module

public import PersistentPhylogeny.RunOrder

@[expose] public section

/-! Round-robin semantics. Each job gets one time slot per round.
Only a job reporting structural completion at this clock tick presents
its buffered queries. A tie is resolved in list order. Cancelled jobs
have no observable suffix. The completed buffers are folded in job
order for the audit of legal addresses. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

def arrive (L : Rule (Fin m) n) (c : ℕ) : List (Job n m) → Option (Store n m)
  | [] => none
  | j::js =>
    if j.ticks = c then
      match completeJob L j with
      | some t => some t
      | none => arrive L c js
    else arrive L c js

def clock (L : Rule (Fin m) n) (js : List (Job n m)) : ℕ → ℕ → ℕ × Option (Store n m)
  | 0, c => (c,arrive L c js)
  | k+1, c =>
    match arrive L c js with
    | some t => (c,some t)
    | none => clock L js k (c+1)

def issued (c : ℕ) (js : List (Job n m)) :=
  js.flatMap fun j => if j.ticks ≤ c then j.qs else []

lemma arrival (L : Rule (Fin m) n) (c : ℕ) (js : List (Job n m)) :
    (arrive L c js = none ↔ ∀ j ∈ js, j.ticks = c → completeJob L j = none) ∧
    ∀ t, arrive L c js = some t →
      ∃ j ∈ js, j.ticks = c ∧ completeJob L j = some t := by
  induction js with
  | nil => simp [arrive]
  | cons j js ih =>
    have tail : ∀ t, arrive L c js = some t →
        ∃ z ∈ j::js, z.ticks = c ∧ completeJob L z = some t := by
      intro t ht
      obtain ⟨z,hz,h⟩ := ih.2 _ ht
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
    rw [arrive]
    split
    next he =>
      cases e : completeJob L j with
      | none => exact ⟨by simp only [List.forall_mem_cons,e,implies_true,true_and,ih.1],tail⟩
      | some a =>
        refine ⟨by simp [he,e],?_⟩
        intro t h
        exact ⟨j,List.mem_cons_self,he,e.trans h⟩
    next he => exact ⟨by simp [he,ih.1],tail⟩

lemma timed (L : Rule (Fin m) n) (js : List (Job n m)) (k c : ℕ) :
    let a := clock L js k c
    a.1 ≤ c+k ∧
    (a.2 = none → ∀ j ∈ js, c ≤ j.ticks → j.ticks ≤ c+k → completeJob L j = none) ∧
    ∀ t, a.2 = some t → ∃ j ∈ js, j.ticks = a.1 ∧ completeJob L j = some t := by
  induction k generalizing c with
  | zero =>
    exact ⟨le_rfl,fun h j hj hl hu => (arrival L c js).1.mp h j hj (by omega),
      (arrival L c js).2⟩
  | succ k ih =>
    rw [clock]
    cases he : arrive L c js with
    | some t =>
      refine ⟨Nat.le_add_right _ _,?_,?_⟩
      · intro h
        change some t = none at h
        contradiction
      · exact fun _ h => (arrival L c js).2 _ (he.trans h)
    | none =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (c+1)
      refine ⟨h₁.trans (by omega),?_,h₃⟩
      intro h j hj hl hu
      by_cases eq : j.ticks = c
      · exact (arrival L c js).1.mp he _ hj eq
      · exact h₂ h _ hj (by omega) (by omega)

lemma allocation (M : Bank n m) (s : Store n m) (_L : Rule (Fin m) n)
    (c : ℕ) (js : List (Job n m))
    (h : ∀ j ∈ js, LegalLog s.live (support M) j.qs ∧ n*j.qs.length ≤ j.ticks) :
    LegalLog s.live (support M) (issued c js) ∧ n*(issued c js).length ≤ js.length*c := by
  induction js with
  | nil => exact ⟨LegalLog.nil _ _,by simp [issued]⟩
  | cons j js ih =>
    obtain ⟨l,w⟩ := h j List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have e : issued c (j::js) = (if j.ticks ≤ c then j.qs else []) ++ issued c js := rfl
    rw [e,List.length_cons,Nat.succ_mul]
    split
    next hc =>
      rw [List.length_append,Nat.mul_add]
      exact ⟨l.append a Finset.Subset.rfl,by omega⟩
    next =>
      rw [List.nil_append]
      exact ⟨a,by omega⟩

lemma launched (M : Bank n m) (s : Store n m) (L : Rule (Fin m) n)
    (hn : 0 < n) (hm : 0 < m) (sm : Small M) (a : Base M s)
    (ds : List (Rows n)) (hs : ∀ d ∈ ds, Saturated M d) :
    let j := launch M s ds
    LegalLog s.live (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
    j.ticks ≤ n+m+n*ds.length+reserve s ∧
    (∀ t, completeJob L j = some t →
      Keeps M L s ds t ∧ j.ticks+reserve t = n+m+n*ds.length+reserve s) ∧
    (completeJob L j = none → ¬ Forced M L s ds) := by
  have p := queue_paid hn hm sm L _ s ds a hs le_rfl
  refine ⟨p.legal,p.credits.trans (Nat.le_add_left _ _),?_,?_,p.failure⟩
  · exact (Nat.add_le_add_left p.bound (n+m)).trans_eq (by omega)
  · intro t ht
    obtain ⟨he,hc⟩ := p.success t ht
    exact ⟨he,by simp only [launch,bill,Nat.add_assoc] at *; omega⟩

def charge (n m : ℕ) := n+m+n

def race (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) (D : List (Rows n)) :=
  let js := D.map (fun d => launch M s [d])
  let z := clock L js (charge n m + reserve s) 0
  (z.2,3*z.1,issued z.1 js)

variable {M : Bank n m} {s : Store n m} {D : List (Rows n)}

lemma race_ok (L : Rule (Fin m) n) (hn : 0 < n) (hm : 0 < m) (sm : Small M)
    (a : Base M s) (hd : Downward s.live L) (ok : Refinements M s D) :
    let z := race M L s D
    LegalLog s.live (support M) z.2.2 ∧ n*z.2.2.length ≤ z.2.1 ∧
    z.2.1 ≤ 3*(charge n m+reserve s) ∧
    (z.1 = none → ¬ Possible M L s) ∧
    ∀ t, z.1 = some t → Base M t ∧ Extends M L s t ∧
      (∃ d ∈ t.H, d ∉ s.H) ∧ z.2.1+3*reserve t ≤ 3*(charge n m+reserve s) := by
  let js := D.map (fun d => launch M s [d])
  let k := charge n m+reserve s
  let z := clock L js k 0
  have aux := fun d (h : d ∈ D) => launched M s L hn hm sm a [d]
    (fun x hx => by
      have e : x = d := by simpa using hx
      rw [e]
      exact (ok.2.1 d h).2)
  have he : ∀ d ∈ D, (launch M s [d]).ticks ≤ k := by
    intro d h
    simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,k,charge] using (aux d h).2.2.1
  obtain ⟨hc,hf,hy⟩ := timed L js k 0
  have ht : z.1 ≤ k := by simpa only [Nat.zero_add] using hc
  have hl : js.length ≤ 3 := by simpa [js] using ok.1
  obtain ⟨lg,cr⟩ := allocation M s L z.1 js (by
    intro j hj
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp hj
    exact ⟨(aux d h).1,(aux d h).2.1⟩)
  refine ⟨lg,cr.trans (Nat.mul_le_mul_right _ hl),Nat.mul_le_mul_left _ ht,?_,?_⟩
  · intro h p
    obtain ⟨d,hd',hp⟩ := ok.2.2 L hd p
    have no := hf h _ (List.mem_map.mpr ⟨d,hd',rfl⟩) (Nat.zero_le _)
      ((he d hd').trans (by omega))
    exact (aux d hd').2.2.2.2 no hp
  · intro t ht'
    obtain ⟨j,hj,hz,e⟩ := hy _ ht'
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hj
    obtain ⟨⟨b,extn,sub⟩,eq⟩ := (aux d hd').2.2.2.1 _ e
    refine ⟨b,extn,⟨d,sub (by simp),(ok.2.1 d hd').1⟩,?_⟩
    change 3*z.1+3*reserve t ≤ 3*k
    have hh : (launch M s [d]).ticks = z.1 := hz
    simp only [List.length_cons,List.length_nil] at eq
    unfold k charge
    omega

end PersistentPhylogeny.Run
