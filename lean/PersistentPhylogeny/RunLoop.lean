module

public import PersistentPhylogeny.RunPass

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {A : Fin m → Bool} {M : Bank n m} {L : Rule (Fin m) n}
  {s : Store n m}

def commit (a : Job n m) (f : Store n m → Job n m) : Job n m :=
  match a.out with
  | none => a
  | some t => bill a.ticks a.qs (f t)

def loop (u : Layout n) (M : Bank n m) (L : Rule (Fin m) n) : ℕ → Store n m → Job n m
  | 0, _ => reject n m 0
  | k+1, s =>
    if h : s.live.Nonempty then
      let W := locate s.H (support M (s.live.min' h))
      commit (phase u M L s W) (loop u M L k)
    else ⟨some s,0,[]⟩

structure Ended (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) (j : Job n m)
    (cap : ℕ) : Prop where
  legal : LegalLog s.live (support M) j.qs
  paid : n*j.qs.length ≤ j.ticks
  bound : j.ticks ≤ cap
  failure : j.out = none → ¬ Possible M L s
  success : ∀ t, j.out = some t → Base M t ∧ Extends M L s t ∧ t.live = ∅

lemma link {j : Job n m} {f : Store n m → Job n m} {c : ℕ}
    (v : Step M L s j)
    (h : ∀ t, j.out = some t → Ended M L t (f t) (c+3*reserve t)) :
    Ended M L s (commit j f) (c+8*(n+m)+3*reserve s) := by
  have hc := v.cost
  unfold commit
  cases e : j.out with
  | none =>
    dsimp only
    refine ⟨v.legal,v.credit,by omega,v.no,?_⟩
    intro t ht
    rw [e] at ht
    contradiction
  | some t =>
    dsimp only
    obtain ⟨_,extn,_⟩ := v.yes t e
    have g := h t e
    rw [e,doneCredit] at hc
    refine ⟨v.legal.append g.legal extn.2.1,?_,?_,?_,?_⟩
    · rw [bill]
      dsimp only
      rw [List.length_append,Nat.mul_add]
      exact Nat.add_le_add v.credit g.paid
    · change j.ticks+(f t).ticks ≤ _
      have := g.bound
      omega
    · exact fun hn hp => g.failure hn (hp.mono extn.2.1 Finset.Subset.rfl)
    · intro u hu
      obtain ⟨b,d,z⟩ := g.success u hu
      exact ⟨b,extn.trans d,z⟩

lemma loop_ok (u : Layout n) (hn : 0 < n) (hm : 0 < m) (sm : Small M)
    (k : ℕ) (s : Store n m) (a : Base M s) (hd : Downward s.live L)
    (fit : FitsInput u M s.live) (hk : 2*limit n m < progress M s+k) :
    Ended M L s (loop u M L k s) (k*(8*(n+m))+3*reserve s) := by
  induction k generalizing s with
  | zero =>
    have := progress_le hn hm sm a
    omega
  | succ k ih =>
    rw [loop]
    split
    next h =>
      let i := s.live.min' h
      let W := locate s.H (support M i)
      have hw := located a (support M i)
      have ha : (assigned M s W).Nonempty :=
        ⟨i,Finset.mem_filter.mpr ⟨Finset.min'_mem _ h,rfl⟩⟩
      have p := phase_ok u hn hm sm a hd fit hw ha
      rw [Nat.succ_mul]
      apply link p
      intro t ht
      obtain ⟨b,e,gt⟩ := p.yes t ht
      exact ih t b (hd.mono e.2.1) (fun f j hj => fit f j (e.2.1 hj)) (by omega)
    next h =>
      have hz := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨LegalLog.nil _ _,by simp,Nat.zero_le _,?_,?_⟩
      · intro e
        change some s = none at e
        contradiction
      · intro t ht
        change some s = some t at ht
        obtain rfl := Option.some.inj ht
        exact ⟨a,unchanged _ _ _,hz⟩

def fuel (n m : ℕ) := 2*limit n m+1

def start (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) :=
  let j := launch M (initial A n) (Uniform.seeds A M)
  commit ⟨completeJob L j,j.ticks,j.qs⟩ (loop u M L (fuel n m))

def solution (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m) :=
  Base M s ∧ activeZeroSets A M ⊆ s.H ∧ ∀ i ∈ inactive A, Saved M L s.H i

lemma initial_forced (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) :
    Feasible (inactive A) (support M) (activeZeroSets A M) L →
      Forced M L (initial A n) (Uniform.seeds A M) := by
  rintro ⟨B,w⟩
  have h := (w.2.insert (A := ∅) (fun _ _ => not_crosses_empty_left _)).insert
    (A := Finset.univ) (fun _ _ => not_crosses_univ_left _)
  refine ⟨B,w.1,h.mono (events_le ?_
    (fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_gain hi)))
    (fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_loss hi))))⟩
  intro x hx
  rw [(Uniform.seeds_spec A M).1] at hx
  rcases Finset.mem_union.mp hx with g | g
  · simp only [initial,Finset.mem_insert,Finset.mem_singleton] at g
    rcases g with rfl | rfl <;> simp
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_req g))

lemma sat_seeds (A : Fin m → Bool) (M : Bank n m) :
    ∀ x ∈ Uniform.seeds A M, Saturated M x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  intro p q he hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrFun he i).symm.trans
    (Finset.mem_filter.mp hp).2⟩

lemma budget (hn : 0 < n) (hm : 0 < m) (s : Store n m) (q : ℕ) (hq : q ≤ m) :
    3*(n+m+n*q+reserve s)+fuel n m*(8*(n+m)) ≤ 400*(n*m) := by
  have h₁ := Nat.mul_le_mul_left n (min_le_right n m)
  have h₂ := Nat.mul_le_mul_right m (min_le_left n m)
  have h₃ := Nat.le_mul_of_pos_right n hm
  have h₄ := Nat.le_mul_of_pos_left m hn
  have h₅ := Nat.mul_le_mul_left n hq
  have h₆ := Nat.mul_le_mul_left n (Direct.row_limit s.live)
  have h₇ := Nat.mul_le_mul_left (n+m) (Nat.sub_le (limit n m) s.H.card)
  have he : (n+m)*limit n m = 8*(n*min n m+min n m*m) := by unfold limit; ring
  have hf : fuel n m*(8*(n+m)) = 16*((n+m)*limit n m)+8*(n+m) := by
    unfold fuel
    ring
  have hs : 3*n*s.live.card = 3*(n*s.live.card) := by ring
  unfold reserve
  rw [hf,hs]
  omega

theorem whole_loop (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (hn : 0 < n) (hm : 0 < m) (sm : Small M) (hd : Downward (inactive A) L)
    (fit : FitsInput u M (inactive A)) :
    let j := start u A M L
    LegalLog (inactive A) (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
    j.ticks ≤ 400*(n*m) ∧
    (j.out = none → ¬ TreeExists A M L) ∧
    ∀ t, j.out = some t → solution A M L t := by
  let s := initial A n
  let ds := Uniform.seeds A M
  let j := launch M s ds
  have budget' := budget hn hm s ds.length (Uniform.seeds_spec A M).2
  obtain ⟨lg,cr,lim,yes,no⟩ := launched M s L hn hm sm (initial_base A M) ds (sat_seeds A M)
  change LegalLog (inactive A) (support M) j.qs at lg
  change j.ticks ≤ n+m+n*ds.length+reserve s at lim
  simp only [start,commit]
  cases e : completeJob L (launch M (initial A n) (Uniform.seeds A M)) with
  | none =>
    refine ⟨lg,cr,show j.ticks ≤ _ by omega,?_,?_⟩
    · exact fun _ h => no e (initial_forced A M L (tree_forward hd h))
    · intro t ht
      change none = some t at ht
      contradiction
  | some t =>
    obtain ⟨⟨b,extn,keep⟩,eq⟩ := yes _ e
    have sub : t.live ⊆ inactive A := extn.2.1
    have p := loop_ok u hn hm sm (fuel n m) t b (hd.mono sub)
      (fun h i hi => fit h i (sub hi)) (by unfold fuel; omega)
    refine ⟨lg.append p.legal sub,?_,?_,?_,?_⟩
    · change n*(j.qs++(loop u M L (fuel n m) t).qs).length ≤
        j.ticks+(loop u M L (fuel n m) t).ticks
      rw [List.length_append,Nat.mul_add]
      exact Nat.add_le_add cr p.paid
    · change j.ticks+(loop u M L (fuel n m) t).ticks ≤ _
      have := p.bound
      change j.ticks+reserve t = n+m+n*ds.length+reserve s at eq
      omega
    · intro h g
      exact p.failure h ((tree_forward hd g).mono sub (Finset.empty_subset _))
    · intro r hg
      obtain ⟨v,ex,z⟩ := p.success r hg
      have all := extn.trans ex
      refine ⟨v,?_,fun i hi => all.2.2 i hi (by rw [z]; exact Finset.notMem_empty _)⟩
      rw [← (Uniform.seeds_spec A M).1]
      exact Finset.Subset.trans keep ex.1

end PersistentPhylogeny.Run
