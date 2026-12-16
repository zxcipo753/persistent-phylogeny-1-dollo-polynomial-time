module

public import PersistentPhylogeny.QueueStep

@[expose] public section

/-! Queue progress and accounting. The remaining stack plus twice the
number of live columns decreases on every pop. Only a new hierarchy
entry triggers a scan of the column bank. -/
namespace PersistentPhylogeny.QueueScan

open Hereditary

structure Run (m n : ℕ) where
  result : Option (List (Rows n) × Cursor m n)
  work : ℕ
  peak : ℕ

variable {n m : ℕ}

/-- A checkpoint counts vector records in the accepted list, stack
and query log. A loss shared by two records may be charged twice. -/
def records (H : List (Rows n)) (c : Cursor m n) :=
  H.length+c.stack.length+c.log.length

def charge (k b : ℕ) (r : Run m n) : Run m n :=
  ⟨r.result,k+r.work,max b r.peak⟩

def loop (S : Fin m → Rows n) : ℕ → List (Rows n) → Cursor m n → Run m n
  | 0, H, c => ⟨some (H,c),2,records H c⟩
  | k+1, H, c =>
    let b := records H c
    match c.stack with
    | [] => ⟨some (H,c),2,b⟩
    | d :: xs =>
      let a := screen d H
      match a.1 with
      | none => ⟨none,a.2+5,b⟩
      | some false => charge (a.2+5) b (loop S k H (pop c xs))
      | some true =>
        let u := dispatch S d (pop c xs)
        charge (a.2+5+u.2) b (loop S k (d::H) u.1)

def Correct (F : Rows m) (S : Fin m → Rows n) (H : List (Rows n)) (c : Cursor m n) :
    Option (List (Rows n) × Cursor m n) → Prop
  | none => ∀ L K, Laminar K → ¬ Holds S H c L K
  | some (A,r) =>
    Ready F S A r ∧ r.stack = [] ∧
      ∀ L K, Laminar K → (Holds S H c L K ↔ Holds S A r L K)

def perPop (n D : ℕ) := 19+5*n+D*(27+39*n)
def perScan (n m : ℕ) := 2+m*(44+38*n)
def allowance (n m D k l : ℕ) := 2+k*perPop n D+(D-l)*perScan n m

variable {F : Rows m} {S : Fin m → Rows n} {H A : List (Rows n)} {c r : Cursor m n}

lemma pull {o : Option (List (Rows n) × Cursor m n)} (h : Correct F S A r o)
    (e : ∀ L K, Laminar K → (Holds S H c L K ↔ Holds S A r L K)) :
    Correct F S H c o := by
  cases o with
  | none => exact fun L K hl => mt (e L K hl).mp (h L K hl)
  | some a =>
    rcases a with ⟨xs,t⟩
    exact ⟨h.1,h.2.1,fun L K hl => (e L K hl).trans (h.2.2 L K hl)⟩

lemma length_limit (h : Ready F S H c) : H.length ≤ 2*n := by
  have hl := card_laminar_fin_le H.toFinset h.lam
    (fun x hx => h.positive x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup h.unique] at hl
  omega

lemma bounds (h : Ready F S H c) {k B : ℕ} (hk : mass c ≤ k) (hb : H.length+k ≤ B) :
    H.length ≤ min B (2*n) ∧ records H c ≤ B+m := by
  have hl := length_limit h
  have hf : F.card ≤ m := by
    simpa using Finset.card_le_card (Finset.subset_univ F)
  have hs := h.size
  unfold mass at hk
  unfold records
  omega

lemma finished (h : Ready F S H c) (e : c.stack = []) :
    Correct F S H c (some (H,c)) := ⟨h,e,fun _ _ _ => Iff.rfl⟩

lemma conflict {d : Rows n} {xs : List (Rows n)} (e : c.stack = d::xs)
    (ha : (screen d H).1 = none) : Correct F S H c none := by
  intro L K hl h
  obtain ⟨x,hx,hc⟩ := (screen_eq d H).1.mp ha
  have hmem : d ∈ c.stack := by rw [e]; exact List.mem_cons_self
  exact hl d (h.2.2.2 d hmem (hc.1.mono Finset.inter_subset_left)) x (h.1 _ hx) hc

lemma screen_cost {d : Rows n} {D : ℕ} (hl : H.length ≤ D) :
    (screen d H).2+5 ≤ perPop n D := by
  have h := (screen_eq d H).2.2
  have hx := Nat.mul_le_mul_right (27+39*n) hl
  unfold perPop
  omega

lemma skip_budget {l k D a w : ℕ} (ha : a ≤ perPop n D)
    (hw : w ≤ allowance n m D k l) : a+w ≤ allowance n m D (k+1) l := by
  unfold allowance at hw ⊢
  rw [Nat.succ_mul]
  omega

lemma scan_budget {l k D a b w : ℕ} (hl : l < D) (ha : a ≤ perPop n D)
    (hb : b ≤ perScan n m) (hw : w ≤ allowance n m D k (l+1)) :
    a+b+w ≤ allowance n m D (k+1) l := by
  unfold allowance at hw ⊢
  rw [Nat.succ_mul,show D-l = D-(l+1)+1 by omega,Nat.succ_mul]
  omega

set_option maxHeartbeats 1500000 in
lemma loop_spec (h : Ready F S H c) (k B : ℕ) (hk : mass c ≤ k) (hb : H.length+k ≤ B) :
    Correct F S H c (loop S k H c).result ∧
    (loop S k H c).work ≤ allowance n m (min B (2*n)) k H.length ∧
    (loop S k H c).peak ≤ B+m := by
  induction k generalizing H c with
  | zero =>
    have e : c.stack = [] := by
      unfold mass at hk
      cases hs : c.stack with
      | nil => rfl
      | cons => rw [hs,List.length_cons] at hk; omega
    exact ⟨finished h e,by simp [loop,allowance],(bounds h hk hb).2⟩
  | succ k ih =>
    obtain ⟨hl,hp⟩ := bounds h hk hb
    rw [loop]
    dsimp only
    cases e : c.stack with
    | nil =>
      dsimp only
      exact ⟨finished h e,by simp [allowance]; omega,hp⟩
    | cons d xs =>
      dsimp only
      have hc := screen_cost (d := d) hl
      cases ha : (screen d H).1 with
      | none =>
        dsimp only
        refine ⟨conflict e ha,?_,hp⟩
        unfold allowance
        rw [Nat.succ_mul]
        omega
      | some b =>
        obtain ⟨ok,he⟩ := (screen_eq d H).2.1 b ha
        cases b with
        | false =>
          dsimp only
          have hm : mass (pop c xs) ≤ k := by
            simp only [mass,pop,e,List.length_cons] at hk ⊢
            omega
          have hn := mt he.mpr Bool.false_ne_true
          obtain ⟨ho,hw,hv⟩ := ih (pop_ready h xs) hm (by omega)
          exact ⟨pull ho (fun L K _ => skipped e hn L K),skip_budget hc hw,max_le hp hv⟩
        | true =>
          dsimp only
          obtain ⟨hf,hd⟩ := he.mp rfl
          obtain ⟨hr,hm,hw,hu⟩ := dispatched h e hd hf ok
          have hb' : (d::H).length+k ≤ B := by rw [List.length_cons]; omega
          have hk' : mass (dispatch S d (pop c xs)).1 ≤ k := by omega
          have hlt := (bounds hr hk' hb').1
          rw [List.length_cons] at hlt
          obtain ⟨ho,hw',hv⟩ := ih hr hk' hb'
          exact ⟨pull ho hu,scan_budget hlt hc hw hw',max_le hp hv⟩

def initial (F : Rows m) (Q : List (Rows n)) : Cursor m n := ⟨F,Q,[]⟩

def execute (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) :=
  loop S (Q.length+2*m) [] (initial F Q)

lemma initial_ready (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) :
    Ready F S [] (initial F Q) := by
  refine ⟨List.nodup_nil,by simp,?_,by simp,Finset.Subset.rfl,
    fun _ h hn => (hn h).elim,LegalLog.nil _ _,by simp [initial]⟩
  simpa using (laminar_empty (α := Fin n))

lemma execute_spec (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)) :
    Correct F S [] (initial F Q) (execute F S Q).result ∧
    (execute F S Q).work ≤ allowance n m (min (Q.length+2*m) (2*n)) (Q.length+2*m) 0 ∧
    (execute F S Q).peak ≤ Q.length+2*m+m := by
  have hf : F.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ F)
  exact loop_spec (initial_ready F S Q) _ _ (by simp only [mass,initial]; omega) (by simp)

end PersistentPhylogeny.QueueScan
