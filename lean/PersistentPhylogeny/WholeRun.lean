module

public import PersistentPhylogeny.EmitRun
public import PersistentPhylogeny.RecordBank
public import PersistentPhylogeny.RowClasses

@[expose] public section

/-! Deterministic block accounting. The clock is a synchronous cost
semantics, not the evaluation order of Lean expressions. A vector slot
is n ticks, a directory sweep n+m. Ticks within one mode have equal
duration, including on jobs cancelled part way through a sweep.

The initial table and row trie, the final per-column hierarchy walks
and stable counting sort have separate budgets. No call to a decision
oracle is made while printing. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {A : Fin m → Bool} {M : Bank n m} {L : Rule (Fin m) n}

lemma paint_lt {k : ℕ} (E : Fin k → Rows n) (i : ℕ) (h : i ≤ k) (j : Fin k) :
    ((paint E i h).parent j).val ≤ j.val := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [paint]
    dsimp only
    split
    next e =>
      subst j
      split
      · rw [(placements E i _).2]
        exact findLastIdx_le _ _ _
      · exact Nat.zero_le _
    next => exact ih _

def emit (A : Fin m → Bool) (M : Bank n m) (H : Family n) : CompactTree n m A :=
  let l := eventsOf A M H
  let a := printTree A M H
  ⟨l.length,a.parent,paint_lt (fun i => (l.get i).1) l.length le_rfl,
    fun i => (l.get i).2,a.last⟩

lemma same_tree {k : ℕ} (ev : Fin k → Event m)
    {f g : Fin k → Fin (k+1)} {x y : Fin n → Fin (k+1)}
    (a : ∀ i, (f i).val ≤ i.val) (b : ∀ i, (g i).val ≤ i.val)
    (e : f = g) (d : x = y) :
    (⟨k,f,a,ev,x⟩ : CompactTree n m A) = ⟨k,g,b,ev,y⟩ := by
  subst g y
  rfl

def driver (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) :=
  if (countRows M).1 ≤ 2*m+1 then start u A M L else reject n m 0

def stride (u : Layout n) (m : ℕ) := if u.sparse then 1 else min n m

def readCost (n m : ℕ) := 128*(n+m)+256*(n*m)

def outputCost (A : Fin m → Bool) (M : Bank n m) : Option (Store n m) → ℕ
  | none => 1
  | some s => 512*(n*m)+64*(n+m)+(printTree A M s.H).work

/-- Directory space, shared vectors, and four banks (checkpoint and
three trials). Jobs have at most m initial entries and two per retired
column. Logs have separate address space including rejected jobs.
Discovery scratch is reused on the next pass. -/
def words (n m : ℕ) :=
  8*(n*m)+128*(n+m)+4*privateWords n m+
    128*(n+n*m)+400*(m*(n+1))

structure Execution (n m : ℕ) (A : Fin m → Bool) where
  answer : Option (CompactTree n m A)
  queries : List (Query m n)
  work : ℕ
  space : ℕ

def execute (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) :
    Execution n m A :=
  let j := driver u A M L
  ⟨j.out.map (fun s => emit A M s.H),j.qs,
    readCost n m + 16384*(j.ticks*stride u m) + outputCost A M j.out,words n m⟩

def Complete (M : Bank n m) (L : Rule (Fin m) n) (r : Execution n m A) :=
  (r.answer.isSome = true ↔ TreeExists A M L) ∧
  (∀ T, r.answer = some T → T.numEdges ≤ 2*m ∧ Output M L T) ∧
  LegalLog (inactive A) (support M) r.queries

lemma storage (hn : 0 < n) (hm : 0 < m) : words n m ≤ 4096*(n*m) := by
  have h := Nat.le_mul_of_pos_right n hm
  have g := Nat.le_mul_of_pos_left m hn
  have ha := Nat.mul_le_mul_right (n+1) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 8 (min_le_right n m)) (4*m))
  have e : (8*m+4*m)*(n+1) = 12*(n*m)+12*m := by ring
  have f : m*(n+1) = n*m+m := by ring
  unfold words privateWords limit
  rw [f]
  omega

lemma completed (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (hn : 0 < n) (hm : 0 < m) (hd : Downward (inactive A) L)
    (fit : FitsInput u M (inactive A)) :
    let r := execute u A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
      r.work ≤ 6600000*(n*m*stride u m) ∧ r.space ≤ 4096*(n*m) := by
  let j := driver u A M L
  have h : LegalLog (inactive A) (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
      j.ticks ≤ 400*(n*m) ∧ (j.out = none → ¬ TreeExists A M L) ∧
      ∀ t, j.out = some t → solution A M L t := by
    unfold j driver
    rw [(profile_count M).1]
    split
    next sm => exact whole_loop u A M L hn hm sm hd fit
    next big =>
      refine ⟨LegalLog.nil _ _,by simp [reject],Nat.zero_le _,
        fun _ t => big (small_of_tree hd t),?_⟩
      intro t ht
      change none = some t at ht
      contradiction
  obtain ⟨lg,cr,cap,no,yes⟩ := h
  have q : j.qs.length ≤ 400*m := by
    apply Nat.le_of_mul_le_mul_left _ hn
    exact (cr.trans cap).trans_eq (by ring)
  have h₁ := Nat.le_mul_of_pos_right n hm
  have h₂ := Nat.le_mul_of_pos_left m hn
  have h₃ : n*m ≤ n*m*stride u m :=
    Nat.le_mul_of_pos_right _ (by unfold stride; split <;> omega)
  have h₄ : j.ticks*stride u m ≤ 400*(n*m*stride u m) :=
    (Nat.mul_le_mul_right _ cap).trans_eq (by ring)
  have emitOK : ∀ t, j.out = some t → Output M L (emit A M t.H) ∧
      (printTree A M t.H).work ≤ 2+n+2*m+2*m*(12+12*n) := by
    intro t e
    obtain ⟨v,p,r,w⟩ := emission A M L t hd (yes _ e)
    have eq : emit A M t.H = buildCompactTree A M (loss t.H) :=
      same_tree (fun i => ((eventsOf A M t.H).get i).2)
        (paint_lt _ _ _) (buildCompactTree A M (loss t.H)).parent_lt p r
    rw [eq]
    exact ⟨v,w⟩
  refine ⟨?_,q,?_,storage hn hm⟩
  · unfold Complete
    refine ⟨?_,?_,lg⟩
    · change (j.out.map (fun s => emit A M s.H)).isSome = true ↔ _
      cases e : j.out with
      | none => exact iff_of_false Bool.false_ne_true (no e)
      | some t =>
        obtain ⟨_,hv,hr⟩ := (emitOK t e).1
        exact iff_of_true rfl ⟨_,_,_,(emit A M t.H).toGeneral hv,(emit A M t.H).toGeneral_realizes hv,hr⟩
    · intro T ht
      change j.out.map (fun s => emit A M s.H) = some T at ht
      obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨(emitOK s hs).1.1,(emitOK s hs).1⟩
  · change readCost n m+16384*(j.ticks*stride u m)+outputCost A M j.out ≤ _
    unfold readCost
    cases e : j.out with
    | none => rw [outputCost]; omega
    | some s =>
      have w := (emitOK s e).2
      have ee : 2*m*(12+12*n) = 24*m+24*(n*m) := by ring
      rw [outputCost]
      omega

def dense (n : ℕ) : Layout n := ⟨Equiv.refl _,false⟩
def ordered (ρ : Fin n ≃ Fin n) : Layout n := ⟨ρ,true⟩

theorem whole_dense (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (hn : 0 < n) (hm : 0 < m) (hd : Downward (inactive A) L) :
    let r := execute (dense n) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m*min n m) ∧ r.space ≤ 4096*(n*m) :=
  completed (dense n) A M L hn hm hd (by intro h; contradiction)

theorem whole_interval (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (hn : 0 < n) (hm : 0 < m) (hd : Downward (inactive A) L)
    (fit : ∀ i ∈ inactive A, Intervals.TwoRuns (fun x => (ρ x).val) (support M i)) :
    let r := execute (ordered ρ) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m) ∧ r.space ≤ 4096*(n*m) := by
  have h := completed (ordered ρ) A M L hn hm hd (fun _ => fit)
  simpa only [stride,ordered,↓reduceIte,Nat.mul_one] using h

end PersistentPhylogeny.Run
