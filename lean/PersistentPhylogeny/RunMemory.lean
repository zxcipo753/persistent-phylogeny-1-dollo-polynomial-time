module

public import PersistentPhylogeny.LiveRecords

@[expose] public section

/-! Every private bank has a store directory, one stack and a log.
A checkpoint in the middle of a new-node scan reserves the new records
up front. The log counts slots even if the rule will eventually refuse.
Leaf nodes of the forest have a flag distinguishing actual clades from
structural singleton leaves. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {s : Store n m} {d : Rows n}

def Represents (s : Store n m) (t : Hierarchy.Forest n) :=
  Hierarchy.Ready t ∧ Hierarchy.nodes t =
    Finset.univ.image Hierarchy.atom ∪ s.H.erase ∅

lemma forest_mem {t : Hierarchy.Forest n} (h : Represents s t) (d : Rows n) :
    d ∈ Hierarchy.nodes t ↔ (∃ x, d = {x}) ∨ (d ≠ ∅ ∧ d ∈ s.H) := by
  rw [h.2,Finset.mem_union,Finset.mem_image,Finset.mem_erase]
  simp only [Hierarchy.atom,Finset.mem_univ,true_and]
  exact or_congr (exists_congr fun _ => eq_comm) Iff.rfl

/-- The same forest update detects an actual crossing in the store and
implements insertion, including a first insertion on a singleton leaf. -/
theorem forest_insert (M : Bank n m) (s : Store n m) (t : Hierarchy.Forest n)
    (d : Rows n) (h : Represents s t) (hd : d.Nonempty) :
    (Hierarchy.update d t).2 ≤ 8+69*n ∧
    ((Hierarchy.update d t).1.isSome = true ↔ Fits s d) ∧
    ∀ v, (Hierarchy.update d t).1 = some v → Represents (after M s d) v := by
  obtain ⟨w,ok,_⟩ := Hierarchy.hierarchy_update d t hd h.1.valid h.1.full h.1.lam
  have size := Hierarchy.limit h.1
  refine ⟨by omega,ok.trans ?_,?_⟩
  · constructor
    · intro f x hx
      by_cases e : x = ∅
      · rw [e]
        exact not_crosses_empty_right _
      exact f _ ((forest_mem h x).mpr (Or.inr ⟨e,hx⟩))
    · intro f x hx
      rcases (forest_mem h x).mp hx with ⟨y,rfl⟩ | a
      · exact not_crosses_singleton_right _ _
      · exact f _ a.2
  · intro v hv
    obtain ⟨a,e⟩ := Hierarchy.advance h.1 hd hv
    refine ⟨a,?_⟩
    rw [e,h.2]
    ext x
    simp only [after,Finset.mem_insert,Finset.mem_union,Finset.mem_erase]
    have : x = d → x ≠ ∅ := fun eq => eq.symm ▸ hd.ne_empty
    tauto

def privateWords (n m : ℕ) := (limit n m+4*m)*(n+1)+32*(n+m)

def footprint (s : Store n m) (ds : List (Rows n)) (q : ℕ) :=
  (s.H.card+ds.length+q)*(n+1)+32*(n+m)

/-- Reachable program counters before each pop. The already written
log is external to the unevaluated suffix. -/
inductive Checkpoint (M : Bank n m) (s : Store n m) (ds : List (Rows n)) :
    Store n m → List (Rows n) → ℕ → Prop
  | beginRun : Checkpoint M s ds s ds 0
  | skip {t a l q} (p : Checkpoint M s ds t (a::l) q) (dup : a ∈ t.H) :
      Checkpoint M s ds t l q
  | insert {t a l q} (p : Checkpoint M s ds t (a::l) q)
      (fresh : a ∉ t.H) (fits : Fits t a) :
      Checkpoint M s ds (after M t a) (push M a (crossed M t a)++l)
        (q+(crossed M t a).card)

theorem bank_capacity (M : Bank n m) (s : Store n m) (ds : List (Rows n))
    (t : Store n m) (l : List (Rows n)) (q : ℕ)
    (hn : 0 < n) (hm : 0 < m) (sm : Small M) (a : Base M s)
    (len : ds.length ≤ m) (sat : ∀ x ∈ ds, Saturated M x)
    (p : Checkpoint M s ds t l q) :
    Base M t ∧ l.length+2*t.live.card ≤ ds.length+2*s.live.card ∧
    q+t.live.card = s.live.card ∧ footprint t l q ≤ privateWords n m := by
  have aux : Base M t ∧ (∀ x ∈ l, Saturated M x) ∧
      l.length+2*t.live.card ≤ ds.length+2*s.live.card ∧
      q+t.live.card = s.live.card := by
    induction p with
    | beginRun => exact ⟨a,sat,le_rfl,Nat.zero_add _⟩
    | skip _ _ ih =>
      obtain ⟨b,h,u,v⟩ := ih
      rw [List.length_cons] at u
      exact ⟨b,(List.forall_mem_cons.mp h).2,by omega,v⟩
    | @insert t d l q _ _ ok ih =>
      obtain ⟨b,h,u,v⟩ := ih
      obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp h
      obtain ⟨hc,hw,_⟩ := counts (ds := l) M t d
      rw [List.length_cons] at u
      refine ⟨next_base b hd ok,?_,by omega,by omega⟩
      intro x hx
      rcases (stack_mem _ _ _ _ _).mp (List.mem_toFinset.mpr hx) with
        ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | e
      · exact hd.union (column M i)
      · exact hd.diff (column M i)
      · exact hl _ (List.mem_toFinset.mp e)
  obtain ⟨b,_,u,v⟩ := aux
  have size := b.bound sm hn hm
  have live := Direct.row_limit s.live
  exact ⟨b,u,v,Nat.add_le_add_right (Nat.mul_le_mul_right (n+1)
    (show t.H.card+l.length+q ≤ limit n m+4*m by omega)) _⟩

end PersistentPhylogeny.Run
