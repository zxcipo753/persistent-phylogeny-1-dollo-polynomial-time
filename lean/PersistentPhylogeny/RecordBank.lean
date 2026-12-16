module

public import PersistentPhylogeny.RunMemory

@[expose] public section

/-! Column directories are indexed by the original identifier. Values
of type Rows in the owner field are handles to immutable clades. Bits
on a retired record are ignored. All rows in the rank queries are in
the supplied order, and all query vectors use original coordinates. -/
namespace PersistentPhylogeny.Run

open Hereditary SparseGraph IntervalCrossing
open scoped Classical

variable {n m : ℕ}

structure Entry (n : ℕ) where
  owner : Rows n
  active : Bool

abbrev Directory (n m : ℕ) := Fin m → Entry n

def Accurate (M : Bank n m) (s : Store n m) (R : Directory n m) :=
  ∀ i, ((R i).active = true ↔ i ∈ s.live) ∧
    (i ∈ s.live → (R i).owner = locate s.H (support M i))

def initDir (A : Fin m → Bool) (M : Bank n m) : Directory n m :=
  fun i => ⟨if (support M i).Nonempty then Finset.univ else ∅,!A i⟩

lemma initDir_ok (A : Fin m → Bool) (M : Bank n m) :
    Accurate M (initial A n) (initDir A M) := by
  intro i
  refine ⟨by simp [initDir,initial,inactive],?_⟩
  intro _
  have b := initial_base A M
  have a := located b (support M i)
  have sub := enclosed (initial A n).H (support M i)
  simp only [initDir]
  split
  next h =>
    rcases Finset.mem_insert.mp a with e | e
    · rw [e] at sub
      exact (h.ne_empty (Finset.subset_empty.mp sub)).elim
    · exact (Finset.mem_singleton.mp e).symm
  next h =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact (Finset.Subset.antisymm (least b.zero Finset.Subset.rfl) (Finset.empty_subset _)).symm

def flags (u : Layout n) (M : Bank n m) (d : Rows n) (i : Fin m) :=
  let p := (RankTable.make (marks u d) n).1
  let q := (RankTable.make (invert (marks u d)) n).1
  if h : (support M i).Nonempty then
    let z := endpoints u (support M i) i.val h
    ((test p q n z).1,!(inside q z).1)
  else (false,true)

lemma flags_ok (u : Layout n) (M : Bank n m) (d : Rows n) (i : Fin m)
    (h : Intervals.TwoRuns u.rank (support M i)) :
    ((flags u M d i).1 = true ↔ Crosses d (support M i)) ∧
    ((flags u M d i).2 = true ↔ support M i ⊆ d) := by
  unfold flags
  dsimp only
  split
  next hp =>
    obtain ⟨_,l,r,e⟩ := endpoint_eq u _ i.val hp h
    obtain ⟨_,_,f,g⟩ := record_flags u _ d _ ⟨l,r⟩ e
    exact ⟨f,by simpa using g⟩
  next hp =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hp]
    exact ⟨iff_of_false Bool.false_ne_true (not_crosses_empty_right _),
      iff_of_true rfl (Finset.empty_subset _)⟩

def refresh (u : Layout n) (M : Bank n m) (d : Rows n) (R : Directory n m) :
    Directory n m := fun i =>
  if (R i).active then
    let v := flags u M d i
    let c := (R i).owner
    ⟨if v.2 = true ∧ d.card < c.card then d else c,!v.1⟩
  else R i

def remove (R : Directory n m) (E : Rows m) : Directory n m :=
  fun i => ⟨(R i).owner,(R i).active && decide (i ∉ E)⟩

def localIds (R : Directory n m) (W : Rows n) :=
  Finset.univ.filter (fun i => (R i).active = true ∧ (R i).owner = W)

def simple (u : Layout n) (M : Bank n m) (H : Family n) (W : Rows n) (i : Fin m) :=
  let S := support M i
  if hp : S.Nonempty then
    decide (S.card = W.card) || oneChild u H W (endpoints u S i.val hp) S.card
  else true

def batchIds (u : Layout n) (M : Bank n m) (s : Store n m) (R : Directory n m) (W : Rows n) :=
  (localIds R W).filter (fun i => simple u M s.H W i = true)

variable {M : Bank n m} {s : Store n m} {R : Directory n m} {u : Layout n}

lemma local_eq (h : Accurate M s R) (W : Rows n) : localIds R W = assigned M s W := by
  ext i
  simp only [localIds,assigned,Finset.mem_filter,Finset.mem_univ,true_and,(h i).1]
  exact and_congr_right fun hi => by rw [(h i).2 hi]

lemma batch_eq (h : Accurate M s R) (b : Base M s) (W : Rows n)
    (hu : u.sparse = true) (fit : FitsInput u M s.live) :
    batchIds u M s R W = easy M s W := by
  ext i
  simp only [batchIds,local_eq h,easy,Finset.mem_filter]
  apply and_congr_right
  intro hi
  have hs := fit hu i (Finset.mem_filter.mp hi).1
  unfold simple
  dsimp only
  split
  next hp =>
    obtain ⟨_,l,r,e⟩ := endpoint_eq u _ i.val hp hs
    rw [Bool.or_eq_true,decide_eq_true_eq]
    exact (complement_lookup u M s W _ _ b ⟨i,hi,rfl⟩ hp ⟨l,r⟩ e).2
  next hp =>
    exact iff_of_true rfl (Or.inl ((Finset.not_nonempty_iff_eq_empty.mp hp).symm ▸ b.zero))

lemma refresh_ok (h : Accurate M s R) (b : Base M s) (hu : u.sparse = true)
    (fit : FitsInput u M s.live) (d : Rows n) (ok : Base M (after M s d)) :
    Accurate M (after M s d) (refresh u M d R) := by
  intro i
  by_cases hi : i ∈ s.live
  · obtain ⟨f,k⟩ := flags_ok u M d i (fit hu _ hi)
    have hn : (!(flags u M d i).1) = true ↔ ¬ Crosses d (support M i) := by
      rw [← f]
      cases (flags u M d i).1 <;> decide
    constructor
    · simp only [refresh,(h i).1.mpr hi,↓reduceIte,hn,after,Finset.mem_sdiff,
        crossed,Finset.mem_filter,hi,true_and]
    · intro _
      simp only [refresh,(h i).1.mpr hi,↓reduceIte,(h i).2 hi,k,redirect_spec M s d b ok,
        redirect]
  · have hn : (R i).active ≠ true := mt (h i).1.mp hi
    simp [refresh,hn,after,hi]

/-- Starting with the exact input directory, the tests read the same
indices as the denotational queue. The two transitions cover all
changes to a committed directory or a private trial copy. -/
theorem live_directory (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (s : Store n m)
    (R : Directory n m) (W d : Rows n) (hu : u.sparse = true)
    (fit : FitsInput u M s.live) (b : Base M s) (h : Accurate M s R) :
    Accurate M (initial A n) (initDir A M) ∧
    localIds R W = assigned M s W ∧ batchIds u M s R W = easy M s W ∧
    Accurate M (rest M s W) (remove R (batchIds u M s R W)) ∧
    (s.live.filter (fun i => (flags u M d i).1 = true)) = crossed M s d ∧
    (Saturated M d → Fits s d → Accurate M (after M s d) (refresh u M d R)) := by
  have e := batch_eq h b W hu fit
  refine ⟨initDir_ok A M,local_eq h W,e,?_,?_,fun sat ok =>
    refresh_ok h b hu fit d (next_base b sat ok)⟩
  · intro i
    rw [e]
    refine ⟨?_,fun hi => (h i).2 (Finset.mem_sdiff.mp hi).1⟩
    simp only [remove,rest,Bool.and_eq_true,decide_eq_true_eq,(h i).1,Finset.mem_sdiff]
  · ext i
    simp only [crossed,Finset.mem_filter]
    exact and_congr_right fun hi => (flags_ok u M d i (fit hu _ hi)).1

end PersistentPhylogeny.Run
