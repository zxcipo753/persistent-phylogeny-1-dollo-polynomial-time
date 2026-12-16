module

public import PersistentPhylogeny.Intervals

@[expose] public section

/-! An alternative dense encoding for a list of labels. Each position of
the ground set is charged to its first label. The two consecutive events
for a label delimit exactly its fresh weight, including zero. -/
namespace PersistentPhylogeny.Intervals

open Hereditary

variable {d : ℕ}

def startMark (j w : ℕ) : Mark := ⟨j,1,w⟩
def endMark (j : ℕ) : Mark := ⟨j,-1,0⟩

def pack (j : ℕ) (U : Rows d) : List (Rows d) → List Mark × ℕ
  | [] => ([],U.card)
  | s :: ss =>
    let r := pack (j+1) (U \ s) ss
    (startMark j (U ∩ s).card :: endMark j :: r.1,r.2)

lemma pack_ordered (j : ℕ) (U : Rows d) (ss : List (Rows d)) (lo hi : ℕ) :
    Ordered lo hi (pack j U ss).1 (fun _ => 0) := by
  induction ss generalizing j U with
  | nil => trivial
  | cons s ss ih =>
    let w := (U ∩ s).card
    have h : add (endMark j) (add (startMark j w) (fun _ => 0)) = (fun _ => 0) := by
      funext i
      simp only [add,bump,startMark,endMark]
      split_ifs <;> omega
    change Ordered lo hi (startMark j w :: endMark j :: (pack (j+1) (U \ s) ss).1) _
    rw [Ordered,Ordered,h]
    refine ⟨?_,?_,ih _ _⟩
    · intro i k _ hik _
      simp only [add,bump,startMark]
      split_ifs <;> omega
    · intro i k _ _ _
      exact ⟨le_rfl,le_rfl⟩

lemma pack_length (j : ℕ) (U : Rows d) (ss : List (Rows d)) :
    (pack j U ss).1.length = 2 * ss.length := by
  induction ss generalizing j U with
  | nil => rfl
  | cons s ss ih =>
    simp only [pack,List.length_cons,ih]
    omega

lemma pack_count (j : ℕ) (U : Rows d) (ss : List (Rows d)) (a b : ℕ) :
    Count a b (pack j U ss).1 = 2 * (min b (j + ss.length) - max a j) := by
  induction ss generalizing j U with
  | nil =>
    change 0 = 2 * (min b (j + 0) - max a j)
    omega
  | cons s ss ih =>
    have h := ih (j+1) (U \ s)
    unfold Count at h ⊢
    simp only [pack,List.filter_cons,keep,startMark,endMark,decide_eq_true_eq,List.length_cons]
    split
    · simp only [List.length_cons]
      omega
    · omega

lemma pack_sweep (j w i g : ℕ) (es : List Mark) :
    misses (startMark j w :: endMark j :: es) g i =
      (if j < i then 0 else w) + misses es g i := by
  by_cases h : j < i
  · simp [misses,sweep,bump,startMark,endMark,weight,h]
  · simp [misses,sweep,bump,startMark,endMark,weight,h,Nat.add_left_comm]

lemma pack_correct (j : ℕ) (U : Rows d) (ss : List (Rows d)) (i : ℕ) :
    misses (pack j U ss).1 (pack j U ss).2 i =
      (U \ ((ss.take (i-j)).toFinset.biUnion id)).card := by
  induction ss generalizing j U with
  | nil => simp [pack,misses,sweep]
  | cons s ss ih =>
    simp only [pack,pack_sweep,ih]
    by_cases h : j < i
    · simp only [h,↓reduceIte,Nat.zero_add]
      rw [show i-j = (i-(j+1))+1 by omega,List.take_succ_cons,
        List.toFinset_cons,Finset.biUnion_insert]
      congr 1
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union,id_eq]
      tauto
    · have e : i-j = 0 := by omega
      have e' : i-(j+1) = 0 := by omega
      simp only [h,↓reduceIte,e,e',List.take_zero,List.toFinset_nil,Finset.biUnion_empty,Finset.sdiff_empty]
      exact Finset.card_inter_add_card_sdiff U s

theorem encoding (ss : List (Rows d)) :
    Encodes ss (pack 0 Finset.univ ss).1 (pack 0 Finset.univ ss).2 := by
  refine ⟨pack_ordered _ _ _ _ _,⟨?_,?_⟩,?_⟩
  · rw [pack_length,pack_count]
    simp
  · intro a b _
    rw [pack_count]
    omega
  · intro i _
    simpa only [Nat.sub_zero] using pack_correct 0 Finset.univ ss i

def selectPrefix (ss : List (Rows d)) : Option ℕ × ℕ :=
  let r := pack 0 Finset.univ ss
  firstPrefix ss.length r.1 r.2

/-- The second result counts the halving sweeps and pruning visits.
Forming the dense weight table is a separate pass through the input. -/
theorem select_correct (ss : List (Rows d)) :
    let uncovered := fun i => (Finset.univ \ ((ss.take i).toFinset.biUnion id)).card
    let r := selectPrefix ss
    r.2 ≤ 1 + 31 * ss.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ ss.length → 1 < uncovered i
    | some j => j < ss.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i) :=
  label_prefix ss _ _ (encoding ss)

end PersistentPhylogeny.Intervals
