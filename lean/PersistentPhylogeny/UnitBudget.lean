module

public import PersistentPhylogeny.Decision

@[expose] public section

namespace PersistentPhylogeny.UnitBudget

open Counterexamples Hereditary Blocks

abbrev Graph (m : ℕ) := Fin m → Fin m → Bool

variable {n m : ℕ} {S : Fin m → Rows n} {g : Graph m}

def Shared (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : Prop :=
  ∃ B, Valid S B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b

def cap (n : ℕ) (g : Graph m) (b : ℕ) : Rule (Fin m) n :=
  fun i d => decide ((∃ j, g i j = true ∨ g j i = true) → d.card ≤ b)

theorem cap_down (n : ℕ) (g : Graph m) (b : ℕ) : Downward Finset.univ (cap n g b) := by
  intro i _
  refine ⟨by simp [cap], ?_⟩
  intro a d had hd
  exact decide_eq_true (fun h => (Finset.card_le_card had).trans ((of_decide_eq_true hd) h))

lemma witness_of_shared {B : Fin m → Rows n} {b : ℕ} (hv : Valid S B)
    (h : ∀ i j, g i j = true → (B i).card + (B j).card ≤ b) :
    Witness Finset.univ S ∅ (cap n g b) B := by
  refine ⟨?_, by simpa only [events, Finset.empty_union] using ((valid_iff S B).mp hv).2⟩
  intro i _
  refine ⟨hv.1 i, decide_eq_true ?_⟩
  rintro ⟨j, hj | hj⟩
  · exact (Nat.le_add_right _ _).trans (h i j hj)
  · exact (Nat.le_add_left _ _).trans (h j i hj)

lemma valid_of_witness {Q : Family n} {L : Rule (Fin m) n} {B : Fin m → Rows n}
    (h : Witness Finset.univ S Q L B) : Valid S B := by
  have he := h.mono Finset.Subset.rfl (Finset.empty_subset Q)
  apply (valid_iff S B).mpr
  exact ⟨fun i => (h.1 i (Finset.mem_univ _)).1,
    by simpa only [events, Finset.empty_union] using he.2⟩

theorem zero (S : Fin m → Rows n) (g : Graph m) :
    Shared S g 0 ↔ Feasible Finset.univ S ∅ (cap n g 0) := by
  constructor
  · rintro ⟨B,hb,h⟩
    exact ⟨B, witness_of_shared hb h⟩
  · rintro ⟨B,w⟩
    refine ⟨B, valid_of_witness w, ?_⟩
    intro i j hij
    have hi := of_decide_eq_true (w.1 i (Finset.mem_univ _)).2
    have hj := of_decide_eq_true (w.1 j (Finset.mem_univ _)).2
    exact Nat.add_le_add (hi ⟨j,Or.inl hij⟩) (hj ⟨i,Or.inr hij⟩)

def requests (S : Fin m → Rows n) (z : Fin m → Bool) : Family n :=
  (Finset.univ.filter (fun i => z i = true)).image S

theorem request_iff {L : Rule (Fin m) n} (hd : Downward Finset.univ L)
    (S : Fin m → Rows n) (z : Fin m → Bool) :
    Feasible Finset.univ S (requests S z) L ↔
      ∃ B, Witness Finset.univ S ∅ L B ∧ ∀ i, z i = true → B i = ∅ := by
  constructor
  · rintro ⟨B,w⟩
    let b := fun i => if z i then ∅ else B i
    have hl : Laminar (insert ∅ (events Finset.univ S B (requests S z))) :=
      w.2.insert (fun X _ => not_crosses_empty_left X)
    refine ⟨b, ⟨?_, hl.mono (events_le (Finset.empty_subset _) ?_ ?_)⟩,
      fun i hi => by simp [b,hi]⟩
    · intro i hi
      by_cases he : z i = true
      · rw [show b i = ∅ by simp [b, he]]
        exact ⟨Finset.disjoint_empty_left _, (hd i hi).1⟩
      · rw [show b i = B i by simp [b, he]]
        exact w.1 i hi
    · intro i hi
      apply Finset.mem_insert_of_mem
      by_cases he : z i = true
      · rw [show b i = ∅ by simp [b, he], Finset.union_empty]
        exact mem_req (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,he⟩, rfl⟩)
      · rw [show b i = B i by simp [b, he]]
        exact mem_gain hi
    · intro i hi
      by_cases he : z i = true
      · simp [b, he]
      · rw [show b i = B i by simp [b, he]]
        exact Finset.mem_insert_of_mem (mem_loss hi)
  · rintro ⟨B,w,hz⟩
    refine ⟨B, w.1, w.2.mono (events_le ?_ (fun _ hi => mem_gain hi) (fun _ hi => mem_loss hi))⟩
    intro X hX
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hX
    have h : S i ∪ B i ∈ events Finset.univ S B ∅ := mem_gain (Finset.mem_univ _)
    rw [hz _ (Finset.mem_filter.mp hi).2, Finset.union_empty] at h
    exact h

def passes (S : Fin m → Rows n) (g : Graph m) (i j : Fin m) : Bool :=
  (checkedClose Finset.univ S {S i,S j} (cap n g 1)).isSome

def pairGrid (m : ℕ) := (List.finRange m).flatMap
  (fun i => (List.finRange m).map (fun j => (i,j)))

def clause (p : Bool) (ij : Fin m × Fin m) : Clause2 m :=
  ⟨⟨ij.1,p⟩, ⟨ij.2,p⟩⟩

/-- Diagonal pairs encode unit clauses. -/
def formula (S : Fin m → Rows n) (g : Graph m) : List (Clause2 m) :=
  ((pairGrid m).filter (fun ij => g ij.1 ij.2)).map (clause true) ++
  ((pairGrid m).filter (fun ij => !(passes S g ij.1 ij.2))).map (clause false)

def SAT (φ : List (Clause2 m)) : Prop :=
  ∃ z, ∀ c ∈ φ, c.eval z = true

lemma variables_length (m : ℕ) : (pairGrid m).length = m*m := by
  have aux : ∀ l : List (Fin m), (l.flatMap (fun i =>
      (List.finRange m).map (fun j => (i,j)))).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        List.length_finRange, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [pairGrid, aux, List.length_finRange]

theorem quadratic (S : Fin m → Rows n) (g : Graph m) :
    (pairGrid m).length = m*m ∧ (formula S g).length ≤ 2*m*m := by
  refine ⟨variables_length m, ?_⟩
  rw [formula, List.length_append, List.length_map, List.length_map]
  have le := Nat.add_le_add (List.length_filter_le (fun ij => g ij.1 ij.2) (pairGrid m))
    (List.length_filter_le (fun ij => !(passes S g ij.1 ij.2)) (pairGrid m))
  rw [variables_length] at le
  rw [Nat.mul_assoc, two_mul]
  exact le

lemma satisfies (S : Fin m → Rows n) (g : Graph m) (z : Fin m → Bool) :
    (∀ c ∈ formula S g, c.eval z = true) ↔
    (∀ i j, g i j = true → z i = true ∨ z j = true) ∧
    (∀ i j, z i = true → z j = true → passes S g i j = true) := by
  have allPairs : ∀ i j : Fin m, (i,j) ∈ pairGrid m := by
    intro i j
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  constructor
  · intro h
    constructor
    · intro i j he
      have hc := h (clause true (i,j)) (List.mem_append_left _
        (List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨allPairs i j,he⟩,rfl⟩))
      simpa [Clause2.eval, Lit.eval, clause] using hc
    · intro i j hi hj
      by_contra he
      have hc := h (clause false (i,j)) (List.mem_append_right _
        (List.mem_map.mpr ⟨(i,j),List.mem_filter.mpr ⟨allPairs i j,by simp [he]⟩,rfl⟩))
      simp [Clause2.eval, Lit.eval, clause, hi, hj] at hc
  · rintro ⟨he,ht⟩ c hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨⟨i,j⟩, hmem, rfl⟩ := List.mem_map.mp h
      simpa [Clause2.eval, Lit.eval, clause] using he i j (List.mem_filter.mp hmem).2
    · obtain ⟨⟨i,j⟩, hmem, rfl⟩ := List.mem_map.mp h
      have hn : (!(passes S g i j)) = true := (List.mem_filter.mp hmem).2
      change (!(z i) || !(z j)) = true
      cases hi : z i <;> cases hj : z j <;> try rfl
      rw [ht _ _ hi hj] at hn
      contradiction

lemma extend_requests (S : Fin m → Rows n) (g : Graph m) (z : Fin m → Bool)
    (hbase : Feasible Finset.univ S ∅ (cap n g 1))
    (ht : ∀ i j, z i = true → z j = true → passes S g i j = true) :
    Feasible Finset.univ S (requests S z) (cap n g 1) := by
  apply (pairwise (cap_down n g 1) S _).mpr
  intro R hr hc
  have one : ∀ a ∈ requests S z, ∀ b ∈ requests S z,
      Feasible Finset.univ S {a,b} (cap n g 1) := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact (extension (cap_down n g 1) S _).mpr
      ⟨hbase, ht _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2⟩
  have casesR : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases casesR with h | h | h
  · rw [Finset.card_eq_zero.mp h]
    exact hbase
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    have ha := hr (Finset.mem_singleton_self a)
    simpa using one a ha a ha
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp h
    exact one a (hr (by simp)) b (hr (by simp))

theorem unit (S : Fin m → Rows n) (g : Graph m) :
    Shared S g 1 ↔ Feasible Finset.univ S ∅ (cap n g 1) ∧ SAT (formula S g) := by
  constructor
  · rintro ⟨B,hb,h⟩
    let z := fun i => decide (B i = ∅)
    have w := witness_of_shared hb h
    refine ⟨⟨B,w⟩, z, (satisfies S g z).mpr ⟨?_, ?_⟩⟩
    · intro i j hij
      have le := h i j hij
      have hz : (B i).card = 0 ∨ (B j).card = 0 := by omega
      simpa [z] using hz
    · intro i j hi hj
      have hq := (request_iff (cap_down n g 1) S z).mpr
        ⟨B, w, fun _ hx => of_decide_eq_true hx⟩
      have sub : ({S i,S j} : Family n) ⊆ requests S z := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
      exact ((extension (cap_down n g 1) S _).mp (hq.mono Finset.Subset.rfl sub)).2
  · rintro ⟨hbase,z,hz⟩
    obtain ⟨he,ht⟩ := (satisfies S g z).mp hz
    obtain ⟨B,w,hb⟩ := (request_iff (cap_down n g 1) S z).mp
      (extend_requests S g z hbase ht)
    refine ⟨B, valid_of_witness w, ?_⟩
    intro i j hij
    rcases he i j hij with hi | hj
    · rw [hb i hi, Finset.card_empty, Nat.zero_add]
      exact of_decide_eq_true (w.1 j (Finset.mem_univ _)).2 ⟨i,Or.inr hij⟩
    · rw [hb j hj, Finset.card_empty, Nat.add_zero]
      exact of_decide_eq_true (w.1 i (Finset.mem_univ _)).2 ⟨j,Or.inl hij⟩

end PersistentPhylogeny.UnitBudget
