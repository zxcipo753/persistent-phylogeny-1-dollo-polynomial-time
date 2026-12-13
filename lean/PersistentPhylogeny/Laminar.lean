module

public import PersistentPhylogeny.Spec
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Laminar Families, Restriction, Size Bounds, and Inclusion-Tree Blocks

Proves foundational properties used throughout the paper:
- Equivalence `¬ Crosses A B ↔ A ⊆ B ∨ B ⊆ A ∨ Disjoint A B` and basic compatibility lemmas.
- Restriction invariance of laminarity and `Phi` (Section 2).
- The `≤ 2|W| - 1` cardinality bound for laminar families of nonempty subsets of `W` (Section 3).
- Inclusion-tree chains, unique smallest enclosing clade `minContainer`, augmentation
  with `univ` and singletons `augmentH`, and the canonical maximal-proper-child partition
  `childBlock` / `repBlock` used in Theorem 4.
-/

namespace PersistentPhylogeny

/-! ### 1. Crossing and Compatibility Basics -/

lemma crosses_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    Crosses A B ↔ Crosses B A := by
  unfold Crosses
  rw [Finset.inter_comm]
  tauto

lemma not_crosses_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    ¬ Crosses A B ↔ A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  unfold Crosses
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
      ← Finset.sdiff_eq_empty_iff_subset, ← Finset.sdiff_eq_empty_iff_subset,
      ← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
  tauto

lemma compatible_iff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Compatible A B ↔ A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
  not_crosses_iff A B

lemma not_crosses_empty_left {α : Type*} [DecidableEq α] (B : Finset α) :
    ¬ Crosses ∅ B := by
  rw [not_crosses_iff]; left; exact Finset.empty_subset B

lemma not_crosses_empty_right {α : Type*} [DecidableEq α] (A : Finset α) :
    ¬ Crosses A ∅ := by
  rw [not_crosses_iff]; right; left; exact Finset.empty_subset A

lemma not_crosses_univ_left {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    ¬ Crosses Finset.univ B := by
  rw [not_crosses_iff]; right; left; exact Finset.subset_univ B

lemma not_crosses_univ_right {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    ¬ Crosses A Finset.univ := by
  rw [not_crosses_iff]; left; exact Finset.subset_univ A

lemma not_crosses_singleton_left {α : Type*} [DecidableEq α] (x : α) (B : Finset α) :
    ¬ Crosses ({x} : Finset α) B := by
  rw [not_crosses_iff]
  by_cases hx : x ∈ B
  · left; exact Finset.singleton_subset_iff.mpr hx
  · right; right; exact Finset.disjoint_singleton_left.mpr hx

lemma not_crosses_singleton_right {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    ¬ Crosses A ({x} : Finset α) := by
  rw [crosses_comm]; exact not_crosses_singleton_left x A

lemma not_crosses_self {α : Type*} [DecidableEq α] (A : Finset α) :
    ¬ Crosses A A := by
  rw [not_crosses_iff]; left; exact Finset.Subset.rfl

lemma crosses_inter_nonempty {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Crosses A B) : (A ∩ B).Nonempty := h.1

lemma crosses_sdiff_left_nonempty {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Crosses A B) : (A \ B).Nonempty := h.2.1

lemma crosses_sdiff_right_nonempty {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Crosses A B) : (B \ A).Nonempty := h.2.2

lemma not_crosses_of_subset {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : A ⊆ B) : ¬ Crosses A B := by
  rw [not_crosses_iff]; left; exact h

lemma not_crosses_of_superset {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : B ⊆ A) : ¬ Crosses A B := by
  rw [not_crosses_iff]; right; left; exact h

lemma not_crosses_of_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : ¬ Crosses A B := by
  rw [not_crosses_iff]; right; right; exact h

/-! ### 2. Laminarity Helpers and Restriction -/

lemma Laminar.mono {α : Type*} [DecidableEq α] {H₁ H₂ : Finset (Finset α)}
    (hsub : H₁ ⊆ H₂) (hlam : Laminar H₂) : Laminar H₁ :=
  fun A hA B hB => hlam A (hsub hA) B (hsub hB)

lemma laminar_empty {α : Type*} [DecidableEq α] : Laminar (∅ : Finset (Finset α)) := by
  intro A hA; simp at hA

lemma Laminar.insert {α : Type*} [DecidableEq α] {H : Finset (Finset α)} {A : Finset α}
    (hlam : Laminar H) (hcomp : ∀ X ∈ H, ¬ Crosses A X) : Laminar (insert A H) := by
  intro X hX Y hY
  rcases Finset.mem_insert.mp hX with rfl | hX' <;>
  rcases Finset.mem_insert.mp hY with rfl | hY'
  · exact not_crosses_self _
  · exact hcomp Y hY'
  · rw [crosses_comm]; exact hcomp X hX'
  · exact hlam X hX' Y hY'

lemma laminar_union_iff {α : Type*} [DecidableEq α] (H₁ H₂ : Finset (Finset α)) :
    Laminar (H₁ ∪ H₂) ↔ Laminar H₁ ∧ Laminar H₂ ∧ ∀ A ∈ H₁, ∀ B ∈ H₂, ¬ Crosses A B := by
  constructor
  · intro h
    refine ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right, ?_⟩
    intro A hA B hB
    exact h A (Finset.mem_union_left _ hA) B (Finset.mem_union_right _ hB)
  · rintro ⟨h1, h2, h12⟩ A hA B hB
    rcases Finset.mem_union.mp hA with hA | hA <;>
    rcases Finset.mem_union.mp hB with hB | hB
    · exact h1 A hA B hB
    · exact h12 A hA B hB
    · rw [crosses_comm]; exact h12 B hB A hA
    · exact h2 A hA B hB

lemma not_crosses_inter {α : Type*} [DecidableEq α] {A B W : Finset α}
    (h : ¬ Crosses A B) : ¬ Crosses (A ∩ W) (B ∩ W) := by
  rw [not_crosses_iff] at h ⊢
  rcases h with hAB | hBA | hdisj
  · left; exact Finset.inter_subset_inter_right hAB
  · right; left; exact Finset.inter_subset_inter_right hBA
  · right; right
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj

lemma Laminar.restrict {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (hlam : Laminar H) (W : Finset α) : Laminar (H.image (· ∩ W)) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨B, hB, rfl⟩
  exact not_crosses_inter (hlam A hA B hB)

/-- Section 2 (Restriction): restricting supports and prescribed sets to any row subset `W`
preserves `Phi`. -/
lemma Phi.restrict {n : ℕ} {F Q : Finset (Finset (Fin n))}
    (hphi : Phi F Q) (W : Finset (Fin n)) :
    Phi (F.image (· ∩ W)) (Q.image (· ∩ W)) := by
  classical
  rcases hphi with ⟨B, hdisj, hlam⟩
  let pick : Finset (Fin n) → Finset (Fin n) := fun S' =>
    if h : ∃ S ∈ F, S ∩ W = S' then B (Classical.choose h) ∩ W else ∅
  refine ⟨pick, ?_, ?_⟩
  · intro S' hS'
    have hex : ∃ S ∈ F, S ∩ W = S' := Finset.mem_image.mp hS'
    have hchoose := Classical.choose_spec hex
    have hpick : pick S' = B (Classical.choose hex) ∩ W := by
      unfold pick
      simp [hex]
    rw [hpick]
    obtain ⟨hSF, hSW⟩ := hchoose
    generalize Classical.choose hex = S at hSF hSW ⊢
    rw [← hSW]
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj S hSF)
  · have hsub :
        Q.image (· ∩ W) ∪ (F.image (· ∩ W)).image (fun S' => S' ∪ pick S') ∪
          (F.image (· ∩ W)).image pick ⊆
        (Q ∪ F.image (fun S => S ∪ B S) ∪ F.image B).image (· ∩ W) := by
      intro X hX
      rcases Finset.mem_union.mp hX with hX12 | hX3
      · rcases Finset.mem_union.mp hX12 with hX1 | hX2
        · rcases Finset.mem_image.mp hX1 with ⟨D, hD, rfl⟩
          exact Finset.mem_image.mpr ⟨D, Finset.mem_union_left _ (Finset.mem_union_left _ hD), rfl⟩
        · rcases Finset.mem_image.mp hX2 with ⟨S', hS', rfl⟩
          have hex : ∃ S ∈ F, S ∩ W = S' := Finset.mem_image.mp hS'
          have hchoose := Classical.choose_spec hex
          have hpick : pick S' = B (Classical.choose hex) ∩ W := by
            unfold pick
            simp [hex]
          obtain ⟨hSF, hSW⟩ := hchoose
          generalize Classical.choose hex = S at hSF hSW hpick ⊢
          refine Finset.mem_image.mpr ⟨S ∪ B S,
            Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨S, hSF, rfl⟩)), ?_⟩
          rw [hpick, ← hSW, Finset.union_inter_distrib_right]
      · rcases Finset.mem_image.mp hX3 with ⟨S', hS', rfl⟩
        have hex : ∃ S ∈ F, S ∩ W = S' := Finset.mem_image.mp hS'
        have hchoose := Classical.choose_spec hex
        have hpick : pick S' = B (Classical.choose hex) ∩ W := by
          unfold pick
          simp [hex]
        obtain ⟨hSF, _⟩ := hchoose
        generalize Classical.choose hex = S at hSF hpick ⊢
        refine Finset.mem_image.mpr ⟨B S,
          Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨S, hSF, rfl⟩), ?_⟩
        rw [hpick]
    exact (hlam.restrict W).mono hsub

lemma Phi.mono {n : ℕ} {F₁ F₂ Q₁ Q₂ : Finset (Finset (Fin n))}
    (hF : F₁ ⊆ F₂) (hQ : Q₁ ⊆ Q₂) (hphi : Phi F₂ Q₂) : Phi F₁ Q₁ := by
  rcases hphi with ⟨B, hdisj, hlam⟩
  refine ⟨B, fun S hS => hdisj S (hF hS), hlam.mono ?_⟩
  intro X hX
  rcases Finset.mem_union.mp hX with hX12 | hX3
  · rcases Finset.mem_union.mp hX12 with hX1 | hX2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hQ hX1))
    · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hF hS, rfl⟩))
  · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hF hS, rfl⟩)

lemma phi_erase_empty_iff {n : ℕ} (F Q : Finset (Finset (Fin n))) :
    Phi F Q ↔ Phi (F.erase ∅) (Q.erase ∅) := by
  constructor
  · exact Phi.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  · rintro ⟨B, hdisj, hlam⟩
    let B' : Finset (Fin n) → Finset (Fin n) := fun S => if S = ∅ then ∅ else B S
    refine ⟨B', ?_, ?_⟩
    · intro S hS
      by_cases h0 : S = ∅
      · simp [B', h0]
      · simp only [B', h0, ↓reduceIte]
        exact hdisj S (Finset.mem_erase.mpr ⟨h0, hS⟩)
    · have hsub :
          Q ∪ F.image (fun S => S ∪ B' S) ∪ F.image B' ⊆
          insert ∅ (Q.erase ∅ ∪ (F.erase ∅).image (fun S => S ∪ B S) ∪ (F.erase ∅).image B) := by
        intro X hX
        by_cases hX0 : X = ∅
        · simp [hX0]
        · apply Finset.mem_insert_of_mem
          rcases Finset.mem_union.mp hX with hX12 | hX3
          · rcases Finset.mem_union.mp hX12 with hX1 | hX2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hX0, hX1⟩))
            · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
              have hS0 : S ≠ ∅ := by
                intro hs; subst hs; simp [B'] at hX0
              simp only [B', hS0, ↓reduceIte]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨S, Finset.mem_erase.mpr ⟨hS0, hS⟩, rfl⟩))
          · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
            have hS0 : S ≠ ∅ := by
              intro hs; subst hs; simp [B'] at hX0
            simp only [B', hS0, ↓reduceIte]
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨S, Finset.mem_erase.mpr ⟨hS0, hS⟩, rfl⟩)
      exact (hlam.insert (fun Y _ => not_crosses_empty_left Y)).mono hsub

/-! ### 3. Cardinality Bound `≤ 2|W| - 1` for Laminar Families (Section 3) -/

/-- Any laminar family `H` of nonempty subsets of a nonempty finite set `W` has at most
`2 * |W| - 1` members. -/
theorem card_laminar_subset_le {α : Type*} [DecidableEq α]
    (W : Finset α) (H : Finset (Finset α))
    (hlam : Laminar H)
    (hsub : ∀ A ∈ H, A ⊆ W)
    (hne : ∀ A ∈ H, A.Nonempty)
    (hW : W.Nonempty) :
    H.card ≤ 2 * W.card - 1 := by
  induction hk : W.card using Nat.strong_induction_on generalizing W H with
  | h k ih =>
    let H' : Finset (Finset α) := H.erase W
    have hcard_H : H.card ≤ H'.card + 1 := by
      dsimp only [H']
      by_cases hWin : W ∈ H
      · have := Finset.card_erase_add_one hWin
        omega
      · rw [Finset.erase_eq_of_notMem hWin]
        omega
    have hlam' : Laminar H' := hlam.mono (Finset.erase_subset W H)
    have hssub : ∀ A ∈ H', A ⊂ W := by
      intro A hA
      have hneW : A ≠ W := (Finset.mem_erase.mp hA).1
      have hA_in : A ∈ H := (Finset.mem_erase.mp hA).2
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub A hA_in, hneW⟩
    have hne' : ∀ A ∈ H', A.Nonempty := fun A hA => hne A (Finset.mem_of_mem_erase hA)
    -- Maximal elements of H'
    let M : Finset (Finset α) := H'.filter (fun C => ∀ B ∈ H', C ⊆ B → C = B)
    have hM_sub : M ⊆ H' := Finset.filter_subset _ _
    -- Every A ∈ H' is contained in some C ∈ M (by picking a max-cardinality superset in H')
    have hcover : ∀ A ∈ H', ∃ C ∈ M, A ⊆ C := by
      intro A hA
      let S_A := H'.filter (fun B => A ⊆ B)
      have hSA_ne : S_A.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hA, Finset.Subset.rfl⟩⟩
      obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image S_A Finset.card hSA_ne
      have hC_H' : C ∈ H' := (Finset.mem_filter.mp hC_mem).1
      have hAC : A ⊆ C := (Finset.mem_filter.mp hC_mem).2
      refine ⟨C, Finset.mem_filter.mpr ⟨hC_H', ?_⟩, hAC⟩
      intro B hB hCB
      have hB_SA : B ∈ S_A := Finset.mem_filter.mpr ⟨hB, Finset.Subset.trans hAC hCB⟩
      have hcard_le : B.card ≤ C.card := hC_max B hB_SA
      exact Finset.eq_of_subset_of_card_le hCB hcard_le
    -- Distinct maximal elements are pairwise disjoint
    have hM_disj : Set.PairwiseDisjoint (M : Set (Finset α)) id := by
      intro C₁ hC₁ C₂ hC₂ hne12
      have h1 := Finset.mem_filter.mp hC₁
      have h2 := Finset.mem_filter.mp hC₂
      have hnc := (not_crosses_iff C₁ C₂).mp (hlam' C₁ h1.1 C₂ h2.1)
      rcases hnc with h12 | h21 | hdj
      · exact absurd (h1.2 C₂ h2.1 h12) hne12
      · exact absurd (h2.2 C₁ h1.1 h21).symm hne12
      · exact hdj
    -- Sum of cardinalities of M is at most W.card
    have hsum_M : ∑ C ∈ M, C.card ≤ W.card := by
      have hbi : (M.biUnion id).card = ∑ C ∈ M, C.card := Finset.card_biUnion hM_disj
      rw [← hbi]
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      exact (hssub C (hM_sub hC)).1 hxC
    -- Bound H'.card by summing over maximal elements
    have hH'_card : H'.card ≤ ∑ C ∈ M, (H'.filter (· ⊆ C)).card := by
      calc H'.card
          ≤ (M.biUnion (fun C => H'.filter (· ⊆ C))).card := by
            apply Finset.card_le_card
            intro A hA
            obtain ⟨C, hC, hAC⟩ := hcover A hA
            exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hA, hAC⟩⟩
        _ ≤ ∑ C ∈ M, (H'.filter (· ⊆ C)).card := Finset.card_biUnion_le
    -- Apply IH to each C ∈ M
    have hih_each : ∀ C ∈ M, (H'.filter (· ⊆ C)).card ≤ 2 * C.card - 1 := by
      intro C hC
      have hC_H' : C ∈ H' := hM_sub hC
      have hC_lt : C.card < k := by
        rw [← hk]; exact Finset.card_lt_card (hssub C hC_H')
      exact ih C.card hC_lt C (H'.filter (· ⊆ C))
        (hlam'.mono (Finset.filter_subset _ _))
        (fun A hA => (Finset.mem_filter.mp hA).2)
        (fun A hA => hne' A (Finset.mem_filter.mp hA).1)
        (hne' C hC_H') rfl
    have hH'_sum : H'.card ≤ ∑ C ∈ M, (2 * C.card - 1) :=
      le_trans hH'_card (Finset.sum_le_sum hih_each)
    -- Case split on M.card
    have hW_pos : 1 ≤ W.card := Finset.Nonempty.card_pos hW
    by_cases hM0 : M.card = 0
    · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0
      rw [hMe, Finset.sum_empty] at hH'_sum
      omega
    · by_cases hM1 : M.card = 1
      · obtain ⟨C, hMeq⟩ := Finset.card_eq_one.mp hM1
        have hC_M : C ∈ M := by rw [hMeq]; exact Finset.mem_singleton_self C
        have hC_lt : C.card < W.card := Finset.card_lt_card (hssub C (hM_sub hC_M))
        rw [hMeq, Finset.sum_singleton] at hH'_sum
        omega
      · have hM2 : 2 ≤ M.card := by omega
        have hsum_add : (∑ C ∈ M, (2 * C.card - 1)) + M.card = 2 * ∑ C ∈ M, C.card := by
          have h1 : ∀ C ∈ M, (2 * C.card - 1) + 1 = 2 * C.card := by
            intro C hC
            have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos (hne' C (hM_sub hC))
            omega
          calc (∑ C ∈ M, (2 * C.card - 1)) + M.card
              = ∑ C ∈ M, ((2 * C.card - 1) + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const]
                simp
            _ = ∑ C ∈ M, (2 * C.card) := Finset.sum_congr rfl h1
            _ = 2 * ∑ C ∈ M, C.card := (Finset.mul_sum M _ 2).symm
        omega

/-- Corollary on `Fin n`: any laminar family of nonempty subsets of `Fin n` has at most
`2 * n - 1` members (when `n ≥ 1`), and at most `2 * n` members for all `n`. -/
theorem card_laminar_fin_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (hlam : Laminar H) (hne : ∀ A ∈ H, A.Nonempty) :
    H.card ≤ 2 * n - 1 := by
  by_cases hn : n = 0
  · subst hn
    have hHe : H = ∅ := by
      ext A
      simp only [Finset.notMem_empty, iff_false]
      intro hA
      obtain ⟨x, _⟩ := hne A hA
      exact Fin.elim0 x
    simp [hHe]
  · have hW : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have h := card_laminar_subset_le (Finset.univ : Finset (Fin n)) H hlam
      (fun A _ => Finset.subset_univ A) hne hW
    simpa [Finset.card_univ, Fintype.card_fin] using h

/-! ### 4. Chains of Enclosing Clades, Augmentation, and Child Blocks -/

/-- Any two members of a laminar family containing a common nonempty set are comparable. -/
lemma laminar_containers_comparable {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (hlam : Laminar H) {S A B : Finset α} (hS : S.Nonempty)
    (hA : A ∈ H) (hB : B ∈ H) (hSA : S ⊆ A) (hSB : S ⊆ B) :
    A ⊆ B ∨ B ⊆ A := by
  have hnc := (not_crosses_iff A B).mp (hlam A hA B hB)
  rcases hnc with h | h | hdj
  · left; exact h
  · right; exact h
  · exfalso
    obtain ⟨x, hx⟩ := hS
    exact Finset.disjoint_left.mp hdj (hSA hx) (hSB hx)

/-- A laminar family containing at least one superset of a nonempty set `S` has a unique
inclusion-minimal member containing `S`. -/
lemma exists_min_container {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (hlam : Laminar H) {S : Finset α} (hS : S.Nonempty)
    (hex : ∃ A ∈ H, S ⊆ A) :
    ∃ M ∈ H, S ⊆ M ∧ ∀ A ∈ H, S ⊆ A → M ⊆ A := by
  let C := H.filter (fun A => S ⊆ A)
  have hC_ne : C.Nonempty := by
    rcases hex with ⟨A, hA, hSA⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hSA⟩⟩
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image C Finset.card hC_ne
  have hM_H : M ∈ H := (Finset.mem_filter.mp hM_mem).1
  have hSM : S ⊆ M := (Finset.mem_filter.mp hM_mem).2
  refine ⟨M, hM_H, hSM, ?_⟩
  intro A hA hSA
  have hcomp := laminar_containers_comparable hlam hS hM_H hA hSM hSA
  rcases hcomp with hMA | hAM
  · exact hMA
  · have hA_C : A ∈ C := Finset.mem_filter.mpr ⟨hA, hSA⟩
    have hle : M.card ≤ A.card := hM_min A hA_C
    exact (Finset.eq_of_subset_of_card_le hAM hle).symm.subset

/-- Augment a family of subsets of `Fin n` with `univ` (when `n ≥ 1`) and all singletons. -/
def augmentH {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (if (Finset.univ : Finset (Fin n)).Nonempty then insert Finset.univ H else H) ∪
    Finset.univ.image (fun x : Fin n => ({x} : Finset (Fin n)))

lemma subset_augmentH {n : ℕ} (H : Finset (Finset (Fin n))) : H ⊆ augmentH H := by
  intro A hA
  apply Finset.mem_union_left
  split_ifs
  · exact Finset.mem_insert_of_mem hA
  · exact hA

lemma univ_mem_augmentH {n : ℕ} (H : Finset (Finset (Fin n)))
    (hu : (Finset.univ : Finset (Fin n)).Nonempty) :
    Finset.univ ∈ augmentH H := by
  apply Finset.mem_union_left
  simp [hu]

lemma singleton_mem_augmentH {n : ℕ} (H : Finset (Finset (Fin n))) (x : Fin n) :
    ({x} : Finset (Fin n)) ∈ augmentH H := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

lemma Laminar.augmentH {n : ℕ} {H : Finset (Finset (Fin n))} (hlam : Laminar H) :
    Laminar (PersistentPhylogeny.augmentH H) := by
  unfold PersistentPhylogeny.augmentH
  rw [laminar_union_iff]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact hlam.insert (fun X _ => not_crosses_univ_left X)
    · exact hlam
  · intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
    exact not_crosses_singleton_left x B
  · intro A _ B hB
    rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩
    exact not_crosses_singleton_right A x

lemma augmentH_nonempty {n : ℕ} {H : Finset (Finset (Fin n))}
    (hne : ∀ D ∈ H, D.Nonempty) : ∀ D ∈ augmentH H, D.Nonempty := by
  intro D hD
  rcases Finset.mem_union.mp hD with h1 | h2
  · split_ifs at h1 with hu
    · rcases Finset.mem_insert.mp h1 with rfl | hD'
      · exact hu
      · exact hne D hD'
    · exact hne D h1
  · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
    exact Finset.singleton_nonempty x

lemma mem_of_crosses_augmentH {n : ℕ} {H : Finset (Finset (Fin n))}
    {D S : Finset (Fin n)} (hD : D ∈ augmentH H) (hcr : Crosses D S) : D ∈ H := by
  rcases Finset.mem_union.mp hD with h1 | h2
  · split_ifs at h1 with hu
    · rcases Finset.mem_insert.mp h1 with rfl | hD'
      · exact absurd hcr (not_crosses_univ_left S)
      · exact hD'
    · exact h1
  · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
    exact absurd hcr (not_crosses_singleton_left x S)

/-- Maximal proper child of `M` in `H` containing `x` (when `M` is not a singleton `{x}`).
Defined canonically via maximum cardinality among `{A ∈ H | x ∈ A ∧ A ⊂ M}`. -/
noncomputable def childBlock {n : ℕ} (H : Finset (Finset (Fin n))) (M : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) :=
  let C := H.filter (fun A => x ∈ A ∧ A ⊂ M)
  if hC : C.Nonempty then
    Classical.choose (Finset.exists_max_image C Finset.card hC)
  else
    {x}

lemma childBlock_spec {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card) {x : Fin n} (hx : x ∈ M) :
    childBlock H M x ∈ H ∧
    x ∈ childBlock H M x ∧
    childBlock H M x ⊂ M ∧
    (∀ A ∈ H, x ∈ A → A ⊂ M → A ⊆ childBlock H M x) := by
  let C := H.filter (fun A => x ∈ A ∧ A ⊂ M)
  have hsing_ssub : ({x} : Finset (Fin n)) ⊂ M := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    intro heq
    rw [← heq, Finset.card_singleton] at hM_card
    omega
  have hC_ne : C.Nonempty :=
    ⟨{x}, Finset.mem_filter.mpr ⟨hsing x, Finset.mem_singleton_self x, hsing_ssub⟩⟩
  have hcb_eq : childBlock H M x = Classical.choose (Finset.exists_max_image C Finset.card hC_ne) := by
    unfold childBlock
    exact dite_eq_left hC_ne
  have hspec := Classical.choose_spec (Finset.exists_max_image C Finset.card hC_ne)
  rw [← hcb_eq] at hspec
  have hmem := Finset.mem_filter.mp hspec.1
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  intro A hA hxA hAM
  have hcomp := laminar_containers_comparable hlam (Finset.singleton_nonempty x) hA hmem.1
    (Finset.singleton_subset_iff.mpr hxA) (Finset.singleton_subset_iff.mpr hmem.2.1)
  rcases hcomp with hsub | hsup
  · exact hsub
  · have hA_C : A ∈ C := Finset.mem_filter.mpr ⟨hA, hxA, hAM⟩
    have hle : A.card ≤ (childBlock H M x).card := hspec.2 A hA_C
    exact (Finset.eq_of_subset_of_card_le hsup hle).symm.subset

lemma childBlock_eq_of_mem {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card)
    {x y : Fin n} (hx : x ∈ M) (hy_in : y ∈ childBlock H M x) :
    childBlock H M y = childBlock H M x := by
  have hx_spec := childBlock_spec hlam hsing hM_card hx
  have hy : y ∈ M := hx_spec.2.2.1.1 hy_in
  have hy_spec := childBlock_spec hlam hsing hM_card hy
  have h1 : childBlock H M x ⊆ childBlock H M y :=
    hy_spec.2.2.2 (childBlock H M x) hx_spec.1 hy_in hx_spec.2.2.1
  have hx_in_y : x ∈ childBlock H M y := h1 hx_spec.2.1
  have h2 : childBlock H M y ⊆ childBlock H M x :=
    hx_spec.2.2.2 (childBlock H M y) hy_spec.1 hx_in_y hy_spec.2.2.1
  exact Finset.Subset.antisymm h2 h1

lemma childBlock_disjoint_of_not_mem {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card)
    {x y : Fin n} (hx : x ∈ M) (hy : y ∈ M) (hnot : y ∉ childBlock H M x) :
    Disjoint (childBlock H M x) (childBlock H M y) := by
  have hx_spec := childBlock_spec hlam hsing hM_card hx
  have hy_spec := childBlock_spec hlam hsing hM_card hy
  have hnc := (not_crosses_iff _ _).mp (hlam _ hx_spec.1 _ hy_spec.1)
  rcases hnc with hxy | hyx | hdj
  · exfalso
    have hx_in_y : x ∈ childBlock H M y := hxy hx_spec.2.1
    have heq := childBlock_eq_of_mem hlam hsing hM_card hy hx_in_y
    exact hnot (heq ▸ hy_spec.2.1)
  · exfalso
    exact hnot (hyx hy_spec.2.1)
  · exact hdj

/-- Canonical representative of the child block of `M` containing `x`. -/
noncomputable def repBlock {n : ℕ} (H : Finset (Finset (Fin n))) (M : Finset (Fin n)) (x : Fin n) : Fin n :=
  if h : (childBlock H M x).Nonempty then (childBlock H M x).min' h else x

lemma repBlock_mem_childBlock {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card) {x : Fin n} (hx : x ∈ M) :
    repBlock H M x ∈ childBlock H M x := by
  have hspec := childBlock_spec hlam hsing hM_card hx
  have hne : (childBlock H M x).Nonempty := ⟨x, hspec.2.1⟩
  simp only [repBlock, hne, ↓reduceDIte]
  exact Finset.min'_mem _ hne

lemma repBlock_mem_M {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card) {x : Fin n} (hx : x ∈ M) :
    repBlock H M x ∈ M :=
  (childBlock_spec hlam hsing hM_card hx).2.2.1.1 (repBlock_mem_childBlock hlam hsing hM_card hx)

lemma repBlock_eq_of_mem_childBlock {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card)
    {x y : Fin n} (hx : x ∈ M) (hy_in : y ∈ childBlock H M x) :
    repBlock H M y = repBlock H M x := by
  have heq := childBlock_eq_of_mem hlam hsing hM_card hx hy_in
  have hne : (childBlock H M x).Nonempty := ⟨y, hy_in⟩
  have hney : (childBlock H M y).Nonempty := by rw [heq]; exact hne
  simp only [repBlock, dite_eq_left hney, dite_eq_left hne]
  congr 1

lemma repBlock_idem {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M : Finset (Fin n)} (hM_card : 1 < M.card) {x : Fin n} (hx : x ∈ M) :
    repBlock H M (repBlock H M x) = repBlock H M x :=
  repBlock_eq_of_mem_childBlock hlam hsing hM_card hx (repBlock_mem_childBlock hlam hsing hM_card hx)

/-- If `S ⊂ M` does not cross any member of `H` and `M` is the minimal member of `H`
containing `S`, then `S` is a union of child blocks of `M`: membership of `x ∈ M` in `S`
depends only on its canonical block representative `repBlock H M x`. -/
lemma mem_iff_repBlock_mem {n : ℕ} {H : Finset (Finset (Fin n))}
    (hlam : Laminar H) (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H)
    {M S : Finset (Fin n)} (hM_card : 1 < M.card)
    (hM_min : ∀ A ∈ H, S ⊆ A → M ⊆ A)
    (hS_nc : ∀ D ∈ H, ¬ Crosses D S)
    {x : Fin n} (hx : x ∈ M) :
    x ∈ S ↔ repBlock H M x ∈ S := by
  have hspec := childBlock_spec hlam hsing hM_card hx
  have hrep := repBlock_mem_childBlock hlam hsing hM_card hx
  have hnc := (not_crosses_iff _ _).mp (hS_nc _ hspec.1)
  rcases hnc with hsub | hsup | hdj
  · exact ⟨fun _ => hsub hrep, fun _ => hsub hspec.2.1⟩
  · exfalso
    have hM_sub := hM_min _ hspec.1 hsup
    exact hspec.2.2.1.2 hM_sub
  · constructor
    · intro hxS; exact absurd hxS (Finset.disjoint_left.mp hdj hspec.2.1)
    · intro hrepS; exact absurd hrepS (Finset.disjoint_left.mp hdj hrep)

end PersistentPhylogeny
