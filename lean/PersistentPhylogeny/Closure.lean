module

public import PersistentPhylogeny.Laminar

@[expose] public section

/-!
# Forcing Rule, Laminar Closure Procedure, and Extension Theorem (Lemma 3 & Theorem 4)

Unrestricted part of Section 3. Neither loss constraints nor containment of new events in old events are part of these statements.
- **Lemma 3 (`lemma3_forcing_rule`, `lemma3_completion`)**: Whenever a required clade `D`
  crosses a support `S`, every laminar completion has gain `D ∪ S` and loss `D \ S`.
- **Computable Laminar Closure (`close`, `close_iff_hasLaminarClosure`)**: Exact deterministic
  closure procedure using fuel 2n + 1 (via `card_laminar_fin_le`),
  succeeding if and only if `HasLaminarClosure F Q` holds.
- **Theorem 4 (`theorem4_extension`, `theorem4_extension_close`)**:
  `Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q ↔ Phi F ∅ ∧ (close F Q).isSome`.
-/

namespace PersistentPhylogeny

/-! ### 1. Forcing Rule (Lemma 3) -/

/-- **Lemma 3 (Forcing Rule — Pair Form)**: If `B_S` is disjoint from `S`, `D` crosses `S`,
and `D` crosses neither `S ∪ B_S` nor `B_S`, then `S ∪ B_S = D ∪ S` and `B_S = D \ S`. -/
theorem lemma3_forcing_rule {α : Type*} [DecidableEq α]
    {D S B_S : Finset α}
    (hdisj : Disjoint B_S S)
    (hcross : Crosses D S)
    (hncA : ¬ Crosses (S ∪ B_S) D)
    (hncB : ¬ Crosses B_S D) :
    S ∪ B_S = D ∪ S ∧ B_S = D \ S := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hcross
  rw [Finset.mem_inter] at hx
  rw [Finset.mem_sdiff] at hy hz
  -- Step 1: D ⊆ S ∪ B_S
  have hDA : D ⊆ S ∪ B_S := by
    have hnc := (not_crosses_iff (S ∪ B_S) D).mp hncA
    rcases hnc with hAD | hDA | hdj
    · exact absurd (hAD (Finset.mem_union_left _ hz.1)) hz.2
    · exact hDA
    · exact absurd hx.1 (Finset.disjoint_left.mp hdj (Finset.mem_union_left _ hx.2))
  -- Step 2: D \ S ⊆ B_S
  have hDsB : D \ S ⊆ B_S := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    rcases Finset.mem_union.mp (hDA hw.1) with hwS | hwB
    · exact absurd hwS hw.2
    · exact hwB
  -- Step 3: B_S ⊆ D
  have hBD : B_S ⊆ D := by
    have hnc := (not_crosses_iff B_S D).mp hncB
    rcases hnc with hBD | hDB | hdj
    · exact hBD
    · exact absurd hx.2 (Finset.disjoint_left.mp hdisj (hDB hx.1))
    · have hyB : y ∈ B_S := hDsB (Finset.mem_sdiff.mpr hy)
      exact absurd hy.1 (Finset.disjoint_left.mp hdj hyB)
  -- Step 4: B_S = D \ S and S ∪ B_S = D ∪ S
  have hBeq : B_S = D \ S := by
    apply Finset.Subset.antisymm
    · intro w hw
      exact Finset.mem_sdiff.mpr ⟨hBD hw, Finset.disjoint_left.mp hdisj hw⟩
    · exact hDsB
  refine ⟨?_, hBeq⟩
  rw [hBeq]
  ext w
  simp only [Finset.mem_union, Finset.mem_sdiff]
  by_cases hwS : w ∈ S <;> tauto

/-- **Lemma 3 (Forcing Rule on Completions)**: If `D ∈ Q` crosses `S ∈ F`, every witness `B`
to `IsCompletion F Q B` satisfies `S ∪ B S = D ∪ S` and `B S = D \ S`. -/
theorem lemma3_completion {n : ℕ} {F Q : Finset (Finset (Fin n))}
    {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion F Q B)
    {D S : Finset (Fin n)} (hD : D ∈ Q) (hS : S ∈ F) (hcross : Crosses D S) :
    S ∪ B S = D ∪ S ∧ B S = D \ S := by
  have hA_in : S ∪ B S ∈ Q ∪ F.image (fun T => T ∪ B T) ∪ F.image B :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
  have hB_in : B S ∈ Q ∪ F.image (fun T => T ∪ B T) ∪ F.image B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
  have hD_in : D ∈ Q ∪ F.image (fun T => T ∪ B T) ∪ F.image B :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hD)
  exact lemma3_forcing_rule (hcomp.1 S hS) hcross
    (hcomp.2 _ hA_in _ hD_in) (hcomp.2 _ hB_in _ hD_in)

/-! ### 2. Computable Laminar Closure Procedure (`close`) -/

/-- All forced clades `(D ∪ S, D \ S)` generated in one sweep from `D ∈ H` crossing `S ∈ F`. -/
def forcedSets {n : ℕ} (F H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((H ×ˢ F).filter (fun p => Crosses p.1 p.2)).biUnion (fun p => {p.1 ∪ p.2, p.1 \ p.2})

lemma mem_forcedSets_iff {n : ℕ} {F H : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    X ∈ forcedSets F H ↔
      ∃ D ∈ H, ∃ S ∈ F, Crosses D S ∧ (X = D ∪ S ∨ X = D \ S) := by
  unfold forcedSets
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨D, S⟩, ⟨⟨hD, hS⟩, hcr⟩, hX⟩
    exact ⟨D, hD, S, hS, hcr, hX⟩
  · rintro ⟨D, hD, S, hS, hcr, hX⟩
    exact ⟨(D, S), ⟨⟨hD, hS⟩, hcr⟩, hX⟩

lemma forcedSets_nonempty {n : ℕ} {F H : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ forcedSets F H) : X.Nonempty := by
  rcases mem_forcedSets_iff.mp hX with ⟨D, _, S, _, hcr, rfl | rfl⟩
  · exact hcr.1.mono (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
  · exact hcr.2.1

/-- Fuel-bounded fixed-point closure loop. -/
def closeLoop {n : ℕ} (F : Finset (Finset (Fin n))) :
    ℕ → Finset (Finset (Fin n)) → Option (Finset (Finset (Fin n)))
  | 0, H => some H
  | fuel + 1, H =>
    let H' := H ∪ forcedSets F H
    if Laminar H' then
      if H' = H then some H else closeLoop F fuel H'
    else none

/-- Deterministic laminar closure procedure `Close(F, Q)` (Section 3).
Starts from the nonempty sets in `Q`, rejects immediately if non-laminar, and iterates
forcing sweeps until a laminar fixed point is reached or a crossing occurs.
Because any laminar family of nonempty subsets of `Fin n` has at most `2 * n - 1` members,
`2 * n + 1` sweeps strictly exceed the maximum possible number of expansions. -/
def close {n : ℕ} (F Q : Finset (Finset (Fin n))) : Option (Finset (Finset (Fin n))) :=
  let H0 := Q.filter (fun D => D.Nonempty)
  if Laminar H0 then closeLoop F (2 * n + 1) H0 else none

lemma closeLoop_spec {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∀ (fuel : ℕ) (H : Finset (Finset (Fin n))),
      Laminar H →
      (∀ D ∈ H, D.Nonempty) →
      2 * n + 1 ≤ H.card + fuel →
      ∀ H_out : Finset (Finset (Fin n)),
        closeLoop F fuel H = some H_out →
        H ⊆ H_out ∧
        Laminar H_out ∧
        (∀ D ∈ H_out, D.Nonempty) ∧
        (∀ D ∈ H_out, ∀ S ∈ F, Crosses D S → (D ∪ S) ∈ H_out ∧ (D \ S) ∈ H_out) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H hlam hne hbound H_out _
    exfalso
    have hcard := card_laminar_fin_le H hlam hne
    omega
  | succ k ih =>
    intro H hlam hne hbound H_out hres
    unfold closeLoop at hres
    dsimp only at hres
    set H' := H ∪ forcedSets F H
    by_cases hlam' : Laminar H'
    · simp only [hlam', ↓reduceIte] at hres
      by_cases heq : H' = H
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        refine ⟨Finset.Subset.rfl, hlam, hne, ?_⟩
        intro D hD S hS hcr
        have hsub : forcedSets F H ⊆ H := by
          intro X hX; rw [← heq]; exact Finset.mem_union_right H hX
        exact ⟨hsub (mem_forcedSets_iff.mpr ⟨D, hD, S, hS, hcr, Or.inl rfl⟩),
               hsub (mem_forcedSets_iff.mpr ⟨D, hD, S, hS, hcr, Or.inr rfl⟩)⟩
      · simp only [heq, ↓reduceIte] at hres
        have hne' : ∀ D ∈ H', D.Nonempty := by
          intro D hD
          rcases Finset.mem_union.mp hD with hD1 | hD2
          · exact hne D hD1
          · exact forcedSets_nonempty hD2
        have hssub : H ⊂ H' :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨(Finset.subset_union_left : H ⊆ H ∪ forcedSets F H), Ne.symm heq⟩
        have hcard_lt : H.card < H'.card := Finset.card_lt_card hssub
        have hbound' : 2 * n + 1 ≤ H'.card + k := by omega
        obtain ⟨hsub', hlam_out, hne_out, hcl_out⟩ := ih H' hlam' hne' hbound' H_out hres
        exact ⟨Finset.Subset.trans Finset.subset_union_left hsub', hlam_out, hne_out, hcl_out⟩
    · simp [hlam'] at hres

/-- If `H_star` is any laminar family closed under forcing by `F` containing `H`, then
`closeLoop F fuel H` succeeds and its output is a subset of `H_star`. -/
lemma closeLoop_subset_of_closed {n : ℕ} (F H_star : Finset (Finset (Fin n)))
    (hlam_star : Laminar H_star)
    (hcl_star : ∀ D ∈ H_star, ∀ S ∈ F, Crosses D S → (D ∪ S) ∈ H_star ∧ (D \ S) ∈ H_star) :
    ∀ (fuel : ℕ) (H : Finset (Finset (Fin n))),
      H ⊆ H_star →
      ∃ H_out, closeLoop F fuel H = some H_out ∧ H_out ⊆ H_star := by
  intro fuel
  induction fuel with
  | zero =>
    intro H hsub
    exact ⟨H, rfl, hsub⟩
  | succ k ih =>
    intro H hsub
    unfold closeLoop
    dsimp only
    set H' := H ∪ forcedSets F H
    have hsub' : H' ⊆ H_star := by
      intro X hX
      rcases Finset.mem_union.mp hX with hX1 | hX2
      · exact hsub hX1
      · rcases mem_forcedSets_iff.mp hX2 with ⟨D, hD, S, hS, hcr, rfl | rfl⟩
        · exact (hcl_star D (hsub hD) S hS hcr).1
        · exact (hcl_star D (hsub hD) S hS hcr).2
    have hlam' : Laminar H' := hlam_star.mono hsub'
    simp only [hlam', ↓reduceIte]
    by_cases heq : H' = H
    · simp only [heq, ↓reduceIte]
      exact ⟨H, rfl, hsub⟩
    · simp only [heq, ↓reduceIte]
      exact ih H' hsub'

/-- Output properties of `close F Q = some H`. -/
lemma close_some_spec {n : ℕ} {F Q H : Finset (Finset (Fin n))}
    (hres : close F Q = some H) :
    (∀ D ∈ Q, D.Nonempty → D ∈ H) ∧
    Laminar H ∧
    (∀ D ∈ H, D.Nonempty) ∧
    (∀ D ∈ H, ∀ S ∈ F, Crosses D S → (D ∪ S) ∈ H ∧ (D \ S) ∈ H) := by
  unfold close at hres
  dsimp only at hres
  set H0 := Q.filter (fun D => D.Nonempty)
  by_cases hlam0 : Laminar H0
  · simp only [hlam0, ↓reduceIte] at hres
    have hne0 : ∀ D ∈ H0, D.Nonempty := fun D hD => (Finset.mem_filter.mp hD).2
    obtain ⟨hsub, hlam, hne, hcl⟩ :=
      closeLoop_spec F (2 * n + 1) H0 hlam0 hne0 (by omega) H hres
    refine ⟨?_, hlam, hne, hcl⟩
    intro D hD hDne
    exact hsub (Finset.mem_filter.mpr ⟨hD, hDne⟩)
  · simp [hlam0] at hres

/-- Exact equivalence between the computable closure procedure `close F Q` and the declarative
existence predicate `HasLaminarClosure F Q`. -/
theorem close_isSome_iff_hasLaminarClosure {n : ℕ} (F Q : Finset (Finset (Fin n))) :
    (close F Q).isSome ↔ HasLaminarClosure F Q := by
  constructor
  · intro hsome
    obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hQ, hlam, _, hcl⟩ := close_some_spec hH
    exact ⟨H, hQ, hlam, hcl⟩
  · rintro ⟨H_star, hQ_star, hlam_star, hcl_star⟩
    unfold close
    dsimp only
    set H0 := Q.filter (fun D => D.Nonempty)
    have hsub0 : H0 ⊆ H_star := by
      intro D hD
      obtain ⟨hDQ, hDne⟩ := Finset.mem_filter.mp hD
      exact hQ_star D hDQ hDne
    have hlam0 : Laminar H0 := hlam_star.mono hsub0
    simp only [hlam0, ↓reduceIte]
    obtain ⟨H_out, hres, _⟩ :=
      closeLoop_subset_of_closed F H_star hlam_star hcl_star (2 * n + 1) H0 hsub0
    simp [hres]

/-- Necessity of laminar closure: every completion `B` of `(F, Q)` generates a laminar family
closed under forcing by `F` (by Lemma 3). -/
lemma phi_implies_hasLaminarClosure {n : ℕ} {F Q : Finset (Finset (Fin n))}
    (hphi : Phi F Q) : HasLaminarClosure F Q := by
  rcases hphi with ⟨B, hdisj, hlam⟩
  let H_star := Q ∪ F.image (fun S => S ∪ B S) ∪ F.image B
  refine ⟨H_star, ?_, hlam, ?_⟩
  · intro D hD _
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hD)
  · intro D hD S hS hcr
    have hA_in : S ∪ B S ∈ H_star :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
    have hB_in : B S ∈ H_star :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
    obtain ⟨hA_eq, hB_eq⟩ :=
      lemma3_forcing_rule (hdisj S hS) hcr (hlam _ hA_in _ hD) (hlam _ hB_in _ hD)
    exact ⟨hA_eq ▸ hA_in, hB_eq ▸ hB_in⟩

/-! ### 3. Block Expansion Operator and Compatibility Lemmas for Theorem 4 -/

/-- Block expansion at node `M`: lifts any set `E` on child representatives of `M` back to
the union of all child blocks whose canonical representative lies in `E`. -/
noncomputable def expandBlock {n : ℕ} (H' : Finset (Finset (Fin n)))
    (M E : Finset (Fin n)) : Finset (Fin n) :=
  M.filter (fun x => repBlock H' M x ∈ E)

lemma expandBlock_subset {n : ℕ} (H' : Finset (Finset (Fin n))) (M E : Finset (Fin n)) :
    expandBlock H' M E ⊆ M :=
  Finset.filter_subset _ _

lemma expandBlock_mono {n : ℕ} (H' : Finset (Finset (Fin n))) {M E₁ E₂ : Finset (Fin n)}
    (h : E₁ ⊆ E₂) : expandBlock H' M E₁ ⊆ expandBlock H' M E₂ := by
  intro x hx
  simp only [expandBlock, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

lemma expandBlock_disjoint {n : ℕ} (H' : Finset (Finset (Fin n))) {M E₁ E₂ : Finset (Fin n)}
    (h : Disjoint E₁ E₂) : Disjoint (expandBlock H' M E₁) (expandBlock H' M E₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [expandBlock, Finset.mem_filter] at hx1 hx2
  exact Finset.disjoint_left.mp h hx1.2 hx2.2

/-- Every strict subset `D ∈ H'` of `M` lies inside a single child block of `M`, hence is
either wholly contained in `expandBlock H' M E` or wholly disjoint from it. -/
lemma expandBlock_subset_or_disjoint_of_ssubset {n : ℕ} {H' : Finset (Finset (Fin n))}
    (hlam : Laminar H') (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H')
    {M D : Finset (Fin n)} (hM_card : 1 < M.card)
    (hD : D ∈ H') (hDM : D ⊂ M) (E : Finset (Fin n)) :
    D ⊆ expandBlock H' M E ∨ Disjoint D (expandBlock H' M E) := by
  by_cases hDne : D.Nonempty
  · obtain ⟨y, hyD⟩ := hDne
    have hyM : y ∈ M := hDM.1 hyD
    have hy_spec := childBlock_spec hlam hsing hM_card hyM
    have hD_sub_cb : D ⊆ childBlock H' M y := hy_spec.2.2.2 D hD hyD hDM
    by_cases hrep : repBlock H' M y ∈ E
    · left
      intro z hzD
      simp only [expandBlock, Finset.mem_filter]
      refine ⟨hDM.1 hzD, ?_⟩
      rw [repBlock_eq_of_mem_childBlock hlam hsing hM_card hyM (hD_sub_cb hzD)]
      exact hrep
    · right
      rw [Finset.disjoint_left]
      intro z hzD hzE
      simp only [expandBlock, Finset.mem_filter] at hzE
      rw [repBlock_eq_of_mem_childBlock hlam hsing hM_card hyM (hD_sub_cb hzD)] at hzE
      exact hrep hzE.2
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hDne]
    exact Finset.empty_subset _

/-- Compatibility Lemma A: any block expansion at `M ∈ H'` is compatible with every `D ∈ H'`. -/
lemma expandBlock_not_crosses_mem {n : ℕ} {H' : Finset (Finset (Fin n))}
    (hlam : Laminar H') (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H')
    {M D : Finset (Fin n)} (hM : M ∈ H') (hM_card : 1 < M.card)
    (hD : D ∈ H') (E : Finset (Fin n)) :
    ¬ Crosses (expandBlock H' M E) D := by
  have hnc := (not_crosses_iff M D).mp (hlam M hM D hD)
  rcases hnc with hMD | hDM | hdj
  · exact not_crosses_of_subset (Finset.Subset.trans (expandBlock_subset H' M E) hMD)
  · by_cases heq : D = M
    · subst heq; exact not_crosses_of_subset (expandBlock_subset H' D E)
    · have hssub : D ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hDM, heq⟩
      rcases expandBlock_subset_or_disjoint_of_ssubset hlam hsing hM_card hD hssub E with hsub | hdisj
      · exact not_crosses_of_superset hsub
      · exact not_crosses_of_disjoint hdisj.symm
  · exact not_crosses_of_disjoint (Disjoint.mono_left (expandBlock_subset H' M E) hdj)

/-- Compatibility Lemma B: block expansions at any two nodes `M₁, M₂ ∈ H'` of two compatible
sets `E₁, E₂` are compatible. -/
lemma expandBlock_not_crosses_expandBlock {n : ℕ} {H' : Finset (Finset (Fin n))}
    (hlam : Laminar H') (hsing : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H')
    {M₁ M₂ E₁ E₂ : Finset (Fin n)}
    (hM₁ : M₁ ∈ H') (hM₁_card : 1 < M₁.card)
    (hM₂ : M₂ ∈ H') (hM₂_card : 1 < M₂.card)
    (hncE : ¬ Crosses E₁ E₂) :
    ¬ Crosses (expandBlock H' M₁ E₁) (expandBlock H' M₂ E₂) := by
  have hncM := (not_crosses_iff M₁ M₂).mp (hlam M₁ hM₁ M₂ hM₂)
  rcases hncM with h12 | h21 | hdj
  · by_cases heq : M₁ = M₂
    · subst heq
      rw [not_crosses_iff] at hncE ⊢
      rcases hncE with hE12 | hE21 | hEdj
      · left; exact expandBlock_mono H' hE12
      · right; left; exact expandBlock_mono H' hE21
      · right; right; exact expandBlock_disjoint H' hEdj
    · have hssub : M₁ ⊂ M₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h12, heq⟩
      rcases expandBlock_subset_or_disjoint_of_ssubset hlam hsing hM₂_card hM₁ hssub E₂ with hsub | hdisj
      · exact not_crosses_of_subset (Finset.Subset.trans (expandBlock_subset H' M₁ E₁) hsub)
      · exact not_crosses_of_disjoint (Disjoint.mono_left (expandBlock_subset H' M₁ E₁) hdisj)
  · by_cases heq : M₂ = M₁
    · subst heq
      rw [not_crosses_iff] at hncE ⊢
      rcases hncE with hE12 | hE21 | hEdj
      · left; exact expandBlock_mono H' hE12
      · right; left; exact expandBlock_mono H' hE21
      · right; right; exact expandBlock_disjoint H' hEdj
    · have hssub : M₂ ⊂ M₁ := Finset.ssubset_iff_subset_ne.mpr ⟨h21, heq⟩
      rcases expandBlock_subset_or_disjoint_of_ssubset hlam hsing hM₁_card hM₂ hssub E₁ with hsub | hdisj
      · exact not_crosses_of_superset (Finset.Subset.trans (expandBlock_subset H' M₂ E₂) hsub)
      · exact not_crosses_of_disjoint (Disjoint.mono_right (expandBlock_subset H' M₂ E₂) hdisj.symm)
  · exact not_crosses_of_disjoint
      (Disjoint.mono (expandBlock_subset H' M₁ E₁) (expandBlock_subset H' M₂ E₂) hdj)

/-! ### 4. Extension by Laminar Closure (Theorem 4) -/

/-- **Theorem 4 (Extension by Laminar Closure — Declarative Form)**:
For arbitrary supports `F` and prescribed clades `Q`, `Phi F Q` holds if and only if
`Phi F ∅` holds and `HasLaminarClosure F Q` holds. -/
theorem theorem4_extension {n : ℕ} (F Q : Finset (Finset (Fin n))) :
    Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q := by
  classical
  constructor
  · intro hphi
    exact ⟨hphi.mono Finset.Subset.rfl (Finset.empty_subset Q), phi_implies_hasLaminarClosure hphi⟩
  · rintro ⟨⟨B₀, hdisj₀, hlam₀⟩, hcl⟩
    -- Obtain the canonical nonempty closed laminar family H via close F Q
    have hsome : (close F Q).isSome := (close_isSome_iff_hasLaminarClosure F Q).mpr hcl
    obtain ⟨H, hH_eq⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hQ_H, hlam_H, hne_H, hcl_H⟩ := close_some_spec hH_eq
    -- Handle n = 0 separately
    by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => ∅, fun _ _ => Finset.disjoint_empty_left _, ?_⟩
      intro X _ Y _
      have hXe : X = ∅ := by ext x; exact Fin.elim0 x
      rw [hXe]; exact not_crosses_empty_left Y
    · have hu_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let H' : Finset (Finset (Fin n)) := augmentH H
      have hlam_H' : Laminar H' := hlam_H.augmentH
      have hsing_H' : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ H' := singleton_mem_augmentH H
      have huniv_H' : Finset.univ ∈ H' := univ_mem_augmentH H hu_ne
      -- Every nonempty support S crossing no D ∈ H' has a unique minimal enclosing node M(S) ∈ H'
      have hmin_ex : ∀ S : Finset (Fin n), S.Nonempty →
          ∃ M ∈ H', S ⊆ M ∧ ∀ A ∈ H', S ⊆ A → M ⊆ A := fun S hS =>
        exists_min_container hlam_H' hS ⟨Finset.univ, huniv_H', Finset.subset_univ S⟩
      let minM : ∀ S : Finset (Fin n), S.Nonempty → Finset (Fin n) := fun S hS =>
        Classical.choose (hmin_ex S hS)
      -- Define the extended loss map B
      let B : Finset (Fin n) → Finset (Fin n) := fun S =>
        if hSne : S.Nonempty then
          if hcr : ∃ D ∈ H', Crosses D S then
            Classical.choose hcr \ S
          else
            let M := minM S hSne
            if S = M then ∅ else expandBlock H' M (B₀ S)
        else ∅
      -- Classify every event set (S ∪ B S) and (B S) for S ∈ F into:
      -- (1) ∅, (2) a member of H', or (3) expandBlock H' M E with M ∈ H', 1 < M.card, E ∈ E₀
      let E₀ : Finset (Finset (Fin n)) :=
        F.image (fun S => S ∪ B₀ S) ∪ F.image B₀
      have hlam_E₀ : Laminar E₀ := by
        have hsub : E₀ ⊆ ∅ ∪ F.image (fun S => S ∪ B₀ S) ∪ F.image B₀ := by
          intro X hX; simp only [Finset.empty_union]; exact hX
        exact hlam₀.mono hsub
      have hB_props : ∀ S ∈ F,
          Disjoint (B S) S ∧
          (S ∪ B S = ∅ ∨ S ∪ B S ∈ H' ∨
            ∃ M ∈ H', 1 < M.card ∧ ∃ E ∈ E₀, S ∪ B S = expandBlock H' M E) ∧
          (B S = ∅ ∨ B S ∈ H' ∨
            ∃ M ∈ H', 1 < M.card ∧ ∃ E ∈ E₀, B S = expandBlock H' M E) := by
        intro S hSF
        by_cases hSne : S.Nonempty
        · by_cases hcr : ∃ D ∈ H', Crosses D S
          · have hD_spec := Classical.choose_spec hcr
            have hB_eq : B S = Classical.choose hcr \ S := by simp [B, hSne, hcr]
            obtain ⟨hD_H', hD_cr⟩ := hD_spec
            generalize Classical.choose hcr = D at hD_H' hD_cr hB_eq
            have hD_H : D ∈ H := mem_of_crosses_augmentH hD_H' hD_cr
            have hforced := hcl_H D hD_H S hSF hD_cr
            have hA_eq : S ∪ B S = D ∪ S := by
              rw [hB_eq]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            refine ⟨?_, Or.inr (Or.inl ?_), Or.inr (Or.inl ?_)⟩
            · rw [hB_eq]; exact Finset.sdiff_disjoint
            · rw [hA_eq]; exact subset_augmentH H hforced.1
            · rw [hB_eq]; exact subset_augmentH H hforced.2
          · have hS_nc : ∀ D ∈ H', ¬ Crosses D S := by
              intro D hD hDcr; exact hcr ⟨D, hD, hDcr⟩
            have hM_spec := Classical.choose_spec (hmin_ex S hSne)
            set M := minM S hSne
            have hM_H' : M ∈ H' := hM_spec.1
            have hSM : S ⊆ M := hM_spec.2.1
            have hM_min : ∀ A ∈ H', S ⊆ A → M ⊆ A := hM_spec.2.2
            by_cases hSM_eq : S = M
            · have hB_eq : B S = ∅ := by
                dsimp only [B]
                simp only [hSne, hcr, ↓reduceDIte]
                change (if S = M then ∅ else expandBlock H' M (B₀ S)) = ∅
                simp [hSM_eq]
              refine ⟨by rw [hB_eq]; exact Finset.disjoint_empty_left S,
                      Or.inr (Or.inl (by rw [hB_eq, Finset.union_empty, hSM_eq]; exact hM_H')),
                      Or.inl hB_eq⟩
            · have hB_eq : B S = expandBlock H' M (B₀ S) := by
                dsimp only [B]
                simp only [hSne, hcr, ↓reduceDIte]
                change (if S = M then ∅ else expandBlock H' M (B₀ S)) = expandBlock H' M (B₀ S)
                simp [hSM_eq]
              have hS_ssub : S ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hSM, hSM_eq⟩
              have hM_card : 1 < M.card := by
                have h1 : 1 ≤ S.card := Finset.Nonempty.card_pos hSne
                have h2 : S.card < M.card := Finset.card_lt_card hS_ssub
                omega
              have hrep_iff : ∀ x ∈ M, x ∈ S ↔ repBlock H' M x ∈ S := fun x hx =>
                mem_iff_repBlock_mem hlam_H' hsing_H' hM_card hM_min hS_nc hx
              have hdisj_BS : Disjoint (B S) S := by
                rw [hB_eq, Finset.disjoint_left]
                intro x hxB hxS
                simp only [expandBlock, Finset.mem_filter] at hxB
                have hrepS : repBlock H' M x ∈ S := (hrep_iff x hxB.1).mp hxS
                exact Finset.disjoint_left.mp (hdisj₀ S hSF) hxB.2 hrepS
              have hA_eq : S ∪ B S = expandBlock H' M (S ∪ B₀ S) := by
                rw [hB_eq]
                ext x
                simp only [expandBlock, Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (hxS | ⟨hxM, hrepB⟩)
                  · exact ⟨hSM hxS, Or.inl ((hrep_iff x (hSM hxS)).mp hxS)⟩
                  · exact ⟨hxM, Or.inr hrepB⟩
                · rintro ⟨hxM, hrepS | hrepB⟩
                  · left; exact (hrep_iff x hxM).mpr hrepS
                  · right; exact ⟨hxM, hrepB⟩
              refine ⟨hdisj_BS, Or.inr (Or.inr ?_), Or.inr (Or.inr ?_)⟩
              · exact ⟨M, hM_H', hM_card, S ∪ B₀ S,
                  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S, hSF, rfl⟩), hA_eq⟩
              · exact ⟨M, hM_H', hM_card, B₀ S,
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hSF, rfl⟩), hB_eq⟩
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
          have hB_eq : B S = ∅ := by simp [B, hSne]
          refine ⟨by rw [hB_eq]; exact Finset.disjoint_empty_left S,
                  Or.inl (by rw [hB_eq, hSe]; simp),
                  Or.inl hB_eq⟩
      -- Every element of Q ∪ F.image (S ∪ B S) ∪ F.image B falls into one of the three classes
      have hclass : ∀ X ∈ Q ∪ F.image (fun S => S ∪ B S) ∪ F.image B,
          X = ∅ ∨ X ∈ H' ∨
            ∃ M ∈ H', 1 < M.card ∧ ∃ E ∈ E₀, X = expandBlock H' M E := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hX1 | hX2
          · by_cases hXne : X.Nonempty
            · exact Or.inr (Or.inl (subset_augmentH H (hQ_H X hX1 hXne)))
            · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hXne)
          · rcases Finset.mem_image.mp hX2 with ⟨S, hSF, rfl⟩
            exact (hB_props S hSF).2.1
        · rcases Finset.mem_image.mp hX3 with ⟨S, hSF, rfl⟩
          exact (hB_props S hSF).2.2
      -- Conclude IsCompletion F Q B!
      refine ⟨B, fun S hSF => (hB_props S hSF).1, ?_⟩
      intro X hX Y hY
      rcases hclass X hX with rfl | hXH' | ⟨M₁, hM₁, hM₁c, E₁, hE₁, rfl⟩
      · exact not_crosses_empty_left Y
      · rcases hclass Y hY with rfl | hYH' | ⟨M₂, hM₂, hM₂c, E₂, hE₂, rfl⟩
        · exact not_crosses_empty_right X
        · exact hlam_H' X hXH' Y hYH'
        · rw [crosses_comm]
          exact expandBlock_not_crosses_mem hlam_H' hsing_H' hM₂ hM₂c hXH' E₂
      · rcases hclass Y hY with rfl | hYH' | ⟨M₂, hM₂, hM₂c, E₂, hE₂, rfl⟩
        · exact not_crosses_empty_right _
        · exact expandBlock_not_crosses_mem hlam_H' hsing_H' hM₁ hM₁c hYH' E₁
        · exact expandBlock_not_crosses_expandBlock hlam_H' hsing_H' hM₁ hM₁c hM₂ hM₂c
            (hlam_E₀ E₁ hE₁ E₂ hE₂)

/-- **Theorem 4 (Extension by Laminar Closure — Algorithmic `close` Form)**:
`Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome`. -/
theorem theorem4_extension_close {n : ℕ} (F Q : Finset (Finset (Fin n))) :
    Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome := by
  rw [theorem4_extension, close_isSome_iff_hasLaminarClosure]

end PersistentPhylogeny
