module

public import PersistentPhylogeny.Closure

@[expose] public section

/-!
# Hypergraph Components, Component Rules (Lemma 5), Red-Black Reduction (Corollary 6), and Ordinary-Source Completeness (Lemma 7)

Formalizes Section 4 (Lemma 5 and Corollary 6) and Section 6.3 (Lemma 7) of the paper:
- Hypergraph connected components (`componentOf`, `activeComponents`) and the computable
  fixed-point component grower `growComponent` (`≤ n` scans).
- **Lemma 5 (`lemma5_i_components`, `lemma5_ii_red`, `lemma5_ii_black`,
  `lemma5_iii_full_gain`, `lemma5_iv_commit`)**.
- **Corollary 6 (`corollary6_red_black_reduction`)**:
  `HasRedBlackReduction P R ↔ Phi P R`.
- **Lemma 7 (`lemma7_ordinary_source`)**: In any feasible cleaned connected component with
  at least one pending support, some inclusion-minimal nonempty signature `q` of the
  ordinary (maximal-black) skeleton has every character taking full gain `W` in a local
  solution, so realizing `q` in any order preserves full feasibility and isolates a
  representative row in the ordinary skeleton.
-/

namespace PersistentPhylogeny

/-! ### 1. Hypergraph Connected Components and Computable `growComponent` -/

lemma hyperAdj_symm {n : ℕ} {E : Finset (Finset (Fin n))} {x y : Fin n}
    (h : HyperAdj E x y) : HyperAdj E y x := by
  rcases h with ⟨e, he, hx, hy⟩
  exact ⟨e, he, hy, hx⟩

lemma hyperReach_symm {n : ℕ} {E : Finset (Finset (Fin n))} {x y : Fin n}
    (h : HyperReach E x y) : HyperReach E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hyperAdj_symm hstep) ih

lemma hyperReach_trans {n : ℕ} {E : Finset (Finset (Fin n))} {x y z : Fin n}
    (h1 : HyperReach E x y) (h2 : HyperReach E y z) : HyperReach E x z :=
  Relation.ReflTransGen.trans h1 h2

lemma mem_componentOf_iff {n : ℕ} {E : Finset (Finset (Fin n))} {x y : Fin n} :
    y ∈ componentOf E x ↔ HyperReach E x y := by
  classical
  simp [componentOf]

lemma self_mem_componentOf {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n) :
    x ∈ componentOf E x :=
  mem_componentOf_iff.mpr Relation.ReflTransGen.refl

lemma componentOf_eq_of_mem {n : ℕ} {E : Finset (Finset (Fin n))} {x y : Fin n}
    (hy : y ∈ componentOf E x) : componentOf E y = componentOf E x := by
  have hxy : HyperReach E x y := mem_componentOf_iff.mp hy
  ext z
  simp only [mem_componentOf_iff]
  exact ⟨fun hyz => hyperReach_trans hxy hyz,
         fun hxz => hyperReach_trans (hyperReach_symm hxy) hxz⟩

lemma componentOf_disjoint_of_not_mem {n : ℕ} {E : Finset (Finset (Fin n))} {x y : Fin n}
    (hnot : y ∉ componentOf E x) : Disjoint (componentOf E x) (componentOf E y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  have hxz : HyperReach E x z := mem_componentOf_iff.mp hzx
  have hyz : HyperReach E y z := mem_componentOf_iff.mp hzy
  exact hnot (mem_componentOf_iff.mpr (hyperReach_trans hxz (hyperReach_symm hyz)))

lemma edge_subset_componentOf {n : ℕ} {E : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    {x : Fin n} (he : e ∈ E) (hx : x ∈ e) : e ⊆ componentOf E x := by
  intro y hy
  exact mem_componentOf_iff.mpr (Relation.ReflTransGen.single ⟨e, he, hx, hy⟩)

lemma activeComponents_nonempty_mem {n : ℕ} {E : Finset (Finset (Fin n))}
    {W : Finset (Fin n)} (hW : W ∈ activeComponents E) :
    W.Nonempty ∧ ∃ e ∈ E, e.Nonempty ∧ e ⊆ W := by
  classical
  rcases Finset.mem_image.mp hW with ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨⟨x, self_mem_componentOf E x⟩, e, he, ⟨x, hxe⟩, edge_subset_componentOf he hxe⟩

lemma activeComponents_pairwise_disjoint {n : ℕ} {E : Finset (Finset (Fin n))}
    {W₁ W₂ : Finset (Fin n)} (h1 : W₁ ∈ activeComponents E) (h2 : W₂ ∈ activeComponents E)
    (hne : W₁ ≠ W₂) : Disjoint W₁ W₂ := by
  classical
  rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨y, _, rfl⟩
  apply componentOf_disjoint_of_not_mem
  intro hy
  exact hne (componentOf_eq_of_mem hy).symm

lemma edge_subset_or_disjoint_activeComponent {n : ℕ} {E : Finset (Finset (Fin n))}
    {W : Finset (Fin n)} (hW : W ∈ activeComponents E)
    {e : Finset (Fin n)} (he : e ∈ E) :
    e ⊆ W ∨ Disjoint e W := by
  classical
  rcases Finset.mem_image.mp hW with ⟨x, _, rfl⟩
  by_cases hne : (e ∩ componentOf E x).Nonempty
  · left
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_inter] at hy
    rw [← componentOf_eq_of_mem hy.2]
    exact edge_subset_componentOf he hy.1
  · right
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

lemma mem_activeComponents_of_edge {n : ℕ} {E : Finset (Finset (Fin n))}
    {e : Finset (Fin n)} (he : e ∈ E) {x : Fin n} (hx : x ∈ e) :
    componentOf E x ∈ activeComponents E := by
  classical
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨e, he, hx⟩⟩, rfl⟩

/-- Connectedness dichotomy for a component `W`: any nontrivial bipartition `(A, W \ A)`
is crossed by at least one edge `e ∈ E`. -/
lemma component_cut_edge {n : ℕ} {E : Finset (Finset (Fin n))}
    {W A : Finset (Fin n)} (hW : W ∈ activeComponents E)
    (hAW : A ⊆ W) (hAne : A.Nonempty) (hWne : (W \ A).Nonempty) :
    ∃ e ∈ E, (e ∩ A).Nonempty ∧ (e \ A).Nonempty := by
  classical
  rcases Finset.mem_image.mp hW with ⟨r, _, rfl⟩
  obtain ⟨x, hxA⟩ := hAne
  obtain ⟨y, hyWA⟩ := hWne
  rw [Finset.mem_sdiff] at hyWA
  have hxy : HyperReach E x y := by
    have hrx : HyperReach E r x := mem_componentOf_iff.mp (hAW hxA)
    have hry : HyperReach E r y := mem_componentOf_iff.mp hyWA.1
    exact hyperReach_trans (hyperReach_symm hrx) hry
  -- Walk along the reachability chain from x ∈ A to y ∉ A
  have hwalk : ∀ {a b : Fin n}, HyperReach E a b → a ∈ A → b ∉ A →
      ∃ e ∈ E, (e ∩ A).Nonempty ∧ (e \ A).Nonempty := by
    intro a b hab
    induction hab with
    | refl => intro ha hna; exact absurd ha hna
    | @tail c d _ hcd ih =>
      intro ha hnd
      by_cases hcA : c ∈ A
      · rcases hcd with ⟨e, he, hce, hde⟩
        exact ⟨e, he, ⟨c, Finset.mem_inter.mpr ⟨hce, hcA⟩⟩,
               ⟨d, Finset.mem_sdiff.mpr ⟨hde, hnd⟩⟩⟩
      · exact ih ha hcA
  exact hwalk hxy hxA hyWA.2

/-! #### Computable Component Grower (`growComponent`) -/

/-- One scan enlarging row set `W` by all edges in `E` intersecting `W`. -/
def growStep {n : ℕ} (E : Finset (Finset (Fin n))) (W : Finset (Fin n)) : Finset (Fin n) :=
  W ∪ (E.filter (fun e => (e ∩ W).Nonempty)).biUnion id

/-- Fuel-bounded fixed-point iteration for `growStep`. -/
def growLoop {n : ℕ} (E : Finset (Finset (Fin n))) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, W => W
  | k + 1, W =>
    let W' := growStep E W
    if W' = W then W else growLoop E k W'

/-- Computable connected component containing nonempty seed `seed` in hypergraph `E`.
Terminates in at most `n` scans because `W` grows strictly at each non-fixed step. -/
def growComponent {n : ℕ} (E : Finset (Finset (Fin n))) (seed : Finset (Fin n)) :
    Finset (Fin n) :=
  growLoop E (n + 1) seed

lemma growStep_subset_componentOf {n : ℕ} {E : Finset (Finset (Fin n))} {x : Fin n}
    {W : Finset (Fin n)} (hW : W ⊆ componentOf E x) :
    growStep E W ⊆ componentOf E x := by
  intro z hz
  rcases Finset.mem_union.mp hz with hzW | hzE
  · exact hW hzW
  · rcases Finset.mem_biUnion.mp hzE with ⟨e, heF, hze⟩
    obtain ⟨heE, ⟨w, hw⟩⟩ := Finset.mem_filter.mp heF
    rw [Finset.mem_inter] at hw
    have hxw : HyperReach E x w := mem_componentOf_iff.mp (hW hw.2)
    exact mem_componentOf_iff.mpr
      (Relation.ReflTransGen.tail hxw ⟨e, heE, hw.1, hze⟩)

lemma growLoop_spec {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n) :
    ∀ (fuel : ℕ) (W : Finset (Fin n)),
      x ∈ W →
      W ⊆ componentOf E x →
      n + 1 ≤ W.card + fuel →
      growLoop E fuel W = componentOf E x := by
  intro fuel
  induction fuel with
  | zero =>
    intro W _ _ hbound
    exfalso
    have hle : W.card ≤ n := by
      have := Finset.card_le_univ W
      simpa [Fintype.card_fin] using this
    omega
  | succ k ih =>
    intro W hxW hWsub hbound
    unfold growLoop
    dsimp only
    set W' := growStep E W
    by_cases heq : W' = W
    · simp only [heq, ↓reduceIte]
      apply Finset.Subset.antisymm hWsub
      intro y hy
      have hxy : HyperReach E x y := mem_componentOf_iff.mp hy
      clear hy
      induction hxy with
      | refl => exact hxW
      | @tail a b _ hab iha =>
        rcases hab with ⟨e, heE, hae, hbe⟩
        have hbW' : b ∈ W' := by
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨e, ?_, hbe⟩
          exact Finset.mem_filter.mpr ⟨heE, ⟨a, Finset.mem_inter.mpr ⟨hae, iha⟩⟩⟩
        rwa [heq] at hbW'
    · simp only [heq, ↓reduceIte]
      have hsub_W : W ⊆ W' := Finset.subset_union_left
      have hssub : W ⊂ W' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_W, Ne.symm heq⟩
      have hlt : W.card < W'.card := Finset.card_lt_card hssub
      exact ih W' (hsub_W hxW) (growStep_subset_componentOf hWsub) (by omega)

lemma growComponent_eq_componentOf {n : ℕ} {E : Finset (Finset (Fin n))}
    {e : Finset (Fin n)} (he : e ∈ E) {x : Fin n} (hx : x ∈ e) :
    growComponent E e = componentOf E x :=
  growLoop_spec E x (n + 1) e hx (edge_subset_componentOf he hx) (by omega)

lemma growComponent_mem_activeComponents {n : ℕ} {E : Finset (Finset (Fin n))}
    {e : Finset (Fin n)} (he : e ∈ E) (hne : e.Nonempty) :
    growComponent E e ∈ activeComponents E := by
  obtain ⟨x, hx⟩ := hne
  rw [growComponent_eq_componentOf he hx]
  exact mem_activeComponents_of_edge he hx

/-! ### 2. Restriction to a Component and Lemma 5 (Component Rules) -/

/-- Nonempty edges of family `F` contained in row set `W`. -/
def restrictEdges {n : ℕ} (F : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  F.filter (fun e => e.Nonempty ∧ e ⊆ W)

lemma restrictEdges_subset {n : ℕ} (F : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
    restrictEdges F W ⊆ F :=
  Finset.filter_subset _ _

/-- A local completion on `W` is a completion whose loss sets all lie inside `W`. -/
lemma phi_local_witness_inside {n : ℕ} {P_W R_W : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hP : ∀ S ∈ P_W, S ⊆ W) (hR : ∀ D ∈ R_W, D ⊆ W) (hphi : Phi P_W R_W) :
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion P_W R_W B ∧ (∀ S ∈ P_W, B S ⊆ W) := by
  rcases hphi with ⟨B, hdisj, hlam⟩
  let B' : Finset (Fin n) → Finset (Fin n) := fun S => B S ∩ W
  refine ⟨B', ⟨?_, ?_⟩, fun _ _ => Finset.inter_subset_right⟩
  · intro S hS
    exact Disjoint.mono_left Finset.inter_subset_left (hdisj S hS)
  · have hsub :
        R_W ∪ P_W.image (fun S => S ∪ B' S) ∪ P_W.image B' ⊆
        (R_W ∪ P_W.image (fun S => S ∪ B S) ∪ P_W.image B).image (· ∩ W) := by
      intro X hX
      rcases Finset.mem_union.mp hX with hX12 | hX3
      · rcases Finset.mem_union.mp hX12 with hX1 | hX2
        · refine Finset.mem_image.mpr
            ⟨X, Finset.mem_union_left _ (Finset.mem_union_left _ hX1), ?_⟩
          exact Finset.inter_eq_left.mpr (hR X hX1)
        · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
          refine Finset.mem_image.mpr
            ⟨S ∪ B S, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨S, hS, rfl⟩)), ?_⟩
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr (hP S hS)]
      · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
        exact Finset.mem_image.mpr
          ⟨B S, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩), rfl⟩
    exact (hlam.restrict W).mono hsub

/-- **Lemma 5(i) (Component Decomposition)**: An instance `(P, R)` is feasible iff every
connected component `W ∈ activeComponents (P ∪ R)` is feasible. -/
theorem lemma5_i_components {n : ℕ} (P R : Finset (Finset (Fin n))) :
    Phi P R ↔ ∀ W ∈ activeComponents (P ∪ R), Phi (restrictEdges P W) (restrictEdges R W) := by
  classical
  constructor
  · intro hphi W _
    exact hphi.mono (restrictEdges_subset P W) (restrictEdges_subset R W)
  · intro hloc
    -- For each W ∈ activeComponents (P ∪ R), pick a local witness B_W with all losses inside W
    have hloc_in : ∀ W ∈ activeComponents (P ∪ R),
        ∃ B : Finset (Fin n) → Finset (Fin n),
          IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
          (∀ S ∈ restrictEdges P W, B S ⊆ W) := by
      intro W hW
      exact phi_local_witness_inside
        (fun S hS => (Finset.mem_filter.mp hS).2.2)
        (fun D hD => (Finset.mem_filter.mp hD).2.2)
        (hloc W hW)
    -- For any nonempty edge S ∈ P, let compOf S be its unique active component
    let B : Finset (Fin n) → Finset (Fin n) := fun S =>
      if h : ∃ W ∈ activeComponents (P ∪ R), S ∈ restrictEdges P W then
        Classical.choose (hloc_in (Classical.choose h) (Classical.choose_spec h).1) S
      else ∅
    -- Helper: for any S ∈ restrictEdges P W, B S = B_W S
    have hB_eq : ∀ W (hW : W ∈ activeComponents (P ∪ R)) S, S ∈ restrictEdges P W →
        B S = Classical.choose (hloc_in W hW) S := by
      intro W hW S hSW
      have hex : ∃ W' ∈ activeComponents (P ∪ R), S ∈ restrictEdges P W' := ⟨W, hW, hSW⟩
      have hB_val : B S = Classical.choose (hloc_in (Classical.choose hex)
          (Classical.choose_spec hex).1) S := by simp [B, hex]
      have hW_eq : Classical.choose hex = W := by
        by_contra hne
        have hdj := activeComponents_pairwise_disjoint (Classical.choose_spec hex).1 hW hne
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hSW).2.1
        have hx1 : x ∈ Classical.choose hex :=
          (Finset.mem_filter.mp (Classical.choose_spec hex).2).2.2 hx
        have hx2 : x ∈ W := (Finset.mem_filter.mp hSW).2.2 hx
        exact Finset.disjoint_left.mp hdj hx1 hx2
      rw [hB_val]
      subst hW_eq
      rfl
    refine ⟨B, ?_, ?_⟩
    · intro S hSP
      by_cases hSne : S.Nonempty
      · obtain ⟨x, hx⟩ := hSne
        have hW : componentOf (P ∪ R) x ∈ activeComponents (P ∪ R) :=
          mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hx
        have hSW : S ∈ restrictEdges P (componentOf (P ∪ R) x) :=
          Finset.mem_filter.mpr ⟨hSP, ⟨x, hx⟩,
            edge_subset_componentOf (Finset.mem_union_left R hSP) hx⟩
        rw [hB_eq _ hW S hSW]
        exact (Classical.choose_spec (hloc_in _ hW)).1.1 S hSW
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        rw [hSe]; exact Finset.disjoint_empty_right _
    · -- Classify every set X in the global family as either ∅ or lying in the local family of some W
      have hclass : ∀ X ∈ R ∪ P.image (fun S => S ∪ B S) ∪ P.image B,
          X = ∅ ∨ ∃ W, ∃ (hW : W ∈ activeComponents (P ∪ R)),
            let B_W := Classical.choose (hloc_in W hW)
            X ⊆ W ∧
            X ∈ restrictEdges R W ∪ (restrictEdges P W).image (fun S => S ∪ B_W S) ∪
              (restrictEdges P W).image B_W := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hXR | hXP
          · by_cases hXne : X.Nonempty
            · obtain ⟨x, hx⟩ := hXne
              have hW : componentOf (P ∪ R) x ∈ activeComponents (P ∪ R) :=
                mem_activeComponents_of_edge (Finset.mem_union_right P hXR) hx
              have hsub : X ⊆ componentOf (P ∪ R) x :=
                edge_subset_componentOf (Finset.mem_union_right P hXR) hx
              have hXW : X ∈ restrictEdges R (componentOf (P ∪ R) x) :=
                Finset.mem_filter.mpr ⟨hXR, ⟨x, hx⟩, hsub⟩
              exact Or.inr ⟨_, hW, hsub,
                Finset.mem_union_left _ (Finset.mem_union_left _ hXW)⟩
            · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hXne)
          · rcases Finset.mem_image.mp hXP with ⟨S, hSP, rfl⟩
            by_cases hSne : S.Nonempty
            · obtain ⟨x, hx⟩ := hSne
              have hW : componentOf (P ∪ R) x ∈ activeComponents (P ∪ R) :=
                mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hx
              have hsub : S ⊆ componentOf (P ∪ R) x :=
                edge_subset_componentOf (Finset.mem_union_left R hSP) hx
              have hSW : S ∈ restrictEdges P (componentOf (P ∪ R) x) :=
                Finset.mem_filter.mpr ⟨hSP, ⟨x, hx⟩, hsub⟩
              rw [hB_eq _ hW S hSW]
              have hBsub := (Classical.choose_spec (hloc_in _ hW)).2 S hSW
              exact Or.inr ⟨_, hW, Finset.union_subset hsub hBsub,
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨S, hSW, rfl⟩))⟩
            · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
              have hBe : B S = ∅ := by
                have hno : ¬ ∃ W ∈ activeComponents (P ∪ R), S ∈ restrictEdges P W := by
                  rintro ⟨W, _, hSW⟩
                  exact hSne (Finset.mem_filter.mp hSW).2.1
                simp [B, hno]
              left; rw [hBe, hSe]; simp
        · rcases Finset.mem_image.mp hX3 with ⟨S, hSP, rfl⟩
          by_cases hSne : S.Nonempty
          · obtain ⟨x, hx⟩ := hSne
            have hW : componentOf (P ∪ R) x ∈ activeComponents (P ∪ R) :=
              mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hx
            have hsub : S ⊆ componentOf (P ∪ R) x :=
              edge_subset_componentOf (Finset.mem_union_left R hSP) hx
            have hSW : S ∈ restrictEdges P (componentOf (P ∪ R) x) :=
              Finset.mem_filter.mpr ⟨hSP, ⟨x, hx⟩, hsub⟩
            rw [hB_eq _ hW S hSW]
            have hBsub := (Classical.choose_spec (hloc_in _ hW)).2 S hSW
            exact Or.inr ⟨_, hW, hBsub,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hSW, rfl⟩)⟩
          · have hno : ¬ ∃ W ∈ activeComponents (P ∪ R), S ∈ restrictEdges P W := by
              rintro ⟨W, _, hSW⟩
              exact hSne (Finset.mem_filter.mp hSW).2.1
            left; simp [B, hno]
      intro X hX Y hY
      rcases hclass X hX with rfl | ⟨W₁, hW₁, hXW₁, hXloc⟩
      · exact not_crosses_empty_left Y
      · rcases hclass Y hY with rfl | ⟨W₂, hW₂, hYW₂, hYloc⟩
        · exact not_crosses_empty_right X
        · by_cases heq : W₁ = W₂
          · subst heq
            exact (Classical.choose_spec (hloc_in W₁ hW₁)).1.2 X hXloc Y hYloc
          · exact not_crosses_of_disjoint
              (Disjoint.mono hXW₁ hYW₂ (activeComponents_pairwise_disjoint hW₁ hW₂ heq))

/-- **Lemma 5(ii) (Universal Red Deletion)**: A red edge equal to its component `W` may be
deleted without changing feasibility. -/
theorem lemma5_ii_red {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hWR : W ∈ R) (hW : W ∈ activeComponents (P ∪ R)) :
    Phi P R ↔ Phi P (R.erase W) := by
  constructor
  · exact Phi.mono Finset.Subset.rfl (Finset.erase_subset W R)
  · intro hphi
    rw [lemma5_i_components]
    intro W' hW'
    by_cases heq : W' = W
    · subst heq
      have hphi_sub : Phi (restrictEdges P W') (restrictEdges (R.erase W') W') :=
        hphi.mono (restrictEdges_subset P W') (restrictEdges_subset (R.erase W') W')
      obtain ⟨B, ⟨hdisj, hlam⟩, hBin⟩ := phi_local_witness_inside
        (fun S hS => (Finset.mem_filter.mp hS).2.2)
        (fun D hD => (Finset.mem_filter.mp hD).2.2) hphi_sub
      refine ⟨B, hdisj, ?_⟩
      have hsub :
          restrictEdges R W' ∪ (restrictEdges P W').image (fun S => S ∪ B S) ∪
            (restrictEdges P W').image B ⊆
          insert W' (restrictEdges (R.erase W') W' ∪
            (restrictEdges P W').image (fun S => S ∪ B S) ∪
            (restrictEdges P W').image B) := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hX1 | hX2
          · by_cases hXW' : X = W'
            · subst hXW'; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              apply Finset.mem_union_left; apply Finset.mem_union_left
              obtain ⟨hXR, hXne, hXsub⟩ := Finset.mem_filter.mp hX1
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hXW', hXR⟩, hXne, hXsub⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hX2))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX3)
      have hall_sub : ∀ X ∈ restrictEdges (R.erase W') W' ∪
          (restrictEdges P W').image (fun S => S ∪ B S) ∪
          (restrictEdges P W').image B, X ⊆ W' := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hX1 | hX2
          · exact (Finset.mem_filter.mp hX1).2.2
          · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
            exact Finset.union_subset (Finset.mem_filter.mp hS).2.2 (hBin S hS)
        · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
          exact hBin S hS
      exact (hlam.insert (fun X hX => not_crosses_of_superset (hall_sub X hX))).mono hsub
    · -- W' ≠ W: W is disjoint from W', so restrictEdges R W' = restrictEdges (R.erase W) W'
      have hReq : restrictEdges R W' = restrictEdges (R.erase W) W' := by
        ext D
        simp only [restrictEdges, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hDR, hDne, hDW'⟩
          refine ⟨⟨?_, hDR⟩, hDne, hDW'⟩
          intro hDW; subst hDW
          have hdj := activeComponents_pairwise_disjoint hW hW' (Ne.symm heq)
          obtain ⟨x, hx⟩ := hDne
          exact Finset.disjoint_left.mp hdj hx (hDW' hx)
        · rintro ⟨⟨_, hDR⟩, hDne, hDW'⟩
          exact ⟨hDR, hDne, hDW'⟩
      rw [hReq]
      exact hphi.mono (restrictEdges_subset P W') (restrictEdges_subset (R.erase W) W')

/-- **Lemma 5(ii) (Universal Black Deletion)**: A black edge equal to its component `W` may
be assigned `(W, ∅)` and deleted without changing feasibility. -/
theorem lemma5_ii_black {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hWP : W ∈ P) (hW : W ∈ activeComponents (P ∪ R)) :
    Phi P R ↔ Phi (P.erase W) R := by
  constructor
  · exact Phi.mono (Finset.erase_subset W P) Finset.Subset.rfl
  · intro hphi
    rw [lemma5_i_components]
    intro W' hW'
    by_cases heq : W' = W
    · subst heq
      have hphi_sub : Phi (restrictEdges (P.erase W') W') (restrictEdges R W') :=
        hphi.mono (restrictEdges_subset (P.erase W') W') (restrictEdges_subset R W')
      obtain ⟨B, ⟨hdisj, hlam⟩, hBin⟩ := phi_local_witness_inside
        (fun S hS => (Finset.mem_filter.mp hS).2.2)
        (fun D hD => (Finset.mem_filter.mp hD).2.2) hphi_sub
      let B' : Finset (Fin n) → Finset (Fin n) := fun S => if S = W' then ∅ else B S
      refine ⟨B', ?_, ?_⟩
      · intro S hS
        by_cases hSW : S = W'
        · simp [B', hSW]
        · simp only [B', hSW, ↓reduceIte]
          obtain ⟨hSP, hSne, hSub⟩ := Finset.mem_filter.mp hS
          exact hdisj S (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hSW, hSP⟩, hSne, hSub⟩)
      · have hsub :
            restrictEdges R W' ∪ (restrictEdges P W').image (fun S => S ∪ B' S) ∪
              (restrictEdges P W').image B' ⊆
            insert ∅ (insert W' (restrictEdges R W' ∪
              (restrictEdges (P.erase W') W').image (fun S => S ∪ B S) ∪
              (restrictEdges (P.erase W') W').image B)) := by
          intro X hX
          rcases Finset.mem_union.mp hX with hX12 | hX3
          · rcases Finset.mem_union.mp hX12 with hX1 | hX2
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_union_left _ hX1)))
            · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
              by_cases hSW : S = W'
              · subst hSW; simp [B']
              · simp only [B', hSW, ↓reduceIte]
                obtain ⟨hSP, hSne, hSub⟩ := Finset.mem_filter.mp hS
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
                      ⟨Finset.mem_erase.mpr ⟨hSW, hSP⟩, hSne, hSub⟩, rfl⟩))))
          · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
            by_cases hSW : S = W'
            · subst hSW; simp [B']
            · simp only [B', hSW, ↓reduceIte]
              obtain ⟨hSP, hSne, hSub⟩ := Finset.mem_filter.mp hS
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hSW, hSP⟩, hSne, hSub⟩, rfl⟩)))
        have hall_sub : ∀ X ∈ restrictEdges R W' ∪
            (restrictEdges (P.erase W') W').image (fun S => S ∪ B S) ∪
            (restrictEdges (P.erase W') W').image B, X ⊆ W' := by
          intro X hX
          rcases Finset.mem_union.mp hX with hX12 | hX3
          · rcases Finset.mem_union.mp hX12 with hX1 | hX2
            · exact (Finset.mem_filter.mp hX1).2.2
            · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
              exact Finset.union_subset (Finset.mem_filter.mp hS).2.2 (hBin S hS)
          · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
            exact hBin S hS
        have hlam1 := hlam.insert (fun X hX => not_crosses_of_superset (hall_sub X hX))
        have hlam2 := hlam1.insert (fun X _ => not_crosses_empty_left X)
        exact hlam2.mono hsub
    · have hPeq : restrictEdges P W' = restrictEdges (P.erase W) W' := by
        ext S
        simp only [restrictEdges, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hSP, hSne, hSW'⟩
          refine ⟨⟨?_, hSP⟩, hSne, hSW'⟩
          intro hSW; subst hSW
          have hdj := activeComponents_pairwise_disjoint hW hW' (Ne.symm heq)
          obtain ⟨x, hx⟩ := hSne
          exact Finset.disjoint_left.mp hdj hx (hSW' hx)
        · rintro ⟨⟨_, hSP⟩, hSne, hSW'⟩
          exact ⟨hSP, hSne, hSW'⟩
      rw [hPeq]
      exact hphi.mono (restrictEdges_subset (P.erase W) W') (restrictEdges_subset R W')

/-- **Lemma 5(iii) (Full-Component Black Gain)**: In any active component `W` with no universal
red edge (`W ∉ R`), every local solution on `W` has some pending black character `S ∈ restrictEdges P W`
with gain set `S ∪ B S = W` (and hence loss `B S = W \ S`). -/
theorem lemma5_iii_full_gain {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hW : W ∈ activeComponents (P ∪ R))
    (hnoRed : W ∉ restrictEdges R W)
    {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (restrictEdges P W) (restrictEdges R W) B)
    (hBin : ∀ S ∈ restrictEdges P W, B S ⊆ W) :
    ∃ S ∈ restrictEdges P W, S ∪ B S = W ∧ B S = W \ S := by
  let P_W := restrictEdges P W
  let R_W := restrictEdges R W
  let G := P_W.image (fun S => S ∪ B S) ∪ R_W
  have hG_lam : Laminar G := by
    apply hcomp.2.mono
    intro X hX
    rcases Finset.mem_union.mp hX with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
  have hG_sub : ∀ X ∈ G, X ⊆ W := by
    intro X hX
    rcases Finset.mem_union.mp hX with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
      exact Finset.union_subset (Finset.mem_filter.mp hS).2.2 (hBin S hS)
    · exact (Finset.mem_filter.mp h2).2.2
  have hG_ne_mem : ∀ X ∈ G, X.Nonempty := by
    intro X hX
    rcases Finset.mem_union.mp hX with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
      exact (Finset.mem_filter.mp hS).2.1.mono Finset.subset_union_left
    · exact (Finset.mem_filter.mp h2).2.1
  -- G is nonempty because W is an active component
  obtain ⟨_, e0, he0, he0_ne, he0_sub⟩ := activeComponents_nonempty_mem hW
  have hG_ne : G.Nonempty := by
    rcases Finset.mem_union.mp he0 with heP | heR
    · exact ⟨e0 ∪ B e0, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e0, Finset.mem_filter.mpr ⟨heP, he0_ne, he0_sub⟩, rfl⟩)⟩
    · exact ⟨e0, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heR, he0_ne, he0_sub⟩)⟩
  obtain ⟨M, hM_G, hM_max⟩ := Finset.exists_max_image G Finset.card hG_ne
  -- Show M = W by connectedness of W
  have hMW : M = W := by
    by_contra hne
    have hMsub : M ⊆ W := hG_sub M hM_G
    have hWdiff_ne : (W \ M).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hWM; exact hne (Finset.Subset.antisymm hMsub hWM)
    obtain ⟨e, heE, heM, hedM⟩ := component_cut_edge hW hMsub (hG_ne_mem M hM_G) hWdiff_ne
    have he_ne : e.Nonempty := heM.mono Finset.inter_subset_left
    have he_sub : e ⊆ W := by
      rcases edge_subset_or_disjoint_activeComponent hW heE with hsub | hdj
      · exact hsub
      · exfalso
        obtain ⟨x, hx⟩ := heM
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.mp hdj hx.1 (hMsub hx.2)
    -- Exhibit X_e ∈ G containing e
    have hex_X : ∃ X ∈ G, e ⊆ X := by
      rcases Finset.mem_union.mp heE with heP | heR
      · exact ⟨e ∪ B e, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heP, he_ne, he_sub⟩, rfl⟩),
          Finset.subset_union_left⟩
      · exact ⟨e, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨heR, he_ne, he_sub⟩), Finset.Subset.rfl⟩
    obtain ⟨X, hXG, heX⟩ := hex_X
    have hnc := (not_crosses_iff M X).mp (hG_lam M hM_G X hXG)
    rcases hnc with hMX | hXM | hdj
    · have hlt : M.card < X.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hMX, ?_⟩
        intro hMXeq; subst hMXeq
        obtain ⟨y, hy⟩ := hedM
        rw [Finset.mem_sdiff] at hy
        exact hy.2 (heX hy.1)
      have hle : X.card ≤ M.card := hM_max X hXG
      omega
    · obtain ⟨y, hy⟩ := hedM
      rw [Finset.mem_sdiff] at hy
      exact hy.2 (hXM (heX hy.1))
    · obtain ⟨x, hx⟩ := heM
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdj hx.2 (heX hx.1)
  rw [hMW] at hM_G
  rcases Finset.mem_union.mp hM_G with hW_P | hW_R
  · rcases Finset.mem_image.mp hW_P with ⟨S, hS, hSW⟩
    have hdj := hcomp.1 S hS
    have hBS : B S = W \ S := by
      rw [← hSW]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hxB; exact ⟨Or.inr hxB, Finset.disjoint_left.mp hdj hxB⟩
      · rintro ⟨hxS | hxB, hnxS⟩
        · exact absurd hxS hnxS
        · exact hxB
    exact ⟨S, hS, hSW, hBS⟩
  · exact absurd hW_R hnoRed

/-- **Lemma 5(iv) (Local Gain Commitment)**: For any pending support `S` in component `W`,
requiring `S` to have gain `W` in a local solution is equivalent to deleting `S` and adding
`W \ S` (if nonempty) as a required red edge. -/
theorem lemma5_iv_local {n : ℕ} {P_W R_W : Finset (Finset (Fin n))} {W S : Finset (Fin n)}
    (hP : ∀ T ∈ P_W, T ⊆ W) (hR : ∀ D ∈ R_W, D ⊆ W)
    (hS : S ∈ P_W) :
    (∃ B, IsCompletion P_W R_W B ∧ S ∪ B S = W) ↔
    Phi (P_W.erase S) (if (W \ S).Nonempty then insert (W \ S) R_W else R_W) := by
  let R' := if (W \ S).Nonempty then insert (W \ S) R_W else R_W
  constructor
  · rintro ⟨B, ⟨hdisj, hlam⟩, hSW⟩
    have hBS : B S = W \ S := by
      rw [← hSW]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hxB; exact ⟨Or.inr hxB, Finset.disjoint_left.mp (hdisj S hS) hxB⟩
      · rintro ⟨hxS | hxB, hnxS⟩
        · exact absurd hxS hnxS
        · exact hxB
    refine ⟨B, fun T hT => hdisj T (Finset.mem_of_mem_erase hT), hlam.mono ?_⟩
    intro X hX
    rcases Finset.mem_union.mp hX with hX12 | hX3
    · rcases Finset.mem_union.mp hX12 with hX1 | hX2
      · by_cases hne : (W \ S).Nonempty
        · simp only [hne, ↓reduceIte, Finset.mem_insert] at hX1
          rcases hX1 with rfl | hXR
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, hBS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hXR)
        · simp only [hne, ↓reduceIte] at hX1
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hX1)
      · rcases Finset.mem_image.mp hX2 with ⟨T, hT, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨T, Finset.mem_of_mem_erase hT, rfl⟩))
    · rcases Finset.mem_image.mp hX3 with ⟨T, hT, rfl⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨T, Finset.mem_of_mem_erase hT, rfl⟩)
  · intro hphi'
    have hR'sub : ∀ D ∈ R', D ⊆ W := by
      intro D hD
      by_cases hne : (W \ S).Nonempty
      · simp only [R', hne, ↓reduceIte, Finset.mem_insert] at hD
        rcases hD with rfl | hDR
        · exact Finset.sdiff_subset
        · exact hR D hDR
      · simp only [R', hne, ↓reduceIte] at hD
        exact hR D hD
    obtain ⟨B, ⟨hdisj, hlam⟩, hBin⟩ := phi_local_witness_inside
      (fun T hT => hP T (Finset.mem_of_mem_erase hT)) hR'sub hphi'
    let B' : Finset (Fin n) → Finset (Fin n) := fun T => if T = S then W \ S else B T
    refine ⟨B', ⟨?_, ?_⟩, ?_⟩
    · intro T hT
      by_cases hTS : T = S
      · subst hTS; simp [B', Finset.sdiff_disjoint]
      · simp only [B', hTS, ↓reduceIte]
        exact hdisj T (Finset.mem_erase.mpr ⟨hTS, hT⟩)
    · have hS_sub : S ⊆ W := hP S hS
      have hSW : S ∪ (W \ S) = W := Finset.union_sdiff_of_subset hS_sub
      have hsub :
          R_W ∪ P_W.image (fun T => T ∪ B' T) ∪ P_W.image B' ⊆
          insert ∅ (insert W (R' ∪ (P_W.erase S).image (fun T => T ∪ B T) ∪
            (P_W.erase S).image B)) := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hX1 | hX2
          · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
            apply Finset.mem_union_left; apply Finset.mem_union_left
            by_cases hne : (W \ S).Nonempty
            · simp only [R', hne, ↓reduceIte]; exact Finset.mem_insert_of_mem hX1
            · simp only [R', hne, ↓reduceIte]; exact hX1
          · rcases Finset.mem_image.mp hX2 with ⟨T, hT, rfl⟩
            by_cases hTS : T = S
            · subst hTS; simp [B', hSW]
            · simp only [B', hTS, ↓reduceIte]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨T, Finset.mem_erase.mpr ⟨hTS, hT⟩, rfl⟩))))
        · rcases Finset.mem_image.mp hX3 with ⟨T, hT, rfl⟩
          by_cases hTS : T = S
          · subst hTS
            simp only [B', ↓reduceIte]
            by_cases hne : (W \ T).Nonempty
            · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
              apply Finset.mem_union_left; apply Finset.mem_union_left
              simp [R', hne]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
              exact Finset.mem_insert_self _ _
          · simp only [B', hTS, ↓reduceIte]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨T, Finset.mem_erase.mpr ⟨hTS, hT⟩, rfl⟩)))
      have hall_sub : ∀ X ∈ R' ∪ (P_W.erase S).image (fun T => T ∪ B T) ∪
          (P_W.erase S).image B, X ⊆ W := by
        intro X hX
        rcases Finset.mem_union.mp hX with hX12 | hX3
        · rcases Finset.mem_union.mp hX12 with hX1 | hX2
          · exact hR'sub X hX1
          · rcases Finset.mem_image.mp hX2 with ⟨T, hT, rfl⟩
            exact Finset.union_subset (hP T (Finset.mem_of_mem_erase hT)) (hBin T hT)
        · rcases Finset.mem_image.mp hX3 with ⟨T, hT, rfl⟩
          exact hBin T hT
      have hlam1 := hlam.insert (fun X hX => not_crosses_of_superset (hall_sub X hX))
      have hlam2 := hlam1.insert (fun X _ => not_crosses_empty_left X)
      exact hlam2.mono hsub
    · simp only [B', ↓reduceIte]
      exact Finset.union_sdiff_of_subset (hP S hS)

/-- **Lemma 5(iv) (Global Form)**: Committing a black gain `W` for `S ∈ restrictEdges P W`
on the global instance `(P, R)` yields `Phi (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R)`
iff `(P, R)` has a solution whose local solution on `W` gives `S` gain `W`. -/
theorem lemma5_iv_global {n : ℕ} {P R : Finset (Finset (Fin n))} {W S : Finset (Fin n)}
    (hW : W ∈ activeComponents (P ∪ R))
    (hSP : S ∈ P) (hSne : S.Nonempty) (hSW : S ⊆ W) :
    Phi (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R) ↔
      (∀ W' ∈ activeComponents (P ∪ R), W' ≠ W →
        Phi (restrictEdges P W') (restrictEdges R W')) ∧
      (∃ B, IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧ S ∪ B S = W) := by
  let R' := if (W \ S).Nonempty then insert (W \ S) R else R
  let P_W := restrictEdges P W
  let R_W := restrictEdges R W
  have hS_PW : S ∈ P_W := Finset.mem_filter.mpr ⟨hSP, hSne, hSW⟩
  have hP_sub : ∀ T ∈ P_W, T ⊆ W := fun T hT => (Finset.mem_filter.mp hT).2.2
  have hR_sub : ∀ D ∈ R_W, D ⊆ W := fun D hD => (Finset.mem_filter.mp hD).2.2
  have hloc_iff := lemma5_iv_local hP_sub hR_sub hS_PW
  -- Show restrictEdges (P.erase S) W = P_W.erase S and restrictEdges R' W = local R'
  have hPW_eq : restrictEdges (P.erase S) W = P_W.erase S := by
    ext T; simp only [restrictEdges, P_W, Finset.mem_filter, Finset.mem_erase]; tauto
  have hRW_eq : restrictEdges R' W = if (W \ S).Nonempty then insert (W \ S) R_W else R_W := by
    by_cases hne : (W \ S).Nonempty
    · simp only [R', hne, ↓reduceIte]
      ext D
      simp only [restrictEdges, R_W, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hDR, hDne, hDW⟩
        · left; rfl
        · right; exact ⟨hDR, hDne, hDW⟩
      · rintro (rfl | ⟨hDR, hDne, hDW⟩)
        · exact ⟨Or.inl rfl, hne, Finset.sdiff_subset⟩
        · exact ⟨Or.inr hDR, hDne, hDW⟩
    · simp only [R', hne, ↓reduceIte]; rfl
  constructor
  · intro hphi'
    refine ⟨?_, hloc_iff.mpr ?_⟩
    · intro W' hW' hneW
      have hdj := activeComponents_pairwise_disjoint hW hW' (Ne.symm hneW)
      have hP' : restrictEdges P W' = restrictEdges (P.erase S) W' := by
        ext T
        simp only [restrictEdges, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hTP, hTne, hTW'⟩
          refine ⟨⟨?_, hTP⟩, hTne, hTW'⟩
          intro hTS; subst hTS
          obtain ⟨x, hx⟩ := hTne
          exact Finset.disjoint_left.mp hdj (hSW hx) (hTW' hx)
        · rintro ⟨⟨_, hTP⟩, hTne, hTW'⟩; exact ⟨hTP, hTne, hTW'⟩
      have hR'sub : restrictEdges R W' ⊆ R' := by
        intro D hD
        have hDR : D ∈ R := (Finset.mem_filter.mp hD).1
        by_cases hne : (W \ S).Nonempty
        · simp only [R', hne, ↓reduceIte]; exact Finset.mem_insert_of_mem hDR
        · simp only [R', hne, ↓reduceIte]; exact hDR
      rw [hP']
      exact hphi'.mono (restrictEdges_subset _ _) hR'sub
    · rw [← hPW_eq, ← hRW_eq]
      exact hphi'.mono (restrictEdges_subset _ _) (restrictEdges_subset _ _)
  · rintro ⟨hother, hW_ex⟩
    have hphi_W : Phi (restrictEdges (P.erase S) W) (restrictEdges R' W) := by
      rw [hPW_eq, hRW_eq]; exact hloc_iff.mp hW_ex
    -- Every active component W'' of (P.erase S ∪ R') is contained in a unique active component of P ∪ R
    rw [lemma5_i_components]
    intro W'' hW''
    obtain ⟨_, e0, he0, he0_ne, he0_sub⟩ := activeComponents_nonempty_mem hW''
    -- Show every edge in P.erase S ∪ R' is contained in some old component of P ∪ R
    have hedge_in_old : ∀ e ∈ P.erase S ∪ R', e.Nonempty →
        ∃ W₀ ∈ activeComponents (P ∪ R), e ⊆ W₀ := by
      intro e he hne
      rcases Finset.mem_union.mp he with heP | heR
      · obtain ⟨x, hx⟩ := hne
        have heOld : e ∈ P ∪ R := Finset.mem_union_left R (Finset.mem_of_mem_erase heP)
        exact ⟨componentOf (P ∪ R) x, mem_activeComponents_of_edge heOld hx,
          edge_subset_componentOf heOld hx⟩
      · by_cases hWS : (W \ S).Nonempty
        · simp only [R', hWS, ↓reduceIte, Finset.mem_insert] at heR
          rcases heR with rfl | hDR
          · exact ⟨W, hW, Finset.sdiff_subset⟩
          · obtain ⟨x, hx⟩ := hne
            have heOld : e ∈ P ∪ R := Finset.mem_union_right P hDR
            exact ⟨componentOf (P ∪ R) x, mem_activeComponents_of_edge heOld hx,
              edge_subset_componentOf heOld hx⟩
        · simp only [R', hWS, ↓reduceIte] at heR
          obtain ⟨x, hx⟩ := hne
          have heOld : e ∈ P ∪ R := Finset.mem_union_right P heR
          exact ⟨componentOf (P ∪ R) x, mem_activeComponents_of_edge heOld hx,
            edge_subset_componentOf heOld hx⟩
    obtain ⟨W₀, hW₀, he0_W₀⟩ := hedge_in_old e0 he0 he0_ne
    -- In fact W'' ⊆ W₀
    have hW''_sub : W'' ⊆ W₀ := by
      classical
      rcases Finset.mem_image.mp hW'' with ⟨x₀, hx₀, hW''_eq⟩
      obtain ⟨y0, hy0⟩ := he0_ne
      have hy0_W'' : y0 ∈ W'' := he0_sub hy0
      rw [← hW''_eq] at hy0_W'' ⊢
      rw [← componentOf_eq_of_mem hy0_W'']
      intro z hz
      have hyz : HyperReach (P.erase S ∪ R') y0 z := mem_componentOf_iff.mp hz
      have hy0_W₀ : y0 ∈ W₀ := he0_W₀ hy0
      clear hz
      induction hyz with
      | refl => exact hy0_W₀
      | @tail a b _ hab iha =>
        rcases hab with ⟨e, he, hae, hbe⟩
        obtain ⟨W₁, hW₁, heW₁⟩ := hedge_in_old e he ⟨a, hae⟩
        have hW₁_eq : W₁ = W₀ := by
          by_contra hne
          exact Finset.disjoint_left.mp (activeComponents_pairwise_disjoint hW₁ hW₀ hne)
            (heW₁ hae) iha
        exact hW₁_eq ▸ heW₁ hbe
    -- Therefore restrictEdges (P.erase S) W'' ⊆ restrictEdges (P.erase S) W₀ and same for R'
    have hsubP : restrictEdges (P.erase S) W'' ⊆ restrictEdges (P.erase S) W₀ :=
      fun T hT => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨h1, h2, Finset.Subset.trans h3 hW''_sub⟩
    have hsubR : restrictEdges R' W'' ⊆ restrictEdges R' W₀ :=
      fun D hD => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hD
        exact Finset.mem_filter.mpr ⟨h1, h2, Finset.Subset.trans h3 hW''_sub⟩
    by_cases hW₀W : W₀ = W
    · subst hW₀W
      exact hphi_W.mono hsubP hsubR
    · -- On W₀ ≠ W, every edge of P.erase S in W₀ is in P and every edge of R' in W₀ is in R
      have hdj := activeComponents_pairwise_disjoint hW hW₀ (Ne.symm hW₀W)
      have hP0 : restrictEdges (P.erase S) W₀ ⊆ restrictEdges P W₀ :=
        fun T hT => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hT
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, h2, h3⟩
      have hR0 : restrictEdges R' W₀ ⊆ restrictEdges R W₀ :=
        fun D hD => by
          obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hD
          by_cases hWS : (W \ S).Nonempty
          · simp only [R', hWS, ↓reduceIte, Finset.mem_insert] at h1
            rcases h1 with rfl | hDR
            · exfalso
              obtain ⟨x, hx⟩ := h2
              exact Finset.disjoint_left.mp hdj (Finset.sdiff_subset hx) (h3 hx)
            · exact Finset.mem_filter.mpr ⟨hDR, h2, h3⟩
          · simp only [R', hWS, ↓reduceIte] at h1
            exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
      exact (hother W₀ hW₀ hW₀W).mono (Finset.Subset.trans hsubP hP0)
        (Finset.Subset.trans hsubR hR0)

/-! ### 3. Corollary 6 (Successful Red-Black Reduction) -/

/-- **Corollary 6 (Successful Red-Black Reduction, Bonizzoni et al. / Section 4)**:
A successful red-black reduction exists from `(P, R)` if and only if `Phi P R` holds. -/
theorem corollary6_red_black_reduction {n : ℕ} (P R : Finset (Finset (Fin n))) :
    HasRedBlackReduction P R ↔ Phi P R := by
  constructor
  · intro hred
    induction hred with
    | empty P R hP hR =>
      rw [phi_erase_empty_iff]
      have hPe : P.erase ∅ = ∅ := by
        ext S; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false]
        rintro ⟨hne, hSP⟩; exact hne (hP S hSP)
      have hRe : R.erase ∅ = ∅ := by
        ext D; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false]
        rintro ⟨hne, hDR⟩; exact hne (hR D hDR)
      rw [hPe, hRe]
      exact ⟨fun _ => ∅, fun _ h => by simp at h, by simp [laminar_empty]⟩
    | deleteUniversalRed P R W hWR _ hW _ ih =>
      exact (lemma5_ii_red hWR hW).mpr ih
    | realizeBlack P R S W hSP hSne hW hSW _ ih =>
      obtain ⟨hother, ⟨B, hcomp, _⟩⟩ := (lemma5_iv_global hW hSP hSne hSW).mp ih
      rw [lemma5_i_components]
      intro W' hW'
      by_cases heq : W' = W
      · subst heq; exact ⟨B, hcomp⟩
      · exact hother W' hW' heq
  · intro hphi
    -- Strong induction on potential 2 * |P_ne| + |R_ne|
    induction hpot : 2 * (P.filter (·.Nonempty)).card + (R.filter (·.Nonempty)).card
        using Nat.strong_induction_on generalizing P R with
    | h k ih =>
      by_cases hact : (activeComponents (P ∪ R)).Nonempty
      · obtain ⟨W, hW⟩ := hact
        by_cases hWR : W ∈ R
        · have hWne : W.Nonempty := (activeComponents_nonempty_mem hW).1
          have hphi' : Phi P (R.erase W) := (lemma5_ii_red hWR hW).mp hphi
          have hR_card : ((R.erase W).filter (·.Nonempty)).card < (R.filter (·.Nonempty)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset_filter _ (Finset.erase_subset W R), ?_⟩
            intro heq
            have hWin : W ∈ R.filter (·.Nonempty) := Finset.mem_filter.mpr ⟨hWR, hWne⟩
            rw [← heq] at hWin
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp hWin).1).1 rfl
          have hlt : 2 * (P.filter (·.Nonempty)).card +
              ((R.erase W).filter (·.Nonempty)).card < k := by omega
          exact HasRedBlackReduction.deleteUniversalRed P R W hWR hWne hW
            (ih _ hlt P (R.erase W) hphi' rfl)
        · have hnoRed : W ∉ restrictEdges R W := fun h => hWR (Finset.mem_filter.mp h).1
          have hloc : Phi (restrictEdges P W) (restrictEdges R W) :=
            (lemma5_i_components P R).mp hphi W hW
          obtain ⟨B, hcomp, hBin⟩ := phi_local_witness_inside
            (fun S hS => (Finset.mem_filter.mp hS).2.2)
            (fun D hD => (Finset.mem_filter.mp hD).2.2) hloc
          obtain ⟨S, hS_PW, hSW_eq, _⟩ := lemma5_iii_full_gain hW hnoRed hcomp hBin
          obtain ⟨hSP, hSne, hSsub⟩ := Finset.mem_filter.mp hS_PW
          let R' := if (W \ S).Nonempty then insert (W \ S) R else R
          have hphi' : Phi (P.erase S) R' :=
            (lemma5_iv_global hW hSP hSne hSsub).mpr
              ⟨fun W' hW' _ => (lemma5_i_components P R).mp hphi W' hW', ⟨B, hcomp, hSW_eq⟩⟩
          have hP_card : ((P.erase S).filter (·.Nonempty)).card + 1 =
              (P.filter (·.Nonempty)).card := by
            have hSin : S ∈ P.filter (·.Nonempty) := Finset.mem_filter.mpr ⟨hSP, hSne⟩
            have heq : (P.erase S).filter (·.Nonempty) = (P.filter (·.Nonempty)).erase S := by
              ext T; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq]
            exact Finset.card_erase_add_one hSin
          have hR_card : (R'.filter (·.Nonempty)).card ≤ (R.filter (·.Nonempty)).card + 1 := by
            by_cases hne : (W \ S).Nonempty
            · simp only [R', hne, ↓reduceIte]
              have hsub : (insert (W \ S) R).filter (·.Nonempty) ⊆
                  insert (W \ S) (R.filter (·.Nonempty)) := by
                intro D hD
                obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hD
                rcases Finset.mem_insert.mp h1 with rfl | hDR
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hDR, h2⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
            · simp only [R', hne, ↓reduceIte]
              omega
          have hlt : 2 * ((P.erase S).filter (·.Nonempty)).card +
              (R'.filter (·.Nonempty)).card < k := by omega
          exact HasRedBlackReduction.realizeBlack P R S W hSP hSne hW hSsub
            (ih _ hlt (P.erase S) R' hphi' rfl)
      · have hP0 : ∀ S ∈ P, S = ∅ := by
          intro S hSP
          by_contra hne
          have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨x, hx⟩ := hSne
          exact hact ⟨componentOf (P ∪ R) x,
            mem_activeComponents_of_edge (Finset.mem_union_left R hSP) hx⟩
        have hR0 : ∀ D ∈ R, D = ∅ := by
          intro D hDR
          by_contra hne
          have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨x, hx⟩ := hDne
          exact hact ⟨componentOf (P ∪ R) x,
            mem_activeComponents_of_edge (Finset.mem_union_right P hDR) hx⟩
        exact HasRedBlackReduction.empty P R hP0 hR0

/-! ### 4. Lemma 7 (Completeness of Ordinary Lists with Full Retries, Section 6.3) -/

/-- Maximal pending black supports in a component `W`. -/
def maximalSupports {n : ℕ} (P_W : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  P_W.filter (fun S => ∀ T ∈ P_W, S ⊆ T → S = T)

/-- Ordinary-skeleton signature of row `x`: the set of maximal black supports containing `x`. -/
def ordinarySignature {n : ℕ} (P_W : Finset (Finset (Fin n))) (x : Fin n) :
    Finset (Finset (Fin n)) :=
  (maximalSupports P_W).filter (fun S => x ∈ S)

/-- **Lemma 7 (Section 6.3 — Ordinary-Source Full-Gain Existence)**:
In a feasible cleaned connected component `W` (`W ∉ P_W`, `W ∉ R_W`, `P_W.Nonempty`),
there exists a local solution `B` and an inclusion-minimal nonempty observed ordinary
signature `q = ordinarySignature P_W x₀` such that EVERY character `S ∈ q` has gain `W`
(`S ∪ B S = W`). Consequently, realizing the characters of `q` in any order preserves
feasibility of the full component and isolates `x₀` in the ordinary skeleton. -/
theorem lemma7_ordinary_source {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hW : W ∈ activeComponents (P ∪ R))
    (hnoBlack : W ∉ restrictEdges P W)
    (hnoRed : W ∉ restrictEdges R W)
    (hphi : Phi (restrictEdges P W) (restrictEdges R W)) :
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
      (∀ S ∈ restrictEdges P W, B S ⊆ W) ∧
      ∃ x₀ ∈ W,
        let q := ordinarySignature (restrictEdges P W) x₀
        q.Nonempty ∧
        (∀ y ∈ W, (ordinarySignature (restrictEdges P W) y).Nonempty →
          ordinarySignature (restrictEdges P W) y ⊆ q →
          ordinarySignature (restrictEdges P W) y = q) ∧
        (∀ S ∈ q, S ∪ B S = W) := by
  let P_W := restrictEdges P W
  let R_W := restrictEdges R W
  obtain ⟨B, hcomp, hBin⟩ := phi_local_witness_inside
    (fun S hS => (Finset.mem_filter.mp hS).2.2)
    (fun D hD => (Finset.mem_filter.mp hD).2.2) hphi
  obtain ⟨S₀, hS₀, hS₀_gain, hS₀_loss⟩ := lemma5_iii_full_gain hW hnoRed hcomp hBin
  -- Ascend from S₀ to a maximal support S ∈ maximalSupports P_W (which also has gain W)
  let supers := P_W.filter (fun T => S₀ ⊆ T)
  have hsup_ne : supers.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨hS₀, Finset.Subset.rfl⟩⟩
  obtain ⟨S, hS_sup, hS_max⟩ := Finset.exists_max_image supers Finset.card hsup_ne
  obtain ⟨hS_PW, hS₀S⟩ := Finset.mem_filter.mp hS_sup
  have hS_isMax : S ∈ maximalSupports P_W := by
    refine Finset.mem_filter.mpr ⟨hS_PW, ?_⟩
    intro T hT hST
    have hT_sup : T ∈ supers := Finset.mem_filter.mpr ⟨hT, Finset.Subset.trans hS₀S hST⟩
    exact Finset.eq_of_subset_of_card_le hST (hS_max T hT_sup)
  have hS_gain : S ∪ B S = W := by
    by_cases heq : S = S₀
    · rw [heq]; exact hS₀_gain
    · have hS₀_ssub : S₀ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS₀S, Ne.symm heq⟩
      -- S ∪ B S meets D₀ = W \ S₀ and contains S₀, so laminarity forces W \ S₀ ⊆ S ∪ B S
      have hD₀_in : B S₀ ∈ R_W ∪ P_W.image (fun T => T ∪ B T) ∪ P_W.image B :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S₀, hS₀, rfl⟩)
      have hAS_in : S ∪ B S ∈ R_W ∪ P_W.image (fun T => T ∪ B T) ∪ P_W.image B :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS_PW, rfl⟩))
      have hnc := (not_crosses_iff (S ∪ B S) (B S₀)).mp (hcomp.2 _ hAS_in _ hD₀_in)
      have hAS_sub : S ∪ B S ⊆ W :=
        Finset.union_subset (Finset.mem_filter.mp hS_PW).2.2 (hBin S hS_PW)
      obtain ⟨w, hwS, hnwS₀⟩ := Finset.exists_of_ssubset hS₀_ssub
      have hwD₀ : w ∈ B S₀ := by
        rw [hS₀_loss]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hS_PW).2.2 hwS, hnwS₀⟩
      obtain ⟨z, hzS₀⟩ := (Finset.mem_filter.mp hS₀).2.1
      rcases hnc with h1 | h2 | hdj
      · exfalso
        exact Finset.disjoint_left.mp (hcomp.1 S₀ hS₀) (h1 (Finset.mem_union_left _ (hS₀S hzS₀))) hzS₀
      · apply Finset.Subset.antisymm hAS_sub
        intro x hxW
        by_cases hxS₀ : x ∈ S₀
        · exact Finset.mem_union_left _ (hS₀S hxS₀)
        · exact h2 (hS₀_loss.symm ▸ Finset.mem_sdiff.mpr ⟨hxW, hxS₀⟩)
      · exact absurd hwD₀ (Finset.disjoint_left.mp hdj (Finset.mem_union_left _ hwS))
  -- Put D = W \ S = B S (nonempty since W ∉ P_W)
  have hD_eq : B S = W \ S := by
    rw [← hS_gain]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro hx; exact ⟨Or.inr hx, Finset.disjoint_left.mp (hcomp.1 S hS_PW) hx⟩
    · rintro ⟨hxS | hxB, hnx⟩; exact absurd hxS hnx; exact hxB
  have hD_ne : (W \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hWS
    have hSW_eq : S = W := Finset.Subset.antisymm (Finset.mem_filter.mp hS_PW).2.2 hWS
    rw [hSW_eq] at hS_PW
    exact hnoBlack hS_PW
  -- Consider proper gains of maximal supports containing D = W \ S, together with D itself
  let propGains := (maximalSupports P_W).image (fun T => T ∪ B T) |>.filter (fun A => A ⊂ W)
  let chain := insert (W \ S) (propGains.filter (fun A => W \ S ⊆ A))
  have hchain_ne : chain.Nonempty := ⟨W \ S, Finset.mem_insert_self _ _⟩
  obtain ⟨K, hK_mem, hK_max⟩ := Finset.exists_max_image chain Finset.card hchain_ne
  have hK_ssub : K ⊂ W := by
    rcases Finset.mem_insert.mp hK_mem with rfl | hK_p
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      obtain ⟨z, hzS⟩ := (Finset.mem_filter.mp hS_PW).2.1
      have hzW : z ∈ W := (Finset.mem_filter.mp hS_PW).2.2 hzS
      rw [← heq] at hzW
      exact (Finset.mem_sdiff.mp hzW).2 hzS
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hK_p).1).2
  have hK_D : W \ S ⊆ K := by
    rcases Finset.mem_insert.mp hK_mem with rfl | hK_p
    · exact Finset.Subset.rfl
    · exact (Finset.mem_filter.mp hK_p).2
  -- K contains every proper gain A ∈ propGains
  have hK_contains_all : ∀ A ∈ propGains, A ⊆ K := by
    intro A hA
    obtain ⟨hA_im, hA_ssub⟩ := Finset.mem_filter.mp hA
    rcases Finset.mem_image.mp hA_im with ⟨T, hT_max, rfl⟩
    have hT_PW : T ∈ P_W := (Finset.mem_filter.mp hT_max).1
    have hT_ne_S : T ≠ S := by
      intro hTS; subst hTS; exact hA_ssub.2 (by rw [hS_gain])
    -- Since T is maximal and T ≠ S, T is not a subset of S, so T meets D = W \ S
    have hT_meets_D : (T ∩ (W \ S)).Nonempty := by
      by_contra hnot
      have hTS : T ⊆ S := by
        intro x hxT
        by_contra hnxS
        have hxD : x ∈ W \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hT_PW).2.2 hxT, hnxS⟩
        exact hnot ⟨x, Finset.mem_inter.mpr ⟨hxT, hxD⟩⟩
      exact hT_ne_S ((Finset.mem_filter.mp hT_max).2 S hS_PW hTS)
    have hAT_in : T ∪ B T ∈ R_W ∪ P_W.image (fun U => U ∪ B U) ∪ P_W.image B :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨T, hT_PW, rfl⟩))
    have hD_in : W \ S ∈ R_W ∪ P_W.image (fun U => U ∪ B U) ∪ P_W.image B :=
      hD_eq ▸ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS_PW, rfl⟩)
    have hnc := (not_crosses_iff (T ∪ B T) (W \ S)).mp (hcomp.2 _ hAT_in _ hD_in)
    rcases hnc with hAT_D | hD_AT | hdj
    · exact Finset.Subset.trans hAT_D hK_D
    · -- Both K and T ∪ B T are in chain and contain nonempty W \ S, so comparable; max card gives ⊆ K
      have hAT_chain : T ∪ B T ∈ chain :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hA, hD_AT⟩)
      have hK_in : K ∈ R_W ∪ P_W.image (fun U => U ∪ B U) ∪ P_W.image B := by
        rcases Finset.mem_insert.mp hK_mem with rfl | hK_p
        · exact hD_in
        · obtain ⟨hK_im, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hK_p).1
          rcases Finset.mem_image.mp hK_im with ⟨U, hU_max, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨U, (Finset.mem_filter.mp hU_max).1, rfl⟩))
      have hcomp_AK := laminar_containers_comparable hcomp.2 hD_ne hAT_in hK_in hD_AT hK_D
      rcases hcomp_AK with hsub | hsup
      · exact hsub
      · exact (Finset.eq_of_subset_of_card_le hsup (hK_max _ hAT_chain)).symm.subset
    · exfalso
      obtain ⟨x, hx⟩ := hT_meets_D
      rw [Finset.mem_inter] at hx
      exact Finset.disjoint_left.mp hdj (Finset.mem_union_left _ hx.1) hx.2
  -- Pick a row x₁ ∈ W \ K; it lies in S, so its signature is nonempty and every T ∈ sig x₁ has gain W
  obtain ⟨x₁, hx₁W, hnx₁K⟩ := Finset.exists_of_ssubset hK_ssub
  have hx₁S : x₁ ∈ S := by
    by_contra hnx₁S
    exact hnx₁K (hK_D (Finset.mem_sdiff.mpr ⟨hx₁W, hnx₁S⟩))
  have hsig1_ne : (ordinarySignature P_W x₁).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨hS_isMax, hx₁S⟩⟩
  have hsig1_full : ∀ T ∈ ordinarySignature P_W x₁, T ∪ B T = W := by
    intro T hT
    obtain ⟨hT_max, hx₁T⟩ := Finset.mem_filter.mp hT
    have hT_PW : T ∈ P_W := (Finset.mem_filter.mp hT_max).1
    have hAT_sub : T ∪ B T ⊆ W :=
      Finset.union_subset (Finset.mem_filter.mp hT_PW).2.2 (hBin T hT_PW)
    by_contra hneW
    have hAT_prop : T ∪ B T ∈ propGains :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T, hT_max, rfl⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨hAT_sub, hneW⟩⟩
    exact hnx₁K (hK_contains_all _ hAT_prop (Finset.mem_union_left _ hx₁T))
  -- Choose y ∈ W with minimum-cardinality nonempty signature contained in ordinarySignature P_W x₁
  let cands := W.filter (fun y =>
    (ordinarySignature P_W y).Nonempty ∧ ordinarySignature P_W y ⊆ ordinarySignature P_W x₁)
  have hcands_ne : cands.Nonempty :=
    ⟨x₁, Finset.mem_filter.mpr ⟨hx₁W, hsig1_ne, Finset.Subset.rfl⟩⟩
  obtain ⟨x₀, hx₀_c, hx₀_min⟩ :=
    Finset.exists_min_image cands (fun y => (ordinarySignature P_W y).card) hcands_ne
  obtain ⟨hx₀W, hx₀_ne, hx₀_sub⟩ := Finset.mem_filter.mp hx₀_c
  refine ⟨B, hcomp, hBin, x₀, hx₀W, hx₀_ne, ?_, fun T hT => hsig1_full T (hx₀_sub hT)⟩
  intro y hyW hy_ne hy_sub
  have hy_c : y ∈ cands := Finset.mem_filter.mpr ⟨hyW, hy_ne, Finset.Subset.trans hy_sub hx₀_sub⟩
  exact Finset.eq_of_subset_of_card_le hy_sub (hx₀_min y hy_c)

end PersistentPhylogeny
