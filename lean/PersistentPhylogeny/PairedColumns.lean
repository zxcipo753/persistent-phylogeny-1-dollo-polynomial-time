module

public import PersistentPhylogeny.Laminar

@[expose] public section

/-!
# Paired Columns and Constructive Tree Builder (Lemma 2)

Proves the complete equivalence (Lemma 2 and its initially active generalization in Section 2):
- **Forward (`hasPersistentTree_implies_phi`)**: Any general rooted 1-Dollo persistent phylogeny
  on an arbitrary finite vertex set `V` yields a laminar completion `Phi (inactiveSupports initActive M)
  (activeZeroSets initActive M)`.
- **Backward (`buildCompactTree`, `buildCompactTree_valid`, `buildCompactTree_numEdges_le`)**:
  Given any laminar completion `B` of `(inactiveSupports initActive M, activeZeroSets initActive M)`,
  the deterministic constructive builder `buildCompactTree` outputs a valid `CompactTree` realizing
  `M` with at most `2 * m` edges.
- **Combined Equivalence (`lemma2_paired_columns`)**:
  `HasPersistentTree n m initActive M ↔ Phi (inactiveSupports initActive M) (activeZeroSets initActive M)`.
-/

namespace PersistentPhylogeny

/-! ### 1. Ancestry and Clades in a General Persistent Tree -/

section Forward

variable {V : Type} [Fintype V] [DecidableEq V] {n m : ℕ} {initActive : Fin m → Bool}

/-- `IsAnc T u v` holds when `u` lies on the path from `T.root` to `v` (inclusive). -/
inductive IsAnc (T : GeneralPersistentTree V n m initActive) : V → V → Prop
  | refl (v : V) : IsAnc T v v
  | step {u v p : V} : T.parent v = some p → IsAnc T u p → IsAnc T u v

lemma IsAnc.trans {T : GeneralPersistentTree V n m initActive} {u v w : V}
    (h1 : IsAnc T u v) (h2 : IsAnc T v w) : IsAnc T u w := by
  induction h2 with
  | refl => exact h1
  | step hp _ ih => exact IsAnc.step hp ih

lemma IsAnc.depth_le {T : GeneralPersistentTree V n m initActive} {u v : V}
    (h : IsAnc T u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hp _ ih => exact Nat.le_trans ih (Nat.le_of_lt (T.depth_parent _ _ hp))

lemma IsAnc.depth_lt_of_ne {T : GeneralPersistentTree V n m initActive} {u v : V}
    (h : IsAnc T u v) (hne : u ≠ v) : T.depth u < T.depth v := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp hup => exact Nat.lt_of_le_of_lt hup.depth_le (T.depth_parent _ _ hp)

lemma IsAnc.eq_root_of_anc_root {T : GeneralPersistentTree V n m initActive} {u : V}
    (h : IsAnc T u T.root) : u = T.root := by
  cases h with
  | refl => rfl
  | step hp _ => rw [T.parent_root] at hp; contradiction

lemma IsAnc.of_parent {T : GeneralPersistentTree V n m initActive} {u v p : V}
    (h : IsAnc T u v) (hne : u ≠ v) (hp : T.parent v = some p) : IsAnc T u p := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp' hup =>
    rw [hp] at hp'
    cases hp'
    exact hup

lemma IsAnc.total_of_common_desc {T : GeneralPersistentTree V n m initActive} {u v w : V}
    (hu : IsAnc T u w) (hv : IsAnc T v w) : IsAnc T u v ∨ IsAnc T v u := by
  induction hd : T.depth w using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases huw : u = w
    · subst huw; right; exact hv
    · by_cases hvw : v = w
      · subst hvw; left; exact hu
      · have hw_ne : w ≠ T.root := by
          intro hwr; subst hwr
          exact huw (IsAnc.eq_root_of_anc_root hu)
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_ne_root w hw_ne)
        have hup := IsAnc.of_parent hu huw hp
        have hvp := IsAnc.of_parent hv hvw hp
        have hdp : T.depth p < d := hd ▸ T.depth_parent w p hp
        exact ih (T.depth p) hdp hup hvp rfl

/-- Descendant row set (clade) of vertex `u` in `T`. -/
noncomputable def clade (T : GeneralPersistentTree V n m initActive) (u : V) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun r => IsAnc T u (T.rowVertex r))

lemma mem_clade {T : GeneralPersistentTree V n m initActive} {u : V} {r : Fin n} :
    r ∈ clade T u ↔ IsAnc T u (T.rowVertex r) := by
  classical
  simp [clade]

lemma clade_subset_of_isAnc {T : GeneralPersistentTree V n m initActive} {u v : V}
    (h : IsAnc T u v) : clade T v ⊆ clade T u := by
  intro r hr
  rw [mem_clade] at hr ⊢
  exact h.trans hr

lemma clade_not_crosses (T : GeneralPersistentTree V n m initActive) (u v : V) :
    ¬ Crosses (clade T u) (clade T v) := by
  rw [not_crosses_iff]
  by_cases hne : (clade T u ∩ clade T v).Nonempty
  · obtain ⟨r, hr⟩ := hne
    rw [Finset.mem_inter, mem_clade, mem_clade] at hr
    rcases IsAnc.total_of_common_desc hr.1 hr.2 with huv | hvu
    · right; left; exact clade_subset_of_isAnc huv
    · left; exact clade_subset_of_isAnc hvu
  · right; right
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- `HasEventAt T ev u` holds when `u` is a non-root vertex whose incoming edge carries `ev`. -/
def HasEventAt (T : GeneralPersistentTree V n m initActive) (ev : Event m) (u : V) : Prop :=
  ∃ hu : u ≠ T.root, T.edgeEvent u hu = ev

lemma HasEventAt.unique {T : GeneralPersistentTree V n m initActive} {ev : Event m} {u₁ u₂ : V}
    (h1 : HasEventAt T ev u₁) (h2 : HasEventAt T ev u₂) : u₁ = u₂ := by
  rcases h1 with ⟨hu1, he1⟩
  rcases h2 with ⟨hu2, he2⟩
  exact T.unique_event u₁ hu1 u₂ hu2 (he1.trans he2.symm)

lemma HasEventAt.ne_root {T : GeneralPersistentTree V n m initActive} {ev : Event m} {u : V}
    (h : HasEventAt T ev u) : u ≠ T.root := h.1

/-- For an initially active character `i`, vertex `v` has state `false` iff a loss edge for `i`
is an ancestor of `v`. -/
lemma state_false_iff_of_active (T : GeneralPersistentTree V n m initActive)
    {i : Fin m} (hact : initActive i = true) (v : V) :
    T.state v i = false ↔ ∃ l, HasEventAt T ⟨i, false⟩ l ∧ IsAnc T l v := by
  induction hd : T.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = T.root
    · subst hv
      rw [T.state_root i, hact]
      constructor
      · intro h; contradiction
      · rintro ⟨l, hl, hanc⟩
        exact absurd (IsAnc.eq_root_of_anc_root hanc) hl.ne_root
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_ne_root v hv)
      have hdp : T.depth p < d := hd ▸ T.depth_parent v p hp
      have htr := T.edge_transition v hv p hp
      by_cases hch : (T.edgeEvent v hv).char = i
      · have hsign : (T.edgeEvent v hv).isGain = false :=
          T.no_gain_if_active v hv (hch ▸ hact)
        have htr2 := htr.2
        simp only [hsign, Bool.false_eq_true, ↓reduceIte, hch] at htr2
        have hloss : HasEventAt T ⟨i, false⟩ v := by
          refine ⟨hv, ?_⟩
          cases he : T.edgeEvent v hv with
          | mk c g =>
            simp only [he] at hch hsign
            simp [hch, hsign]
        constructor
        · intro _; exact ⟨v, hloss, IsAnc.refl v⟩
        · intro _; exact htr2.2
      · have hst : T.state v i = T.state p i := htr.1 i (Ne.symm hch)
        rw [hst, ih (T.depth p) hdp p rfl]
        constructor
        · rintro ⟨l, hl, hanc⟩
          exact ⟨l, hl, IsAnc.step hp hanc⟩
        · rintro ⟨l, hl, hanc⟩
          have hne : l ≠ v := by
            intro hlv; subst hlv
            rcases hl with ⟨hlne, hle⟩
            have : (T.edgeEvent l hv).char = i := by
              rw [hle]
            exact hch this
          exact ⟨l, hl, IsAnc.of_parent hanc hne hp⟩

/-- For an initially inactive character `i`, if `T.state v i = true` then some gain edge for `i`
is an ancestor of `v`. -/
lemma exists_gain_anc_of_state_true (T : GeneralPersistentTree V n m initActive)
    {i : Fin m} (hinact : initActive i = false) (v : V) (htrue : T.state v i = true) :
    ∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g v := by
  induction hd : T.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = T.root
    · subst hv; rw [T.state_root i, hinact] at htrue; contradiction
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_ne_root v hv)
      have hdp : T.depth p < d := hd ▸ T.depth_parent v p hp
      have htr := T.edge_transition v hv p hp
      by_cases hch : (T.edgeEvent v hv).char = i
      · cases hg : (T.edgeEvent v hv).isGain with
        | false =>
          have htr2 := htr.2
          simp only [hg, Bool.false_eq_true, ↓reduceIte, hch] at htr2
          rw [htr2.2] at htrue; contradiction
        | true =>
          refine ⟨v, ⟨hv, ?_⟩, IsAnc.refl v⟩
          cases he : T.edgeEvent v hv with
          | mk c g =>
            simp only [he] at hch hg
            simp [hch, hg]
      · have hst : T.state p i = true := by
          rw [← htr.1 i (Ne.symm hch)]; exact htrue
        obtain ⟨g, hg, hanc⟩ := ih (T.depth p) hdp p hst rfl
        exact ⟨g, hg, IsAnc.step hp hanc⟩

/-- For an initially inactive character `i`, every loss edge lies strictly below a gain edge. -/
lemma gain_anc_of_loss (T : GeneralPersistentTree V n m initActive)
    {i : Fin m} (hinact : initActive i = false) {l : V} (hl : HasEventAt T ⟨i, false⟩ l) :
    ∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g l ∧ g ≠ l := by
  rcases hl with ⟨hlne, hle⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_ne_root l hlne)
  have htr2 := (T.edge_transition l hlne p hp).2
  rw [hle] at htr2
  simp only [Bool.false_eq_true, ↓reduceIte] at htr2
  obtain ⟨g, hg, hanc⟩ := exists_gain_anc_of_state_true T hinact p htr2.1
  have hne : g ≠ l := by
    intro hgl; subst hgl
    have h1 := hanc.depth_le
    have h2 := T.depth_parent g p hp
    omega
  exact ⟨g, hg, IsAnc.step hp hanc, hne⟩

/-- For an initially inactive character `i`, `T.state v i = true` iff a gain edge is an ancestor
of `v` and no loss edge is an ancestor of `v`. -/
lemma state_true_iff_of_inactive (T : GeneralPersistentTree V n m initActive)
    {i : Fin m} (hinact : initActive i = false) (v : V) :
    T.state v i = true ↔
      (∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g v) ∧
      ¬ (∃ l, HasEventAt T ⟨i, false⟩ l ∧ IsAnc T l v) := by
  induction hd : T.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v = T.root
    · subst hv
      rw [T.state_root i, hinact]
      constructor
      · intro h; contradiction
      · rintro ⟨⟨g, hg, hanc⟩, _⟩
        exact absurd (IsAnc.eq_root_of_anc_root hanc) hg.ne_root
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_ne_root v hv)
      have hdp : T.depth p < d := hd ▸ T.depth_parent v p hp
      have htr := T.edge_transition v hv p hp
      by_cases hch : (T.edgeEvent v hv).char = i
      · cases hg : (T.edgeEvent v hv).isGain with
        | false =>
          have htr2 := htr.2
          simp only [hg, Bool.false_eq_true, ↓reduceIte, hch] at htr2
          have hloss : HasEventAt T ⟨i, false⟩ v := by
            refine ⟨hv, ?_⟩
            cases he : T.edgeEvent v hv with
            | mk c g =>
              simp only [he] at hch hg
              simp [hch, hg]
          rw [htr2.2]
          constructor
          · intro h; contradiction
          · rintro ⟨_, hnol⟩
            exact absurd ⟨v, hloss, IsAnc.refl v⟩ hnol
        | true =>
          have htr2 := htr.2
          simp only [hg, ↓reduceIte, hch] at htr2
          have hgain : HasEventAt T ⟨i, true⟩ v := by
            refine ⟨hv, ?_⟩
            cases he : T.edgeEvent v hv with
            | mk c g =>
              simp only [he] at hch hg
              simp [hch, hg]
          rw [htr2.2]
          constructor
          · intro _
            refine ⟨⟨v, hgain, IsAnc.refl v⟩, ?_⟩
            rintro ⟨l, hl, hanc⟩
            have hlv : l ≠ v := by
              intro heq; subst heq
              rcases hl with ⟨hlne, hle⟩
              have : (⟨i, false⟩ : Event m) = ⟨i, true⟩ := hle.symm.trans hgain.2
              cases this
            have hlp : IsAnc T l p := IsAnc.of_parent hanc hlv hp
            obtain ⟨g', hg', hg'l, _⟩ := gain_anc_of_loss T hinact hl
            have hg'v : g' = v := hg'.unique hgain
            subst hg'v
            have h1 := (hg'l.trans hlp).depth_le
            have h2 := T.depth_parent g' p hp
            omega
          · intro _; rfl
      · have hst : T.state v i = T.state p i := htr.1 i (Ne.symm hch)
        rw [hst, ih (T.depth p) hdp p rfl]
        have hgain_iff :
            (∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g p) ↔
            (∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g v) := by
          constructor
          · rintro ⟨g, hg, hanc⟩; exact ⟨g, hg, IsAnc.step hp hanc⟩
          · rintro ⟨g, hg, hanc⟩
            have hne : g ≠ v := by
              intro hgv; subst hgv
              rcases hg with ⟨_, hge⟩
              have : (T.edgeEvent g hv).char = i := by rw [hge]
              exact hch this
            exact ⟨g, hg, IsAnc.of_parent hanc hne hp⟩
        have hloss_iff :
            (∃ l, HasEventAt T ⟨i, false⟩ l ∧ IsAnc T l p) ↔
            (∃ l, HasEventAt T ⟨i, false⟩ l ∧ IsAnc T l v) := by
          constructor
          · rintro ⟨l, hl, hanc⟩; exact ⟨l, hl, IsAnc.step hp hanc⟩
          · rintro ⟨l, hl, hanc⟩
            have hne : l ≠ v := by
              intro hlv; subst hlv
              rcases hl with ⟨_, hle⟩
              have : (T.edgeEvent l hv).char = i := by rw [hle]
              exact hch this
            exact ⟨l, hl, IsAnc.of_parent hanc hne hp⟩
        rw [hgain_iff, hloss_iff]

/-- **Lemma 2 (Forward Direction)**: Any general rooted 1-Dollo persistent phylogeny realizing
`(M, initActive)` induces a laminar completion witnessing
`Phi (inactiveSupports initActive M) (activeZeroSets initActive M)`. -/
theorem hasPersistentTree_implies_phi {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} (hT : HasPersistentTree n m initActive M) :
    Phi (inactiveSupports initActive M) (activeZeroSets initActive M) := by
  classical
  rcases hT with ⟨V, _, _, T, hreal⟩
  -- For each character i, define its gain clade and loss clade (or ∅ if absent)
  let gainSet : Fin m → Finset (Fin n) := fun i =>
    if h : ∃ g, HasEventAt T ⟨i, true⟩ g then clade T (Classical.choose h) else ∅
  let lossSet : Fin m → Finset (Fin n) := fun i =>
    if h : ∃ l, HasEventAt T ⟨i, false⟩ l then clade T (Classical.choose h) else ∅
  -- Every gainSet, lossSet, and active zeroSet is either ∅ or clade T u for some u
  have hgain_clade : ∀ i, gainSet i = ∅ ∨ ∃ u : V, gainSet i = clade T u := by
    intro i
    by_cases h : ∃ g, HasEventAt T ⟨i, true⟩ g
    · right; refine ⟨Classical.choose h, ?_⟩; simp [gainSet, h]
    · left; simp [gainSet, h]
  have hloss_clade : ∀ i, lossSet i = ∅ ∨ ∃ u : V, lossSet i = clade T u := by
    intro i
    by_cases h : ∃ l, HasEventAt T ⟨i, false⟩ l
    · right; refine ⟨Classical.choose h, ?_⟩; simp [lossSet, h]
    · left; simp [lossSet, h]
  -- Active zero sets equal lossSet
  have hactive_eq : ∀ i, initActive i = true → zeroSet M i = lossSet i := by
    intro i hact
    ext r
    simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hreal r i, state_false_iff_of_active T hact]
    by_cases h : ∃ l, HasEventAt T ⟨i, false⟩ l
    · have hspec := Classical.choose_spec h
      have hl_eq : lossSet i = clade T (Classical.choose h) := by simp [lossSet, h]
      rw [hl_eq, mem_clade]
      constructor
      · rintro ⟨l, hl, hanc⟩
        have : l = Classical.choose h := hl.unique hspec
        exact this ▸ hanc
      · intro hanc
        exact ⟨Classical.choose h, hspec, hanc⟩
    · have hl_eq : lossSet i = ∅ := by simp [lossSet, h]
      rw [hl_eq]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨l, hl, _⟩
      exact h ⟨l, hl⟩
  -- Inactive characters satisfy lossSet ⊆ gainSet and support = gainSet \ lossSet
  have hinact_props : ∀ i, initActive i = false →
      Disjoint (lossSet i) (support M i) ∧ support M i ∪ lossSet i = gainSet i := by
    intro i hinact
    have hsub : lossSet i ⊆ gainSet i := by
      by_cases hl : ∃ l, HasEventAt T ⟨i, false⟩ l
      · have hlspec := Classical.choose_spec hl
        obtain ⟨g, hg, hgl, _⟩ := gain_anc_of_loss T hinact hlspec
        have hex_g : ∃ g', HasEventAt T ⟨i, true⟩ g' := ⟨g, hg⟩
        have hgspec := Classical.choose_spec hex_g
        have hgeq : g = Classical.choose hex_g := hg.unique hgspec
        have hleq : lossSet i = clade T (Classical.choose hl) := by simp [lossSet, hl]
        have hgeq' : gainSet i = clade T (Classical.choose hex_g) := by simp [gainSet, hex_g]
        rw [hleq, hgeq', ← hgeq]
        exact clade_subset_of_isAnc hgl
      · have hleq : lossSet i = ∅ := by simp [lossSet, hl]
        rw [hleq]; exact Finset.empty_subset _
    have hdiff : ∀ r : Fin n, r ∈ support M i ↔ r ∈ gainSet i ∧ r ∉ lossSet i := by
      intro r
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hreal r i, state_true_iff_of_inactive T hinact]
      have hg_iff : (∃ g, HasEventAt T ⟨i, true⟩ g ∧ IsAnc T g (T.rowVertex r)) ↔ r ∈ gainSet i := by
        by_cases h : ∃ g, HasEventAt T ⟨i, true⟩ g
        · have hspec := Classical.choose_spec h
          have heq : gainSet i = clade T (Classical.choose h) := by simp [gainSet, h]
          rw [heq, mem_clade]
          exact ⟨fun ⟨g, hg, hanc⟩ => (hg.unique hspec) ▸ hanc,
                 fun hanc => ⟨Classical.choose h, hspec, hanc⟩⟩
        · have heq : gainSet i = ∅ := by simp [gainSet, h]
          rw [heq]; simp only [Finset.notMem_empty, iff_false]
          exact fun ⟨g, hg, _⟩ => h ⟨g, hg⟩
      have hl_iff : (∃ l, HasEventAt T ⟨i, false⟩ l ∧ IsAnc T l (T.rowVertex r)) ↔ r ∈ lossSet i := by
        by_cases h : ∃ l, HasEventAt T ⟨i, false⟩ l
        · have hspec := Classical.choose_spec h
          have heq : lossSet i = clade T (Classical.choose h) := by simp [lossSet, h]
          rw [heq, mem_clade]
          exact ⟨fun ⟨l, hl, hanc⟩ => (hl.unique hspec) ▸ hanc,
                 fun hanc => ⟨Classical.choose h, hspec, hanc⟩⟩
        · have heq : lossSet i = ∅ := by simp [lossSet, h]
          rw [heq]; simp only [Finset.notMem_empty, iff_false]
          exact fun ⟨l, hl, _⟩ => h ⟨l, hl⟩
      rw [hg_iff, hl_iff]
    constructor
    · rw [Finset.disjoint_left]
      intro r hrL hrS
      exact ((hdiff r).mp hrS).2 hrL
    · ext r
      rw [Finset.mem_union, hdiff r]
      constructor
      · rintro (⟨hG, _⟩ | hL)
        · exact hG
        · exact hsub hL
      · intro hG
        by_cases hL : r ∈ lossSet i
        · right; exact hL
        · left; exact ⟨hG, hL⟩
  -- Define B on inactiveSupports by choosing a character i with support M i = S
  let B : Finset (Fin n) → Finset (Fin n) := fun S =>
    if h : ∃ i : Fin m, initActive i = false ∧ support M i = S then
      lossSet (Classical.choose h)
    else ∅
  refine ⟨B, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
    have hin : initActive i = false := (Finset.mem_filter.mp hi).2
    have hex : ∃ j : Fin m, initActive j = false ∧ support M j = support M i := ⟨i, hin, rfl⟩
    have hB : B (support M i) = lossSet (Classical.choose hex) := by simp [B, hex]
    have hsp := Classical.choose_spec hex
    obtain ⟨hsp1, hsp2⟩ := hsp
    generalize Classical.choose hex = j at hB hsp1 hsp2
    rw [hB, ← hsp2]
    exact (hinact_props j hsp1).1
  · -- Every set in Q ∪ F.image (S ∪ B S) ∪ F.image B is either ∅ or clade T u
    have hall : ∀ X ∈ activeZeroSets initActive M ∪
        (inactiveSupports initActive M).image (fun S => S ∪ B S) ∪
        (inactiveSupports initActive M).image B,
        X = ∅ ∨ ∃ u : V, X = clade T u := by
      intro X hX
      rcases Finset.mem_union.mp hX with hX12 | hX3
      · rcases Finset.mem_union.mp hX12 with hX1 | hX2
        · rcases Finset.mem_image.mp hX1 with ⟨i, hi, rfl⟩
          rw [hactive_eq i (Finset.mem_filter.mp hi).2]
          exact hloss_clade i
        · rcases Finset.mem_image.mp hX2 with ⟨S, hS, rfl⟩
          rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
          have hex : ∃ j : Fin m, initActive j = false ∧ support M j = support M i :=
            ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
          have hB : B (support M i) = lossSet (Classical.choose hex) := by simp [B, hex]
          have hsp := Classical.choose_spec hex
          obtain ⟨hsp1, hsp2⟩ := hsp
          generalize Classical.choose hex = j at hB hsp1 hsp2
          rw [hB, ← hsp2, (hinact_props j hsp1).2]
          exact hgain_clade j
      · rcases Finset.mem_image.mp hX3 with ⟨S, hS, rfl⟩
        rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
        have hex : ∃ j : Fin m, initActive j = false ∧ support M j = support M i :=
          ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
        have hB : B (support M i) = lossSet (Classical.choose hex) := by simp [B, hex]
        rw [hB]
        exact hloss_clade _
    intro X hX Y hY
    rcases hall X hX with rfl | ⟨u, rfl⟩
    · exact not_crosses_empty_left Y
    · rcases hall Y hY with rfl | ⟨v, rfl⟩
      · exact not_crosses_empty_right _
      · exact clade_not_crosses T u v

end Forward

/-! ### 2. Constructive Compact Tree Builder from a Laminar Completion (Lemma 2 Backward) -/

section Backward

/-- Raw list of `(clade, event)` pairs emitted for character `i` from loss map `B`. -/
def charEventPairs {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) (i : Fin m) :
    List (Finset (Fin n) × Event m) :=
  if initActive i = true then
    let D := zeroSet M i
    if D.Nonempty then [(D, ⟨i, false⟩)] else []
  else
    let S := support M i
    if S.Nonempty then
      let b := B S
      let a := S ∪ b
      if b.Nonempty then [(a, ⟨i, true⟩), (b, ⟨i, false⟩)] else [(a, ⟨i, true⟩)]
    else []

/-- All emitted `(clade, event)` pairs across `i : Fin m`. -/
def rawEventPairs {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    List (Finset (Fin n) × Event m) :=
  (List.finRange m).flatMap (charEventPairs initActive M B)

/-- Decreasing-cardinality sort of `(clade, event)` pairs. -/
def sortedEventPairs {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    List (Finset (Fin n) × Event m) :=
  (rawEventPairs initActive M B).mergeSort (fun p₁ p₂ => decide (p₂.1.card ≤ p₁.1.card))

/-- Find the last index `< limit` in a list of length `k` satisfying predicate `P`,
returning `idx.succ : Fin (k + 1)` if found, or `0` (root) if none exists. -/
def findLastIdx {k : ℕ} (P : Fin k → Bool) : (limit : ℕ) → limit ≤ k → Fin (k + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ k⟩
  | j + 1, hj =>
    if P ⟨j, hj⟩ then ⟨j + 1, Nat.succ_lt_succ hj⟩
    else findLastIdx P j (Nat.le_of_lt hj)

lemma findLastIdx_le {k : ℕ} (P : Fin k → Bool) (limit : ℕ) (hlim : limit ≤ k) :
    (findLastIdx P limit hlim).val ≤ limit := by
  induction limit with
  | zero => simp [findLastIdx]
  | succ j ih =>
    unfold findLastIdx
    split_ifs
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (Nat.le_of_lt hlim)) (Nat.le_succ j)

lemma findLastIdx_eq_zero_iff {k : ℕ} (P : Fin k → Bool) (limit : ℕ) (hlim : limit ≤ k) :
    (findLastIdx P limit hlim).val = 0 ↔ ∀ i : Fin k, i.val < limit → P i = false := by
  induction limit with
  | zero =>
    simp [findLastIdx]
  | succ j ih =>
    unfold findLastIdx
    split_ifs with hP
    · constructor
      · intro h; simp at h
      · intro hall
        have := hall ⟨j, hlim⟩ (Nat.lt_succ_self j)
        rw [hP] at this; contradiction
    · rw [ih (Nat.le_of_lt hlim)]
      constructor
      · intro hall i hi
        by_cases hij : i.val = j
        · have : i = ⟨j, hlim⟩ := Fin.ext hij
          subst this
          exact Bool.eq_false_iff.mpr hP
        · exact hall i (by omega)
      · intro hall i hi
        exact hall i (Nat.lt_succ_of_lt hi)

lemma findLastIdx_eq_succ_iff {k : ℕ} (P : Fin k → Bool) (limit : ℕ) (hlim : limit ≤ k)
    (p : Fin k) :
    findLastIdx P limit hlim = p.succ ↔
      p.val < limit ∧ P p = true ∧ ∀ i : Fin k, p.val < i.val → i.val < limit → P i = false := by
  induction limit with
  | zero =>
    simp [findLastIdx, Fin.ext_iff]
  | succ j ih =>
    unfold findLastIdx
    split_ifs with hP
    · constructor
      · intro heq
        have hpj : p.val = j := by
          have := congrArg Fin.val heq
          simpa [Fin.succ] using this.symm
        have hp_eq : p = ⟨j, hlim⟩ := Fin.ext hpj
        refine ⟨by omega, hp_eq ▸ hP, ?_⟩
        intro i hi1 hi2; omega
      · rintro ⟨h1, _, h3⟩
        have hpj : p.val = j := by
          by_contra hne
          have hlt : p.val < j := by omega
          have := h3 ⟨j, hlim⟩ hlt (Nat.lt_succ_self j)
          rw [hP] at this; contradiction
        exact Fin.ext (by simp [Fin.succ, hpj])
    · rw [ih (Nat.le_of_lt hlim)]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨Nat.lt_succ_of_lt h1, h2, ?_⟩
        intro i hi1 hi2
        by_cases hij : i.val = j
        · have : i = ⟨j, hlim⟩ := Fin.ext hij
          subst this; exact Bool.eq_false_iff.mpr hP
        · exact h3 i hi1 (by omega)
      · rintro ⟨h1, h2, h3⟩
        have hpj : p.val ≠ j := by
          intro heq
          have : p = ⟨j, hlim⟩ := Fin.ext heq
          subst this; exact hP h2
        refine ⟨by omega, h2, ?_⟩
        intro i hi1 hi2
        exact h3 i hi1 (Nat.lt_succ_of_lt hi2)

/-- Constructive tree builder (Lemma 2): builds a `CompactTree` from a laminar loss map `B`. -/
def buildCompactTree {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    CompactTree n m initActive :=
  let L := sortedEventPairs initActive M B
  let k := L.length
  { numEdges := k
    parent := fun e =>
      let E := (L.get e).1
      findLastIdx (fun i => decide (E ⊆ (L.get i).1)) e.val (Nat.le_of_lt e.isLt)
    parent_lt := fun e =>
      findLastIdx_le _ e.val (Nat.le_of_lt e.isLt)
    event := fun e => (L.get e).2
    rowVertex := fun r =>
      findLastIdx (fun i => decide (r ∈ (L.get i).1)) k (Nat.le_refl k) }

/-! #### Properties of `rawEventPairs` and `sortedEventPairs` -/

lemma charEventPairs_length_le {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) (i : Fin m) :
    (charEventPairs initActive M B i).length ≤ 2 := by
  unfold charEventPairs
  dsimp only
  split_ifs <;> simp

lemma mem_charEventPairs_active {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n))
    {c : Fin m} (hact : initActive c = true) (p : Finset (Fin n) × Event m) :
    p ∈ charEventPairs initActive M B c ↔
      (zeroSet M c).Nonempty ∧ p = (zeroSet M c, ⟨c, false⟩) := by
  unfold charEventPairs
  dsimp only
  by_cases hD : (zeroSet M c).Nonempty <;> simp [hact, hD]

lemma mem_charEventPairs_inactive {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n))
    {c : Fin m} (hinact : initActive c = false) (p : Finset (Fin n) × Event m) :
    p ∈ charEventPairs initActive M B c ↔
      (support M c).Nonempty ∧
      (p = (support M c ∪ B (support M c), ⟨c, true⟩) ∨
       ((B (support M c)).Nonempty ∧ p = (B (support M c), ⟨c, false⟩))) := by
  unfold charEventPairs
  dsimp only
  by_cases hS : (support M c).Nonempty
  · by_cases hB : (B (support M c)).Nonempty <;> simp [hinact, hS, hB]
  · simp [hinact, hS]

lemma list_sum_map_le_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hmul : c * (t.length + 1) = c * t.length + c := Nat.mul_succ c t.length
    omega

lemma buildCompactTree_numEdges_le {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    (buildCompactTree initActive M B).numEdges ≤ 2 * m := by
  dsimp [buildCompactTree, sortedEventPairs, rawEventPairs]
  rw [List.length_mergeSort, List.length_flatMap]
  have hle := list_sum_map_le_const (List.finRange m)
    (fun i => (charEventPairs initActive M B i).length) 2
    (fun i _ => charEventPairs_length_le initActive M B i)
  simpa [List.length_finRange] using hle

lemma mem_charEventPairs_char {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n))
    {i : Fin m} {p : Finset (Fin n) × Event m}
    (hp : p ∈ charEventPairs initActive M B i) : p.2.char = i := by
  cases hact : initActive i with
  | true =>
    rcases (mem_charEventPairs_active initActive M B hact p).mp hp with ⟨_, rfl⟩
    rfl
  | false =>
    rcases (mem_charEventPairs_inactive initActive M B hact p).mp hp with ⟨_, rfl | ⟨_, rfl⟩⟩ <;> rfl

lemma charEventPairs_nodup_events {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) (i : Fin m) :
    ((charEventPairs initActive M B i).map Prod.snd).Nodup := by
  unfold charEventPairs
  dsimp only
  split_ifs <;> simp

lemma rawEventPairs_nodup_events {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    ((rawEventPairs initActive M B).map Prod.snd).Nodup := by
  unfold rawEventPairs
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ => charEventPairs_nodup_events initActive M B i, ?_⟩
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  refine hnd.imp_of_mem ?_
  intro i _ j _ hij e he1 he2
  rcases List.mem_map.mp he1 with ⟨p1, hp1, rfl⟩
  rcases List.mem_map.mp he2 with ⟨p2, hp2, hpeq⟩
  have c1 := mem_charEventPairs_char initActive M B hp1
  have c2 := mem_charEventPairs_char initActive M B hp2
  rw [hpeq] at c2
  exact hij (c1.symm.trans c2)

lemma sortedEventPairs_perm {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    (sortedEventPairs initActive M B).Perm (rawEventPairs initActive M B) :=
  List.mergeSort_perm _ _

lemma sortedEventPairs_nodup_events {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    ((sortedEventPairs initActive M B).map Prod.snd).Nodup :=
  ((sortedEventPairs_perm initActive M B).map Prod.snd).nodup_iff.mpr
    (rawEventPairs_nodup_events initActive M B)

lemma sortedEventPairs_pairwise_card {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n)) :
    (sortedEventPairs initActive M B).Pairwise (fun p₁ p₂ => p₂.1.card ≤ p₁.1.card) := by
  have h := List.pairwise_mergeSort
    (le := fun (p₁ p₂ : Finset (Fin n) × Event m) => decide (p₂.1.card ≤ p₁.1.card))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (rawEventPairs initActive M B)
  exact h.imp (by intro a b hab; simpa [decide_eq_true_eq] using hab)

lemma sortedEventPairs_card_antitone {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n))
    {i j : Fin (sortedEventPairs initActive M B).length} (hij : i.val ≤ j.val) :
    ((sortedEventPairs initActive M B).get j).1.card ≤
      ((sortedEventPairs initActive M B).get i).1.card := by
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · have hlt : i.val < j.val := Nat.lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
    have hpw := sortedEventPairs_pairwise_card initActive M B
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw i.val j.val i.isLt j.isLt hlt

lemma mem_sortedEventPairs_iff {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) (B : Finset (Fin n) → Finset (Fin n))
    (p : Finset (Fin n) × Event m) :
    p ∈ sortedEventPairs initActive M B ↔ p ∈ charEventPairs initActive M B p.2.char := by
  rw [(sortedEventPairs_perm initActive M B).mem_iff]
  unfold rawEventPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hp⟩
    have hc := mem_charEventPairs_char initActive M B hp
    rwa [hc]
  · intro hp
    exact ⟨p.2.char, List.mem_finRange _, hp⟩

lemma sortedEventPairs_nonempty_and_laminar {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B) :
    let L := sortedEventPairs initActive M B
    (∀ idx : Fin L.length, (L.get idx).1.Nonempty) ∧
    (∀ i j : Fin L.length, ¬ Crosses (L.get i).1 (L.get j).1) := by
  intro L
  have hmem_fam : ∀ idx : Fin L.length,
      (L.get idx).1.Nonempty ∧
      (L.get idx).1 ∈ activeZeroSets initActive M ∪
        (inactiveSupports initActive M).image (fun S => S ∪ B S) ∪
        (inactiveSupports initActive M).image B := by
    intro idx
    have hp := (mem_sortedEventPairs_iff initActive M B _).mp (List.get_mem L idx)
    set c := (L.get idx).2.char
    cases hact : initActive c with
    | true =>
      rcases (mem_charEventPairs_active initActive M B hact _).mp hp with ⟨hD, heq⟩
      have hE : (L.get idx).1 = zeroSet M c := congrArg Prod.fst heq
      rw [hE]
      refine ⟨hD, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hact⟩, rfl⟩
    | false =>
      rcases (mem_charEventPairs_inactive initActive M B hact _).mp hp with ⟨hS, h1 | ⟨hB, h2⟩⟩
      · have hE : (L.get idx).1 = support M c ∪ B (support M c) := congrArg Prod.fst h1
        have hS_in : support M c ∈ inactiveSupports initActive M :=
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hact⟩, rfl⟩
        rw [hE]
        refine ⟨hS.mono Finset.subset_union_left,
          Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image.mpr ⟨support M c, hS_in, rfl⟩
      · have hE : (L.get idx).1 = B (support M c) := congrArg Prod.fst h2
        have hS_in : support M c ∈ inactiveSupports initActive M :=
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hact⟩, rfl⟩
        rw [hE]
        refine ⟨hB, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_image.mpr ⟨support M c, hS_in, rfl⟩
  exact ⟨fun idx => (hmem_fam idx).1,
         fun i j => hcomp.2 _ (hmem_fam i).2 _ (hmem_fam j).2⟩

/-- In the descending-cardinality sorted list of a laminar family of nonempty sets,
the strict-prefix containers of `E_j` coincide with the prefix containers of its parent `E_p`. -/
lemma sortedEventPairs_parent_chain {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B)
    (j p : Fin (sortedEventPairs initActive M B).length)
    (hpar : (buildCompactTree initActive M B).parent j = p.succ) :
    p.val < j.val ∧
    ∀ i : Fin (sortedEventPairs initActive M B).length,
      (i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
        ((sortedEventPairs initActive M B).get i).1) ↔
      (i.val ≤ p.val ∧ ((sortedEventPairs initActive M B).get p).1 ⊆
        ((sortedEventPairs initActive M B).get i).1) := by
  have hnl := sortedEventPairs_nonempty_and_laminar hcomp
  have hfind := (findLastIdx_eq_succ_iff
    (fun i : Fin (sortedEventPairs initActive M B).length =>
      decide (((sortedEventPairs initActive M B).get j).1 ⊆
        ((sortedEventPairs initActive M B).get i).1))
    j.val (Nat.le_of_lt j.isLt) p).mp hpar
  rcases hfind with ⟨hp_lt, hp_sub_b, hp_last⟩
  have hp_sub : ((sortedEventPairs initActive M B).get j).1 ⊆
      ((sortedEventPairs initActive M B).get p).1 := of_decide_eq_true hp_sub_b
  refine ⟨hp_lt, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨hi_lt, hji⟩
    have hi_le : i.val ≤ p.val := by
      by_contra hgt
      have hlt : p.val < i.val := by omega
      have hfl := hp_last i hlt hi_lt
      rw [decide_eq_true hji] at hfl
      contradiction
    refine ⟨hi_le, ?_⟩
    have hcomp_ip := (not_crosses_iff _ _).mp (hnl.2 p i)
    rcases hcomp_ip with hpi | hip | hdj
    · exact hpi
    · have hcard := sortedEventPairs_card_antitone initActive M B hi_le
      exact (Finset.eq_of_subset_of_card_le hip hcard).symm.subset
    · exfalso
      obtain ⟨x, hx⟩ := hnl.1 j
      exact Finset.disjoint_left.mp hdj (hp_sub hx) (hji hx)
  · rintro ⟨hi_le, hpi⟩
    exact ⟨Nat.lt_of_le_of_lt hi_le hp_lt, Finset.Subset.trans hp_sub hpi⟩

/-- Similarly, for any row `r` placed at `rowVertex r = p.succ`, the sets in `L` containing `r`
are precisely the sets at indices `i ≤ p` containing `(L.get p).1`. -/
lemma sortedEventPairs_row_chain {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B)
    (r : Fin n) (p : Fin (sortedEventPairs initActive M B).length)
    (hrow : (buildCompactTree initActive M B).rowVertex r = p.succ) :
    ∀ i : Fin (sortedEventPairs initActive M B).length,
      r ∈ ((sortedEventPairs initActive M B).get i).1 ↔
      (i.val ≤ p.val ∧ ((sortedEventPairs initActive M B).get p).1 ⊆
        ((sortedEventPairs initActive M B).get i).1) := by
  have hnl := sortedEventPairs_nonempty_and_laminar hcomp
  have hfind := (findLastIdx_eq_succ_iff
    (fun i : Fin (sortedEventPairs initActive M B).length =>
      decide (r ∈ ((sortedEventPairs initActive M B).get i).1))
    (sortedEventPairs initActive M B).length
    (Nat.le_refl _) p).mp hrow
  rcases hfind with ⟨_, hrp_b, hp_last⟩
  have hrp : r ∈ ((sortedEventPairs initActive M B).get p).1 := of_decide_eq_true hrp_b
  intro i
  constructor
  · intro hri
    have hi_le : i.val ≤ p.val := by
      by_contra hgt
      have hlt : p.val < i.val := by omega
      have hfl := hp_last i hlt i.isLt
      rw [decide_eq_true hri] at hfl
      contradiction
    refine ⟨hi_le, ?_⟩
    have hcomp_ip := (not_crosses_iff _ _).mp (hnl.2 p i)
    rcases hcomp_ip with hpi | hip | hdj
    · exact hpi
    · have hcard := sortedEventPairs_card_antitone initActive M B hi_le
      exact (Finset.eq_of_subset_of_card_le hip hcard).symm.subset
    · exact absurd hri (Finset.disjoint_left.mp hdj hrp)
  · rintro ⟨_, hpi⟩
    exact hpi hrp

/-- Predicate saying event `ev` appears at some index `i ≤ j` whose clade contains `E_j`. -/
def eventOnChain {n m : ℕ} (L : List (Finset (Fin n) × Event m))
    (j : Fin L.length) (ev : Event m) : Prop :=
  ∃ i : Fin L.length, i.val ≤ j.val ∧ (L.get j).1 ⊆ (L.get i).1 ∧ (L.get i).2 = ev

/-- Helper: `T.state 0 c = initActive c` for `(0 : Fin (T.numEdges + 1))`. -/
lemma CompactTree.state_zero_fin {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) (c : Fin m) :
    T.state 0 c = initActive c :=
  T.state_zero c

/-- Exact state characterization at every non-root vertex `j.succ` of `buildCompactTree`. -/
lemma buildCompactTree_state_succ_iff {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B)
    (j : Fin (sortedEventPairs initActive M B).length) (c : Fin m) :
    (initActive c = true →
      ((buildCompactTree initActive M B).state j.succ c = false ↔
        eventOnChain (sortedEventPairs initActive M B) j ⟨c, false⟩)) ∧
    (initActive c = false →
      ((buildCompactTree initActive M B).state j.succ c = true ↔
        eventOnChain (sortedEventPairs initActive M B) j ⟨c, true⟩ ∧
        ¬ eventOnChain (sortedEventPairs initActive M B) j ⟨c, false⟩)) := by
  induction hj : j.val using Nat.strong_induction_on generalizing j with
  | h k ih =>
    -- Relate parent's state to eventOnChain on strict prefix
    have hpar_state :
        (initActive c = true →
          ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).parent j) c = false ↔
            ∃ i : Fin (sortedEventPairs initActive M B).length,
              i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
                ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩)) ∧
        (initActive c = false →
          ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).parent j) c = true ↔
            (∃ i : Fin (sortedEventPairs initActive M B).length,
              i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
                ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ⟨c, true⟩) ∧
            ¬ (∃ i : Fin (sortedEventPairs initActive M B).length,
              i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
                ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩))) := by
      cases hp0 : (buildCompactTree initActive M B).parent j using Fin.cases with
      | zero =>
        have hzero := (findLastIdx_eq_zero_iff
          (fun i : Fin (sortedEventPairs initActive M B).length =>
            decide (((sortedEventPairs initActive M B).get j).1 ⊆
              ((sortedEventPairs initActive M B).get i).1))
          j.val (Nat.le_of_lt j.isLt)).mp (by
            have hv := congrArg Fin.val hp0
            simpa [buildCompactTree] using hv)
        have hnone : ∀ i : Fin (sortedEventPairs initActive M B).length,
            i.val < j.val → ¬ (((sortedEventPairs initActive M B).get j).1 ⊆
              ((sortedEventPairs initActive M B).get i).1) := by
          intro i hi hsub
          have := hzero i hi
          rw [decide_eq_true hsub] at this
          contradiction
        constructor
        · intro hact
          rw [CompactTree.state_zero_fin, hact]
          constructor
          · intro h; contradiction
          · rintro ⟨i, hi, hsub, _⟩; exact False.elim (hnone i hi hsub)
        · intro hinact
          rw [CompactTree.state_zero_fin, hinact]
          constructor
          · intro h; contradiction
          · rintro ⟨⟨i, hi, hsub, _⟩, _⟩; exact False.elim (hnone i hi hsub)
      | succ p =>
        have hpc := sortedEventPairs_parent_chain hcomp j p hp0
        have hp_lt : p.val < k := hj ▸ hpc.1
        have hih := ih p.val hp_lt p rfl
        have hiff : ∀ ev : Event m,
            eventOnChain (sortedEventPairs initActive M B) p ev ↔
            ∃ i : Fin (sortedEventPairs initActive M B).length,
              i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
                ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ev := by
          intro ev
          constructor
          · rintro ⟨i, hi, hsub, hev⟩
            obtain ⟨h1, h2⟩ := (hpc.2 i).mpr ⟨hi, hsub⟩
            exact ⟨i, h1, h2, hev⟩
          · rintro ⟨i, hi, hsub, hev⟩
            obtain ⟨h1, h2⟩ := (hpc.2 i).mp ⟨hi, hsub⟩
            exact ⟨i, h1, h2, hev⟩
        constructor
        · intro hact
          exact (hih.1 hact).trans (hiff ⟨c, false⟩)
        · intro hinact
          exact (hih.2 hinact).trans (and_congr (hiff ⟨c, true⟩) (not_congr (hiff ⟨c, false⟩)))
    -- Now analyze the event at edge j
    have hstep := (buildCompactTree initActive M B).state_succ j c
    change (buildCompactTree initActive M B).state j.succ c =
      if c = ((sortedEventPairs initActive M B).get j).2.char then
        ((sortedEventPairs initActive M B).get j).2.isGain
      else (buildCompactTree initActive M B).state ((buildCompactTree initActive M B).parent j) c at hstep
    constructor
    · intro hact
      rw [hstep]
      by_cases hch : c = ((sortedEventPairs initActive M B).get j).2.char
      · have hp := (mem_sortedEventPairs_iff initActive M B _).mp
          (List.get_mem (sortedEventPairs initActive M B) j)
        rw [← hch] at hp
        rcases (mem_charEventPairs_active initActive M B hact _).mp hp with ⟨_, heq⟩
        have hgj : ((sortedEventPairs initActive M B).get j).2 = ⟨c, false⟩ := congrArg Prod.snd heq
        simp only [hch, ↓reduceIte]
        rw [hgj]
        exact ⟨fun _ => ⟨j, Nat.le_refl _, Finset.Subset.rfl, hgj⟩, fun _ => rfl⟩
      · simp only [hch, ↓reduceIte]
        rw [hpar_state.1 hact]
        constructor
        · rintro ⟨i, hi, hsub, hev⟩
          exact ⟨i, Nat.le_of_lt hi, hsub, hev⟩
        · rintro ⟨i, hi, hsub, hev⟩
          have hne : i ≠ j := by
            intro hij; subst hij
            exact hch (congrArg Event.char hev).symm
          exact ⟨i, Nat.lt_of_le_of_ne hi (fun h => hne (Fin.ext h)), hsub, hev⟩
    · intro hinact
      rw [hstep]
      by_cases hch : c = ((sortedEventPairs initActive M B).get j).2.char
      · simp only [hch, ↓reduceIte]
        have hpj := (mem_sortedEventPairs_iff initActive M B _).mp
          (List.get_mem (sortedEventPairs initActive M B) j)
        rw [← hch] at hpj
        rcases (mem_charEventPairs_inactive initActive M B hinact _).mp hpj with
          ⟨hS, hj_gain | ⟨_, hj_loss⟩⟩
        · have hgain : ((sortedEventPairs initActive M B).get j).2 = ⟨c, true⟩ :=
            congrArg Prod.snd hj_gain
          have hEj : ((sortedEventPairs initActive M B).get j).1 = support M c ∪ B (support M c) :=
            congrArg Prod.fst hj_gain
          rw [hgain]
          constructor
          · intro _
            refine ⟨⟨j, Nat.le_refl _, Finset.Subset.rfl, hgain⟩, ?_⟩
            rintro ⟨i, hi, _, hev_i⟩
            have hpi := (mem_sortedEventPairs_iff initActive M B _).mp
              (List.get_mem (sortedEventPairs initActive M B) i)
            rw [hev_i] at hpi
            rcases (mem_charEventPairs_inactive initActive M B hinact _).mp hpi with
              ⟨_, hi_gain | ⟨_, hi_loss⟩⟩
            · have := congrArg (fun p => p.2.isGain) hi_gain
              rw [hev_i] at this
              simp at this
            · have hEi : ((sortedEventPairs initActive M B).get i).1 = B (support M c) :=
                congrArg Prod.fst hi_loss
              have hcard_le := sortedEventPairs_card_antitone initActive M B hi
              have hS_in : support M c ∈ inactiveSupports initActive M :=
                Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hinact⟩, rfl⟩
              have hdj : Disjoint (B (support M c)) (support M c) := hcomp.1 _ hS_in
              have hcard_u : (support M c ∪ B (support M c)).card =
                  (support M c).card + (B (support M c)).card :=
                Finset.card_union_of_disjoint hdj.symm
              have hS_pos : 0 < (support M c).card := Finset.Nonempty.card_pos hS
              rw [hEi, hEj, hcard_u] at hcard_le
              omega
          · intro _; rfl
        · have hloss : ((sortedEventPairs initActive M B).get j).2 = ⟨c, false⟩ :=
            congrArg Prod.snd hj_loss
          rw [hloss]
          constructor
          · intro h; contradiction
          · rintro ⟨_, hnol⟩
            exact absurd ⟨j, Nat.le_refl _, Finset.Subset.rfl, hloss⟩ hnol
      · simp only [hch, ↓reduceIte]
        rw [hpar_state.2 hinact]
        have hlift : ∀ sg : Bool,
            (∃ i : Fin (sortedEventPairs initActive M B).length,
              i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
                ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ⟨c, sg⟩) ↔
            eventOnChain (sortedEventPairs initActive M B) j ⟨c, sg⟩ := by
          intro sg
          constructor
          · rintro ⟨i, hi, hsub, hev⟩; exact ⟨i, Nat.le_of_lt hi, hsub, hev⟩
          · rintro ⟨i, hi, hsub, hev⟩
            have hne : i ≠ j := by
              intro hij; subst hij
              exact hch (congrArg Event.char hev).symm
            exact ⟨i, Nat.lt_of_le_of_ne hi (fun h => hne (Fin.ext h)), hsub, hev⟩
        rw [hlift true, hlift false]

/-- **Lemma 2 (Backward Direction — Validity)**: For any laminar completion `B`,
`buildCompactTree initActive M B` is a valid `CompactTree` realizing `M`. -/
theorem buildCompactTree_valid {n m : ℕ} {initActive : Fin m → Bool}
    {M : Fin n → Fin m → Bool} {B : Finset (Fin n) → Finset (Fin n)}
    (hcomp : IsCompletion (inactiveSupports initActive M) (activeZeroSets initActive M) B) :
    (buildCompactTree initActive M B).Valid M := by
  have hinj : Function.Injective (buildCompactTree initActive M B).event := by
    intro i j hij
    have hnd := sortedEventPairs_nodup_events initActive M B
    rw [List.nodup_iff_injective_get] at hnd
    have hiL : i.val < ((sortedEventPairs initActive M B).map Prod.snd).length := by
      rw [List.length_map]; exact i.isLt
    have hjL : j.val < ((sortedEventPairs initActive M B).map Prod.snd).length := by
      rw [List.length_map]; exact j.isLt
    have heq : ((sortedEventPairs initActive M B).map Prod.snd).get ⟨i.val, hiL⟩ =
               ((sortedEventPairs initActive M B).map Prod.snd).get ⟨j.val, hjL⟩ := by
      simpa [buildCompactTree] using hij
    have hval := congrArg Fin.val (hnd heq)
    exact Fin.ext hval
  -- Helper: state at parent j in terms of strict prefix
  have hpar_active : ∀ (j : Fin (sortedEventPairs initActive M B).length) (c : Fin m),
      initActive c = true →
      ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).parent j) c = false ↔
        ∃ i : Fin (sortedEventPairs initActive M B).length,
          i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
            ((sortedEventPairs initActive M B).get i).1 ∧
          ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩) := by
    intro j c hact
    cases hp0 : (buildCompactTree initActive M B).parent j using Fin.cases with
    | zero =>
      have hzero := (findLastIdx_eq_zero_iff
        (fun i : Fin (sortedEventPairs initActive M B).length =>
          decide (((sortedEventPairs initActive M B).get j).1 ⊆
            ((sortedEventPairs initActive M B).get i).1))
        j.val (Nat.le_of_lt j.isLt)).mp (by
          have hv := congrArg Fin.val hp0
          simpa [buildCompactTree] using hv)
      rw [CompactTree.state_zero_fin, hact]
      constructor
      · intro h; contradiction
      · rintro ⟨i, hi, hsub, _⟩
        have := hzero i hi
        rw [decide_eq_true hsub] at this; contradiction
    | succ p =>
      have hpc := sortedEventPairs_parent_chain hcomp j p hp0
      refine ((buildCompactTree_state_succ_iff hcomp p c).1 hact).trans ?_
      constructor
      · rintro ⟨i, hi, hsub, hev⟩
        obtain ⟨h1, h2⟩ := (hpc.2 i).mpr ⟨hi, hsub⟩
        exact ⟨i, h1, h2, hev⟩
      · rintro ⟨i, hi, hsub, hev⟩
        obtain ⟨h1, h2⟩ := (hpc.2 i).mp ⟨hi, hsub⟩
        exact ⟨i, h1, h2, hev⟩
  have hpar_inactive : ∀ (j : Fin (sortedEventPairs initActive M B).length) (c : Fin m),
      initActive c = false →
      ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).parent j) c = true ↔
        (∃ i : Fin (sortedEventPairs initActive M B).length,
          i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
            ((sortedEventPairs initActive M B).get i).1 ∧
          ((sortedEventPairs initActive M B).get i).2 = ⟨c, true⟩) ∧
        ¬ (∃ i : Fin (sortedEventPairs initActive M B).length,
          i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
            ((sortedEventPairs initActive M B).get i).1 ∧
          ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩)) := by
    intro j c hinact
    cases hp0 : (buildCompactTree initActive M B).parent j using Fin.cases with
    | zero =>
      have hzero := (findLastIdx_eq_zero_iff
        (fun i : Fin (sortedEventPairs initActive M B).length =>
          decide (((sortedEventPairs initActive M B).get j).1 ⊆
            ((sortedEventPairs initActive M B).get i).1))
        j.val (Nat.le_of_lt j.isLt)).mp (by
          have hv := congrArg Fin.val hp0
          simpa [buildCompactTree] using hv)
      rw [CompactTree.state_zero_fin, hinact]
      constructor
      · intro h; contradiction
      · rintro ⟨⟨i, hi, hsub, _⟩, _⟩
        have := hzero i hi
        rw [decide_eq_true hsub] at this; contradiction
    | succ p =>
      have hpc := sortedEventPairs_parent_chain hcomp j p hp0
      have hiff : ∀ sg : Bool,
          eventOnChain (sortedEventPairs initActive M B) p ⟨c, sg⟩ ↔
          ∃ i : Fin (sortedEventPairs initActive M B).length,
            i.val < j.val ∧ ((sortedEventPairs initActive M B).get j).1 ⊆
              ((sortedEventPairs initActive M B).get i).1 ∧
            ((sortedEventPairs initActive M B).get i).2 = ⟨c, sg⟩ := by
        intro sg
        constructor
        · rintro ⟨i, hi, hsub, hev⟩
          obtain ⟨h1, h2⟩ := (hpc.2 i).mpr ⟨hi, hsub⟩
          exact ⟨i, h1, h2, hev⟩
        · rintro ⟨i, hi, hsub, hev⟩
          obtain ⟨h1, h2⟩ := (hpc.2 i).mp ⟨hi, hsub⟩
          exact ⟨i, h1, h2, hev⟩
      exact ((buildCompactTree_state_succ_iff hcomp p c).2 hinact).trans
        (and_congr (hiff true) (not_congr (hiff false)))
  refine ⟨?_, hinj, ?_⟩
  · -- legal_flip
    intro e
    set c := ((buildCompactTree initActive M B).event e).char
    have hpe := (mem_sortedEventPairs_iff initActive M B _).mp
      (List.get_mem (sortedEventPairs initActive M B) e)
    cases hact : initActive c with
    | true =>
      rcases (mem_charEventPairs_active initActive M B hact _).mp hpe with ⟨_, heq⟩
      have hev_e : (buildCompactTree initActive M B).event e = ⟨c, false⟩ := congrArg Prod.snd heq
      rw [hev_e]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_contra hnot
      have hf : (buildCompactTree initActive M B).state
          ((buildCompactTree initActive M B).parent e) c = false :=
        Bool.eq_false_iff.mpr hnot
      obtain ⟨i, hi, _, hev_i⟩ := (hpar_active e c hact).mp hf
      have hij : i = e := hinj (hev_i.trans hev_e.symm)
      subst hij
      exact Nat.lt_irrefl _ hi
    | false =>
      rcases (mem_charEventPairs_inactive initActive M B hact _).mp hpe with
        ⟨hS, he_gain | ⟨hB, he_loss⟩⟩
      · have hev_e : (buildCompactTree initActive M B).event e = ⟨c, true⟩ := congrArg Prod.snd he_gain
        simp only [hev_e, ↓reduceIte, true_and]
        rw [Bool.eq_false_iff]
        intro htr
        obtain ⟨⟨i, hi, _, hev_i⟩, _⟩ := (hpar_inactive e c hact).mp htr
        have hij : i = e := hinj (hev_i.trans hev_e.symm)
        subst hij
        exact Nat.lt_irrefl _ hi
      · have hev_e : (buildCompactTree initActive M B).event e = ⟨c, false⟩ := congrArg Prod.snd he_loss
        have hEe : ((sortedEventPairs initActive M B).get e).1 = B (support M c) :=
          congrArg Prod.fst he_loss
        rw [hev_e]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hpar_inactive e c hact]
        refine ⟨?_, ?_⟩
        · have hgain_mem : (support M c ∪ B (support M c), (⟨c, true⟩ : Event m)) ∈
              sortedEventPairs initActive M B := by
            rw [mem_sortedEventPairs_iff]
            exact (mem_charEventPairs_inactive initActive M B hact _).mpr ⟨hS, Or.inl rfl⟩
          obtain ⟨g, hg⟩ := List.mem_iff_get.mp hgain_mem
          have hEg : ((sortedEventPairs initActive M B).get g).1 = support M c ∪ B (support M c) :=
            congrArg Prod.fst hg
          have hEvg : ((sortedEventPairs initActive M B).get g).2 = ⟨c, true⟩ :=
            congrArg Prod.snd hg
          have hsub : ((sortedEventPairs initActive M B).get e).1 ⊆
              ((sortedEventPairs initActive M B).get g).1 := by
            rw [hEe, hEg]; exact Finset.subset_union_right
          have hS_in : support M c ∈ inactiveSupports initActive M :=
            Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hact⟩, rfl⟩
          have hdj : Disjoint (B (support M c)) (support M c) := hcomp.1 _ hS_in
          have hlt_card : ((sortedEventPairs initActive M B).get e).1.card <
              ((sortedEventPairs initActive M B).get g).1.card := by
            rw [hEe, hEg, Finset.card_union_of_disjoint hdj.symm]
            have hS_pos : 0 < (support M c).card := Finset.Nonempty.card_pos hS
            omega
          have hg_lt : g.val < e.val := by
            by_contra hge
            have hle : e.val ≤ g.val := by omega
            have hcard_le := sortedEventPairs_card_antitone initActive M B hle
            omega
          exact ⟨g, hg_lt, hsub, hEvg⟩
        · rintro ⟨i, hi, _, hev_i⟩
          have hij : i = e := hinj (hev_i.trans hev_e.symm)
          subst hij
          exact Nat.lt_irrefl _ hi
  · -- realizes
    intro r c
    have hrow_active : initActive c = true →
        ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).rowVertex r) c = false ↔
          ∃ i : Fin (sortedEventPairs initActive M B).length,
            r ∈ ((sortedEventPairs initActive M B).get i).1 ∧
            ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩) := by
      intro hact
      cases hr0 : (buildCompactTree initActive M B).rowVertex r using Fin.cases with
      | zero =>
        have hzero := (findLastIdx_eq_zero_iff
          (fun i : Fin (sortedEventPairs initActive M B).length =>
            decide (r ∈ ((sortedEventPairs initActive M B).get i).1))
          (sortedEventPairs initActive M B).length
          (Nat.le_refl _)).mp (by
            have hv := congrArg Fin.val hr0
            simpa [buildCompactTree] using hv)
        rw [CompactTree.state_zero_fin, hact]
        constructor
        · intro h; contradiction
        · rintro ⟨i, hri, _⟩
          have := hzero i i.isLt
          rw [decide_eq_true hri] at this; contradiction
      | succ p =>
        have hrc := sortedEventPairs_row_chain hcomp r p hr0
        refine ((buildCompactTree_state_succ_iff hcomp p c).1 hact).trans ?_
        constructor
        · rintro ⟨i, hi, hsub, hev⟩
          exact ⟨i, (hrc i).mpr ⟨hi, hsub⟩, hev⟩
        · rintro ⟨i, hri, hev⟩
          obtain ⟨h1, h2⟩ := (hrc i).mp hri
          exact ⟨i, h1, h2, hev⟩
    have hrow_inactive : initActive c = false →
        ((buildCompactTree initActive M B).state ((buildCompactTree initActive M B).rowVertex r) c = true ↔
          (∃ i : Fin (sortedEventPairs initActive M B).length,
            r ∈ ((sortedEventPairs initActive M B).get i).1 ∧
            ((sortedEventPairs initActive M B).get i).2 = ⟨c, true⟩) ∧
          ¬ (∃ i : Fin (sortedEventPairs initActive M B).length,
            r ∈ ((sortedEventPairs initActive M B).get i).1 ∧
            ((sortedEventPairs initActive M B).get i).2 = ⟨c, false⟩)) := by
      intro hinact
      cases hr0 : (buildCompactTree initActive M B).rowVertex r using Fin.cases with
      | zero =>
        have hzero := (findLastIdx_eq_zero_iff
          (fun i : Fin (sortedEventPairs initActive M B).length =>
            decide (r ∈ ((sortedEventPairs initActive M B).get i).1))
          (sortedEventPairs initActive M B).length
          (Nat.le_refl _)).mp (by
            have hv := congrArg Fin.val hr0
            simpa [buildCompactTree] using hv)
        rw [CompactTree.state_zero_fin, hinact]
        constructor
        · intro h; contradiction
        · rintro ⟨⟨i, hri, _⟩, _⟩
          have := hzero i i.isLt
          rw [decide_eq_true hri] at this; contradiction
      | succ p =>
        have hrc := sortedEventPairs_row_chain hcomp r p hr0
        have hiff : ∀ sg : Bool,
            eventOnChain (sortedEventPairs initActive M B) p ⟨c, sg⟩ ↔
            ∃ i : Fin (sortedEventPairs initActive M B).length,
              r ∈ ((sortedEventPairs initActive M B).get i).1 ∧
              ((sortedEventPairs initActive M B).get i).2 = ⟨c, sg⟩ := by
          intro sg
          constructor
          · rintro ⟨i, hi, hsub, hev⟩; exact ⟨i, (hrc i).mpr ⟨hi, hsub⟩, hev⟩
          · rintro ⟨i, hri, hev⟩
            obtain ⟨h1, h2⟩ := (hrc i).mp hri
            exact ⟨i, h1, h2, hev⟩
        exact ((buildCompactTree_state_succ_iff hcomp p c).2 hinact).trans
          (and_congr (hiff true) (not_congr (hiff false)))
    cases hact : initActive c with
    | true =>
      have hfalse_iff : (buildCompactTree initActive M B).state
          ((buildCompactTree initActive M B).rowVertex r) c = false ↔ M r c = false := by
        rw [hrow_active hact]
        constructor
        · rintro ⟨i, hri, hev⟩
          have hpi := (mem_sortedEventPairs_iff initActive M B _).mp
            (List.get_mem (sortedEventPairs initActive M B) i)
          rw [hev] at hpi
          rcases (mem_charEventPairs_active initActive M B hact _).mp hpi with ⟨_, heq⟩
          have hEi : ((sortedEventPairs initActive M B).get i).1 = zeroSet M c :=
            congrArg Prod.fst heq
          rw [hEi] at hri
          exact (Finset.mem_filter.mp hri).2
        · intro hM
          have hrD : r ∈ zeroSet M c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM⟩
          have hD : (zeroSet M c).Nonempty := ⟨r, hrD⟩
          have hmem : (zeroSet M c, (⟨c, false⟩ : Event m)) ∈ sortedEventPairs initActive M B := by
            rw [mem_sortedEventPairs_iff]
            exact (mem_charEventPairs_active initActive M B hact _).mpr ⟨hD, rfl⟩
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
          exact ⟨i, (congrArg Prod.fst hi).symm ▸ hrD, congrArg Prod.snd hi⟩
      cases hst : (buildCompactTree initActive M B).state
          ((buildCompactTree initActive M B).rowVertex r) c <;> cases hM : M r c
      · rfl
      · exfalso; have := hfalse_iff.mp hst; rw [hM] at this; contradiction
      · exfalso; have := hfalse_iff.mpr hM; rw [hst] at this; contradiction
      · rfl
    | false =>
      have htrue_iff : (buildCompactTree initActive M B).state
          ((buildCompactTree initActive M B).rowVertex r) c = true ↔ M r c = true := by
        rw [hrow_inactive hact]
        have hS_in : support M c ∈ inactiveSupports initActive M :=
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hact⟩, rfl⟩
        have hdj : Disjoint (B (support M c)) (support M c) := hcomp.1 _ hS_in
        constructor
        · rintro ⟨⟨i, hri, hev⟩, hnol⟩
          have hpi := (mem_sortedEventPairs_iff initActive M B _).mp
            (List.get_mem (sortedEventPairs initActive M B) i)
          rw [hev] at hpi
          rcases (mem_charEventPairs_inactive initActive M B hact _).mp hpi with
            ⟨hS, hi_gain | ⟨_, hi_loss⟩⟩
          · have hEi : ((sortedEventPairs initActive M B).get i).1 =
                support M c ∪ B (support M c) := congrArg Prod.fst hi_gain
            rw [hEi, Finset.mem_union] at hri
            rcases hri with hrS | hrB
            · exact (Finset.mem_filter.mp hrS).2
            · exfalso
              have hB : (B (support M c)).Nonempty := ⟨r, hrB⟩
              have hmemL : (B (support M c), (⟨c, false⟩ : Event m)) ∈
                  sortedEventPairs initActive M B := by
                rw [mem_sortedEventPairs_iff]
                exact (mem_charEventPairs_inactive initActive M B hact _).mpr ⟨hS, Or.inr ⟨hB, rfl⟩⟩
              obtain ⟨l, hl⟩ := List.mem_iff_get.mp hmemL
              exact hnol ⟨l, (congrArg Prod.fst hl).symm ▸ hrB, congrArg Prod.snd hl⟩
          · exfalso
            have := congrArg (fun p => p.2.isGain) hi_loss
            rw [hev] at this
            simp at this
        · intro hM
          have hrS : r ∈ support M c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hM⟩
          have hS : (support M c).Nonempty := ⟨r, hrS⟩
          have hmemG : (support M c ∪ B (support M c), (⟨c, true⟩ : Event m)) ∈
              sortedEventPairs initActive M B := by
            rw [mem_sortedEventPairs_iff]
            exact (mem_charEventPairs_inactive initActive M B hact _).mpr ⟨hS, Or.inl rfl⟩
          obtain ⟨g, hg⟩ := List.mem_iff_get.mp hmemG
          refine ⟨⟨g, (congrArg Prod.fst hg).symm ▸ Finset.mem_union_left _ hrS,
                     congrArg Prod.snd hg⟩, ?_⟩
          rintro ⟨l, hrl, hevl⟩
          have hpl := (mem_sortedEventPairs_iff initActive M B _).mp
            (List.get_mem (sortedEventPairs initActive M B) l)
          rw [hevl] at hpl
          rcases (mem_charEventPairs_inactive initActive M B hact _).mp hpl with
            ⟨_, hl_gain | ⟨_, hl_loss⟩⟩
          · have := congrArg (fun p => p.2.isGain) hl_gain
            rw [hevl] at this
            simp at this
          · have hEl : ((sortedEventPairs initActive M B).get l).1 = B (support M c) :=
              congrArg Prod.fst hl_loss
            rw [hEl] at hrl
            exact Finset.disjoint_left.mp hdj hrl hrS
      cases hst : (buildCompactTree initActive M B).state
          ((buildCompactTree initActive M B).rowVertex r) c <;> cases hM : M r c
      · rfl
      · exfalso; have := htrue_iff.mpr hM; rw [hst] at this; contradiction
      · exfalso; have := htrue_iff.mp hst; rw [hM] at this; contradiction
      · rfl

/-- **Lemma 2 (Paired Columns, Full Equivalence with Initially Active Characters)**:
A rooted 1-Dollo persistent phylogeny realizing `(M, initActive)` exists if and only if
`Phi (inactiveSupports initActive M) (activeZeroSets initActive M)` holds. Moreover, any
laminar completion constructively yields a `CompactTree` with at most `2 * m` edges. -/
theorem lemma2_paired_columns {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) :
    HasPersistentTree n m initActive M ↔
      Phi (inactiveSupports initActive M) (activeZeroSets initActive M) := by
  constructor
  · exact hasPersistentTree_implies_phi
  · rintro ⟨B, hcomp⟩
    exact (buildCompactTree initActive M B).toGeneral_hasPersistentTree
      (buildCompactTree_valid hcomp)

/-- Zero-root specialization of Lemma 2. -/
theorem lemma2_zero_root {n m : ℕ} (M : Fin n → Fin m → Bool) :
    HasZeroRootPersistentTree n m M ↔
      Phi (Finset.univ.image (support M)) ∅ := by
  have h1 : inactiveSupports (fun _ : Fin m => false) M = Finset.univ.image (support M) := by
    simp [inactiveSupports]
  have h2 : activeZeroSets (fun _ : Fin m => false) M = ∅ := by
    simp [activeZeroSets]
  unfold HasZeroRootPersistentTree
  rw [lemma2_paired_columns, h1, h2]

end Backward

end PersistentPhylogeny
