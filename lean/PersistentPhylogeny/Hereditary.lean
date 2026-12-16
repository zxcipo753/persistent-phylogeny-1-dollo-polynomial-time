module

public import PersistentPhylogeny.Closure
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Indexed completions. The set of indices can shrink, but the oracle always
receives the original column and original row indices. -/
namespace PersistentPhylogeny.Hereditary

abbrev Rows (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Rows n)
abbrev Rule (ι : Type) (n : ℕ) := ι → Rows n → Bool

variable {ι : Type} {n : ℕ}

def Downward (F : Finset ι) (L : Rule ι n) : Prop :=
  ∀ i ∈ F, L i ∅ = true ∧ ∀ A B, A ⊆ B → L i B = true → L i A = true

def events (F : Finset ι) (S B : ι → Rows n) (Q : Family n) : Family n :=
  Q ∪ F.image (fun i => S i ∪ B i) ∪ F.image B

def Witness (F : Finset ι) (S : ι → Rows n) (Q : Family n)
    (L : Rule ι n) (B : ι → Rows n) : Prop :=
  (∀ i ∈ F, Disjoint (B i) (S i) ∧ L i (B i) = true) ∧ Laminar (events F S B Q)

def Feasible (F : Finset ι) (S : ι → Rows n) (Q : Family n) (L : Rule ι n) : Prop :=
  ∃ B, Witness F S Q L B

variable {F G : Finset ι} {S B : ι → Rows n} {Q H K : Family n} {L : Rule ι n}
  {i : ι} {D : Rows n}

lemma mem_gain (hi : i ∈ F) : S i ∪ B i ∈ events F S B Q :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

lemma mem_loss (hi : i ∈ F) : B i ∈ events F S B Q :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

lemma mem_req (hD : D ∈ Q) : D ∈ events F S B Q :=
  Finset.mem_union_left _ (Finset.mem_union_left _ hD)

lemma events_le (hq : Q ⊆ K) (ha : ∀ i ∈ F, S i ∪ B i ∈ K)
    (hb : ∀ i ∈ F, B i ∈ K) : events F S B Q ⊆ K := by
  intro X hX
  rcases Finset.mem_union.mp hX with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact hq h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact ha j hj
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact hb j hj

lemma Witness.mono (w : Witness F S Q L B) (hg : G ⊆ F) (hk : K ⊆ Q) :
    Witness G S K L B :=
  ⟨fun j hj => w.1 j (hg hj), w.2.mono (events_le (fun _ h => mem_req (hk h))
    (fun _ h => mem_gain (hg h)) (fun _ h => mem_loss (hg h)))⟩

lemma Feasible.mono (w : Feasible F S Q L) (hg : G ⊆ F) (hk : K ⊆ Q) :
    Feasible G S K L := by
  obtain ⟨b, hb⟩ := w
  exact ⟨b, hb.mono hg hk⟩

theorem forcing (w : Witness F S Q L B) (hD : D ∈ events F S B Q)
    (hi : i ∈ F) (hx : Crosses D (S i)) :
    S i ∪ B i = D ∪ S i ∧ B i = D \ S i :=
  lemma3_forcing_rule (w.1 i hi).1 hx (w.2 _ (mem_gain hi) _ hD) (w.2 _ (mem_loss hi) _ hD)

def Closed (F : Finset ι) (S : ι → Rows n) (L : Rule ι n) (H : Family n) : Prop :=
  ∀ D ∈ H, ∀ i ∈ F, Crosses D (S i) →
    D ∪ S i ∈ H ∧ D \ S i ∈ H ∧ L i (D \ S i) = true

lemma Witness.closed (w : Witness F S Q L B) : Closed F S L (events F S B Q) := by
  intro d hd j hj hx
  obtain ⟨ha, hb⟩ := forcing w hd hj hx
  exact ⟨ha ▸ (mem_gain hj : S j ∪ B j ∈ events F S B Q),
    hb ▸ (mem_loss hj : B j ∈ events F S B Q), hb ▸ (w.1 j hj).2⟩

/-- The structural closure is independent of the oracle. Check every indexed
forced loss on its result. The same test tolerates an empty seed. -/
def checkedClose (F : Finset ι) (S : ι → Rows n) (Q : Family n) (L : Rule ι n) :
    Option (Family n) :=
  (close (F.image S) Q).filter (fun H =>
    decide (∀ d ∈ H, ∀ j ∈ F, Crosses d (S j) → L j (d \ S j) = true))

lemma close_le (hl : Laminar K) (hc : Closed F S L K)
    (hq : ∀ d ∈ Q, d.Nonempty → d ∈ K) :
    ∃ H, close (F.image S) Q = some H ∧ H ⊆ K := by
  have hs : Q.filter Finset.Nonempty ⊆ K := by
    intro d hd
    exact hq d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
  have ht : ∀ d ∈ K, ∀ t ∈ F.image S, Crosses d t → d ∪ t ∈ K ∧ d \ t ∈ K := by
    intro d hd t ht hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hc d hd j hj hx).1, (hc d hd j hj hx).2.1⟩
  unfold close
  dsimp only
  simp only [hl.mono hs, ↓reduceIte]
  exact closeLoop_subset_of_closed _ _ hl ht _ _ hs

lemma checked_of_closed (hl : Laminar K) (hc : Closed F S L K)
    (hq : ∀ d ∈ Q, d.Nonempty → d ∈ K) : (checkedClose F S Q L).isSome := by
  obtain ⟨H, he, hs⟩ := close_le hl hc hq
  have ht : ∀ d ∈ H, ∀ j ∈ F, Crosses d (S j) → L j (d \ S j) = true :=
    fun d hd j hj hx => (hc d (hs hd) j hj hx).2.2
  simpa [checkedClose, he, Option.filter] using ht

lemma checked_spec (he : checkedClose F S Q L = some H) :
    close (F.image S) Q = some H ∧ (∀ d ∈ Q, d.Nonempty → d ∈ H) ∧
    Laminar H ∧ Closed F S L H := by
  unfold checkedClose at he
  cases e : close (F.image S) Q with
  | none => simp [e] at he
  | some K =>
    have ht : ∀ d ∈ K, ∀ j ∈ F, Crosses d (S j) → L j (d \ S j) = true := by
      by_contra h
      simp [e, Option.filter, h] at he
    have hk : K = H := by simp only [e, Option.filter_some, decide_eq_true ht, ↓reduceIte, Option.some.injEq] at he; exact he
    subst H
    obtain ⟨hq, hl, _, hc⟩ := close_some_spec e
    refine ⟨rfl, hq, hl, ?_⟩
    intro d hd j hj hx
    obtain ⟨ha, hb⟩ := hc d hd (S j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩) hx
    exact ⟨ha, hb, ht d hd j hj hx⟩

/-- The child containing x must be wholly inside E. -/
noncomputable def interior (H : Family n) (M E : Rows n) : Rows n :=
  M.filter (fun x => childBlock H M x ⊆ E)

section Blocks

variable {M N E A : Rows n}

lemma interior_le (hl : Laminar H) (hs : ∀ x : Fin n, ({x} : Rows n) ∈ H)
    (hm : 1 < M.card) (E : Rows n) : interior H M E ⊆ E := by
  intro x hx
  obtain ⟨hxm, hxe⟩ := Finset.mem_filter.mp hx
  exact hxe (childBlock_spec hl hs hm hxm).2.1

lemma interior_fixed (hl : Laminar H) (hs : ∀ x : Fin n, ({x} : Rows n) ∈ H)
    (hm : 1 < M.card) (E : Rows n) :
    expandBlock H M (interior H M E) = interior H M E := by
  ext x
  simp only [expandBlock, interior, Finset.mem_filter]
  by_cases hx : x ∈ M
  · rw [childBlock_eq_of_mem hl hs hm hx (repBlock_mem_childBlock hl hs hm hx)]
    exact ⟨fun h => ⟨hx, h.2.2⟩, fun h => ⟨hx, repBlock_mem_M hl hs hm hx, h.2⟩⟩
  · exact ⟨fun h => (hx h.1).elim, fun h => (hx h.1).elim⟩

lemma interior_compatible (hl : Laminar H) (hs : ∀ x : Fin n, ({x} : Rows n) ∈ H)
    (hM : M ∈ H) (hm : 1 < M.card) (hN : N ∈ H) (hn : 1 < N.card)
    (hc : ¬ Crosses E A) : ¬ Crosses (interior H M E) (interior H N A) := by
  by_cases he : M = N
  · subst N
    have mono : ∀ {U V : Rows n}, U ⊆ V → interior H M U ⊆ interior H M V := by
      intro U V huv x hx
      obtain ⟨hxM, hxu⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxM, Finset.Subset.trans hxu huv⟩
    rcases (not_crosses_iff _ _).mp hc with h | h | h
    · exact not_crosses_of_subset (mono h)
    · exact not_crosses_of_superset (mono h)
    · exact not_crosses_of_disjoint (Disjoint.mono (interior_le hl hs hm E)
        (interior_le hl hs hm A) h)
  · have aux : ∀ {U V : Rows n}, U ⊂ V → U ∈ H → 1 < V.card → ∀ X Y : Rows n,
        ¬ Crosses (interior H U X) (interior H V Y) := by
      intro U V huv hu hv X Y
      have hu' : interior H U X ⊆ U := Finset.filter_subset _ _
      have h := expandBlock_subset_or_disjoint_of_ssubset hl hs hv hu huv (interior H V Y)
      rw [interior_fixed hl hs hv] at h
      rcases h with h | h
      · exact not_crosses_of_subset (Finset.Subset.trans hu' h)
      · exact not_crosses_of_disjoint (Disjoint.mono_left hu' h)
    rcases (not_crosses_iff _ _).mp (hl _ hM _ hN) with h | h | h
    · exact aux (Finset.ssubset_iff_subset_ne.mpr ⟨h, he⟩) hM hn E A
    · rw [crosses_comm]
      exact aux (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm he⟩) hN hm A E
    · exact not_crosses_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) h)

lemma interior_union (hl : Laminar H) (hs : ∀ x : Fin n, ({x} : Rows n) ∈ H)
    (hm : 1 < M.card) (ha : A ⊆ M) (hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X)
    (hnc : ∀ X ∈ H, ¬ Crosses X A) (E : Rows n) :
    A ∪ interior H M E = interior H M (A ∪ E) := by
  ext x
  simp only [interior, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hx | ⟨hx, ht⟩)
    · have spec := childBlock_spec hl hs hm (ha hx)
      rcases (not_crosses_iff _ _).mp (hnc _ spec.1) with h | h | h
      · exact ⟨ha hx, Finset.Subset.trans h Finset.subset_union_left⟩
      · exact (spec.2.2.1.2 (hmin _ spec.1 h)).elim
      · exact (Finset.disjoint_left.mp h spec.2.1 hx).elim
    · exact ⟨hx, Finset.Subset.trans ht Finset.subset_union_right⟩
  · rintro ⟨hx, ht⟩
    by_cases hxa : x ∈ A
    · exact Or.inl hxa
    right
    have spec := childBlock_spec hl hs hm hx
    refine ⟨hx, ?_⟩
    intro y hy
    rcases Finset.mem_union.mp (ht hy) with h | h
    · rcases (not_crosses_iff _ _).mp (hnc _ spec.1) with h' | h' | h'
      · exact (hxa (h' spec.2.1)).elim
      · exact (spec.2.2.1.2 (hmin _ spec.1 h')).elim
      · exact (Finset.disjoint_left.mp h' hy h).elim
    · exact h

theorem projected_pair (hl : Laminar H) (hs : ∀ x : Fin n, ({x} : Rows n) ∈ H)
    (hm : 1 < M.card) (ha : A ⊆ M) (hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X)
    (hnc : ∀ X ∈ H, ¬ Crosses X A) (b : Rows n) (hd : Disjoint b A) :
    interior H M (A ∪ b) ⊆ A ∪ b ∧ interior H M b ⊆ b ∧
      interior H M (A ∪ b) \ interior H M b = A := by
  have h := interior_le hl hs hm b
  refine ⟨interior_le hl hs hm _,h,?_⟩
  rw [← interior_union hl hs hm ha hmin hnc b]
  exact Finset.union_sdiff_cancel_right (Disjoint.mono_left h hd).symm

end Blocks

def Piece (H K : Family n) (E : Rows n) : Prop :=
  E = ∅ ∨ E ∈ augmentH H ∨
    ∃ M ∈ augmentH H, 1 < M.card ∧ ∃ X ∈ K, E = interior (augmentH H) M X

lemma pieces_laminar (hl : Laminar H) (hk : Laminar K)
    (hp : ∀ X ∈ Q, Piece H K X) : Laminar Q := by
  have aux : ∀ M ∈ augmentH H, 1 < M.card → ∀ X Y, Y ∈ augmentH H →
      ¬ Crosses (interior (augmentH H) M X) Y := by
    intro M hM hm X Y hY
    rw [← interior_fixed hl.augmentH (singleton_mem_augmentH H) hm X]
    exact expandBlock_not_crosses_mem hl.augmentH (singleton_mem_augmentH H) hM hm hY _
  intro X hx Y hy
  rcases hp X hx with rfl | hX | ⟨M, hM, hm, A, ha, rfl⟩
  · exact not_crosses_empty_left _
  · rcases hp Y hy with rfl | hY | ⟨N, hN, hn, B', _, rfl⟩
    · exact not_crosses_empty_right _
    · exact hl.augmentH X hX Y hY
    · rw [crosses_comm]
      exact aux N hN hn B' X hX
  · rcases hp Y hy with rfl | hY | ⟨N, hN, hn, B', hb, rfl⟩
    · exact not_crosses_empty_right _
    · exact aux M hM hm A Y hY
    · exact interior_compatible hl.augmentH (singleton_mem_augmentH H)
        hM hm hN hn (hk A ha B' hb)

/-- Project one pair. On an unforced column both projections use the same node. -/
def Shrinks (H : Family n) (A b b' : Rows n) : Prop :=
  (∀ d ∈ H, ¬ Crosses d A) →
    (A ∪ b' ⊆ A ∪ b ∧ b' ⊆ b) ∧
    (b' = ∅ ∨ ∃ M ∈ augmentH H,
      A ∪ b' = interior (augmentH H) M (A ∪ b) ∧ b' = interior (augmentH H) M b)

lemma project_pair (hd : Downward F L) (hl : Laminar H) (hc : Closed F S L H)
    (w : Witness F S ∅ L B) (hi : i ∈ F) :
    ∃ b, (Disjoint b (S i) ∧ L i b = true) ∧
      Piece H (events F S B ∅) (S i ∪ b) ∧ Piece H (events F S B ∅) b ∧
      Shrinks H (S i) (B i) b := by
  by_cases hx : ∃ d ∈ H, Crosses d (S i)
  · obtain ⟨d, hD, hcr⟩ := hx
    obtain ⟨ha, hb, ht⟩ := hc d hD i hi hcr
    have he : S i ∪ (d \ S i) = d ∪ S i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    refine ⟨d \ S i, ⟨Finset.sdiff_disjoint, ht⟩, Or.inr (Or.inl ?_),
      Or.inr (Or.inl (subset_augmentH H hb)), fun h => (h d hD hcr).elim⟩
    rw [he]
    exact subset_augmentH H ha
  have hem : Shrinks H (S i) (B i) ∅ := by
    intro _
    rw [Finset.union_empty]
    exact ⟨⟨Finset.subset_union_left, Finset.empty_subset _⟩, Or.inl rfl⟩
  by_cases h0 : S i = ∅
  · exact ⟨∅, ⟨Finset.disjoint_empty_left _, (hd i hi).1⟩,
      Or.inl (by rw [Finset.union_empty, h0]), Or.inl rfl, hem⟩
  have hs := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨M, hM, hsub, hmin⟩ := exists_min_container hl.augmentH hs
    ⟨Finset.univ, univ_mem_augmentH H (hs.mono (Finset.subset_univ _)), Finset.subset_univ _⟩
  by_cases he : S i = M
  · refine ⟨∅, ⟨Finset.disjoint_empty_left _, (hd i hi).1⟩,
      Or.inr (Or.inl ?_), Or.inl rfl, hem⟩
    rw [Finset.union_empty, he]
    exact hM
  have hm : 1 < M.card := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩)
    have hpos := hs.card_pos
    omega
  have hnc : ∀ d ∈ augmentH H, ¬ Crosses d (S i) :=
    fun d hD hcr => hx ⟨d, mem_of_crosses_augmentH hD hcr, hcr⟩
  have hle := interior_le hl.augmentH (singleton_mem_augmentH H) hm (B i)
  have ha := interior_union hl.augmentH (singleton_mem_augmentH H) hm hsub hmin hnc (B i)
  refine ⟨interior (augmentH H) M (B i),
    ⟨Disjoint.mono_left hle (w.1 i hi).1, (hd i hi).2 _ _ hle (w.1 i hi).2⟩,
    Or.inr (Or.inr ⟨M, hM, hm, _, mem_gain hi, ha⟩),
    Or.inr (Or.inr ⟨M, hM, hm, _, mem_loss hi, rfl⟩), ?_⟩
  intro _
  exact ⟨⟨Finset.union_subset_union Finset.Subset.rfl hle, hle⟩, Or.inr ⟨M, hM, ha, rfl⟩⟩

theorem extension_containment (hd : Downward F L) (w : Witness F S ∅ L B)
    (he : checkedClose F S Q L = some H) :
    ∃ B', Witness F S Q L B' ∧ ∀ i ∈ F, Shrinks H (S i) (B i) (B' i) := by
  classical
  obtain ⟨_, hq, hl, hc⟩ := checked_spec he
  have aux := fun (j : ι) (hj : j ∈ F) => project_pair hd hl hc w hj
  let B' := fun j => if h : j ∈ F then Classical.choose (aux j h) else ∅
  have prop : ∀ j ∈ F, (Disjoint (B' j) (S j) ∧ L j (B' j) = true) ∧
      Piece H (events F S B ∅) (S j ∪ B' j) ∧ Piece H (events F S B ∅) (B' j) ∧
      Shrinks H (S j) (B j) (B' j) := by
    intro j hj
    simp only [B', hj, ↓reduceDIte]
    exact Classical.choose_spec (aux j hj)
  refine ⟨B', ⟨fun j hj => (prop j hj).1, pieces_laminar hl w.2 ?_⟩,
    fun j hj => (prop j hj).2.2.2⟩
  intro X hX
  rcases Finset.mem_union.mp hX with h | h
  · rcases Finset.mem_union.mp h with h | h
    · by_cases hx : X = ∅
      · exact Or.inl hx
      · exact Or.inr (Or.inl (subset_augmentH H (hq _ h (Finset.nonempty_iff_ne_empty.mpr hx))))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact (prop j hj).2.1
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact (prop j hj).2.2.1

theorem extension (hd : Downward F L) (S : ι → Rows n) (Q : Family n) :
    Feasible F S Q L ↔ Feasible F S ∅ L ∧ (checkedClose F S Q L).isSome := by
  constructor
  · rintro ⟨B, w⟩
    exact ⟨⟨B, w.mono Finset.Subset.rfl (Finset.empty_subset _)⟩,
      checked_of_closed w.2 w.closed (fun _ h _ => mem_req h)⟩
  · rintro ⟨⟨B, w⟩, ht⟩
    obtain ⟨H, he⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨b, hb, _⟩ := extension_containment hd w he
    exact ⟨b, hb⟩

/-- No compatibility assumptions on the seeds. The empty subfamily is tested too. -/
theorem pairwise (hd : Downward F L) (S : ι → Rows n) (Q : Family n) :
    Feasible F S Q L ↔ ∀ R ⊆ Q, R.card ≤ 2 → Feasible F S R L := by
  classical
  constructor
  · exact fun h _ hr _ => h.mono Finset.Subset.rfl hr
  intro hp
  have single : ∀ d ∈ Q, ∃ K, checkedClose F S {d} L = some K := by
    intro d h
    exact Option.isSome_iff_exists.mp ((extension hd S {d}).mp
      (hp {d} (Finset.singleton_subset_iff.mpr h) (by simp))).2
  let C := fun d => if h : d ∈ Q then Classical.choose (single d h) else ∅
  have hs : ∀ d ∈ Q, checkedClose F S {d} L = some (C d) := by
    intro d h
    simp only [C, h, ↓reduceDIte]
    exact Classical.choose_spec (single d h)
  let K := Q.biUnion C
  have hl : Laminar K := by
    intro X hX Y hY
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hX
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hY
    have hsub : ({a,b} : Family n) ⊆ Q := by
      intro d h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ha
      · exact (Finset.mem_singleton.mp h).symm ▸ hb
    have hcard : ({a,b} : Family n).card ≤ 2 := Finset.card_le_two
    obtain ⟨B, w⟩ := hp _ hsub hcard
    have aux : ∀ d ∈ Q, d ∈ ({a,b} : Family n) → C d ⊆ events F S B {a,b} := by
      intro d hdq hdp
      obtain ⟨H, he, hh⟩ := close_le (Q := {d}) w.2 w.closed (by
        intro x hx _
        rw [Finset.mem_singleton.mp hx]
        exact mem_req hdp)
      have e := Option.some_injective _ (he.symm.trans (checked_spec (hs d hdq)).1)
      exact e ▸ hh
    exact w.2 X (aux a ha (by simp) hxa) Y (aux b hb (by simp) hyb)
  have hc : Closed F S L K := by
    intro d h j hj hx
    obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hu, hb, ht⟩ := (checked_spec (hs a ha)).2.2.2 d hda j hj hx
    exact ⟨Finset.mem_biUnion.mpr ⟨a, ha, hu⟩, Finset.mem_biUnion.mpr ⟨a, ha, hb⟩, ht⟩
  refine (extension hd S Q).mpr ⟨hp ∅ (Finset.empty_subset _) (by simp),
    checked_of_closed hl hc ?_⟩
  intro d hdq hne
  exact Finset.mem_biUnion.mpr ⟨d, hdq, (checked_spec (hs d hdq)).2.1 d (by simp) hne⟩

def badSupports (i : Fin 2) : Rows 4 := if i = 0 then {0,1} else {0,2}

def badRule (i : Fin 2) (b : Rows 4) : Bool :=
  decide (b = ∅ ∨ b = if i = 0 then {2,3} else {3})

theorem nonhereditary :
    ¬ Downward Finset.univ badRule ∧
    Feasible Finset.univ badSupports ∅ badRule ∧
    (checkedClose Finset.univ badSupports {{0,1,2}} badRule).isSome ∧
    ¬ Feasible Finset.univ badSupports {{0,1,2}} badRule := by
  refine ⟨fun h => ?_, ⟨fun i => if i = 0 then {2,3} else {3}, by decide, by decide⟩,
    by decide, ?_⟩
  · exact absurd ((h 0 (Finset.mem_univ _)).2 {2} {2,3} (by decide) (by decide)) (by decide)
  · rintro ⟨B, w⟩
    have h0 : B 0 = ∅ ∨ B 0 = {2,3} := by
      simpa [badRule] using (w.1 0 (Finset.mem_univ _)).2
    have h1 : B 1 = ∅ ∨ B 1 = {3} := by
      simpa [badRule] using (w.1 1 (Finset.mem_univ _)).2
    have ha := mem_gain (S := badSupports) (Q := {{0,1,2}}) (B := B) (Finset.mem_univ (0 : Fin 2))
    have hb := mem_gain (S := badSupports) (Q := {{0,1,2}}) (B := B) (Finset.mem_univ (1 : Fin 2))
    have hd : ({0,1,2} : Rows 4) ∈ events Finset.univ badSupports B {{0,1,2}} :=
      mem_req (by simp)
    have hx := w.2 _ ha _ hb
    have hy := w.2 _ ha _ hd
    have hz := w.2 _ hb _ hd
    have hl := w.2 _ (mem_loss (Finset.mem_univ (0 : Fin 2))) _ hd
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rw [h0, h1] at hx <;> rw [h0] at hy <;> rw [h1] at hz <;>
      rw [h0] at hl <;> revert hx hy hz hl <;> decide

end PersistentPhylogeny.Hereditary
