module

public import PersistentPhylogeny.Decision

@[expose] public section

/-! A way to obtain a short list without keeping the hierarchy between
calls. Use a minimal compatible region containing a live support, and a
maximal connected union whose complement is still crossed. -/
namespace PersistentPhylogeny.Hereditary

variable {n m : ℕ} {F : Finset (Fin m)} {S B : Fin m → Rows n}
  {H Q : Family n} {L : Rule (Fin m) n} {A C W : Rows n}

def Quiet (F : Finset (Fin m)) (S : Fin m → Rows n) (A : Rows n) : Prop :=
  ∀ i ∈ F, ¬ Crosses A (S i)

lemma quiet_extension (hd : Downward F L) (w : Feasible F S ∅ L) (hl : Laminar Q)
    (hq : ∀ d ∈ Q, Quiet F S d) : Feasible F S Q L :=
  (extension hd S Q).mpr ⟨w, checked_of_closed hl
    (fun d h i hi hx => (hq d h i hi hx).elim) (fun _ h _ => h)⟩

lemma two_quiet (hd : Downward F L) (w : Feasible F S ∅ L)
    (hw : Quiet F S W) (hc : Quiet F S C) (hs : C ⊆ W) : Feasible F S {W,C} L := by
  apply quiet_extension hd w
  · have h : Laminar ({C} : Family n) := by
      intro X hx Y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact not_crosses_self _
    apply h.insert
    intro X hx
    rw [Finset.mem_singleton.mp hx]
    exact not_crosses_of_superset hs
  · intro X hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hw
    · exact hc

/-- A difference represented inside a fixed hierarchy. -/
def Difference (H : Family n) (A : Rows n) : Prop :=
  ∃ b ∈ H, A ∪ b ∈ H ∧ Disjoint b A

lemma combine_nested {b c : Rows n} (hl : Laminar H) (he : ∅ ∈ H)
    (hb : b ∈ H) (ha : A ∪ b ∈ H) (hba : Disjoint b A)
    (hc : c ∈ H) (hg : C ∪ c ∈ H) (hcc : Disjoint c C)
    (hm : (A ∩ C).Nonempty) (hs : C ∪ c ⊆ A ∪ b) :
    Difference H (A ∪ C) := by
  by_cases hca : C ⊆ A
  · rw [Finset.union_eq_left.mpr hca]
    exact ⟨b,hb,ha,hba⟩
  have hbg : b ⊆ C ∪ c := by
    rcases (not_crosses_iff _ _).mp (hl _ hb _ hg) with h | h | h
    · exact h
    · obtain ⟨x,hx⟩ := hm
      obtain ⟨hxA,hxC⟩ := Finset.mem_inter.mp hx
      exact (Finset.disjoint_left.mp hba (h (Finset.mem_union_left _ hxC)) hxA).elim
    · exfalso
      apply hca
      intro x hx
      rcases Finset.mem_union.mp (hs (Finset.mem_union_left _ hx)) with hy | hy
      · exact hy
      · exact (Finset.disjoint_left.mp h hy (Finset.mem_union_left _ hx)).elim
  have hi : b ∩ c ∈ H := by
    rcases (not_crosses_iff _ _).mp (hl _ hb _ hc) with h | h | h
    · rw [Finset.inter_eq_left.mpr h]; exact hb
    · rw [Finset.inter_eq_right.mpr h]; exact hc
    · rw [Finset.disjoint_iff_inter_eq_empty.mp h]; exact he
  refine ⟨b ∩ c, hi, ?_, ?_⟩
  · have eq : A ∪ C ∪ (b ∩ c) = A ∪ b := by
      apply Finset.Subset.antisymm
      · exact Finset.union_subset (Finset.union_subset Finset.subset_union_left
          (Finset.Subset.trans Finset.subset_union_left hs))
          (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_right)
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        rcases Finset.mem_union.mp (hbg h) with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,h'⟩)
    rw [eq]
    exact ha
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨h,h'⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp hy).elim (Finset.disjoint_left.mp hba h)
      (Finset.disjoint_left.mp hcc h')

theorem connected_union (hl : Laminar H) (he : ∅ ∈ H) (ha : Difference H A)
    (hc : Difference H C) (hm : (A ∩ C).Nonempty) : Difference H (A ∪ C) := by
  obtain ⟨b,hb,hu,hba⟩ := ha
  obtain ⟨c,hc,hv,hcc⟩ := hc
  rcases (not_crosses_iff _ _).mp (hl _ hu _ hv) with h | h | h
  · rw [Finset.union_comm A C]
    exact combine_nested hl he hc hv hcc hb hu hba (by rw [Finset.inter_comm]; exact hm) h
  · exact combine_nested hl he hb hu hba hc hv hcc hm h
  · obtain ⟨x,hx⟩ := hm
    obtain ⟨hxA,hxC⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp h (Finset.mem_union_left _ hxA)
      (Finset.mem_union_left _ hxC)).elim

def Virtual (F : Finset (Fin m)) (S : Fin m → Rows n) (R : Rows n) : Prop :=
  ∀ H : Family n, Laminar H → ∅ ∈ H → (∀ i ∈ F, Difference H (S i)) → Difference H R

lemma actual {i : Fin m} (hi : i ∈ F) : Virtual F S (S i) :=
  fun _ _ _ h => h i hi

lemma gain_in_region {b : Rows n} (hl : Laminar H) (hw : W ∈ H)
    (ha : A ∪ b ∈ H) (hb : b ∈ H) (hd : Disjoint b A)
    (hn : A.Nonempty) (hs : A ⊂ W) : A ∪ b ⊆ W := by
  obtain ⟨x,hx⟩ := hn
  rcases (not_crosses_iff _ _).mp (hl _ ha _ hw) with h | h | h
  · exact h
  · obtain ⟨y,hyw,hya⟩ := Finset.exists_of_ssubset hs
    have hyb := (Finset.mem_union.mp (h hyw)).resolve_left hya
    rcases (not_crosses_iff _ _).mp (hl _ hb _ hw) with h' | h' | h'
    · exact Finset.union_subset hs.1 h'
    · exact (Finset.disjoint_left.mp hd (h' (hs.1 hx)) hx).elim
    · exact (Finset.disjoint_left.mp h' hyb hyw).elim
  · exact (Finset.disjoint_left.mp h (Finset.mem_union_left _ hx) (hs.1 hx)).elim

lemma loss_eq {b : Rows n} (hd : Disjoint b A) (he : A ∪ b = W) : b = W \ A := by
  rw [← he]
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun h => ⟨Or.inr h, Finset.disjoint_left.mp hd h⟩,
    fun h => h.1.resolve_left h.2⟩

lemma closing_gain {R T b : Rows n} (hl : Laminar H)
    (hw : W ∈ H) (hc : W \ (R ∪ T) ∈ H) (hg : R ∪ b ∈ H) (hb : b ∈ H)
    (hd : Disjoint b R) (hn : R.Nonempty) (hs : R ⊂ W) (ht : T ⊆ R ∪ b) :
    W \ R ∈ H ∨ R ∪ T ∈ H := by
  have hsub := gain_in_region hl hw hg hb hd hn hs
  have hle : R ∪ T ⊆ R ∪ b := Finset.union_subset Finset.subset_union_left ht
  by_cases he : R ∪ b ⊆ R ∪ T
  · exact Or.inr (Finset.Subset.antisymm he hle ▸ hg)
  left
  have hall : W \ (R ∪ T) ⊆ R ∪ b := by
    rcases (not_crosses_iff _ _).mp (hl _ hc _ hg) with h | h | h
    · exact h
    · obtain ⟨x,hx⟩ := hn
      exact ((Finset.mem_sdiff.mp (h (Finset.mem_union_left _ hx))).2
        (Finset.mem_union_left _ hx)).elim
    · exfalso
      apply he
      intro x hx
      by_contra h'
      exact Finset.disjoint_left.mp h (Finset.mem_sdiff.mpr ⟨hsub hx,h'⟩) hx
  have eq : R ∪ b = W := by
    apply Finset.Subset.antisymm hsub
    intro x hx
    by_cases hx' : x ∈ R ∪ T
    · exact hle hx'
    · exact hall (Finset.mem_sdiff.mpr ⟨hx,hx'⟩)
  exact loss_eq hd eq ▸ hb

lemma offer_hit {R T : Rows n} (hl : Laminar H) (hw : W ∈ H) (hc : W \ (R ∪ T) ∈ H)
    (hr : Difference H R) (ht : Difference H T) (hm : (R ∩ T).Nonempty)
    (hs : R ⊂ W) (hs' : T ⊂ W) :
    W \ R ∈ H ∨ W \ T ∈ H ∨ R ∪ T ∈ H := by
  obtain ⟨b,hb,hg,hd⟩ := hr
  obtain ⟨c,he,hf,hj⟩ := ht
  rcases (not_crosses_iff _ _).mp (hl _ hg _ hf) with h | h | h
  · rw [Finset.union_comm R T] at hc ⊢
    exact Or.inr (closing_gain hl hw hc hf he hj (hm.mono Finset.inter_subset_right) hs'
      (Finset.Subset.trans Finset.subset_union_left h))
  · exact (closing_gain hl hw hc hg hb hd (hm.mono Finset.inter_subset_left) hs
      (Finset.Subset.trans Finset.subset_union_left h)).imp_right Or.inr
  · obtain ⟨x,hx⟩ := hm
    obtain ⟨hr',ht'⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp h (Finset.mem_union_left _ hr')
      (Finset.mem_union_left _ ht')).elim

def Offers (F : Finset (Fin m)) (S : Fin m → Rows n) (D : Family n) : Prop :=
  D.card ≤ 3 ∧ (∀ d ∈ D, ¬ Quiet F S d) ∧
  ∀ L, Downward F L → Feasible F S ∅ L → ∃ d ∈ D, Feasible F S {d} L

lemma with_clade (w : Witness F S Q L B) (h : A ∈ insert ∅ (events F S B Q)) :
    Feasible F S {A} L := by
  have hl : Laminar (insert ∅ (events F S B Q)) := w.2.insert (fun _ _ => not_crosses_empty_left _)
  exact ⟨B, w.1, hl.mono (events_le (Finset.singleton_subset_iff.mpr h)
    (fun _ hi => Finset.mem_insert_of_mem (mem_gain hi))
    (fun _ hi => Finset.mem_insert_of_mem (mem_loss hi)))⟩

/-- A single compatible support, a one-block complement, or at most three
seeds, each of which forces at least one column. -/
theorem short_list (hF : F.Nonempty) (S : Fin m → Rows n) :
    (∃ i ∈ F, Quiet F S (S i)) ∨
    (∃ i ∈ F, ∃ W, S i ⊂ W ∧ (S i).Nonempty ∧ Quiet F S W ∧ Quiet F S (W \ S i)) ∨
    ∃ D, Offers F S D := by
  classical
  by_cases hq : ∃ i ∈ F, Quiet F S (S i)
  · exact Or.inl hq
  right
  have hn : ∀ i ∈ F, (S i).Nonempty := by
    intro i hi
    by_contra h
    apply hq
    refine ⟨i,hi,?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact fun _ _ => not_crosses_empty_left _
  let region := (Finset.univ : Rows n).powerset.filter
    (fun W => Quiet F S W ∧ ∃ i ∈ F, S i ⊆ W)
  have hex : region.Nonempty := by
    obtain ⟨i,hi⟩ := hF
    exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      fun _ _ => not_crosses_univ_left _,i,hi,Finset.subset_univ _⟩⟩
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image region Finset.card hex
  obtain ⟨hw,i,hi,hsi⟩ := (Finset.mem_filter.mp hW).2
  have strict : ∀ j ∈ F, S j ⊆ W → S j ⊂ W := by
    intro j hj h
    exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun he => hq ⟨j,hj, he.symm ▸ hw⟩⟩
  by_cases ho : ∃ j ∈ F, S j ⊆ W ∧ Quiet F S (W \ S j)
  · obtain ⟨j,hj,hs,hc⟩ := ho
    exact Or.inl ⟨j,hj,W,strict j hj hs,hn j hj,hw,hc⟩
  right
  let pool := W.powerset.filter (fun R => S i ⊆ R ∧ Virtual F S R ∧ ¬ Quiet F S (W \ R))
  have hp : pool.Nonempty := ⟨S i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsi,
    Finset.Subset.rfl,actual hi,fun h => ho ⟨i,hi,hsi,h⟩⟩⟩
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image pool Finset.card hp
  obtain ⟨hr,hs,hv,hx⟩ := Finset.mem_filter.mp hR
  have hrw := Finset.mem_powerset.mp hr
  have hex' : ∃ j ∈ F, Crosses (W \ R) (S j) := by
    by_contra h
    exact hx (fun j hj h' => h ⟨j,hj,h'⟩)
  obtain ⟨j,hj,hjcr⟩ := hex'
  obtain ⟨x,hx'⟩ := hjcr.1
  obtain ⟨hxw,hxj⟩ := Finset.mem_inter.mp hx'
  obtain ⟨hxx,hxr⟩ := Finset.mem_sdiff.mp hxw
  have ht : S j ⊆ W := by
    rcases (not_crosses_iff _ _).mp (hw _ hj) with h | h | h
    · exact (not_crosses_of_subset (Finset.Subset.trans Finset.sdiff_subset h) hjcr).elim
    · exact h
    · exact (Finset.disjoint_left.mp h hxx hxj).elim
  have hm : (R ∩ S j).Nonempty := by
    obtain ⟨y,hy⟩ := hjcr.2.2
    obtain ⟨hyj,hy'⟩ := Finset.mem_sdiff.mp hy
    exact ⟨y, Finset.mem_inter.mpr ⟨by
      by_contra h
      exact hy' (Finset.mem_sdiff.mpr ⟨ht hyj,h⟩), hyj⟩⟩
  have hr' : R ⊂ W := ⟨hrw,fun h => hxr (h hxx)⟩
  have ht' := strict j hj ht
  have hu : R ∪ S j ⊆ W := Finset.union_subset hrw ht
  have hv' : Virtual F S (R ∪ S j) :=
    fun H hl he h => connected_union hl he (hv H hl he h) (h j hj) hm
  have hc : Quiet F S (W \ (R ∪ S j)) := by
    by_contra h
    have hmem : R ∪ S j ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,
      Finset.Subset.trans hs Finset.subset_union_left,hv',h⟩
    have hle : R = R ∪ S j := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hmem)
    exact hxr (hle.symm ▸ (Finset.mem_union_right R hxj))
  have hneq : R ∪ S j ≠ W := by
    intro he
    apply hjcr.2.1.ne_empty
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro y hy
    obtain ⟨hyw,hyr⟩ := Finset.mem_sdiff.mp hy
    exact (Finset.mem_union.mp (he.symm ▸ hyw)).resolve_left hyr
  have hu' : ¬ Quiet F S (R ∪ S j) := by
    intro h
    have hmem : R ∪ S j ∈ region := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h,i,hi,
        Finset.Subset.trans hs Finset.subset_union_left⟩
    exact hneq (Finset.eq_of_subset_of_card_le hu (hmin _ hmem))
  refine ⟨{W \ R,W \ S j,R ∪ S j}, ?_, ?_, ?_⟩
  · exact Finset.card_le_three
  · intro d h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hx
    · exact fun h => ho ⟨j,hj,ht,h⟩
    · exact hu'
  · intro L hd h
    obtain ⟨B,w⟩ := two_quiet hd h hw hc Finset.sdiff_subset
    let H := insert ∅ (events F S B {W,W \ (R ∪ S j)})
    have hl : Laminar H := w.2.insert (fun _ _ => not_crosses_empty_left _)
    have ha : ∀ a ∈ F, Difference H (S a) := fun a ha =>
      ⟨B a,Finset.mem_insert_of_mem (mem_loss ha),Finset.mem_insert_of_mem (mem_gain ha),
        (w.1 a ha).1⟩
    have hw' : W ∈ H := Finset.mem_insert_of_mem (mem_req (by simp))
    have hc' : W \ (R ∪ S j) ∈ H := Finset.mem_insert_of_mem (mem_req (by simp))
    rcases offer_hit hl hw' hc' (hv _ hl (Finset.mem_insert_self _ _) ha) (ha j hj) hm hr' ht'
      with hh | hh | hh
    · exact ⟨_,Finset.mem_insert_self _ _,with_clade w hh⟩
    · exact ⟨W \ S j,by simp,with_clade w hh⟩
    · exact ⟨R ∪ S j,by simp,with_clade w hh⟩

end PersistentPhylogeny.Hereditary
