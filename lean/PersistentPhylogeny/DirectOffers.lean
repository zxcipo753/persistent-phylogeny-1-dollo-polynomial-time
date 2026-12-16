module

public import PersistentPhylogeny.Offers

@[expose] public section

/-! A constructive short list. No search over sets of rows is needed.
The first growth loop computes the least quiet superset of a column.
The second stops just as the complement of a connected union becomes quiet. -/
namespace PersistentPhylogeny.Direct

open Hereditary

variable {m n : ℕ}

def cheapest (F : Finset (Fin m)) (price : Fin m → ℕ) (h : F.Nonempty) : Fin m :=
  let c := (F.image price).min' (h.image price)
  let T := F.filter (fun i => price i = c)
  have ht : T.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem (F.image price) (h.image price))
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  T.min' ht

lemma cheapest_spec (F : Finset (Fin m)) (price : Fin m → ℕ) (h : F.Nonempty) :
    cheapest F price h ∈ F ∧ ∀ i ∈ F, price (cheapest F price h) ≤ price i := by
  have hx : cheapest F price h ∈
      F.filter (fun i => price i = (F.image price).min' (h.image price)) := by
    unfold cheapest
    exact Finset.min'_mem _ _
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  exact ⟨ha,fun i hi => hb.trans_le (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))⟩

variable (F : Finset (Fin m)) (S : Fin m → Rows n)

def blockers (R : Rows n) := F.filter (fun i => Crosses R (S i))

lemma quiet_iff (R : Rows n) : Quiet F S R ↔ ¬ (blockers F S R).Nonempty := by
  constructor
  · rintro h ⟨j,hj⟩
    exact h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  · exact fun h j hj hx => h ⟨j,Finset.mem_filter.mpr ⟨hj,hx⟩⟩

def hull : ℕ → Rows n → Rows n
  | 0, R => R
  | k+1, R =>
    if h : (blockers F S R).Nonempty then
      hull k (R ∪ S ((blockers F S R).min' h))
    else R

lemma row_limit (R : Rows n) : R.card ≤ n := by
  simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ R)

lemma increase {R T : Rows n} (h : (T \ R).Nonempty) : R.card < (R ∪ T).card := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨ht,hr⟩ := Finset.mem_sdiff.mp hx
  exact Finset.card_lt_card ⟨Finset.subset_union_left,fun hs => hr (hs (Finset.mem_union_right R ht))⟩

lemma hull_spec (k : ℕ) (R : Rows n) (hk : n < R.card + k) :
    R ⊆ hull F S k R ∧ Quiet F S (hull F S k R) ∧
      ∀ W, Quiet F S W → R ⊆ W → hull F S k R ⊆ W := by
  induction k generalizing R with
  | zero => have := row_limit R; omega
  | succ k ih =>
    rw [hull]
    split
    next h =>
      let j := (blockers F S R).min' h
      have hj : j ∈ blockers F S R := Finset.min'_mem _ _
      obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
      have hg := increase hx.2.2
      obtain ⟨hs,hq,hl⟩ := ih (R ∪ S j) (by omega)
      refine ⟨Finset.Subset.trans Finset.subset_union_left hs,hq,?_⟩
      intro W hw hr
      apply hl W hw
      apply Finset.union_subset hr
      rcases (not_crosses_iff _ _).mp (hw j hj) with H | H | H
      · exact (not_crosses_of_subset (Finset.Subset.trans hr H) hx).elim
      · exact H
      · obtain ⟨x,hx⟩ := hx.1
        obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
        exact (Finset.disjoint_left.mp H (hr ha) hb).elim
    next h => exact ⟨Finset.Subset.rfl,(quiet_iff F S R).mpr h,fun _ _ h' => h'⟩

def region (i : Fin m) : Rows n := hull F S (n+1) (S i)

lemma region_spec (i : Fin m) :
    S i ⊆ region F S i ∧ Quiet F S (region F S i) ∧
      ∀ W, Quiet F S W → S i ⊆ W → region F S i ⊆ W :=
  hull_spec F S _ _ (by omega)

inductive Action (m n : ℕ) where
  | drop (i : Fin m)
  | query (i : Fin m) (W : Rows n)
  | choices (a b c : Rows n)

def triple (a b c : Rows n) (j : Fin 3) : Rows n :=
  if j = 0 then a else if j = 1 then b else c

def Good : Action m n → Prop
  | .drop i => i ∈ F ∧ Quiet F S (S i)
  | .query i W => i ∈ F ∧ S i ⊂ W ∧ (S i).Nonempty ∧ Quiet F S W ∧ Quiet F S (W \ S i)
  | .choices a b c => Offers F S {a,b,c}

def enlarge (i : Fin m) (W : Rows n) : ℕ → Rows n → Action m n
  | 0, _ => .drop i
  | k+1, R =>
    if h : (blockers F S (W \ R)).Nonempty then
      let j := (blockers F S (W \ R)).min' h
      let U := R ∪ S j
      if (blockers F S (W \ S j)).Nonempty then
        if (blockers F S (W \ U)).Nonempty then enlarge i W k U
        else .choices (W \ R) (W \ S j) U
      else .query j W
    else .query i W

def choose (h : F.Nonempty) : Action m n :=
  let T := F.filter (fun i => ¬ (blockers F S (S i)).Nonempty)
  if ht : T.Nonempty then .drop (T.min' ht)
  else
    let i := F.min' h
    let W := region F S i
    if (blockers F S (W \ S i)).Nonempty then enlarge F S i W (n+1) (S i)
    else .query i W

lemma finish_offer {W R T : Rows n} (hw : Quiet F S W) (hc : Quiet F S (W \ (R ∪ T)))
    (hr : Virtual F S R) (ht : Virtual F S T) (hm : (R ∩ T).Nonempty)
    (hs : R ⊂ W) (ht' : T ⊂ W) (hx : ¬ Quiet F S (W \ R))
    (hy : ¬ Quiet F S (W \ T)) (hz : ¬ Quiet F S (R ∪ T)) :
    Offers F S {W \ R,W \ T,R ∪ T} := by
  refine ⟨Finset.card_le_three,?_,?_⟩
  · intro d h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  · intro L hd h
    obtain ⟨B,w⟩ := two_quiet hd h hw hc Finset.sdiff_subset
    let H := insert ∅ (events F S B {W,W \ (R ∪ T)})
    have hl : Laminar H := w.2.insert (fun _ _ => not_crosses_empty_left _)
    have ha : ∀ a ∈ F, Difference H (S a) := fun a ha =>
      ⟨B a,Finset.mem_insert_of_mem (mem_loss ha),Finset.mem_insert_of_mem (mem_gain ha),
        (w.1 a ha).1⟩
    have hw' : W ∈ H := Finset.mem_insert_of_mem (mem_req (by simp))
    have hc' : W \ (R ∪ T) ∈ H := Finset.mem_insert_of_mem (mem_req (by simp))
    have he : ∅ ∈ H := Finset.mem_insert_self _ _
    rcases offer_hit hl hw' hc' (hr H hl he ha) (ht H hl he ha) hm hs ht' with hh | hh | hh
    · exact ⟨_,Finset.mem_insert_self _ _,with_clade w hh⟩
    · exact ⟨W \ T,by simp,with_clade w hh⟩
    · exact ⟨R ∪ T,by simp,with_clade w hh⟩

lemma enlarge_spec (i : Fin m) (W : Rows n) (hw : Quiet F S W)
    (hmn : ∀ A, Quiet F S A → S i ⊆ A → W.card ≤ A.card)
    (strict : ∀ j ∈ F, S j ⊆ W → S j ⊂ W ∧ (S j).Nonempty)
    (k : ℕ) (R : Rows n) (hs : S i ⊆ R) (hr : R ⊆ W) (hv : Virtual F S R)
    (hx : (blockers F S (W \ R)).Nonempty) (hk : n < R.card + k) :
    Good F S (enlarge F S i W k R) := by
  induction k generalizing R with
  | zero => have := row_limit R; omega
  | succ k ih =>
    let j := (blockers F S (W \ R)).min' hx
    have hj : j ∈ blockers F S (W \ R) := Finset.min'_mem _ _
    obtain ⟨hj,hcross⟩ := Finset.mem_filter.mp hj
    obtain ⟨x,hxx⟩ := hcross.1
    obtain ⟨hxw,hxj⟩ := Finset.mem_inter.mp hxx
    obtain ⟨hxx,hxr⟩ := Finset.mem_sdiff.mp hxw
    have ht : S j ⊆ W := by
      rcases (not_crosses_iff _ _).mp (hw _ hj) with h | h | h
      · exact (not_crosses_of_subset (Finset.Subset.trans Finset.sdiff_subset h) hcross).elim
      · exact h
      · exact (Finset.disjoint_left.mp h hxx hxj).elim
    have hm : (R ∩ S j).Nonempty := by
      obtain ⟨y,hy⟩ := hcross.2.2
      obtain ⟨hyj,hy'⟩ := Finset.mem_sdiff.mp hy
      exact ⟨y,Finset.mem_inter.mpr ⟨by
        by_contra h
        exact hy' (Finset.mem_sdiff.mpr ⟨ht hyj,h⟩),hyj⟩⟩
    have hu : R ∪ S j ⊆ W := Finset.union_subset hr ht
    have hlt := increase (R := R) (T := S j) ⟨x,Finset.mem_sdiff.mpr ⟨hxj,hxr⟩⟩
    simp only [enlarge, hx, ↓reduceDIte]
    change Good F S (if (blockers F S (W \ S j)).Nonempty then
        if (blockers F S (W \ (R ∪ S j))).Nonempty then enlarge F S i W k (R ∪ S j)
        else .choices (W \ R) (W \ S j) (R ∪ S j) else .query j W)
    split
    next hy =>
      split
      next h =>
        exact ih _ (Finset.Subset.trans hs Finset.subset_union_left) hu
          (fun H hl he ha => connected_union hl he (hv H hl he ha) (ha j hj) hm) h (by omega)
      next h =>
        refine finish_offer F S hw ((quiet_iff F S _).mpr h) hv (actual hj) hm
          ⟨hr,fun z => hxr (z hxx)⟩ (strict j hj ht).1
          (fun z => (quiet_iff F S _).mp z hx) (fun z => (quiet_iff F S _).mp z hy) ?_
        intro hq
        have eq := Finset.eq_of_subset_of_card_le hu
          (hmn _ hq (Finset.Subset.trans hs Finset.subset_union_left))
        apply hcross.2.1.ne_empty
        apply Finset.sdiff_eq_empty_iff_subset.mpr
        intro y hyy
        obtain ⟨hyw,hyr⟩ := Finset.mem_sdiff.mp hyy
        exact (Finset.mem_union.mp (eq.symm ▸ hyw)).resolve_left hyr
    next hy =>
      exact ⟨hj,(strict j hj ht).1,(strict j hj ht).2,hw,(quiet_iff F S _).mpr hy⟩

theorem direct_offers (h : F.Nonempty) : Good F S (choose F S h) := by
  unfold choose
  dsimp only
  split
  next ht =>
    have hx := Finset.mem_filter.mp (Finset.min'_mem _ ht)
    exact ⟨hx.1,(quiet_iff F S _).mpr hx.2⟩
  next ht =>
    let i := F.min' h
    let W := region F S i
    have hi : i ∈ F := Finset.min'_mem _ h
    obtain ⟨hsi,hw,_⟩ := region_spec F S i
    have strict : ∀ j ∈ F, S j ⊆ W → S j ⊂ W ∧ (S j).Nonempty := by
      intro j hj hsub
      have hq : ¬ Quiet F S (S j) := fun q =>
        ht ⟨j,Finset.mem_filter.mpr ⟨hj,(quiet_iff F S _).mp q⟩⟩
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hq (he.symm ▸ hw)⟩,?_⟩
      by_contra he
      apply hq
      rw [Finset.not_nonempty_iff_eq_empty.mp he]
      exact fun _ _ => not_crosses_empty_left _
    split
    next hx =>
      exact enlarge_spec F S i W hw
        (fun A ha hsi' => Finset.card_le_card ((region_spec F S i).2.2 A ha hsi'))
        strict _ _ Finset.Subset.rfl hsi (actual hi) hx (by omega)
    next hx =>
      exact ⟨hi,(strict i hi hsi).1,(strict i hi hsi).2,hw,(quiet_iff F S _).mpr hx⟩

end PersistentPhylogeny.Direct
