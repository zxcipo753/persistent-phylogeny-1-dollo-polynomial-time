module

public import PersistentPhylogeny.Offers
public import PersistentPhylogeny.Components

@[expose] public section

namespace PersistentPhylogeny.Ordinary

open Hereditary

variable {n : ℕ} {P R Q K q P' R' : Family n} {W V S : Rows n}

def Separated (E : Family n) (V : Rows n) : Prop :=
  ∀ e ∈ E, e ⊆ V ∨ Disjoint e V

lemma whole {E : Family n} (hv : Separated E V) (hw : W ∈ activeComponents E) :
    W ⊆ V ∨ Disjoint W V := by
  by_cases h : (W ∩ V).Nonempty
  · left
    by_contra h'
    have hn : (W \ (W ∩ V)).Nonempty := by
      by_contra he
      exact h' (Finset.Subset.trans
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp he))
        Finset.inter_subset_right)
    obtain ⟨e,he,⟨x,hx⟩,⟨y,hy⟩⟩ := component_cut_edge hw Finset.inter_subset_left h hn
    obtain ⟨hxe,hx'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxw,hxv⟩ := Finset.mem_inter.mp hx'
    obtain ⟨hye,hny⟩ := Finset.mem_sdiff.mp hy
    rcases hv e he with hen | hed
    · rcases edge_subset_or_disjoint_activeComponent hw he with hs | hd
      · exact hny (Finset.mem_inter.mpr ⟨hs hye,hen hye⟩)
      · exact Finset.disjoint_left.mp hd hxe hxw
    · exact Finset.disjoint_left.mp hed hxe hxv
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))

def reds (R : Family n) (W S : Rows n) : Family n :=
  if (W \ S).Nonempty then insert (W \ S) R else R

/-- A trace permits arbitrary interleavings of universal deletions and
gains from the signature. Already cleared black labels require no move. -/
inductive Trace (q : Family n) : Family n → Family n → Family n → Family n → Prop
  | done (P R : Family n) : Trace q P R P R
  | red {P R : Family n} {W : Rows n} {P' R' : Family n} : W ∈ R → W ∈ activeComponents (P ∪ R) →
      Trace q P (R.erase W) P' R' → Trace q P R P' R'
  | black {P R : Family n} {W : Rows n} {P' R' : Family n} : W ∈ P → W ∈ activeComponents (P ∪ R) →
      Trace q (P.erase W) R P' R' → Trace q P R P' R'
  | gain {P R : Family n} {W S : Rows n} {P' R' : Family n} : S ∈ q → S ∈ P → S.Nonempty →
      W ∈ activeComponents (P ∪ R) → S ⊆ W →
      Trace q (P.erase S) (reds R W S) P' R' → Trace q P R P' R'

lemma Trace.sound (h : Trace q P R P' R') (hp : Phi P' R') : Phi P R := by
  induction h with
  | done => exact hp
  | red hr hw _ ih => exact (lemma5_ii_red hr hw).mpr (ih hp)
  | black hb hw _ ih => exact (lemma5_ii_black hb hw).mpr (ih hp)
  | @gain p r w s _ _ _ hs hn hw hsw _ ih =>
    obtain ⟨ho,b,hb,_⟩ := (lemma5_iv_global hw hs hn hsw).mp (ih hp)
    apply (lemma5_i_components p r).mpr
    intro v hv
    by_cases he : v = w
    · subst v
      exact ⟨b,hb⟩
    · exact ho v hv he

def Follows (W : Rows n) (K q : Family n) (B : Rows n → Rows n) (P R : Family n) : Prop :=
  (∀ e ∈ P ∪ R, e ⊆ W) ∧
  (∀ s ∈ P, Disjoint (B s) s ∧ s ∪ B s ∈ K ∧ B s ∈ K ∧ (s ∈ q → s ∪ B s = W)) ∧
  (∀ d ∈ R, ∃ X ∈ K, ∃ V, Separated (P ∪ R) V ∧ d = X ∩ V)

variable {B : Rows n → Rows n}

lemma Follows.mono (h : Follows W K q B P R) (hp : P' ⊆ P) (hr : R' ⊆ R) :
    Follows W K q B P' R' := by
  have hs := Finset.union_subset_union hp hr
  refine ⟨fun _ he => h.1 _ (hs he),fun _ he => h.2.1 _ (hp he),?_⟩
  intro d hd
  obtain ⟨X,hX,V,hv,he⟩ := h.2.2 d (hr hd)
  exact ⟨X,hX,V,fun _ he' => hv _ (hs he'),he⟩

lemma Follows.gain (h : Follows W K q B P R) (hq : S ∈ q) (hs : S ∈ P)
    (hv : V ∈ activeComponents (P ∪ R)) :
    Follows W K q B (P.erase S) (reds R V S) := by
  have hvw : V ⊆ W := by
    rcases whole (V := W) (fun _ he => Or.inl (h.1 _ he)) hv with h' | h'
    · exact h'
    obtain ⟨_,e,he,⟨x,hx⟩,hes⟩ := activeComponents_nonempty_mem hv
    exact (Finset.disjoint_left.mp h' (hes hx) (h.1 e he hx)).elim
  have hr : ∀ d ∈ reds R V S, d = V \ S ∨ d ∈ R := by
    intro d hd
    unfold reds at hd
    split at hd
    · exact Finset.mem_insert.mp hd
    · exact Or.inr hd
  have sub : ∀ e ∈ P.erase S ∪ reds R V S, e = V \ S ∨ e ∈ P ∪ R := by
    intro e he
    rcases Finset.mem_union.mp he with hp | h'
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_of_mem_erase hp))
    · exact (hr e h').imp_right (fun h'' => Finset.mem_union_right _ h'')
  refine ⟨?_,fun _ he => h.2.1 _ (Finset.mem_of_mem_erase he),?_⟩
  · intro e he
    rcases sub e he with rfl | h'
    · exact Finset.Subset.trans Finset.sdiff_subset hvw
    · exact h.1 _ h'
  intro d hd
  rcases hr _ hd with rfl | hd'
  · obtain ⟨hdj,_,hb,ha⟩ := h.2.1 S hs
    refine ⟨B S,hb,V,?_,?_⟩
    · intro e he
      rcases sub _ he with rfl | he'
      · exact Or.inl Finset.sdiff_subset
      · exact edge_subset_or_disjoint_activeComponent hv he'
    · rw [loss_eq hdj (ha hq)]
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      exact ⟨fun hx => ⟨⟨hvw hx.1,hx.2⟩,hx.1⟩,fun hx => ⟨hx.2,hx.1.2⟩⟩
  · obtain ⟨X,hX,U,hu,he⟩ := h.2.2 d hd'
    refine ⟨X,hX,U,?_,he⟩
    intro e hej
    rcases sub _ hej with rfl | he'
    · rcases whole hu hv with h' | h'
      · exact Or.inl (Finset.Subset.trans Finset.sdiff_subset h')
      · exact Or.inr (Disjoint.mono_left Finset.sdiff_subset h')
    · exact hu _ he'

lemma Follows.feasible (h : Follows W K q B P R) (hl : Laminar K) : Phi P R := by
  apply (lemma5_i_components _ _).mpr
  intro U hu
  refine ⟨fun s => B s ∩ U, fun s hs =>
    Disjoint.mono_left Finset.inter_subset_left (h.2.1 s (Finset.mem_filter.mp hs).1).1,
    (hl.restrict U).mono ?_⟩
  intro X hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr,⟨x,hx⟩,hs⟩ := Finset.mem_filter.mp hx
      obtain ⟨Y,hy,V,hv,rfl⟩ := h.2.2 _ hr
      rcases whole hv hu with h' | h'
      · refine Finset.mem_image.mpr ⟨Y,hy,?_⟩
        exact Finset.Subset.antisymm
          (fun _ a => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp a).1,h' (Finset.mem_inter.mp a).2⟩)
          (fun _ a => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp a).1,hs a⟩)
      · exact (Finset.disjoint_left.mp h' (hs hx) (Finset.mem_inter.mp hx).2).elim
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp,_,hsu⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_image.mpr ⟨_,(h.2.1 s hp).2.1,?_⟩
      rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hsu]
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,(h.2.1 s (Finset.mem_filter.mp hs).1).2.2.1,rfl⟩

theorem Trace.preserve (ht : Trace q P R P' R') (h : Follows W K q B P R)
    (hl : Laminar K) : Phi P' R' := by
  induction ht with
  | done => exact h.feasible hl
  | red _ _ _ ih => exact ih (h.mono Finset.Subset.rfl (Finset.erase_subset _ _))
  | black _ _ _ ih => exact ih (h.mono (Finset.erase_subset _ _) Finset.Subset.rfl)
  | gain hq hs _ hv _ _ ih => exact ih (h.gain hq hs hv)

def AllOrders (q P R : Family n) : Prop :=
  ∀ P' R', Trace q P R P' R' → Phi P' R'

lemma all_orders (hc : IsCompletion P R B) (hp : ∀ s ∈ P, s ⊆ W)
    (hr : ∀ d ∈ R, d ⊆ W) (hq : ∀ s ∈ q, s ∪ B s = W)
    (hP : P' ⊆ P) (hR : R' ⊆ R) : AllOrders q P' R' := by
  let E := R ∪ P.image (fun s => s ∪ B s) ∪ P.image B
  have h : Follows W E q B P R := by
    refine ⟨?_,?_,?_⟩
    · intro e he
      exact (Finset.mem_union.mp he).elim (hp e) (hr e)
    · intro s hs
      exact ⟨hc.1 s hs,Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s,hs,rfl⟩)),Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s,hs,rfl⟩),hq s⟩
    · intro d hd
      exact ⟨d,Finset.mem_union_left _ (Finset.mem_union_left _ hd),Finset.univ,
        fun _ _ => Or.inl (Finset.subset_univ _),by simp⟩
  exact fun _ _ ht => ht.preserve (h.mono hP hR) hc.2

def Bare (P R : Family n) (x : Fin n) : Prop := ∀ s ∈ P ∪ R, x ∉ s

lemma Trace.isolate {x : Fin n} (ht : Trace q P R P' R')
    (hb : ∀ s ∈ P, x ∈ s → s ∈ q) (hr : ∀ d ∈ R, x ∉ d)
    (ha : ∀ s ∈ q, x ∈ s) (hend : Disjoint P' q) : Bare P' R' x := by
  induction ht with
  | done =>
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact fun hx => Finset.disjoint_left.mp hend hs (hb s hs hx)
    · exact hr s hs
  | red _ _ _ ih =>
    exact ih hb (fun _ hd => hr _ (Finset.mem_of_mem_erase hd)) hend
  | black _ _ _ ih =>
    exact ih (fun _ hs => hb _ (Finset.mem_of_mem_erase hs)) hr hend
  | gain hq _ _ _ _ _ ih =>
    refine ih (fun _ hs => hb _ (Finset.mem_of_mem_erase hs)) ?_ hend
    intro d hd
    unfold reds at hd
    split at hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact fun hx => (Finset.mem_sdiff.mp hx).2 (ha _ hq)
      · exact hr _ hd
    · exact hr _ hd

def Safe (P : Family n) (W : Rows n) (x : Fin n) : Prop :=
  let q := ordinarySignature P x
  x ∈ W ∧ q.Nonempty ∧
  (∀ y ∈ W, (ordinarySignature P y).Nonempty → ordinarySignature P y ⊆ q →
    ordinarySignature P y = q) ∧
  ∀ P' R', Trace q (maximalSupports P) ∅ P' R' → Disjoint P' q →
    Bare P' R' x ∧ HasRedBlackReduction P' R'

theorem safety (hw : W ∈ activeComponents (P ∪ R))
    (hp : W ∉ restrictEdges P W) (hr : W ∉ restrictEdges R W)
    (h : Phi (restrictEdges P W) (restrictEdges R W)) :
    ∃ x, Safe (restrictEdges P W) W x ∧
      AllOrders (ordinarySignature (restrictEdges P W) x) (restrictEdges P W) (restrictEdges R W) := by
  obtain ⟨b,hb,_,x,hx,hq,hmin,hgain⟩ := lemma7_ordinary_source hw hp hr h
  have all : ∀ {p r : Family n}, p ⊆ restrictEdges P W → r ⊆ restrictEdges R W →
      AllOrders (ordinarySignature (restrictEdges P W) x) p r :=
    fun hp' hr' => all_orders hb (fun _ hs => (Finset.mem_filter.mp hs).2.2)
      (fun _ hd => (Finset.mem_filter.mp hd).2.2) hgain hp' hr'
  refine ⟨x,⟨hx,hq,hmin,?_⟩,all Finset.Subset.rfl Finset.Subset.rfl⟩
  intro p r ht hend
  have hs : maximalSupports (restrictEdges P W) ⊆ restrictEdges P W := Finset.filter_subset _ _
  exact ⟨ht.isolate (fun _ hs' hx' => Finset.mem_filter.mpr ⟨hs',hx'⟩)
    (fun _ hd => (Finset.notMem_empty _ hd).elim)
    (fun _ h' => (Finset.mem_filter.mp h').2) hend,
    (corollary6_red_black_reduction p r).mpr (all hs (Finset.empty_subset _) p r ht)⟩

lemma Trace.decreases (ht : Trace q P R P' R') (hne : q.Nonempty)
    (hs : q ⊆ P) (hend : Disjoint P' q) :
    2 * P'.card + R'.card < 2 * P.card + R.card := by
  have general : ∀ p r p' r' : Family n, Trace q p r p' r' →
      2 * p'.card + r'.card ≤ 2 * p.card + r.card := by
    intro p r p' r' h
    induction h with
    | done => exact le_rfl
    | red hr _ _ ih =>
      have he := Finset.card_erase_add_one hr
      omega
    | black hb _ _ ih =>
      have he := Finset.card_erase_add_one hb
      omega
    | @gain p r w s _ _ _ hp _ _ _ _ ih =>
      have he := Finset.card_erase_add_one hp
      unfold reds at ih
      have hle := Finset.card_insert_le (w \ s) r
      split at ih <;> omega
  have strictGain : ∀ {p r p' r' : Family n} {s w : Rows n}, s ∈ p →
      Trace q (p.erase s) (reds r w s) p' r' →
      2 * p'.card + r'.card < 2 * p.card + r.card := by
    intro p r p' r' s w hp t
    have h := general _ _ _ _ t
    have he := Finset.card_erase_add_one hp
    unfold reds at h
    have hle := Finset.card_insert_le (w \ s) r
    split at h <;> omega
  cases ht with
  | done =>
    obtain ⟨s,h⟩ := hne
    exact (Finset.disjoint_left.mp hend (hs h) h).elim
  | red hr _ t =>
    have h := general _ _ _ _ t
    have he := Finset.card_erase_add_one hr
    omega
  | black hb _ t =>
    have h := general _ _ _ _ t
    have he := Finset.card_erase_add_one hb
    omega
  | gain _ hp _ _ _ t => exact strictGain hp t

lemma can_finish (q P R : Family n) (hn : ∀ s ∈ P, s.Nonempty) :
    ∃ p r, Trace q P R p r ∧ Disjoint p q := by
  induction h : P.card using Nat.strong_induction_on generalizing P R with
  | h k ih =>
    by_cases he : Disjoint P q
    · exact ⟨P,R,.done _ _,he⟩
    obtain ⟨s,hs,hq⟩ := Finset.not_disjoint_iff.mp he
    have hne := hn s hs
    have hmem : s ∈ P ∪ R := Finset.mem_union_left _ hs
    obtain ⟨x,hx⟩ := hne
    have hlt : (P.erase s).card < k := by
      rw [← h]
      exact Finset.card_erase_lt_of_mem hs
    obtain ⟨p,r,t,hpr⟩ := ih _ hlt (P.erase s) (reds R (componentOf (P ∪ R) x) s)
      (fun _ ha => hn _ (Finset.mem_of_mem_erase ha)) rfl
    exact ⟨p,r,.gain hq hs ⟨x,hx⟩ (mem_activeComponents_of_edge hmem hx)
      (edge_subset_componentOf hmem hx) t,hpr⟩

/-- Full retries are disjunction over the safe sources at the *original*
state. Components are conjoined. Requiring success for every completed
batch of the selected signature makes the order explicit. -/
def stage (f : Family n → Family n → Prop) (P R : Family n) : Prop :=
  ∀ W ∈ activeComponents (P ∪ R),
    if W ∈ R then f P (R.erase W) else
    if W ∈ P then f (P.erase W) R else
    ∃ x, Safe (restrictEdges P W) W x ∧
      ∀ p r, Trace (ordinarySignature (restrictEdges P W) x) (restrictEdges P W)
        (restrictEdges R W) p r →
        Disjoint p (ordinarySignature (restrictEdges P W) x) → f p r

def retry (k : ℕ) : Family n → Family n → Prop :=
  Nat.rec (motive := fun _ => Family n → Family n → Prop) (fun _ _ => False)
    (fun _ f => stage f) k

theorem retry_iff (k : ℕ) (P R : Family n) (hk : 2 * P.card + R.card < k) :
    retry k P R ↔ Phi P R := by
  induction k generalizing P R with
  | zero => omega
  | succ k ih =>
    change stage (retry k) P R ↔ Phi P R
    have hr : ∀ W ∈ R, retry k P (R.erase W) ↔ Phi P (R.erase W) := by
      intro W hw
      have h := Finset.card_erase_add_one hw
      exact ih _ _ (by omega)
    have hp : ∀ W ∈ P, retry k (P.erase W) R ↔ Phi (P.erase W) R := by
      intro W hw
      have h := Finset.card_erase_add_one hw
      exact ih _ _ (by omega)
    have ht : ∀ W x p r, Safe (restrictEdges P W) W x →
        Trace (ordinarySignature (restrictEdges P W) x) (restrictEdges P W) (restrictEdges R W) p r →
        Disjoint p (ordinarySignature (restrictEdges P W) x) → (retry k p r ↔ Phi p r) := by
      intro W x p r hs t he
      have hsub : ordinarySignature (restrictEdges P W) x ⊆ restrictEdges P W :=
        fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      have hlt := t.decreases hs.2.1 hsub he
      have a := Finset.card_le_card (restrictEdges_subset P W)
      have b := Finset.card_le_card (restrictEdges_subset R W)
      exact ih _ _ (by omega)
    constructor
    · intro h
      apply (lemma5_i_components P R).mpr
      intro W hw
      have hh := h W hw
      split at hh
      next hw' =>
        exact (lemma5_i_components P R).mp
          ((lemma5_ii_red hw' hw).mpr ((hr W hw').mp hh)) W hw
      next =>
        split at hh
        next hw' =>
          exact (lemma5_i_components P R).mp
            ((lemma5_ii_black hw' hw).mpr ((hp W hw').mp hh)) W hw
        next =>
          obtain ⟨x,hs,hall⟩ := hh
          obtain ⟨p,r,t,he⟩ := can_finish (ordinarySignature (restrictEdges P W) x)
            (restrictEdges P W) (restrictEdges R W) (fun _ ha => (Finset.mem_filter.mp ha).2.1)
          exact t.sound ((ht W x p r hs t he).mp (hall p r t he))
    · intro h W hw
      split
      next hw' => exact (hr W hw').mpr ((lemma5_ii_red hw' hw).mp h)
      next hnr =>
        split
        next hw' => exact (hp W hw').mpr ((lemma5_ii_black hw' hw).mp h)
        next hnp =>
          obtain ⟨x,hs,hall⟩ := safety hw
            (fun he => hnp (Finset.mem_filter.mp he).1)
            (fun he => hnr (Finset.mem_filter.mp he).1) ((lemma5_i_components _ _).mp h W hw)
          exact ⟨x,hs,fun p r t he => (ht W x p r hs t he).mpr (hall p r t)⟩

theorem full_retries (P R : Family n) :
    retry (2 * P.card + R.card + 1) P R ↔ HasRedBlackReduction P R := by
  exact (retry_iff _ P R (Nat.lt_succ_self _)).trans (corollary6_red_black_reduction P R).symm

end PersistentPhylogeny.Ordinary
