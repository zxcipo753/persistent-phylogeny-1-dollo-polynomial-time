module

public import PersistentPhylogeny.Containers

@[expose] public section

/-! A growth order may repeat a support. Two last-expansion searches
suffice, even if the rows of a child are interleaved. First stop at the
first cover of the container. If the preceding deficit is itself a node,
repeat on that preceding union. The new deficit strictly contains a node
it cannot equal or lie in. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {s : Store n m} {W R T D : Rows n}

def Local (M : Bank n m) (s : Store n m) (W X : Rows n) : Prop :=
  ∃ i ∈ assigned M s W, X = support M i

def OpenNode (M : Bank n m) (s : Store n m) (W : Rows n) :=
  W ∈ s.H ∧ (assigned M s W).Nonempty ∧
    ∀ X, Local M s W X → X ∉ s.H ∧ W \ X ∉ s.H

lemma opened (h : W ∈ s.H) (e : (assigned M (rest M s W) W).Nonempty) :
    OpenNode M (rest M s W) W := by
  refine ⟨h,e,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hm
  exact not_or.mp (fun hx => hn (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hl,he⟩,hx⟩))

/-- No proper older subnode can contain the support of an assigned
column. This extends to connected unions. -/
def Wide (s : Store n m) (W U : Rows n) : Prop :=
  U ⊆ W ∧ ∀ d ∈ s.H, U ⊆ d → W ⊆ d

lemma Local.wide (a : Local M s W T) : Wide s W T := by
  obtain ⟨i,hi,rfl⟩ := a
  have e := (Finset.mem_filter.mp hi).2
  rw [← e]
  exact ⟨enclosed _ _,fun _ hd h => least hd h⟩

lemma Local.ne (b : Base M s) (o : OpenNode M s W) (a : Local M s W T) :
    T.Nonempty ∧ T ⊂ W := by
  have hn := (o.2.2 T a).1
  exact ⟨Finset.nonempty_iff_ne_empty.mpr (fun h => hn (h.symm ▸ b.zero)),
    Finset.ssubset_iff_subset_ne.mpr ⟨a.wide.1,fun h => hn (h.symm ▸ o.1)⟩⟩

lemma Local.hit (b : Base M s) (a : Local M s W T) (hd : D ∈ s.H)
    (hs : D ⊂ W) (hm : (D ∩ T).Nonempty) : D ⊆ T := by
  have hw := a.wide
  obtain ⟨i,hi,rfl⟩ := a
  have h := b.quiet _ hd _ (Finset.mem_filter.mp hi).1
  rcases (not_crosses_iff _ _).mp h with r | r | r
  · exact r
  · exact (hs.2 (hw.2 D hd r)).elim
  · exact (hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp r)).elim

def cover (l : List (Rows n)) := l.toFinset.biUnion id

lemma in_cover {l : List (Rows n)} {x : Fin n} :
    x ∈ cover l ↔ ∃ d ∈ l, x ∈ d := by
  simp only [cover,Finset.mem_biUnion,List.mem_toFinset,id_eq]

lemma cover_add (l : List (Rows n)) (x : Rows n) :
    cover (l++[x]) = cover l ∪ x := by
  ext y
  simp only [in_cover,List.mem_append,List.mem_singleton,Finset.mem_union]
  constructor
  · rintro ⟨d,h,hx⟩
    rcases h with hd | rfl
    · exact Or.inl ⟨d,hd,hx⟩
    · exact Or.inr hx
  · rintro (⟨d,h,hx⟩ | hx)
    · exact ⟨d,Or.inl h,hx⟩
    · exact ⟨x,Or.inr rfl,hx⟩

def Chain (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n)) :=
  (∀ T ∈ l, Local M s W T) ∧
    ∀ p T q, l = p ++ T::q → p ≠ [] → (cover p ∩ T).Nonempty

lemma Chain.init {l r : List (Rows n)} (a : Chain M s W (l++r)) : Chain M s W l := by
  refine ⟨fun d hd => a.1 d (List.mem_append_left _ hd),?_⟩
  intro p d q he
  exact a.2 p d (q++r) (by rw [he,List.append_assoc,List.cons_append])

lemma snocInduction {α : Type} {motive : List α → Prop} (l : List α)
    (nil : motive []) (snoc : ∀ l a, motive l → motive (l++[a])) : motive l := by
  suffices ∀ t : List α, motive t.reverse by simpa using this l.reverse
  intro t
  induction t with
  | nil => exact nil
  | cons a t ih => rw [List.reverse_cons]; exact snoc t.reverse a ih

lemma snoc_eq {α : Type} {xs ys : List α} {x y : α}
    (e : xs++[x] = ys++[y]) : xs = ys ∧ x = y := by
  have b := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at b
  exact ⟨by simpa using congrArg List.reverse b.2,b.1⟩

lemma chain_virtual (b : Base M s) (o : OpenNode M s W) (l : List (Rows n))
    (a : Chain M s W l) (hne : l ≠ []) :
    Wide s W (cover l) ∧ (cover l).Nonempty ∧ Virtual s.live (support M) (cover l) := by
  induction l using snocInduction with
  | nil => contradiction
  | snoc l t ih =>
    have ht := a.1 t (by simp)
    have hw := ht.wide
    have hv : Virtual s.live (support M) t := by
      obtain ⟨i,hi,rfl⟩ := ht
      exact actual (Finset.mem_filter.mp hi).1
    rw [cover_add]
    by_cases h : l = []
    · rw [h,show cover ([] : List (Rows n)) = ∅ by simp [cover],Finset.empty_union]
      exact ⟨hw,(ht.ne b o).1,hv⟩
    obtain ⟨hl,_,v⟩ := ih a.init h
    exact ⟨⟨Finset.union_subset hl.1 hw.1,fun _ hd hs =>
      hw.2 _ hd (Finset.Subset.trans Finset.subset_union_right hs)⟩,
      (ht.ne b o).1.mono Finset.subset_union_right,fun H l' e g =>
        connected_union l' e (v H l' e g) (hv H l' e g) (a.2 l t [] rfl h)⟩

structure Order (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n)) : Prop where
  chain : Chain M s W l
  ne : l ≠ []
  closed : ∀ T, Local M s W T → (cover l ∩ T).Nonempty → T ⊆ cover l

lemma component_quiet {l : List (Rows n)} (b : Base M s) (o : OpenNode M s W)
    (a : Order M s W l) : Quiet s.live (support M) (cover l) := by
  have hc := (chain_virtual b o l a.chain a.ne).1.1
  intro i hi hx
  obtain ⟨x,hx'⟩ := hx.1
  obtain ⟨hr,ht⟩ := Finset.mem_inter.mp hx'
  have hw : support M i ⊆ W := by
    rcases (not_crosses_iff _ _).mp (b.quiet _ o.1 i hi) with h | h | h
    · exact (not_crosses_of_subset (Finset.Subset.trans hc h) hx).elim
    · exact h
    · exact (Finset.disjoint_left.mp h (hc hr) ht).elim
  let d := locate s.H (support M i)
  have hd : d ⊆ W := least o.1 hw
  have sub : support M i ⊆ cover l := by
    by_cases e : d = W
    · exact a.closed _ ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩,rfl⟩ hx.1
    obtain ⟨t,hm,hxt⟩ := in_cover.mp hr
    have hp := (a.chain.1 _ hm).hit b (located b (support M i))
      (Finset.ssubset_iff_subset_ne.mpr ⟨hd,e⟩) ⟨x,Finset.mem_inter.mpr ⟨enclosed _ _ ht,hxt⟩⟩
    exact fun y hy => in_cover.mpr ⟨t,hm,hp (enclosed _ _ hy)⟩
  exact not_crosses_of_superset sub hx

/-- Denotation of the first prefix covering a target. The state passed
to the next label is the accumulated union. -/
def cut (U : Rows n) : Rows n → List (Rows n) → Rows n × Rows n
  | R, [] => (R,∅)
  | R, t::ts => if U ⊆ R ∪ t then (R,t) else cut U (R ∪ t) ts

lemma cut_aux (U : Rows n) (pre tail : List (Rows n))
    (hmiss : ¬ U ⊆ cover pre) (h : U ⊆ cover (pre++tail)) :
    ∃ p t q, pre++tail = p++t::q ∧ cut U (cover pre) tail = (cover p,t) ∧
      ¬ U ⊆ cover p ∧ U ⊆ cover p ∪ t := by
  induction tail generalizing pre with
  | nil => rw [List.append_nil] at h; contradiction
  | cons t ts ih =>
    rw [cut]
    split
    next h' => exact ⟨pre,t,ts,rfl,rfl,hmiss,h'⟩
    next h' =>
      rw [← cover_add,show pre++t::ts = (pre++[t])++ts by simp]
      exact ih _ (by rw [cover_add]; exact h') (by simpa using h)

lemma cut_spec (U : Rows n) (l : List (Rows n))
    (hp : U.Nonempty) (h : U ⊆ cover l) :
    ∃ p t q, l = p++t::q ∧ cut U ∅ l = (cover p,t) ∧
      ¬ U ⊆ cover p ∧ U ⊆ cover p ∪ t := by
  have he : cover ([] : List (Rows n)) = ∅ := by simp [cover]
  have hn : ¬ U ⊆ cover [] := by
    obtain ⟨x,hx⟩ := hp
    rw [he]
    exact fun hh => Finset.notMem_empty _ (hh hx)
  simpa only [he,List.nil_append] using cut_aux U [] l hn h

def Refinements (M : Bank n m) (s : Store n m) (choices : List (Rows n)) :=
  choices.length ≤ 3 ∧
  (∀ d ∈ choices, d ∉ s.H ∧ Saturated M d) ∧
  ∀ L, Downward s.live L → Possible M L s →
    ∃ d ∈ choices, Forced M L s [d]

def triple (W R T : Rows n) :=
  if R ∪ T = W then [W \ R,W \ T] else [W \ R,W \ T,R ∪ T]

lemma chain_sat (M : Bank n m) (s : Store n m) (W : Rows n) {l : List (Rows n)}
    (h : Chain M s W l) : Saturated M (cover l) := by
  intro x y he hx
  obtain ⟨u,hu,hm⟩ := in_cover.mp hx
  obtain ⟨i,_,rfl⟩ := h.1 _ hu
  exact in_cover.mpr ⟨_,hu,column M i _ _ he hm⟩

lemma clade_forced {B : Fin m → Rows n} {L : Rule (Fin m) n}
    (a : Witness s.live (support M) s.H L B)
    (h : D ∈ events s.live (support M) B s.H) : Forced M L s [D] := by
  refine ⟨B,a.1,a.2.mono (events_le ?_ (fun _ hi => mem_gain hi) (fun _ hi => mem_loss hi))⟩
  intro d hd
  rcases Finset.mem_union.mp hd with hh | hh
  · exact mem_req hh
  · have e : d = D := by simpa using hh
    exact e.symm ▸ h

lemma full_hit {H : Family n} (hl : Laminar H) (hw : W ∈ H)
    (hr : Difference H R) (ht : Difference H T) (hm : (R ∩ T).Nonempty)
    (hs : R ⊂ W) (hs' : T ⊂ W) (eq : R ∪ T = W) :
    W \ R ∈ H ∨ W \ T ∈ H := by
  obtain ⟨b,hb,hg,hd⟩ := hr
  obtain ⟨c,hc,hf,hj⟩ := ht
  have h₁ := gain_in_region hl hw hg hb hd (hm.mono Finset.inter_subset_left) hs
  have h₂ := gain_in_region hl hw hf hc hj (hm.mono Finset.inter_subset_right) hs'
  rcases (not_crosses_iff _ _).mp (hl _ hg _ hf) with h | h | h
  · have hu : T ∪ c = W := Finset.Subset.antisymm h₂ (by
      rw [← eq]
      exact Finset.union_subset (Finset.Subset.trans Finset.subset_union_left h)
        Finset.subset_union_left)
    exact Or.inr (loss_eq hj hu ▸ hc)
  · have hu : R ∪ b = W := Finset.Subset.antisymm h₁ (by
      rw [← eq]
      exact Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans Finset.subset_union_left h))
    exact Or.inl (loss_eq hd hu ▸ hb)
  · obtain ⟨x,hx⟩ := hm
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hx
    exact (Finset.disjoint_left.mp h (Finset.mem_union_left _ u) (Finset.mem_union_left _ v)).elim

end PersistentPhylogeny.Run
