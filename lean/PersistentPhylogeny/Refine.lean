module

public import PersistentPhylogeny.Growth

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ} {M : Bank n m} {s : Store n m} {W R T : Rows n}

lemma triple_ok (b : Base M s) (o : OpenNode M s W)
    (r : Wide s W R) (sr : Saturated M R) (v : Virtual s.live (support M) R)
    (t : Local M s W T) (hm : (R ∩ T).Nonempty)
    (fresh : W \ R ∉ s.H) (last : W \ (R ∪ T) ∈ s.H) :
    Refinements M s (triple W R T) := by
  have hs := (t.ne b o).2
  have hr : R ⊂ W := ⟨r.1,fun h =>
    fresh ((Finset.sdiff_eq_empty_iff_subset.mpr h).symm ▸ b.zero)⟩
  have ht := (o.2.2 T t).2
  have sw := b.sat _ o.1
  obtain ⟨i,hi,rfl⟩ := t
  have st := column M i
  have hsub := Finset.union_subset r.1 hs.1
  refine ⟨by unfold triple; split <;> simp,?_,?_⟩
  · intro d hd
    unfold triple at hd
    split at hd
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨fresh,sw.diff sr⟩
      · exact ⟨ht,sw.diff st⟩
    next hn =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨fresh,sw.diff sr⟩
      · exact ⟨ht,sw.diff st⟩
      · exact ⟨fun h => hn (Finset.Subset.antisymm hsub
          (r.2 _ h Finset.subset_union_left)),sr.union st⟩
  · intro L hd hp
    obtain ⟨B,w⟩ := quiet_extension hd hp b.lam b.quiet
    let E := events s.live (support M) B s.H
    have ha : ∀ j ∈ s.live, Difference E (support M j) :=
      fun j hj => ⟨B j,mem_loss hj,mem_gain hj,(w.1 j hj).1⟩
    have h₁ := v E w.2 (mem_req b.zero) ha
    have h₂ := ha i (Finset.mem_filter.mp hi).1
    have he : W ∈ E := mem_req o.1
    unfold triple
    split
    next eq =>
      rcases full_hit w.2 he h₁ h₂ hm hr hs eq with h | h
      · exact ⟨_,List.mem_cons_self,clade_forced w h⟩
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,clade_forced w h⟩
    next =>
      rcases offer_hit w.2 he (mem_req last) h₁ h₂ hm hr hs with h | h | h
      · exact ⟨_,List.mem_cons_self,clade_forced w h⟩
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,clade_forced w h⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          clade_forced w h⟩

lemma cut_tail (U A : Rows n) (l r : List (Rows n)) (h : U ⊆ A ∪ cover l)
    (hn : ¬ U ⊆ A) : cut U A (l++r) = cut U A l := by
  induction l generalizing A with
  | nil => simp [cover] at h; contradiction
  | cons t ts ih =>
    rw [List.cons_append,cut,cut]
    split
    · rfl
    next he =>
      have eq : cover (t::ts) = t ∪ cover ts := by
        ext x
        simp only [in_cover,List.mem_cons,Finset.mem_union]
        constructor
        · rintro ⟨d,h,hx⟩
          rcases h with rfl | hd
          · exact Or.inl hx
          · exact Or.inr ⟨d,hd,hx⟩
        · rintro (hx | ⟨d,h,hx⟩)
          · exact ⟨t,Or.inl rfl,hx⟩
          · exact ⟨d,Or.inr h,hx⟩
      rw [eq,← Finset.union_assoc] at h
      exact ih _ h he

lemma cover_subset (p q : List (Rows n)) : cover p ⊆ cover (p++q) := by
  intro x hx
  obtain ⟨a,ha,h⟩ := in_cover.mp hx
  exact in_cover.mpr ⟨a,List.mem_append_left _ ha,h⟩

lemma split_cover {l p q : List (Rows n)} (a : Chain M s W l)
    (e : l = p++T::q) (h : cover l ⊆ cover p ∪ T) :
    Chain M s W p ∧ Local M s W T ∧ cover l = cover p ∪ T := by
  subst l
  refine ⟨a.init,a.1 _ (List.mem_append_right _ List.mem_cons_self),
    Finset.Subset.antisymm h (Finset.union_subset (cover_subset _ _) ?_)⟩
  exact fun x hx => in_cover.mpr ⟨T,List.mem_append_right _ List.mem_cons_self,hx⟩

lemma last_choice (b : Base M s) (o : OpenNode M s W) (l : List (Rows n))
    (a : Chain M s W l) (hc : W \ cover l ∈ s.H)
    {p q : List (Rows n)} (e : l = p++T::q)
    (hit : cover l ⊆ cover p ∪ T)
    (hf : W \ cover p ∉ s.H) :
    Refinements M s (triple W (cover p) T) := by
  obtain ⟨ap,ht,eq⟩ := split_cover a e hit
  have np : p ≠ [] := by
    intro h
    rw [h,show cover ([] : List (Rows n)) = ∅ by simp [cover],Finset.empty_union] at eq
    rw [eq] at hc
    exact (o.2.2 _ ht).2 hc
  obtain ⟨r,_,v⟩ := chain_virtual b o p ap np
  rw [eq] at hc
  exact triple_ok b o r (chain_sat M s W ap) v ht (a.2 _ _ _ e np) hf hc

lemma smaller_gap (b : Base M s) (o : OpenNode M s W)
    (p : List (Rows n)) (a : Chain M s W p)
    (hc : W \ cover p ∈ s.H) (hp : ¬ W ⊆ cover p)
    {u v : List (Rows n)} (e : p = u++T::v)
    (miss : ¬ cover p ⊆ cover u) (hit : cover p ⊆ cover u ∪ T) :
    W \ cover u ∉ s.H := by
  intro h
  obtain ⟨_,ht,eq⟩ := split_cover a e hit
  have nu : u ≠ [] := by
    intro hu
    rw [hu,show cover ([] : List (Rows n)) = ∅ by simp [cover],Finset.empty_union] at eq
    rw [eq] at hc
    exact (o.2.2 _ ht).2 hc
  have hu : Chain M s W u := (split_cover a e hit).1
  obtain ⟨hw,⟨z,hz⟩,_⟩ := chain_virtual b o u hu nu
  have hs : W \ cover u ⊂ W :=
    ⟨Finset.sdiff_subset,fun g => (Finset.mem_sdiff.mp (g (hw.1 hz))).2 hz⟩
  have hm : ((W \ cover u) ∩ T).Nonempty := by
    by_contra hn
    apply miss
    intro x hx
    by_contra g
    have hxt := (Finset.mem_union.mp (hit hx)).resolve_left g
    exact hn ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht.wide.1 hxt,g⟩,hxt⟩⟩
  have hsub := ht.hit b h hs hm
  apply hp
  rw [eq]
  intro x hx
  by_cases hu' : x ∈ cover u
  · exact Finset.mem_union_left _ hu'
  · exact Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨hx,hu'⟩))

def propose (s : Store n m) (W : Rows n) (l : List (Rows n)) : List (Rows n) :=
  if cover l = W then
    let a := cut W ∅ l
    if W \ a.1 ∈ s.H then
      let z := cut a.1 ∅ l
      triple W z.1 z.2
    else triple W a.1 a.2
  else [cover l]

theorem proposals (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n))
    (b : Base M s) (o : OpenNode M s W) (a : Order M s W l) :
    Refinements M s (propose s W l) := by
  obtain ⟨hw,hne,_⟩ := chain_virtual b o l a.chain a.ne
  rw [propose]
  split
  next h =>
    obtain ⟨p,t,q,e,hc,hp,ht⟩ := cut_spec (cover l) l hne Finset.Subset.rfl
    rw [h] at hc
    rw [hc]
    dsimp only
    have gap : W \ cover l ∈ s.H := by rw [h,Finset.sdiff_self]; exact b.zero
    split
    next old =>
      obtain ⟨ap,ha,eq⟩ := split_cover a.chain e ht
      have np : p ≠ [] := by
        intro he
        rw [he,show cover ([] : List (Rows n)) = ∅ by simp [cover],Finset.empty_union] at eq
        exact (ha.ne b o).2.2 ((h.symm.trans eq).subset)
      have hn := (chain_virtual b o p ap np).2.1
      obtain ⟨u,v,r,er,hr,hm,hu⟩ := cut_spec (cover p) p hn Finset.Subset.rfl
      have hmiss : ¬ cover p ⊆ ∅ := fun g => hn.ne_empty (Finset.subset_empty.mp g)
      have hz : cut (cover p) ∅ l = (cover u,v) := by
        rw [e,cut_tail _ _ _ _ Finset.subset_union_right hmiss,hr]
      rw [hz]
      have hp' : ¬ W ⊆ cover p := by rw [← h]; exact hp
      exact last_choice b o p ap old er hu (smaller_gap b o p ap old hp' er hm hu)
    next fresh =>
      exact last_choice b o l a.chain gap e ht fresh
  next ne =>
    have hf : cover l ∉ s.H := fun hh => ne
      (Finset.Subset.antisymm hw.1 (hw.2 _ hh Finset.Subset.rfl))
    refine ⟨by simp,?_,?_⟩
    · intro d hd
      have e : d = cover l := by simpa using hd
      rw [e]
      exact ⟨hf,chain_sat M s W a.chain⟩
    · intro L hd hp
      refine ⟨cover l,List.mem_cons_self,quiet_extension hd hp ?_ ?_⟩
      · have aux : ∀ x ∈ s.H, ¬ Crosses (cover l) x := by
          intro x hx cr
          obtain ⟨y,hy⟩ := cr.1
          obtain ⟨hu,hxy⟩ := Finset.mem_inter.mp hy
          obtain ⟨t,ht,hyt⟩ := in_cover.mp hu
          have loc := a.chain.1 t ht
          have sub : x ⊂ W := by
            rcases (not_crosses_iff _ _).mp (b.lam _ hx _ o.1) with h | h | h
            · exact ⟨h,fun g => not_crosses_of_subset (Finset.Subset.trans hw.1 g) cr⟩
            · exact (not_crosses_of_subset (Finset.Subset.trans hw.1 h) cr).elim
            · exact (Finset.disjoint_left.mp h hxy (hw.1 hu)).elim
          have he := loc.hit b hx sub ⟨y,Finset.mem_inter.mpr ⟨hxy,hyt⟩⟩
          exact not_crosses_of_superset (fun _ h => in_cover.mpr ⟨t,ht,he h⟩) cr
        have hi : s.H ∪ [cover l].toFinset = insert (cover l) s.H := by ext d; simp [or_comm]
        rw [hi]
        exact b.lam.insert aux
      · intro d hm
        rcases Finset.mem_union.mp hm with hg | hg
        · exact b.quiet d hg
        · have e : d = cover l := by simpa using hg
          rw [e]
          exact component_quiet b o a

end PersistentPhylogeny.Run
