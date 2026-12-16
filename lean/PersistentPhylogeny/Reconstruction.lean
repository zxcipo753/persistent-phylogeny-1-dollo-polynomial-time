module

public import PersistentPhylogeny.Queries

@[expose] public section

namespace PersistentPhylogeny.Hereditary

variable {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool}
  {L : Rule (Fin m) n} {V : Type} [Fintype V] [DecidableEq V]

def inactive (A : Fin m → Bool) := Finset.univ.filter (fun i => A i = false)

/-- Missing losses have empty descendant set. The rule already accepts
the empty set, so only actual loss edges need a test. -/
def Respects (T : GeneralPersistentTree V n m A) (L : Rule (Fin m) n) : Prop :=
  ∀ i ∈ inactive A, ∀ v, HasEventAt T ⟨i,false⟩ v → L i (clade T v) = true

def TreeExists (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (T : GeneralPersistentTree V n m A), T.Realizes M ∧ Respects T L

noncomputable def descendants (T : GeneralPersistentTree V n m A) (e : Event m) : Rows n := by
  classical
  exact Finset.univ.filter (fun r => ∃ u, HasEventAt T e u ∧ IsAnc T u (T.rowVertex r))

lemma desc_iff (T : GeneralPersistentTree V n m A) (e : Event m) (r : Fin n) :
    r ∈ descendants T e ↔ ∃ u, HasEventAt T e u ∧ IsAnc T u (T.rowVertex r) := by
  classical
  simp [descendants]

lemma desc_eq {T : GeneralPersistentTree V n m A} {e : Event m} {v : V}
    (h : HasEventAt T e v) : descendants T e = clade T v := by
  ext r
  rw [desc_iff,mem_clade]
  exact ⟨fun ⟨_,he,ha⟩ => he.unique h ▸ ha, fun ha => ⟨v,h,ha⟩⟩

lemma desc_absent {T : GeneralPersistentTree V n m A} {e : Event m}
    (h : ¬ ∃ v, HasEventAt T e v) : descendants T e = ∅ := by
  ext r
  rw [desc_iff]
  exact ⟨fun ⟨v,hv,_⟩ => (h ⟨v,hv⟩).elim,fun h' => (Finset.notMem_empty _ h').elim⟩

lemma tree_forward (hd : Downward (inactive A) L) (ht : TreeExists A M L) :
    Feasible (inactive A) (support M) (activeZeroSets A M) L := by
  classical
  obtain ⟨V,_,_,T,hr,hl⟩ := ht
  let B := fun i => descendants T ⟨i,false⟩
  let G := fun i => descendants T ⟨i,true⟩
  have hp : ∀ i ∈ inactive A, Disjoint (B i) (support M i) ∧ support M i ∪ B i = G i := by
    intro i hi
    have hA := (Finset.mem_filter.mp hi).2
    have he : ∀ r, r ∈ support M i ↔ r ∈ G i ∧ r ∉ B i := by
      intro r
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, G, B, desc_iff]
      rw [← hr r i, state_true_iff_of_inactive T hA]
    have hs : B i ⊆ G i := by
      intro r h
      obtain ⟨v,hv,ha⟩ := (desc_iff T ⟨i,false⟩ r).mp h
      obtain ⟨g,hg,hgv,_⟩ := gain_anc_of_loss T hA hv
      exact (desc_iff T _ _).mpr ⟨g,hg,hgv.trans ha⟩
    refine ⟨Finset.disjoint_left.mpr (fun {r} h h' => ((he r).mp h').2 h), ?_⟩
    ext r
    rw [Finset.mem_union, he]
    exact ⟨fun h => h.elim And.left (fun h' => hs h'),
      fun h => if hb : r ∈ B i then Or.inr hb else Or.inl ⟨h,hb⟩⟩
  let K := insert (∅ : Rows n) (Finset.univ.image (clade T))
  have hk : Laminar K := by
    refine Laminar.insert ?_ (fun _ _ => not_crosses_empty_left _)
    intro X hx Y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact clade_not_crosses T x y
  have hm : ∀ e, descendants T e ∈ K := by
    intro e
    by_cases h : ∃ v, HasEventAt T e v
    · obtain ⟨v,hv⟩ := h
      rw [desc_eq hv]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
    · rw [desc_absent h]
      exact Finset.mem_insert_self _ _
  refine ⟨B, ?_, hk.mono (events_le ?_ ?_ (fun i _ => hm ⟨i,false⟩))⟩
  · intro i hi
    refine ⟨(hp i hi).1, ?_⟩
    change L i (descendants T ⟨i,false⟩) = true
    by_cases h : ∃ v, HasEventAt T ⟨i,false⟩ v
    · obtain ⟨v,hv⟩ := h
      rw [desc_eq hv]
      exact hl i hi v hv
    · rw [desc_absent h]
      exact (hd _ hi).1
  · intro D hD
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hD
    have eq : zeroSet M i = descendants T ⟨i,false⟩ := by
      ext r
      simp only [zeroSet,Finset.mem_filter,Finset.mem_univ,true_and,desc_iff]
      rw [← hr r i, state_false_iff_of_active T (Finset.mem_filter.mp hi).2]
    rw [eq]
    exact hm _
  · intro i hi
    rw [(hp i hi).2]
    exact hm _

/-- Equal nonempty supports have comparable gains. A minimum gain
therefore chooses a loss allowed by every copy. -/
lemma normalize {F : Finset (Fin m)} {S B : Fin m → Rows n} {Q : Family n}
    (hd : Downward F L) (w : Witness F S Q L B) :
    ∃ b, IsCompletion (F.image S) Q b ∧ ∀ i ∈ F, L i (b (S i)) = true := by
  classical
  let candidates := fun X => F.filter (fun i => S i = X)
  have chooseMin : ∀ X ∈ F.image S, ∃ j ∈ F, S j = X ∧
      ∀ i ∈ F, S i = X → (S j ∪ B j).card ≤ (S i ∪ B i).card := by
    intro X hX
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hX
    have hn : (candidates X).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨j,hj,hm⟩ := Finset.exists_min_image _ (fun a => (S a ∪ B a).card) hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
    exact ⟨j,h₁,h₂,fun a ha he' => hm a (Finset.mem_filter.mpr ⟨ha,he'⟩)⟩
  let b := fun X => if h : X ∈ F.image S then B (Classical.choose (chooseMin X h)) else ∅
  have spec : ∀ X ∈ F.image S, ∃ j ∈ F, S j = X ∧ b X = B j ∧
      ∀ i ∈ F, S i = X → (S j ∪ B j).card ≤ (S i ∪ B i).card := by
    intro X hX
    obtain ⟨hj,he,hm⟩ := Classical.choose_spec (chooseMin X hX)
    exact ⟨_,hj,he,by simp only [b, hX, ↓reduceDIte],hm⟩
  let b' := fun X => if X = (∅ : Rows n) then ∅ else b X
  have hl : Laminar (insert ∅ (events F S B Q)) := w.2.insert (fun _ _ => not_crosses_empty_left _)
  refine ⟨b', ⟨?_,hl.mono ?_⟩, ?_⟩
  · intro X hX
    obtain ⟨j,hj,he,hb,_⟩ := spec X hX
    by_cases h : X = ∅
    · rw [h]; exact Finset.disjoint_empty_right _
    · rw [show b' X = b X by simp [b',h],hb,← he]
      exact (w.1 j hj).1
  · intro X hX
    rcases Finset.mem_union.mp hX with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_insert_of_mem (mem_req h)
      obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,he,hb,_⟩ := spec Y hY
      by_cases hy : Y = ∅
      · simp [hy,b']
      · rw [show b' Y = b Y by simp [b',hy],hb,← he]
        exact Finset.mem_insert_of_mem (mem_gain hj)
    · obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,_,hb,_⟩ := spec Y hY
      by_cases hy : Y = ∅
      · simp [hy,b']
      · rw [show b' Y = b Y by simp [b',hy],hb]
        exact Finset.mem_insert_of_mem (mem_loss hj)
  · intro i hi
    by_cases h : S i = ∅
    · rw [show b' (S i) = ∅ by simp [h,b']]
      exact (hd _ hi).1
    obtain ⟨j,hj,he,hb,hm⟩ := spec (S i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    have hsub : S j ∪ B j ⊆ S i ∪ B i := by
      rcases (not_crosses_iff _ _).mp (w.2 _ (mem_gain hj) _ (mem_gain hi)) with hs | hs | hs
      · exact hs
      · exact (Finset.eq_of_subset_of_card_le hs (hm i hi rfl)).symm.subset
      · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact (Finset.disjoint_left.mp hs (Finset.mem_union_left _ (he.symm ▸ hx))
          (Finset.mem_union_left _ hx)).elim
    rw [show b' (S i) = b (S i) by simp [b',h],hb]
    refine (hd i hi).2 _ _ ?_ (w.1 i hi).2
    intro x hx
    exact (Finset.mem_union.mp (hsub (Finset.mem_union_right _ hx))).resolve_left
      (fun hxi => Finset.disjoint_left.mp (w.1 j hj).1 hx (he.symm ▸ hxi))

/-- The set printed on any event in the sorted list contains all of its
descendant observations in the actual parent array. -/
lemma below {b : Rows n → Rows n}
    (hc : IsCompletion (inactiveSupports A M) (activeZeroSets A M) b)
    (j : Fin (sortedEventPairs A M b).length) :
    clade ((buildCompactTree A M b).toGeneral (buildCompactTree_valid hc)) j.succ ⊆
      ((sortedEventPairs A M b).get j).1 := by
  let P := sortedEventPairs A M b
  let T := buildCompactTree A M b
  let U := T.toGeneral (M := M) (buildCompactTree_valid hc)
  let label : Fin (T.numEdges + 1) → Rows n := Fin.cases ∅ (fun e => (P.get e).1)
  have step : ∀ (v p : Fin (T.numEdges + 1)), U.parent v = some p → p ≠ 0 →
      label v ⊆ label p := by
    intro v p hp hn
    cases v using Fin.cases with
    | zero =>
      have h0 : U.parent 0 = none := U.parent_root
      rw [h0] at hp
      contradiction
    | succ e =>
      have he : U.parent e.succ = some (T.parent e) := by
        simp only [U, CompactTree.toGeneral]
        rfl
      rw [he] at hp
      cases p using Fin.cases with
      | zero => exact (hn rfl).elim
      | succ q =>
        have hpar : T.parent e = q.succ := Option.some_injective _ hp
        have hpc := sortedEventPairs_parent_chain hc e q hpar
        exact ((hpc.2 q).mpr ⟨le_rfl,Finset.Subset.rfl⟩).2
  have aux : ∀ u v, IsAnc U u v → u ≠ 0 → label v ⊆ label u := by
    intro u v h
    induction h with
    | refl => exact fun _ => Finset.Subset.rfl
    | @step v p hp h ih =>
      intro hn
      have hne : p ≠ 0 := by
        intro h0
        subst p
        exact hn h.eq_root_of_anc_root
      exact Finset.Subset.trans (step _ _ hp hne) (ih hn)
  intro r hr
  have ha : IsAnc U j.succ (T.rowVertex r) := mem_clade.mp hr
  have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
  have hs := aux _ _ ha hne
  cases he : T.rowVertex r using Fin.cases with
  | zero =>
    rw [he] at ha
    exact (hne ha.eq_root_of_anc_root).elim
  | succ p =>
    rw [he] at hs
    exact hs ((sortedEventPairs_row_chain hc r p he p).mpr ⟨le_rfl,Finset.Subset.rfl⟩)

def Output (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (T : CompactTree n m A) : Prop :=
  T.numEdges ≤ 2*m ∧ ∃ hv : T.Valid M, Respects (T.toGeneral hv) L

lemma assemble (hd : Downward (inactive A) L) {b : Rows n → Rows n}
    (hc : IsCompletion (inactiveSupports A M) (activeZeroSets A M) b)
    (ht : ∀ i ∈ inactive A, L i (b (support M i)) = true) :
    Output M L (buildCompactTree A M b) := by
  refine ⟨buildCompactTree_numEdges_le A M b,
    buildCompactTree_valid hc, ?_⟩
  intro i hi v hv
  let P := sortedEventPairs A M b
  let T := buildCompactTree A M b
  let U := T.toGeneral (M := M) (buildCompactTree_valid hc)
  change HasEventAt U ⟨i,false⟩ v at hv
  cases v using Fin.cases with
  | zero => exact (hv.ne_root rfl).elim
  | succ j =>
    have he : (P.get j).2 = ⟨i,false⟩ := by
      obtain ⟨_,hev⟩ := hv
      exact hev
    have hm : ((P.get j).1, (⟨i,false⟩ : Event m)) ∈ sortedEventPairs A M b := by
      rw [← he]
      exact List.get_mem P j
    have hc' := (mem_sortedEventPairs_iff A M b _).mp hm
    obtain ⟨_,h | ⟨_,h⟩⟩ := (mem_charEventPairs_inactive A M b
      (Finset.mem_filter.mp hi).2 _).mp hc'
    · have eq : false = true := congrArg (fun p => p.2.isGain) h
      contradiction
    · have eq : (P.get j).1 = b (support M i) := congrArg Prod.fst h
      refine (hd i hi).2 _ _ ?_ (ht i hi)
      rw [← eq]
      exact below hc j

theorem reconstruct (hd : Downward (inactive A) L)
    (hf : Feasible (inactive A) (support M) (activeZeroSets A M) L) :
    ∃ T : CompactTree n m A, Output M L T := by
  obtain ⟨B,w⟩ := hf
  obtain ⟨b,hc,ht⟩ := normalize hd w
  exact ⟨_, assemble hd hc ht⟩

theorem hereditary_pairs (hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) :
    TreeExists A M L ↔ Feasible (inactive A) (support M) (activeZeroSets A M) L := by
  refine ⟨tree_forward hd, ?_⟩
  intro h
  obtain ⟨T,_,hv,hr⟩ := reconstruct hd h
  exact ⟨_,_,_,T.toGeneral hv,T.toGeneral_realizes hv,hr⟩

end PersistentPhylogeny.Hereditary
