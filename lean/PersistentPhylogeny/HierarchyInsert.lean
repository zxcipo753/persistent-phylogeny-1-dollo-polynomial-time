module

public import PersistentPhylogeny.Hierarchy

@[expose] public section

namespace PersistentPhylogeny.Hierarchy

open Hereditary

variable {n : ℕ} {M : Rows n} {t l r : Forest n} {a b : Cut n}

lemma contained {D : Rows n} (h : D ∈ nodes t) : D ⊆ rows t := by
  induction t with
  | nil => exact (Finset.notMem_empty _ h).elim
  | leaf x =>
    rw [Finset.mem_singleton.mp h]
    exact Finset.Subset.rfl
  | group t ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | cat l r ih ir =>
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.Subset.trans (ih h) Finset.subset_union_left
    · exact Finset.Subset.trans (ir h) Finset.subset_union_right

lemma seal_stable (p : Partition M t a) (h : M ∈ nodes t) :
    weight (closeCut a) ≤ weight t := by
  obtain ⟨he,hc⟩ := p.stable h
  simp only [closeCut,he,↓reduceIte,(cat_spec _ _).2.2.1]
  exact hc

lemma join_left (p : Partition M l a) : rows a.rest ⊆ rows l := by
  rw [← p.ground]
  exact Finset.subset_union_left

lemma join_right (p : Partition M l a) : rows a.chosen ⊆ rows l := by
  rw [← p.ground]
  exact Finset.subset_union_right

lemma one_side (p : Partition M l a) (q : Partition M r b)
    (d : Disjoint (rows l) (rows r)) (hm : M.Nonempty)
    (h : a.placed = true) (g : b.placed = true) : False := by
  obtain ⟨x,hx⟩ := hm
  exact Finset.disjoint_left.mp d (p.covered h hx) (q.covered g hx)

set_option maxHeartbeats 800000 in
lemma separate_spec (p : Partition M l a) (q : Partition M r b)
    (d : Disjoint (rows l) (rows r)) (hm : M.Nonempty) :
    Partition M (.cat l r) (separate a b) := by
  obtain ⟨hr,hn,hw,hv⟩ := cat_spec a.rest b.rest
  obtain ⟨hs,ho,hz,hg⟩ := cat_spec a.chosen b.chosen
  have ex := one_side p q d hm
  have hgnd := p.ground
  have hgnd' := q.ground
  have ha := p.space
  have hb := q.space
  refine ⟨hv p.validRest q.validRest (d.mono (join_left p) (join_left q)),
    hg p.validChosen q.validChosen (d.mono (join_right p) (join_right q)),?_,?_,?_,?_,?_,?_,?_⟩
  · change Disjoint (rows (cat a.rest b.rest)) (rows (cat a.chosen b.chosen))
    rw [hr,hs,Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp p.apart hx hy
    · exact Finset.disjoint_left.mp d (join_left p hx) (join_right q hy)
    · exact Finset.disjoint_left.mp d (join_right p hy) (join_left q hx)
    · exact Finset.disjoint_left.mp q.apart hx hy
  · simp only [separate,hr,hs,rows,← hgnd,← hgnd']
    ext x
    simp only [Finset.mem_union]
    tauto
  · intro h
    change (a.placed || b.placed) = false at h
    have h₁ : a.placed = false := by cases he : a.placed <;> simp_all
    have h₂ : b.placed = false := by cases he : b.placed <;> simp_all
    simp only [separate,hs,rows,p.pending h₁,q.pending h₂,inter_union]
  · intro h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact Finset.Subset.trans (p.covered h) Finset.subset_union_left
    · exact Finset.Subset.trans (q.covered h) Finset.subset_union_right
  · have eq : nodes a.rest ∪ nodes b.rest ∪ (nodes a.chosen ∪ nodes b.chosen) =
        (nodes a.rest ∪ nodes a.chosen) ∪ (nodes b.rest ∪ nodes b.chosen) := by
      ext x
      simp only [Finset.mem_union]
      tauto
    simp only [separate,hn,ho,eq,p.events,q.events,nodes]
    rcases Bool.eq_false_or_eq_true a.placed with ha' | ha' <;>
      rcases Bool.eq_false_or_eq_true b.placed with hb' | hb' <;>
      simp only [ha',hb',Bool.false_eq_true,↓reduceIte,Bool.or_false,Bool.or_true] <;>
      ext x <;> simp [Finset.mem_union,Finset.mem_insert]
  · simp only [separate,hw,hz,weight]
    by_cases he : a.placed = true
    · by_cases he' : b.placed = true
      · exact (ex he he').elim
      · have hf' := Bool.eq_false_iff.mpr he'
        simp only [he,hf',Bool.false_eq_true,↓reduceIte,Bool.or_false] at ha hb ⊢; omega
    · have hf := Bool.eq_false_iff.mpr he
      by_cases he' : b.placed = true
      · simp only [hf,he',Bool.false_eq_true,↓reduceIte,Bool.false_or] at ha hb ⊢; omega
      · have hf' := Bool.eq_false_iff.mpr he'
        simp only [hf,hf',Bool.false_eq_true,↓reduceIte,Bool.or_false] at ha hb ⊢; omega
  · intro h
    simp only [separate,hw,hz,weight,Bool.or_eq_true]
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨he,hc⟩ := p.stable h
      have hf' := Bool.eq_false_iff.mpr (ex he)
      simp only [hf',Bool.false_eq_true,↓reduceIte] at hb
      exact ⟨Or.inl he,by omega⟩
    · obtain ⟨he,hc⟩ := q.stable h
      have hf := Bool.eq_false_iff.mpr (fun h' => ex h' he)
      simp only [hf,Bool.false_eq_true,↓reduceIte] at ha
      exact ⟨Or.inr he,by omega⟩

lemma leaf_spec (M : Rows n) (x : Fin n) :
    Partition M (.leaf x) (walk M M.card (.leaf x)) := by
  by_cases hx : x ∈ M
  · have hs : ({x} : Rows n) ⊆ M := Finset.singleton_subset_iff.mpr hx
    have hf : ({x} : Rows n) ∩ M = {x} := Finset.inter_eq_left.mpr hs
    by_cases h : M.card = 1
    · have he : ({x} : Rows n) = M := Finset.eq_of_subset_of_card_le hs (by simp [h])
      subst M
      constructor <;> simp [walk,WordMasks.load,Valid,nodes,rows,weight]
    · have he : M ≠ {x} := by intro he; rw [he] at h; simp at h
      constructor <;> simp [walk,WordMasks.load,hx,h,Valid,nodes,rows,weight,hf,he]
  · have he : M ≠ {x} := by intro he; rw [he] at hx; simp at hx
    have hf : ({x} : Rows n) ∩ M = ∅ := by
      ext y
      simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨rfl,h⟩
      contradiction
    constructor <;> simp [walk,WordMasks.load,hx,Valid,nodes,rows,weight,hf,he]

set_option maxHeartbeats 1000000 in
lemma group_spec (hm : M.Nonempty) (v : Valid t) (p : Partition M t a)
    (h : ¬ Crosses M (rows t)) (ht : a.total = (rows t).card)
    (hh : a.hits = (rows t ∩ M).card) :
    Partition M (.group t) (wrap M.card t a) := by
  rw [compatible_count] at h
  have inside : M ∈ nodes (.group t) → M ⊆ rows t := fun h' => contained (t := .group t) h'
  have mon : M ⊆ rows t → (rows t ∩ M).card = M.card := (all_iff _ _).mpr
  have hp := Finset.card_pos.mpr hm
  by_cases hz : (rows t ∩ M).card = 0
  · have hn : M ∉ nodes (.group t) := fun h' => (by
      have := mon (inside h')
      omega)
    have hf := Finset.card_eq_zero.mp hz
    have h0 : a.hits = 0 := hh.trans hz
    simp only [wrap,h0,↓reduceIte]
    refine ⟨v,trivial,Finset.disjoint_empty_right _,?_,?_,?_,?_,?_,fun h' => (hn h').elim⟩
    · simp [rows]
    · exact fun _ => hf.symm
    · simp
    · exact Finset.union_empty _
    · simp [weight]
  by_cases hf : (rows t ∩ M).card = (rows t).card
  · have hs := Finset.inter_eq_left.mpr ((full_iff _ _).mp hf)
    have nzt : a.total ≠ 0 := by omega
    have eqt : a.hits = a.total := by omega
    simp only [wrap,eqt,nzt,↓reduceIte]
    by_cases he : (rows t).card = M.card
    · have eq : rows t = M :=
        Finset.eq_of_subset_of_card_le ((full_iff _ _).mp hf) he.ge
      have hg : M ∈ nodes (.group t) := Finset.mem_insert.mpr (Or.inl eq.symm)
      have eqz : a.total = M.card := by omega
      rw [decide_eq_true eqz]
      refine ⟨trivial,v,Finset.disjoint_empty_left _,?_,?_,fun _ => eq.symm.subset,?_,?_,?_⟩
      · simp [rows]
      · simp
      · change ∅ ∪ nodes (.group t) = insert M (nodes (.group t))
        rw [Finset.empty_union,Finset.insert_eq_of_mem hg]
      · simp [weight]
      · simp [weight]
    · have hn : M ∉ nodes (.group t) := fun h' => he (hf.symm.trans (mon (inside h')))
      have eqz : a.total ≠ M.card := by omega
      rw [decide_eq_false eqz]
      refine ⟨trivial,v,Finset.disjoint_empty_left _,?_,?_,?_,?_,?_,fun h' => (hn h').elim⟩
      · simp [rows]
      · exact fun _ => hs.symm
      · simp
      · exact Finset.empty_union _
      · simp [weight]
  have he := (h.resolve_left hz).resolve_left hf
  have hsub := (all_iff _ _).mp he
  obtain ⟨hv,hr,hn,hw⟩ := seal_spec p hsub
  have hbranch : wrap M.card t a =
      ⟨.group (closeCut a),.nil,true,a.good && decide (a.hits = M.card),a.total,a.hits,a.work+16⟩ := by
    simp only [wrap,show a.hits ≠ 0 by omega,show a.hits ≠ a.total by omega,↓reduceIte]
  rw [hbranch]
  refine ⟨hv,trivial,Finset.disjoint_empty_right _,?_,?_,fun _ => hsub,?_,?_,?_⟩
  · simp only [rows,Finset.union_empty,hr]
  · intro hf'
    contradiction
  · simp only [nodes,hn,hr,Finset.union_empty,↓reduceIte]
    ext x
    simp only [Finset.mem_insert]
    tauto
  · simp only [weight,↓reduceIte]
    omega
  · intro h'
    rcases Finset.mem_insert.mp h' with heq | h'
    · exact (hf (he.trans (congrArg Finset.card heq))).elim
    have hw' := seal_stable p h'
    exact ⟨rfl,Nat.succ_le_succ hw'⟩

lemma walk_partition (hm : M.Nonempty) (v : Valid t) (h : Fit M t) :
    Partition M t (walk M M.card t) := by
  induction t with
  | nil =>
    constructor <;> simp [walk,Valid,rows,nodes,weight]
  | leaf x => exact leaf_spec M x
  | cat l r ih ir =>
    obtain ⟨hl,hr⟩ := (fit_cat M l r).mp h
    exact separate_spec (ih v.1 hl) (ir v.2.1 hr) v.2.2.1 hm
  | group t ih =>
    obtain ⟨hc,hf⟩ := (fit_group M t).mp h
    obtain ⟨ht,hh⟩ := cardinalities M M.card t v
    exact group_spec hm v (ih v hf) hc ht hh

/-- The caller supplies a nonempty proposal. Empty events are omitted. -/
def update (M : Rows n) (t : Forest n) : Option (Forest n) × ℕ :=
  let z := WordMasks.size M
  let p := walk M z.1 t
  (if p.good then some (closeCut p) else none,z.2+p.work+5)

theorem hierarchy_update (M : Rows n) (t : Forest n) (hm : M.Nonempty) (v : Valid t)
    (hall : rows t = Finset.univ) (hl : Laminar (nodes t)) :
    (update M t).2 ≤ 8+n*5+32*weight t ∧
    ((update M t).1.isSome ↔ ∀ d ∈ nodes t, ¬ Crosses M d) ∧
    ∀ u, (update M t).1 = some u →
      Valid u ∧ rows u = Finset.univ ∧ nodes u = insert M (nodes t) ∧ Laminar (nodes u) ∧
      weight u ≤ weight t+1 ∧ (M ∈ nodes t → weight u ≤ weight t) := by
  have hw := (work_le M M.card t v).1
  rw [update,WordMasks.size_eq]
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · split
    next h => exact iff_of_true rfl ((walk_good M t v).mp h)
    next h => exact iff_of_false Bool.false_ne_true (mt (walk_good M t v).mpr h)
  · intro u hu
    split at hu
    next h =>
      have hf := (walk_good M t v).mp h
      have p := walk_partition hm v hf
      obtain ⟨hv,hr,hn,hc⟩ := seal_spec p (by rw [hall]; exact Finset.subset_univ _)
      have eq := Option.some.inj hu
      subst u
      exact ⟨hv,hr.trans hall,hn,hn.symm ▸ hl.insert hf,hc,seal_stable p⟩
    next => contradiction

end PersistentPhylogeny.Hierarchy
