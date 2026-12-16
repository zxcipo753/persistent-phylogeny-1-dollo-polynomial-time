module

public import PersistentPhylogeny.HierarchySchedule
public import PersistentPhylogeny.ChildSearch

@[expose] public section

/-! At a sibling list, each top-level group gets the address of one
of its own leaves. Its leaves are written with that address. The later
rank sweep chooses the least rank independently of traversal order. -/
namespace PersistentPhylogeny.ForestOwners

open Hereditary Hierarchy ChildRanks SparseGraph

variable {n : ℕ}

def tops : Forest n → Family n
  | .nil => ∅
  | .leaf x => {{x}}
  | .group t => {rows t}
  | .cat l r => tops l ∪ tops r

lemma top_nodes (t : Forest n) : tops t ⊆ nodes t := by
  induction t with
  | nil => exact Finset.Subset.rfl
  | leaf => exact Finset.Subset.rfl
  | group => exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  | cat _ _ hl hr => exact Finset.union_subset_union hl hr

def anchor : Forest n → Option (Fin n) × ℕ
  | .nil => (none,1)
  | .leaf x => (some x,2)
  | .group t =>
    let a := anchor t
    (a.1,a.2+2)
  | .cat l r =>
    let a := anchor l
    let b := anchor r
    (if a.1.isSome then a.1 else b.1,a.2+b.2+4)

def paint (i : Option (Fin n)) (f : Owners n) : Forest n → Owners n × ℕ
  | .nil => (f,1)
  | .leaf x => (fun y => if y = x.val then i else f y,5)
  | .group t =>
    let a := paint i f t
    (a.1,a.2+2)
  | .cat l r =>
    let a := paint i f l
    let b := paint i a.1 r
    (b.1,a.2+b.2+4)

lemma paint_budget (t : Forest n) (h : Valid t) (i : Option (Fin n)) (f : Owners n) :
    (anchor t).2+(paint i f t).2 ≤ 20*weight t+2 ∧
    (t ≠ .nil → (anchor t).2+(paint i f t).2+8 ≤ 20*weight t) := by
  induction t generalizing f with
  | nil => simp [anchor,paint,weight]
  | leaf => simp [anchor,paint,weight]
  | group t ih =>
    have := (ih h f).1
    simp only [anchor,paint,weight]
    constructor <;> intros <;> omega
  | cat l r il ir =>
    have hl := (il h.1 f).2 h.2.2.2.1
    have hr := (ir h.2.1 (paint i f l).1).2 h.2.2.2.2
    simp only [anchor,paint,weight]
    constructor <;> intros <;> omega

lemma anchor_spec (t : Forest n) :
    ((anchor t).1 = none → rows t = ∅) ∧ ∀ i, (anchor t).1 = some i → i ∈ rows t := by
  induction t with
  | nil => simp [anchor,rows]
  | leaf => simp [anchor,rows,eq_comm]
  | group t ih => exact ih
  | cat l r il ir =>
    rw [anchor,rows]
    dsimp only
    cases e : (anchor l).1 with
    | none =>
      have hl := il.1 e
      rw [hl,Finset.empty_union]
      exact ir
    | some i =>
      refine ⟨fun h => ?_,?_⟩
      · change some i = none at h
        contradiction
      · intro j hj
        change some i = some j at hj
        exact Finset.mem_union_left _ (il.2 _ (e.trans hj))

lemma paint_spec (i : Option (Fin n)) (f : Owners n) (t : Forest n) (x : Fin n) :
    (paint i f t).1 x.val = if x ∈ rows t then i else f x.val := by
  induction t generalizing f with
  | nil => simp [paint,rows]
  | leaf y =>
    change (if x.val = y.val then i else f x.val) = _
    by_cases e : x = y
    · subst x
      simp [rows]
    · have hv : x.val ≠ y.val := mt Fin.ext e
      simp [rows, e, hv]
  | group t ih => exact ih f
  | cat l r il ir =>
    change (paint i (paint i f l).1 r).1 x.val = _
    rw [ir,il,rows]
    by_cases hr : x ∈ rows r <;> by_cases hl : x ∈ rows l <;> simp [hr, hl]

def tag (f : Owners n) (t : Forest n) : Owners n × ℕ :=
  let a := anchor t
  let b := paint a.1 f t
  (b.1,a.2+b.2+2)

def assign (f : Owners n) : Forest n → Owners n × ℕ
  | .nil => (f,1)
  | .leaf x => tag f (.leaf x)
  | .group t => tag f (.group t)
  | .cat l r =>
    let a := assign f l
    let b := assign a.1 r
    (b.1,a.2+b.2+4)

lemma tag_bound (t : Forest n) (h : Valid t) (hn : t ≠ .nil) (f : Owners n) :
    (tag f t).2 ≤ 20*weight t+1 ∧ (t ≠ .nil → (tag f t).2+4 ≤ 20*weight t) := by
  have := (paint_budget t h (anchor t).1 f).2 hn
  unfold tag
  dsimp only
  constructor <;> intros <;> omega

lemma assign_bound (t : Forest n) (h : Valid t) (f : Owners n) :
    (assign f t).2 ≤ 20*weight t+1 ∧ (t ≠ .nil → (assign f t).2+4 ≤ 20*weight t) := by
  induction t generalizing f with
  | nil => simp [assign,weight]
  | leaf x => exact tag_bound (.leaf x) h (by simp) f
  | group t => exact tag_bound (.group t) h (by simp) f
  | cat l r il ir =>
    have hl := (il h.1 f).2 h.2.2.2.1
    have hr := (ir h.2.1 (assign f l).1).2 h.2.2.2.2
    simp only [assign,weight]
    constructor <;> intros <;> omega

structure Describes (t : Forest n) (f g : Owners n) : Prop where
  outside : ∀ x : Fin n, x ∉ rows t → g x.val = f x.val
  inside : ∀ x ∈ rows t, ∃ C ∈ tops t, x ∈ C ∧ C ⊆ rows t ∧ ∃ i ∈ C,
    ∀ y ∈ rows t, g y.val = some i ↔ y ∈ C

lemma Describes.owner_mem {t : Forest n} {f g : Owners n} (h : Describes t f g)
    (x : Fin n) (hx : x ∈ rows t) : ∃ i ∈ rows t, g x.val = some i := by
  obtain ⟨C,_,hc,hs,i,hi,he⟩ := h.inside x hx
  exact ⟨i,hs hi,(he x hx).mpr hc⟩

lemma tag_describes (t : Forest n) (h : rows t ∈ tops t) (f : Owners n) :
    Describes t f (tag f t).1 := by
  constructor
  · intro x hx
    simp only [tag, paint_spec, hx, ↓reduceIte]
  · intro x hx
    refine ⟨rows t,h,hx,Finset.Subset.rfl,?_⟩
    cases e : (anchor t).1 with
    | none =>
      rw [(anchor_spec t).1 e] at hx
      contradiction
    | some i =>
      refine ⟨i,(anchor_spec t).2 i e,?_⟩
      intro y hy
      have hh : (paint (anchor t).1 f t).1 y.val = (anchor t).1 := by rw [paint_spec]; simp only [hy, ↓reduceIte]
      exact iff_of_true (hh.trans e) hy

lemma concat {l r : Forest n} {f g k : Owners n} (hl : Describes l f g) (hr : Describes r g k)
    (apart : Disjoint (rows l) (rows r)) : Describes (.cat l r) f k := by
  have d := Finset.disjoint_left.mp apart
  constructor
  · intro x hx
    exact (hr.outside x (fun h => hx (Finset.mem_union_right _ h))).trans
      (hl.outside x (fun h => hx (Finset.mem_union_left _ h)))
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨C,hc,hx,hs,i,hi,he⟩ := hl.inside x hx
      refine ⟨C,Finset.mem_union_left _ hc,hx,Finset.Subset.trans hs Finset.subset_union_left,
        i,hi,?_⟩
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · rw [hr.outside y (d hy)]
        exact he y hy
      · obtain ⟨j,hj,ej⟩ := hr.owner_mem y hy
        refine iff_of_false (fun e => ?_) (fun h => d (hs h) hy)
        have heq := Option.some.inj (ej.symm.trans e)
        exact d (hs hi) (heq ▸ hj)
    · obtain ⟨C,hc,hx,hs,i,hi,he⟩ := hr.inside x hx
      refine ⟨C,Finset.mem_union_right _ hc,hx,Finset.Subset.trans hs Finset.subset_union_right,
        i,hi,?_⟩
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨j,hj,ej⟩ := hl.owner_mem y hy
        rw [hr.outside y (d hy)]
        refine iff_of_false (fun e => ?_) (fun h => d hy (hs h))
        have heq := Option.some.inj (ej.symm.trans e)
        exact d (heq ▸ hj) (hs hi)
      · exact he y hy

lemma assign_spec (t : Forest n) (h : Valid t) (f : Owners n) : Describes t f (assign f t).1 := by
  induction t generalizing f with
  | nil => exact ⟨fun _ _ => rfl,by simp [rows]⟩
  | leaf x => exact tag_describes (.leaf x) (Finset.mem_singleton_self _) f
  | group t => exact tag_describes (.group t) (Finset.mem_singleton_self _) f
  | cat l r il ir => exact concat (il h.1 f) (ir h.2.1 _) h.2.2.1

def owners (t : Forest n) := assign (fun _ => none) t

theorem forest_owners (t : Forest n) (h : Valid t) :
    let b := owners t
    b.2 ≤ 20*weight t+1 ∧
    (∀ x : Fin n, x ∉ rows t → b.1 x.val = none) ∧
    (∀ x ∈ rows t, ∃ i : Fin n, b.1 x.val = some i ∧ i ∈ cell b.1 i ∧ cell b.1 i ∈ tops t) ∧
    ∀ i, (cell b.1 i).Nonempty → cell b.1 i ∈ nodes t := by
  let f := (owners t).1
  have s : Describes t (fun _ => none) f := assign_spec t h _
  have cell_at : ∀ x ∈ rows t, ∃ i, f x.val = some i ∧ i ∈ cell f i ∧ cell f i ∈ tops t := by
    intro x hx
    obtain ⟨C,hc,hx,hs,i,hi,he⟩ := s.inside x hx
    have e : cell f i = C := by
      ext y
      rw [owner]
      by_cases hy : y ∈ rows t
      · exact he y hy
      · rw [s.outside y hy]
        exact iff_of_false (by simp) (fun h' => hy (hs h'))
    exact ⟨i,(he x (hs hx)).mpr hx,e.symm ▸ hi,e.symm ▸ hc⟩
  refine ⟨(assign_bound t h _).1,s.outside,cell_at,?_⟩
  rintro i ⟨x,hx⟩
  have he := (owner f x i).mp hx
  have hm : x ∈ rows t := by
    by_contra hn
    rw [s.outside x hn] at he
    contradiction
  obtain ⟨j,hj,_,hc⟩ := cell_at x hm
  have e := Option.some.inj (hj.symm.trans he)
  exact top_nodes t (e ▸ hc)

end PersistentPhylogeny.ForestOwners
