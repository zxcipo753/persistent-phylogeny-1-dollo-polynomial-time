module

public import PersistentPhylogeny.WordMasks

@[expose] public section

/-! A forest is a concatenation of sibling lists. Only group and leaf
denote clades. Concatenation does not insert a spurious binary clade.
One postorder pass partitions siblings into two forests, and groups the
selected children at the lowest node containing all marks. -/
namespace PersistentPhylogeny.Hierarchy

open Hereditary

inductive Forest (n : ℕ) where
  | nil
  | leaf (x : Fin n)
  | group (children : Forest n)
  | cat (l r : Forest n)

variable {n : ℕ}

def rows : Forest n → Rows n
  | .nil => ∅
  | .leaf x => {x}
  | .group t => rows t
  | .cat l r => rows l ∪ rows r

def nodes : Forest n → Family n
  | .nil => ∅
  | .leaf x => {{x}}
  | .group t => insert (rows t) (nodes t)
  | .cat l r => nodes l ∪ nodes r

def weight : Forest n → ℕ
  | .nil => 0
  | .leaf _ => 1
  | .group t => weight t + 1
  | .cat l r => weight l + weight r

def Valid : Forest n → Prop
  | .nil | .leaf _ => True
  | .group t => Valid t
  | .cat l r => Valid l ∧ Valid r ∧ Disjoint (rows l) (rows r) ∧ l ≠ .nil ∧ r ≠ .nil

def cat (l r : Forest n) : Forest n :=
  match l,r with
  | .nil, t => t
  | t, .nil => t
  | s, t => .cat s t

lemma cat_spec (l r : Forest n) :
    rows (cat l r) = rows l ∪ rows r ∧ nodes (cat l r) = nodes l ∪ nodes r ∧
      weight (cat l r) = weight l + weight r ∧
      (Valid l → Valid r → Disjoint (rows l) (rows r) → Valid (cat l r)) := by
  cases l <;> cases r <;> simp [cat,rows,nodes,weight,Valid] <;> tauto

def Fit (M : Rows n) (t : Forest n) : Prop := ∀ a ∈ nodes t, ¬ Crosses M a

lemma fit_cat (M : Rows n) (l r : Forest n) :
    Fit M (.cat l r) ↔ Fit M l ∧ Fit M r := by
  constructor
  · exact fun h => ⟨fun a ha => h a (Finset.mem_union_left _ ha),
      fun a ha => h a (Finset.mem_union_right _ ha)⟩
  · exact fun h a ha => (Finset.mem_union.mp ha).elim (h.1 a) (h.2 a)

lemma fit_group (M : Rows n) (t : Forest n) :
    Fit M (.group t) ↔ ¬ Crosses M (rows t) ∧ Fit M t := by
  constructor
  · exact fun h => ⟨h _ (Finset.mem_insert_self _ _),fun a ha => h a (Finset.mem_insert_of_mem ha)⟩
  · rintro ⟨hc,ht⟩ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hc
    · exact ht a ha

/-- Each result contains the marked and unmarked sibling forests,
a flag saying the grouping is already present, and the two counters. -/
structure Cut (n : ℕ) where
  rest : Forest n
  chosen : Forest n
  placed : Bool
  good : Bool
  total : ℕ
  hits : ℕ
  work : ℕ

def closeCut (c : Cut n) : Forest n :=
  cat c.rest (if c.placed then c.chosen else .group c.chosen)

def separate (a b : Cut n) : Cut n :=
  ⟨cat a.rest b.rest,cat a.chosen b.chosen,a.placed || b.placed,a.good && b.good,
    a.total+b.total,a.hits+b.hits,a.work+b.work+14⟩

def wrap (z : ℕ) (t : Forest n) (c : Cut n) : Cut n :=
  let w := c.work+16
  if c.hits = 0 then ⟨.group t,.nil,false,c.good,c.total,0,w⟩
  else if c.hits = c.total then
    ⟨.nil,.group t,decide (c.hits = z),c.good,c.total,c.hits,w⟩
  else ⟨.group (closeCut c),.nil,true,c.good && decide (c.hits = z),c.total,c.hits,w⟩

def walk (M : Rows n) (z : ℕ) : Forest n → Cut n
  | .nil => ⟨.nil,.nil,false,true,0,0,1⟩
  | .leaf x =>
    let a := WordMasks.load M x
    if a.1 then ⟨.nil,.leaf x,decide (z = 1),true,1,1,a.2+7⟩
    else ⟨.leaf x,.nil,false,true,1,0,a.2+7⟩
  | .cat l r => separate (walk M z l) (walk M z r)
  | .group t => wrap z t (walk M z t)

lemma lower_weight {t : Forest n} (h : Valid t) (hne : t ≠ .nil) : 1 ≤ weight t := by
  induction t with
  | nil => contradiction
  | leaf x => exact le_rfl
  | group t ih => exact Nat.succ_pos _
  | cat l r ih il =>
    have h' := ih h.1 h.2.2.2.1
    exact h'.trans (Nat.le_add_right _ _)

lemma work_le (M : Rows n) (z : ℕ) (t : Forest n) (h : Valid t) :
    (walk M z t).work ≤ 32*weight t+1 ∧
      (t ≠ .nil → (walk M z t).work+14 ≤ 32*weight t) := by
  induction t with
  | nil => simp [walk,weight]
  | leaf x => by_cases hx : x ∈ M <;> simp [walk,WordMasks.load,weight,hx]
  | group t ih =>
    have ht := (ih h).1
    have eq : (walk M z (.group t)).work = (walk M z t).work+16 := by
      simp only [walk,wrap]
      split_ifs <;> rfl
    rw [eq,weight]
    constructor <;> intros <;> omega
  | cat l r ih ir =>
    have hl := (ih h.1).2 h.2.2.2.1
    have hr := (ir h.2.1).2 h.2.2.2.2
    simp only [walk,separate,weight]
    constructor <;> intros <;> omega

lemma inter_union (l r M : Rows n) :
    (l ∪ r) ∩ M = (l ∩ M) ∪ (r ∩ M) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_inter]
  tauto

lemma cardinalities (M : Rows n) (z : ℕ) (t : Forest n) (v : Valid t) :
    (walk M z t).total = (rows t).card ∧
    (walk M z t).hits = (rows t ∩ M).card := by
  induction t with
  | nil => simp [walk,rows]
  | leaf x =>
    by_cases hx : x ∈ M
    · have e : ({x} : Rows n) ∩ M = {x} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx)
      simp [walk,WordMasks.load,rows,hx,e]
    · have e : ({x} : Rows n) ∩ M = ∅ := by
        ext y
        simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false]
        rintro ⟨rfl,h⟩
        contradiction
      simp [walk,WordMasks.load,rows,hx,e]
  | group t ih =>
    obtain ⟨ht,hh⟩ := ih v
    simp only [walk,wrap,rows]
    split_ifs <;> simp_all
  | cat l r ih ir =>
    obtain ⟨ha,hb⟩ := ih v.1
    obtain ⟨hc,hd⟩ := ir v.2.1
    have h := v.2.2.1
    have h' : Disjoint (rows l ∩ M) (rows r ∩ M) :=
      h.mono Finset.inter_subset_left Finset.inter_subset_left
    simp [walk,separate,rows,ha,hb,hc,hd,inter_union,
      Finset.card_union_of_disjoint h,Finset.card_union_of_disjoint h']

lemma full_iff (a b : Rows n) : (a ∩ b).card = a.card ↔ a ⊆ b := by
  constructor
  · intro h
    have e : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge
    exact Finset.Subset.trans e.symm.subset Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h]

lemma all_iff (a b : Rows n) : (a ∩ b).card = b.card ↔ b ⊆ a := by
  rw [Finset.inter_comm,full_iff]

lemma compatible_count (a b : Rows n) :
    ¬ Crosses b a ↔ (a ∩ b).card = 0 ∨ (a ∩ b).card = a.card ∨ (a ∩ b).card = b.card := by
  rw [not_crosses_iff,full_iff,all_iff,Finset.card_eq_zero,← Finset.disjoint_iff_inter_eq_empty,
    disjoint_comm]
  tauto

lemma walk_good (M : Rows n) (t : Forest n) (v : Valid t) :
    (walk M M.card t).good = true ↔ Fit M t := by
  induction t with
  | nil => simp [walk,Fit,nodes]
  | leaf x =>
    have h : ¬ Crosses M {x} := by rw [crosses_comm]; exact not_crosses_singleton_left _ _
    by_cases hx : x ∈ M <;> simp [walk,WordMasks.load,hx,Fit,nodes,h]
  | cat l r ih ir =>
    rw [walk,separate,fit_cat]
    dsimp only
    rw [Bool.and_eq_true,ih v.1,ir v.2.1]
  | group t ih =>
    obtain ⟨ht,hh⟩ := cardinalities M M.card t v
    rw [walk,fit_group,compatible_count,wrap]
    rw [ht,hh]
    have hi := ih v
    split_ifs <;> simp only [Bool.and_eq_true,decide_eq_true_eq,hi] <;> tauto

structure Partition (M : Rows n) (t : Forest n) (c : Cut n) : Prop where
  validRest : Valid c.rest
  validChosen : Valid c.chosen
  apart : Disjoint (rows c.rest) (rows c.chosen)
  ground : rows c.rest ∪ rows c.chosen = rows t
  pending : c.placed = false → rows c.chosen = rows t ∩ M
  covered : c.placed = true → M ⊆ rows t
  events : nodes c.rest ∪ nodes c.chosen = if c.placed then insert M (nodes t) else nodes t
  space : weight c.rest + weight c.chosen ≤ weight t + (if c.placed then 1 else 0)
  stable : M ∈ nodes t → c.placed = true ∧ weight c.rest + weight c.chosen ≤ weight t

lemma seal_spec {M : Rows n} {t : Forest n} {c : Cut n} (p : Partition M t c)
    (h : M ⊆ rows t) :
    Valid (closeCut c) ∧ rows (closeCut c) = rows t ∧ nodes (closeCut c) = insert M (nodes t) ∧
    weight (closeCut c) ≤ weight t+1 := by
  have he := p.events
  have hw := p.space
  unfold closeCut
  split
  next hp =>
    simp only [hp, ↓reduceIte] at he hw
    obtain ⟨hr,hn,hc,hv⟩ := cat_spec c.rest c.chosen
    exact ⟨hv p.validRest p.validChosen p.apart,hr.trans p.ground,hn.trans he,hc.trans_le hw⟩
  next hp =>
    have hf : c.placed = false := by cases h' : c.placed <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at he hw
    have hm : rows c.chosen = M := (p.pending hf).trans (Finset.inter_eq_right.mpr h)
    obtain ⟨hr,hn,hc,hv⟩ := cat_spec c.rest (.group c.chosen)
    refine ⟨hv p.validRest p.validChosen p.apart,hr.trans p.ground,?_,?_⟩
    · rw [hn,nodes,hm,← he]
      ext x
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    · rw [hc,weight]
      omega

end PersistentPhylogeny.Hierarchy
