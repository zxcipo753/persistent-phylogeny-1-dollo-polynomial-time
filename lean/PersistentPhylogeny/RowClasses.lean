module

public import PersistentPhylogeny.RunState

@[expose] public section

/-! Count distinct row strings by binary partition. Nodes with no rows
terminate immediately. A nonempty internal node partitions a list of row
indices by reading one cell per row. The cursor is a column index and
the two children get disjoint sublists of the index buffer. -/
namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

def partitionRows (M : Bank n m) : List (Fin m) → Rows n → ℕ × ℕ
  | [], P => (if P.Nonempty then 1 else 0,2)
  | i::is, P =>
    if P.Nonempty then
      let l := partitionRows M is (P.filter fun x => M x i = false)
      let r := partitionRows M is (P.filter fun x => M x i = true)
      (l.1+r.1,8+12*P.card+l.2+r.2)
    else (0,2)

lemma partition_spec (M : Bank n m) (is : List (Fin m)) (P : Rows n)
    (h : ∀ x ∈ P, ∀ y ∈ P, (∀ i ∈ is, M x i = M y i) → M x = M y) :
    (partitionRows M is P).1 = (P.image M).card ∧
    (partitionRows M is P).2 ≤ 2+24*P.card*is.length := by
  induction is generalizing P with
  | nil =>
    rw [partitionRows]
    by_cases hp : P.Nonempty
    · obtain ⟨x,hx⟩ := hp
      have eq : P.image M = {M x} := by
        ext z
        constructor
        · intro hz
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_singleton.mpr (h y hy x hx (by simp))
        · intro hz
          rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_image_of_mem _ hx
      simp [eq,show P.Nonempty from ⟨_,hx⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simp
  | cons i is ih =>
    rw [partitionRows]
    split
    next hp =>
      let C := fun v : Bool => P.filter (fun x => M x i = v)
      have sub (v : Bool) : C v ⊆ P := Finset.filter_subset _ _
      have aux (v : Bool) := ih (C v) (by
        intro x hx y hy he
        apply h _ (sub v hx) _ (sub v hy)
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        · exact he _ hj)
      have union : P = C false ∪ C true := by
        ext x
        simp only [C,Finset.mem_union,Finset.mem_filter]
        cases M x i <;> simp
      have sep : Disjoint ((C false).image M) ((C true).image M) := by
        rw [Finset.disjoint_left]
        intro z hx hy
        obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y,hy',he⟩ := Finset.mem_image.mp hy
        exact Bool.false_ne_true ((Finset.mem_filter.mp hx').2.symm.trans
          ((congrFun he i).symm.trans (Finset.mem_filter.mp hy').2))
      have ds : Disjoint (C false) (C true) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact Finset.disjoint_left.mp sep (Finset.mem_image_of_mem _ hx)
          (Finset.mem_image_of_mem _ hy)
      have sz : P.card = (C false).card+(C true).card :=
        (congrArg Finset.card union).trans (Finset.card_union_of_disjoint ds)
      obtain ⟨a,u⟩ := aux false
      obtain ⟨b,v⟩ := aux true
      constructor
      · change (partitionRows M is (C false)).1+(partitionRows M is (C true)).1 = _
        rw [a,b]
        exact ((congrArg (fun X : Rows n => (X.image M).card) union).trans
          (by rw [Finset.image_union,Finset.card_union_of_disjoint sep])).symm
      · change 8+12*P.card+(partitionRows M is (C false)).2+
          (partitionRows M is (C true)).2 ≤ _
        have pos := Finset.card_pos.mpr hp
        have eq : 24*P.card*(i::is).length =
            24*(C false).card*is.length+24*(C true).card*is.length+24*P.card := by
          rw [List.length_cons,sz]
          ring
        omega
    next hp =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hp]
      simp

def countRows (M : Bank n m) := partitionRows M (List.finRange m) Finset.univ

theorem profile_count (M : Bank n m) :
    (countRows M).1 = (profiles M).card ∧ (countRows M).2 ≤ 2+24*(n*m) := by
  have h := partition_spec M (List.finRange m) Finset.univ
    (fun _ _ _ _ he => funext (fun i => he i (by simp)))
  simpa only [countRows,profiles,Finset.card_univ,Fintype.card_fin,List.length_finRange,
    Nat.mul_assoc] using h

end PersistentPhylogeny.Run
