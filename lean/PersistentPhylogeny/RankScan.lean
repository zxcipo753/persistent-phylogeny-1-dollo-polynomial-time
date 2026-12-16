module

public import PersistentPhylogeny.Order

@[expose] public section

/-! Check a supplied order by taking the span of each column, then the
span of its holes. The upper endpoint is exclusive. Empty input yields
the empty span [0,0), so the same test handles constant columns. -/
namespace PersistentPhylogeny.Intervals

open Hereditary

variable {n m : ℕ} {r : Fin n → ℕ} {S : Rows n}

def hull (r : Fin n → ℕ) (S : Rows n) : Rows n :=
  Finset.univ.filter fun z => (∃ x ∈ S, r x ≤ r z) ∧ ∃ y ∈ S, r z ≤ r y

lemma in_hull (z : Fin n) :
    z ∈ hull r S ↔ (∃ x ∈ S, r x ≤ r z) ∧ ∃ y ∈ S, r z ≤ r y := by
  simp only [hull,Finset.mem_filter,Finset.mem_univ,true_and]

lemma hull_sub (r : Fin n → ℕ) (S : Rows n) : S ⊆ hull r S :=
  fun x hx => (in_hull x).mpr ⟨⟨x,hx,le_rfl⟩,x,hx,le_rfl⟩

lemma hull_interval (r : Fin n → ℕ) (S : Rows n) : Interval r (hull r S) := by
  intro x hx y hy z hxz hzy
  obtain ⟨a,ha,hax⟩ := ((in_hull x).mp hx).1
  obtain ⟨b,hb,hyb⟩ := ((in_hull y).mp hy).2
  exact (in_hull z).mpr ⟨⟨a,ha,hax.trans hxz⟩,b,hb,hzy.trans hyb⟩

lemma hull_le_iff (r : Fin n → ℕ) (S : Rows n) : hull r S ⊆ S ↔ Interval r S := by
  constructor
  · intro h x hx y hy z hxz hzy
    exact h ((in_hull z).mpr ⟨⟨x,hx,hxz⟩,y,hy,hzy⟩)
  · intro h z hz
    obtain ⟨⟨x,hx,hxz⟩,y,hy,hzy⟩ := (in_hull z).mp hz
    exact h x hx y hy z hxz hzy

theorem holes_iff (r : Fin n → ℕ) (S : Rows n) :
    Interval r (hull r S \ S) ↔ TwoRuns r S := by
  constructor
  · intro h
    have he : hull r S \ (hull r S \ S) = S := by
      ext z
      simp only [Finset.mem_sdiff]
      exact ⟨fun hz => Classical.byContradiction (fun h' => hz.2 ⟨hz.1,h'⟩),
        fun hz => ⟨hull_sub r S hz,fun hn => hn.2 hz⟩⟩
    have hd := difference (hull_interval r S) h
    rw [he] at hd
    exact hd
  · rintro ⟨A,B,ha,hb,he⟩ x hx y hy z hxz hzy
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨hull_interval r S x h₁ y h₃ z hxz hzy,?_⟩
    intro hz
    obtain ⟨u,hu,hux⟩ := ((in_hull x).mp h₁).1
    obtain ⟨v,hv,hyv⟩ := ((in_hull y).mp h₃).2
    rw [he] at hu hv hz h₂ h₄
    rcases Finset.mem_union.mp hz with za | zb
    · have ub := (Finset.mem_union.mp hu).resolve_left fun ua =>
        h₂ (Finset.mem_union_left _ (ha u ua z za x hux hxz))
      have vb := (Finset.mem_union.mp hv).resolve_left fun va =>
        h₄ (Finset.mem_union_left _ (ha z za v va y hzy hyv))
      exact h₂ (Finset.mem_union_right _ (hb u ub v vb x hux (hxz.trans (hzy.trans hyv))))
    · have ua := (Finset.mem_union.mp hu).resolve_right fun ub =>
        h₂ (Finset.mem_union_right _ (hb u ub z zb x hux hxz))
      have va := (Finset.mem_union.mp hv).resolve_right fun vb =>
        h₄ (Finset.mem_union_right _ (hb z zb v vb y hzy hyv))
      exact h₂ (Finset.mem_union_left _ (ha u ua v va x hux (hxz.trans (hzy.trans hyv))))

def upper (r : Fin n → ℕ) : List (Fin n) → ℕ × ℕ
  | [] => (0,0)
  | x :: xs =>
    let a := upper r xs
    (max (r x+1) a.1,a.2+1)

def lower (r : Fin n → ℕ) (b : ℕ) : List (Fin n) → ℕ × ℕ
  | [] => (b,0)
  | x :: xs =>
    let a := lower r b xs
    (min (r x) a.1,a.2+1)

lemma upper_spec (r : Fin n → ℕ) (xs : List (Fin n)) (z : ℕ) :
    (z < (upper r xs).1 ↔ ∃ x ∈ xs, z ≤ r x) ∧ (upper r xs).2 = xs.length := by
  induction xs with
  | nil => simp [upper]
  | cons x xs ih =>
    have h : z < max (r x+1) (upper r xs).1 ↔ z ≤ r x ∨ z < (upper r xs).1 := by omega
    refine ⟨?_,congrArg Nat.succ ih.2⟩
    simp only [upper,List.mem_cons,exists_eq_or_imp,h,ih.1]

lemma lower_spec (r : Fin n → ℕ) (xs : List (Fin n)) (b z : ℕ) :
    ((lower r b xs).1 ≤ z ↔ b ≤ z ∨ ∃ x ∈ xs, r x ≤ z) ∧ (lower r b xs).2 = xs.length := by
  induction xs with
  | nil => simp [lower]
  | cons x xs ih =>
    have h : min (r x) (lower r b xs).1 ≤ z ↔ r x ≤ z ∨ (lower r b xs).1 ≤ z := by omega
    refine ⟨?_,congrArg Nat.succ ih.2⟩
    simp only [lower,List.mem_cons,exists_eq_or_imp,h,ih.1]
    tauto

structure Bounds where
  lo : ℕ
  hi : ℕ
  visits : ℕ

def Bounds.hit (b : Bounds) (z : ℕ) := decide (b.lo ≤ z ∧ z < b.hi)

def bounds (r : Fin n → ℕ) (f : Fin n → Bool) : Bounds :=
  let rows := List.finRange n
  let xs := rows.filter f
  let hi := upper r xs
  let lo := lower r hi.1 xs
  ⟨lo.1,hi.1,rows.length+hi.2+lo.2⟩

lemma bounds_spec (r : Fin n → ℕ) (f : Fin n → Bool) (S : Rows n)
    (hf : ∀ x, f x = true ↔ x ∈ S) :
    (∀ x, (bounds r f).hit (r x) = true ↔ x ∈ hull r S) ∧ (bounds r f).visits ≤ 3*n := by
  let xs := (List.finRange n).filter f
  have hxs : ∀ x, x ∈ xs ↔ x ∈ S := by
    intro x
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,hf]
  constructor
  · intro z
    change decide ((lower r (upper r xs).1 xs).1 ≤ r z ∧ r z < (upper r xs).1) = true ↔ _
    rw [decide_eq_true_eq,(lower_spec _ _ _ _).1,in_hull]
    have hlo : (∃ x ∈ xs, r x ≤ r z) ↔ ∃ x ∈ S, r x ≤ r z := by simp only [hxs]
    have hup : r z < (upper r xs).1 ↔ ∃ y ∈ S, r z ≤ r y := by
      rw [(upper_spec _ _ _).1]
      simp only [hxs]
    rw [hlo,← hup]
    exact ⟨fun h => ⟨h.1.resolve_left (Nat.not_le_of_gt h.2),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  · have he : xs.length ≤ n := (List.length_filter_le _ _).trans_eq List.length_finRange
    change (List.finRange n).length + (upper r xs).2 + (lower r (upper r xs).1 xs).2 ≤ _
    rw [List.length_finRange,(upper_spec _ _ 0).2,(lower_spec _ _ _ 0).2]
    omega

def inspect (r : Fin n → ℕ) (f : Fin n → Bool) : Bool × ℕ :=
  let outer := bounds r f
  let gap := fun x => outer.hit (r x) && !(f x)
  let inner := bounds r gap
  let rows := List.finRange n
  let bad := rows.filter (fun x => inner.hit (r x) && !(gap x))
  (bad.isEmpty,outer.visits+inner.visits+rows.length)

lemma neg_bit (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem inspect_spec (r : Fin n → ℕ) (f : Fin n → Bool) (S : Rows n)
    (hf : ∀ x, f x = true ↔ x ∈ S) :
    ((inspect r f).1 = true ↔ TwoRuns r S) ∧ (inspect r f).2 ≤ 7*n := by
  let gap := fun x => (bounds r f).hit (r x) && !(f x)
  let T := hull r S \ S
  obtain ⟨he,hc⟩ := bounds_spec r f S hf
  have ht : ∀ x, gap x = true ↔ x ∈ T := by
    intro x
    simp only [gap,T,Bool.and_eq_true,neg_bit,he,hf,Finset.mem_sdiff]
  obtain ⟨hi,hw⟩ := bounds_spec r gap T ht
  let bad := (List.finRange n).filter (fun x => (bounds r gap).hit (r x) && !(gap x))
  have hx : ∀ x, x ∈ bad ↔ x ∈ hull r T ∧ x ∉ T := by
    intro x
    simp only [bad,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
      neg_bit,hi,ht]
  constructor
  · change bad.isEmpty = true ↔ _
    rw [List.isEmpty_iff,← holes_iff,← hull_le_iff]
    constructor
    · intro h x hmem
      by_contra hn
      have hh := (hx x).mpr ⟨hmem,hn⟩
      rw [h] at hh
      exact List.not_mem_nil hh
    · intro h
      cases e : bad with
      | nil => rfl
      | cons x xs =>
        have hh : x ∈ bad := by rw [e]; exact List.mem_cons_self
        obtain ⟨h₁,h₂⟩ := (hx x).mp hh
        exact (h₂ (h h₁)).elim
  · change (bounds r f).visits + (bounds r gap).visits + (List.finRange n).length ≤ _
    rw [List.length_finRange]
    omega

def scanOrder (r : Fin n → ℕ) (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    List (Fin m) → Bool × ℕ
  | [] => (true,0)
  | i :: xs =>
    let a := inspect r (fun x => M x i)
    let b := scanOrder r A M xs
    ((A i || a.1) && b.1,a.2+b.2)

theorem order_check (r : Fin n → ℕ) (A : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    let v := scanOrder r A M (List.finRange m)
    (v.1 = true ↔ ∀ i ∈ inactive A, TwoRuns r (support M i)) ∧ v.2 ≤ 7*n*m := by
  have aux : ∀ xs : List (Fin m),
      ((scanOrder r A M xs).1 = true ↔ ∀ i ∈ xs, A i = false → TwoRuns r (support M i)) ∧
      (scanOrder r A M xs).2 ≤ 7*n*xs.length := by
    intro xs
    induction xs with
    | nil => simp [scanOrder]
    | cons i xs ih =>
      obtain ⟨he,hc⟩ := inspect_spec r (fun x => M x i) (support M i)
        (fun x => by simp [support])
      constructor
      · simp only [scanOrder,Bool.and_eq_true,Bool.or_eq_true,he,ih.1,List.forall_mem_cons]
        cases A i <;> simp
      · exact (Nat.add_le_add hc ih.2).trans (by rw [List.length_cons,Nat.mul_succ,Nat.add_comm])
  simpa only [List.length_finRange,List.mem_finRange,true_implies,inactive,
    Finset.mem_filter,Finset.mem_univ,true_and] using aux (List.finRange m)

end PersistentPhylogeny.Intervals
