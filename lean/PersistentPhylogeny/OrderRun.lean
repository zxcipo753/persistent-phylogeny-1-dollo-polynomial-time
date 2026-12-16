module

public import PersistentPhylogeny.WholeRun

@[expose] public section

namespace PersistentPhylogeny.Run

open Hereditary
open scoped Classical

variable {n m : ℕ}

/-- Convert an injective observation ranking into its order type. -/
lemma dense_ranks (r : Fin n → ℕ) (hr : Function.Injective r) :
    ∃ ρ : Fin n ≃ Fin n, ∀ S, Intervals.TwoRuns r S →
      Intervals.TwoRuns (fun x => (ρ x).val) S := by
  let before := fun x => Finset.univ.filter (fun y => r y < r x)
  have bound (x : Fin n) : (before x).card < n := by
    have lt : before x ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro h
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ x))).2
    simpa using Finset.card_lt_card lt
  let f := fun x => (⟨(before x).card,bound x⟩ : Fin n)
  have strict : ∀ x y, r x < r y → (f x).val < (f y).val := by
    intro x y e
    change (before x).card < (before y).card
    apply Finset.card_lt_card
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans e⟩
    · intro h
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp
        (h (Finset.mem_filter.mpr ⟨Finset.mem_univ x,e⟩))).2
  have reflects : ∀ x y, (f x).val ≤ (f y).val → r x ≤ r y :=
    fun x y h => Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge h (strict y x e))
  have inj : Function.Injective f := fun x y h =>
    hr (Nat.le_antisymm (reflects _ _ (congrArg Fin.val h).le)
      (reflects _ _ (congrArg Fin.val h).ge))
  let ρ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have keep : ∀ S, Intervals.Interval r S → Intervals.Interval (fun x => (ρ x).val) S :=
    fun _ h x hx y hy z l u => h x hx y hy z (reflects _ _ l) (reflects _ _ u)
  refine ⟨ρ,?_⟩
  rintro S ⟨a,b,ha,hb,he⟩
  exact ⟨a,b,keep _ ha,keep _ hb,he⟩

/-- The outer option indicates a failed order check. Rejection by the
phylogeny algorithm is the inner option. -/
def checked (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) :=
  let p := Intervals.scanOrder (fun x => (ρ x).val) A M (List.finRange m)
  if p.1 then
    let z := execute (ordered ρ) A M L
    (some z,p.2+z.work)
  else (none,p.2)

theorem checked_order (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (hn : 0 < n) (hm : 0 < m) (hd : Downward (inactive A) L) :
    let z := checked ρ A M L
    z.2 ≤ 6600007*(n*m) ∧
    (z.1.isSome = true ↔ ∀ i ∈ inactive A,
      Intervals.TwoRuns (fun x => (ρ x).val) (support M i)) ∧
    ∀ r, z.1 = some r → Complete M L r ∧ r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m) := by
  obtain ⟨he,w⟩ := Intervals.order_check (fun x => (ρ x).val) A M
  rw [Nat.mul_assoc] at w
  unfold checked
  dsimp only
  split
  next h =>
    obtain ⟨v,q,b,s⟩ := whole_interval ρ A M L hn hm hd (he.mp h)
    refine ⟨?_,iff_of_true rfl (he.mp h),?_⟩
    · dsimp only
      omega
    · intro r e
      obtain rfl := Option.some.inj e
      exact ⟨v,q,s⟩
  next h =>
    exact ⟨w.trans (Nat.mul_le_mul_right _ (by decide : 7 ≤ 6600007)),
      iff_of_false Bool.false_ne_true (mt he.mpr h),by simp⟩

theorem one_call_run (A : Fin m → Bool) (M : Bank n m) (hn : 0 < n) (hm : 0 < m) :
    let answer := recognize n m (fun _ => false) (Intervals.masked A M)
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome = true → ∃ ρ : Fin n ≃ Fin n,
      ∀ L, Downward (inactive A) L →
        let z := checked ρ A M L
        z.2 ≤ 6600007*(n*m) ∧ ∃ r, z.1 = some r ∧ Complete M L r ∧
          r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m)) := by
  obtain ⟨_,no,yes⟩ := Intervals.one_call A M
  refine ⟨no,?_⟩
  intro hy
  obtain ⟨r,hr,all⟩ := yes hy
  obtain ⟨ρ,hρ⟩ := dense_ranks r hr
  refine ⟨ρ,?_⟩
  intro L hd
  obtain ⟨w,he,good⟩ := checked_order ρ A M L hn hm hd
  have ok := he.mpr (fun i hi => hρ _ (all i hi))
  obtain ⟨v,ev⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨w,v,ev,good _ ev⟩

end PersistentPhylogeny.Run
