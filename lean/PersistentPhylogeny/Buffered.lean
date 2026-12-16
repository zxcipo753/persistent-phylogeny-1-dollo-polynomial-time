module

public import PersistentPhylogeny.Elimination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Store one entry per address. Reads consult only the stored cells,
including when two inputs of a gate refer to the same previous cell. -/
namespace PersistentPhylogeny.Elimination

open Counterexamples UnitBudget

variable {m : ℕ}

def cells (t : Table m) (layer : Address m → Gate m) : Finset (Address m × Bool × ℕ) :=
  Finset.univ.image (fun p => (p,(layer p).execute t))

def load (rows : Finset (Address m × Bool × ℕ)) (p : Address m) : Bool :=
  decide (∃ r ∈ rows, r.1 = p ∧ r.2.1 = true)

def buffer (t : Table m) (layer : Address m → Gate m) : Table m × ℕ :=
  let rows := cells t layer
  (load rows,∑ r ∈ rows, r.2.2)

lemma address_injective (t : Table m) (layer : Address m → Gate m) :
    Function.Injective (fun p => (p,(layer p).execute t)) :=
  fun _ _ h => (Prod.mk.inj h).1

theorem buffer_spec (t : Table m) (layer : Address m → Gate m) :
    (cells t layer).card = (m*2)*(m*2) ∧ buffer t layer = materialize t layer := by
  have hi : Set.InjOn (fun p => (p,(layer p).execute t))
      (↑(Finset.univ : Finset (Address m))) := (address_injective t layer).injOn
  refine ⟨?_,Prod.ext ?_ ?_⟩
  · rw [cells,Finset.card_image_of_injOn hi,Finset.card_univ]
    simp [Address,Value]
  · funext p
    rw [Bool.eq_iff_iff]
    change decide (∃ r ∈ cells t layer, r.1 = p ∧ r.2.1 = true) = true ↔
      ((layer p).execute t).1 = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨r,hr,hp,hv⟩
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
      change q = p at hp
      subst q
      exact hv
    · exact fun h => ⟨(p,(layer p).execute t),
        Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,rfl,h⟩
  · simp only [buffer,cells,Finset.sum_image hi,materialize]

def tabulate : List (Fin m) → Table m → Table m × ℕ
  | [], t => (t,0)
  | i :: xs, t =>
    let u := buffer t (eliminate i)
    let r := tabulate xs u.1
    (r.1,u.2+r.2)

lemma tabulate_eq (xs : List (Fin m)) (t : Table m) : tabulate xs t = layers xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons i xs ih => simp only [tabulate,layers,(buffer_spec t (eliminate i)).2,ih]

def buffered (φ : List (Clause2 m)) : Bool × ℕ :=
  let u := buffer (fun _ => false) (compile φ)
  let r := tabulate (List.finRange m) u.1
  let ans := (finish m).execute r.1
  (ans.1,u.2+r.2+ans.2)

theorem buffered_eq (φ : List (Clause2 m)) : buffered φ = solve φ := by
  simp only [buffered,solve,initial,tabulate_eq,(buffer_spec (fun _ => false) (compile φ)).2]

theorem buffered_spec (φ : List (Clause2 m)) :
    ((buffered φ).1 = true ↔ SAT φ) ∧
    (buffered φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1) := by
  rw [buffered_eq]
  exact ⟨solve_correct φ,gate_count φ⟩

end PersistentPhylogeny.Elimination
