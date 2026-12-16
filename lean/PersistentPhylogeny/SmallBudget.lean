module

public import PersistentPhylogeny.Greedy
public import PersistentPhylogeny.Elimination

@[expose] public section

namespace PersistentPhylogeny.SmallBudget

open Hereditary UnitBudget Elimination

variable {n m : ℕ}

/-- The three outputs are the answer, the number of candidate tests and
pair tests, and the number of Boolean gates in the elimination circuit. -/
def decideSmall (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : Bool × ℕ × ℕ :=
  let a := Greedy.loop (m+1) S (cap n g b) Finset.univ
  if b = 0 then (a.1,a.2,0) else
    let u := solve (formula S g)
    (a.1 && u.1,a.2 + (pairGrid m).length,u.2)

theorem small_correct (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (hb : b ≤ 1) :
    let r := decideSmall S g b
    (r.1 = true ↔ Shared S g b) ∧
    r.2.1 ≤ 2*m*m ∧
    r.2.2 ≤ (m*2)*(m*2)*(6*(2*m*m)+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1) := by
  obtain ⟨ha,hc⟩ := Greedy.recognize_caps S (cap n g b) (cap_down n g b)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [decideSmall, ↓reduceIte]
    refine ⟨ha.trans (zero S g).symm,?_,Nat.zero_le _⟩
    rw [Nat.mul_assoc,two_mul]
    omega
  · simp only [decideSmall, Nat.one_ne_zero, ↓reduceIte]
    refine ⟨?_,?_,?_⟩
    · rw [Bool.and_eq_true,ha,budget_one]
    · rw [variables_length,Nat.mul_assoc,two_mul]
      exact Nat.add_le_add hc le_rfl
    · rw [gate_count]
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (quadratic S g).2)
          le_rfl)) le_rfl) le_rfl

end PersistentPhylogeny.SmallBudget
