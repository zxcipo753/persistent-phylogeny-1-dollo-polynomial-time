module

public import PersistentPhylogeny.WordGreedy
public import PersistentPhylogeny.WordSAT
public import PersistentPhylogeny.BitVerifier

@[expose] public section

/-! Construct both signs of clauses in a single pass through the ordered
column pairs. The negative list is the initial tail of the final formula.
A self-pair handles a single request. -/
namespace PersistentPhylogeny.WordBudget

open WordMasks WordSAT UnitBudget Counterexamples Hereditary

variable {n m : ℕ}

def build (F : Rows m) (S : Fin m → Rows n) (g : Graph m) :
    List (Fin m × Fin m) → Cost (List (Clause2 m) × List (Clause2 m))
  | [] => (([],[]),3)
  | p :: ps =>
    let r := build F S g ps
    let h := check F S g 1 (S p.1) (S p.2)
    let yes := if g p.1 p.2 then clause true p :: r.1.1 else r.1.1
    let no := if h.1 then r.1.2 else clause false p :: r.1.2
    ((yes,no),r.2+(h.2+20))

lemma build_spec (S : Fin m → Rows n) (g : Graph m) (xs : List (Fin m × Fin m)) :
    (build Finset.univ S g xs).1 =
      ((xs.filter (fun p => g p.1 p.2)).map (clause true),
       (xs.filter (fun p => !(passes S g p.1 p.2))).map (clause false)) ∧
    (build Finset.univ S g xs).2 ≤ 3+xs.length*(checkCost n m+20) := by
  induction xs with
  | nil => simp [build]
  | cons p ps ih =>
    obtain ⟨hv,hc⟩ := mask_closure Finset.univ S g 1 (S p.1) (S p.2)
    change (check Finset.univ S g 1 (S p.1) (S p.2)).1 = passes S g p.1 p.2 at hv
    constructor
    · cases he : g p.1 p.2 <;> cases hh : passes S g p.1 p.2 <;>
        simp [build,ih.1,hv,he,hh]
    · rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add ih.2 (Nat.add_le_add_right hc _)

def concat : List (Clause2 m) → List (Clause2 m) → Cost (List (Clause2 m))
  | [], ys => (ys,1)
  | x :: xs, ys =>
    let r := concat xs ys
    (x::r.1,r.2+7)

lemma concat_spec (xs ys : List (Clause2 m)) :
    concat xs ys = (xs ++ ys,1+xs.length*7) := by
  induction xs with
  | nil => simp [concat]
  | cons x xs ih => simp [concat,ih,Nat.succ_mul,Nat.add_assoc]

def clauses (S : Fin m → Rows n) (g : Graph m) : Cost (List (Clause2 m)) :=
  let a := WordMasks.initial m
  let r := build a.1 S g (pairGrid m)
  let f := concat r.1.1 r.1.2
  (f.1,a.2+r.2+f.2)

def formulaCost (n m : ℕ) := (2+m*5)+(3+m*m*(checkCost n m+20))+(1+m*m*7)

theorem word_clauses (S : Fin m → Rows n) (g : Graph m) :
    (clauses S g).1 = formula S g ∧ (clauses S g).2 ≤ formulaCost n m := by
  obtain ⟨hv,hc⟩ := build_spec S g (pairGrid m)
  rw [variables_length] at hc
  have h := List.length_filter_le (fun p => g p.1 p.2) (pairGrid m)
  rw [variables_length] at h
  unfold clauses
  simp only [initial_eq,concat_spec,hv,List.length_map]
  refine ⟨rfl,?_⟩
  exact Nat.add_le_add (Nat.add_le_add_left hc _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right 7 h) _)

def recognizeBits (S : Fin m → Rows n) (g : Graph m) (b : ℕ) : Cost Bool :=
  let r := decideCaps S g b
  if b = 0 then (r.1,r.2+1) else
    let f := clauses S g
    let t := decideSAT f.1
    (r.1 && t.1,r.2+f.2+t.2+2)

def polynomial (n m : ℕ) := capsCost n m + formulaCost n m + satCost m (2*m*m) + 2

theorem word_small (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (hb : b ≤ 1) :
    ((recognizeBits S g b).1 = true ↔ Shared S g b) ∧
    (recognizeBits S g b).2 ≤ polynomial n m := by
  obtain ⟨he,hc⟩ := mask_greedy S g b
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · refine ⟨he.trans (zero S g).symm,?_⟩
    change (decideCaps S g 0).2+1 ≤ _
    unfold polynomial
    omega
  · obtain ⟨hv,hw⟩ := word_clauses S g
    obtain ⟨ht,hq⟩ := table_sat (formula S g)
    have hq' := hq.trans (sat_mono (quadratic S g).2 m)
    simp only [recognizeBits,Nat.one_ne_zero,↓reduceIte,hv,Bool.and_eq_true]
    constructor
    · rw [he,ht,unit]
    · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hc hw) hq') _

end PersistentPhylogeny.WordBudget
