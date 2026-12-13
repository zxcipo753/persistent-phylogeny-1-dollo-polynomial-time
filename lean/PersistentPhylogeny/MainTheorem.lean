module

public import PersistentPhylogeny.SpecGate
public import PersistentPhylogeny.Laminar
public import PersistentPhylogeny.PairedColumns
public import PersistentPhylogeny.Closure
public import PersistentPhylogeny.Components
public import PersistentPhylogeny.Algorithm
public import PersistentPhylogeny.Counterexamples

@[expose] public section

/-!
# Main Theorem Assembly and Independent `rfl` Spec-Gate

Wires together all verified modules (`Laminar`, `PairedColumns`, `Closure`, `Components`,
`Algorithm`, `Counterexamples`) to discharge every top-level `PersistentPhylogeny.SpecGate`
statement and confirm each statement definitionally via `rfl` with strictly standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace PersistentPhylogeny.MainTheorem

open PersistentPhylogeny
open PersistentPhylogeny.SpecGate
open PersistentPhylogeny.Counterexamples

/-! ### 1. Top-Level Headline Theorems Discharging `SpecGate` -/

/-- **Theorem 1** (General rooted binary 1-Dollo persistent phylogeny recognition & construction). -/
theorem theorem1_main : Theorem1Stmt :=
  ⟨fun n m initActive M => recognize n m initActive M,
   fun _ _ initActive M => theorem1_correctness initActive M⟩

/-- **Theorem 1 (Zero-Root Specialization)**. -/
theorem theorem1_zero_root : Theorem1ZeroRootStmt :=
  ⟨fun n m M => recognize n m (fun _ => false) M,
   fun _ _ M => theorem1_correctness (fun _ => false) M⟩

/-- **Theorem 1 (Full Constructive + Polynomial `O(n^3 m^3)` Time & `O(nm + n^2)` Space)**:
On every `n × m` binary matrix (`n, m ≥ 1`) with arbitrary initially active set `initActive`,
the deterministic recognizer `recognize` / `recognizeTraced`:
1. decides `HasPersistentTree n m initActive M` exactly without backtracking,
2. constructs a valid `CompactTree` with `≤ 2 * m` edges on every feasible input,
3. executes at most `2 * m` outer iterations and at most `m ^ 2` closure trials,
4. keeps at most `2 * n` active red/closure sets (`O(n m + n ^ 2)` working words), and
5. performs at most `32 * n ^ 3 * m ^ 3` primitive bit-level operations. -/
theorem theorem1_full_polytime {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool) :
    ((recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
    (∀ T, recognize n m initActive M = some T → T.Valid M ∧ T.numEdges ≤ 2 * m) ∧
    let st := (recognizeTraced n m initActive M).2
    st.outerIters ≤ 2 * m ∧
    st.trialCount ≤ m ^ 2 ∧
    st.maxRedCard ≤ 2 * n ∧
    st.maxClosureCard ≤ 2 * n ∧
    st.bitOps ≤ 32 * n ^ 3 * m ^ 3 :=
  ⟨(theorem1_correctness initActive M).1,
   (theorem1_correctness initActive M).2,
   theorem1_polynomial_bounds hn hm initActive M⟩

/-- **Lemma 2** (Paired columns with initially active characters). -/
theorem lemma2_main : Lemma2Stmt :=
  fun _ _ initActive M => lemma2_paired_columns initActive M

/-- **Lemma 3** (Forcing rule). -/
theorem lemma3_main : Lemma3Stmt :=
  fun _ _ _ _ hcomp _ hD _ hS hcr => lemma3_completion hcomp hD hS hcr

/-- **Laminar Size Bound** (`≤ 2n - 1` distinct nonempty members, Section 3). -/
theorem laminar_card_bound_main (n : ℕ) (H : Finset (Finset (Fin n)))
    (hlam : Laminar H) (hne : ∀ A ∈ H, A.Nonempty) :
    H.card ≤ 2 * n - 1 :=
  card_laminar_fin_le H hlam hne

/-- **Theorem 4** (Extension by laminar closure — declarative form). -/
theorem theorem4_main : Theorem4Stmt :=
  fun _ F Q => theorem4_extension F Q

/-- **Theorem 4** (Extension by laminar closure — computable `close` form). -/
theorem theorem4_close_main (n : ℕ) (F Q : Finset (Finset (Fin n))) :
    Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome :=
  theorem4_extension_close F Q

/-- **Corollary 6** (Successful red-black reduction equivalence). -/
theorem corollary6_main : Corollary6Stmt :=
  fun _ P R => corollary6_red_black_reduction P R

/-- **Lemma 7** (Ordinary-list completeness — full-gain minimal ordinary signature). -/
theorem lemma7_main {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)}
    (hW : W ∈ activeComponents (P ∪ R))
    (hnoBlack : W ∉ restrictEdges P W)
    (hnoRed : W ∉ restrictEdges R W)
    (hphi : Phi (restrictEdges P W) (restrictEdges R W)) :
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
      (∀ S ∈ restrictEdges P W, B S ⊆ W) ∧
      ∃ x₀ ∈ W,
        let q := ordinarySignature (restrictEdges P W) x₀
        q.Nonempty ∧
        (∀ y ∈ W, (ordinarySignature (restrictEdges P W) y).Nonempty →
          ordinarySignature (restrictEdges P W) y ⊆ q →
          ordinarySignature (restrictEdges P W) y = q) ∧
        (∀ S ∈ q, S ∪ B S = W) :=
  lemma7_ordinary_source hW hnoBlack hnoRed hphi

/-! ### 2. Sections 4–8 Explicit Families and Obstructions Re-Exported -/

theorem two_sweep_necessity_main :
    let F := Finset.univ.image fiveRowSupports
    let D0 : Finset (Fin 5) := {2, 4}
    let H1 := ({D0} : Finset (Finset (Fin 5))) ∪ forcedSets F {D0}
    HasZeroRootPersistentTree 5 4 (matrixOfSupports fiveRowSupports) ∧
    Laminar H1 ∧ H1.card = 5 ∧ close F {D0} = none :=
  five_row_two_sweep_necessity

theorem prop74_4x3_main :
    HasZeroRootPersistentTree 4 3 (matrixOfSupports tiny4x3Supports) ∧
    Phi ({({1, 3} : Finset (Fin 4)), {2, 3}}) {({3} : Finset (Fin 4))} ∧
    Phi ({({2, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {2}} ∧
    Phi ({({1, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {1}} :=
  prop74_4x3_counterexample

theorem prop74_6x4_main :
    HasZeroRootPersistentTree 6 4 (matrixOfSupports sixRowSupports) ∧
    (∀ i, Disjoint (sixRowLosses1 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses1 i) ∪
      Finset.univ.image sixRowLosses1) ∧
    (∀ i, Disjoint (sixRowLosses2 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses2 i) ∪
      Finset.univ.image sixRowLosses2) :=
  prop74_6x4_two_continuations

theorem shortcut_5x5_6x6_main :
    HasZeroRootPersistentTree 5 5 (matrixOfSupports shortcut5x5Supports) ∧
    HasZeroRootPersistentTree 6 6 (matrixOfSupports shortcut6x6Supports) :=
  shortcut_5x5_and_6x6_feasible

theorem infeasible_path_red123_main :
    ¬ Phi ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}}) {({0, 1, 2} : Finset (Fin 4))} :=
  infeasible_path_with_red123

theorem infeasible_H0_main :
    ¬ HasZeroRootPersistentTree 4 4 (matrixOfSupports H0Supports) :=
  infeasible_H0

theorem activeCalls_exact_main (k : ℕ) : activeCalls k = 3 * 2 ^ k - 2 :=
  activeCalls_closed_form k

theorem Kk_feasible_all_k_main (k : ℕ) :
    HasZeroRootPersistentTree (5 + 4 * k) (5 + 3 * k) (matrixOfSupports (KkSupports k)) :=
  Kk_feasible_all_k k

theorem Jk_red123_infeasible_all_k_main (k : ℕ) :
    let F := (Finset.univ.filter (fun c : Fin (5 + 3 * k) => c.val < 3 + 3 * k)).image (KkSupports k)
    let D : Finset (Fin (5 + 4 * k)) := Finset.univ.filter (fun r => r.val < 3)
    ¬ Phi F {D} :=
  Jk_with_red123_infeasible_all_k k

theorem exists_2cnf_majority_main {p q : ℕ} (φ : List (Clause2 (p + q)))
    {x₁ x₂ x₃ : Fin p → Bool}
    (h1 : Exists2CNFRel p q φ x₁) (h2 : Exists2CNFRel p q φ x₂) (h3 : Exists2CNFRel p q φ x₃) :
    Exists2CNFRel p q φ (maj3 x₁ x₂ x₃) :=
  exists_2cnf_closed_under_majority φ h1 h2 h3

theorem three_arms_not_2cnf_main :
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) ∧
    ¬ ThreeArmsLossProj (fun _ => true) ∧
    ∀ (q : ℕ) (φ : List (Clause2 (3 + q))),
      ¬ (∀ v : Fin 3 → Bool, Exists2CNFRel 3 q φ v ↔ ThreeArmsLossProj v) :=
  three_arms_not_exists_2cnf

theorem four_arms_helly_main :
    ¬ HasZeroRootPersistentTree 5 4 (matrixOfSupports fourArmsSupports) ∧
    ∀ drop : Fin 4,
      Phi ((Finset.univ.erase drop).image fourArmsSupports) ∅ :=
  four_arms_helly_failure

/-! ### 3. Definitional `rfl` Spec-Gate Confirmations -/

/-- Definitional `rfl` confirmation that `Theorem1Stmt` expands directly to the un-wrapped
textbook recognition & construction statement. -/
theorem spec_gate_rfl_theorem1 :
    Theorem1Stmt =
      (∃ (alg : ∀ (n m : ℕ) (initActive : Fin m → Bool),
          (Fin n → Fin m → Bool) → Option (CompactTree n m initActive)),
        ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
          ((alg n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
          (∀ T : CompactTree n m initActive, alg n m initActive M = some T →
            T.Valid M ∧ T.numEdges ≤ 2 * m)) :=
  rfl

/-- Definitional `rfl` confirmation for `Lemma2Stmt`. -/
theorem spec_gate_rfl_lemma2 :
    Lemma2Stmt =
      (∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
        HasPersistentTree n m initActive M ↔
          Phi (inactiveSupports initActive M) (activeZeroSets initActive M)) :=
  rfl

/-- Definitional `rfl` confirmation for `Lemma3Stmt`. -/
theorem spec_gate_rfl_lemma3 :
    Lemma3Stmt =
      (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
        IsCompletion F Q B →
        ∀ D ∈ Q, ∀ S ∈ F, Crosses D S → S ∪ B S = D ∪ S ∧ B S = D \ S) :=
  rfl

/-- Definitional `rfl` confirmation for `Theorem4Stmt`. -/
theorem spec_gate_rfl_theorem4 :
    Theorem4Stmt =
      (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
        Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q) :=
  rfl

/-- Definitional `rfl` confirmation for `Corollary6Stmt`. -/
theorem spec_gate_rfl_corollary6 :
    Corollary6Stmt =
      (∀ (n : ℕ) (P R : Finset (Finset (Fin n))),
        HasRedBlackReduction P R ↔ Phi P R) :=
  rfl

/-! ### 4. Concrete Non-Vacuity Witnesses (Including Initially Active Characters) -/

/-- Non-vacuity check: `recognize` genuinely accepts the 4×3 branching matrix (zero-root),
genuine initially-active instances, and rejects the infeasible 4-cycle `H₀`. -/
theorem nonvacuity_recognize_yes_and_no :
    (recognize 4 3 (fun _ => false) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 3 (fun i => decide (i = 0)) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 4 (fun _ => false) (matrixOfSupports H0Supports)).isSome = false := by
  decide

end PersistentPhylogeny.MainTheorem
