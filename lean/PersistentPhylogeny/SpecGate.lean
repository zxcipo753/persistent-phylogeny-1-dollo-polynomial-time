module

public import PersistentPhylogeny.Spec
public import PersistentPhylogeny.Hereditary
public import PersistentPhylogeny.Decision
public import PersistentPhylogeny.CellProbes
public import PersistentPhylogeny.Projections
public import PersistentPhylogeny.Joint
public import PersistentPhylogeny.Matching
public import PersistentPhylogeny.UnitBudget
public import PersistentPhylogeny.Elimination
public import PersistentPhylogeny.Offers
public import PersistentPhylogeny.Queries
public import PersistentPhylogeny.Reconstruction
public import PersistentPhylogeny.OracleTree
public import PersistentPhylogeny.Ordinary
public import PersistentPhylogeny.Intervals
public import PersistentPhylogeny.Search
public import PersistentPhylogeny.Certificates
public import PersistentPhylogeny.Uniform
public import PersistentPhylogeny.Prefix
public import PersistentPhylogeny.PackedSearch
public import PersistentPhylogeny.Transport
public import PersistentPhylogeny.Order
public import PersistentPhylogeny.Greedy
public import PersistentPhylogeny.SmallBudget
public import PersistentPhylogeny.Minimize
public import PersistentPhylogeny.Retries
public import PersistentPhylogeny.Sweeps
public import PersistentPhylogeny.BudgetWork
public import PersistentPhylogeny.Buffered
public import PersistentPhylogeny.RankScan
public import PersistentPhylogeny.NegativeLayers
public import PersistentPhylogeny.Encoding
public import PersistentPhylogeny.DirectOffers
public import PersistentPhylogeny.Direct
public import PersistentPhylogeny.FlatRetries
public import PersistentPhylogeny.BitVerifier
public import PersistentPhylogeny.BitReduction
public import PersistentPhylogeny.WordMasks
public import PersistentPhylogeny.WordClosure
public import PersistentPhylogeny.WordGreedy
public import PersistentPhylogeny.WordSAT
public import PersistentPhylogeny.WordBudget
public import PersistentPhylogeny.SparseGraph
public import PersistentPhylogeny.Adjacency
public import PersistentPhylogeny.Hierarchy
public import PersistentPhylogeny.HierarchyInsert
public import PersistentPhylogeny.HierarchySchedule
public import PersistentPhylogeny.EndpointBank
public import PersistentPhylogeny.EndpointSweep
public import PersistentPhylogeny.EndpointPrefix
public import PersistentPhylogeny.EncodedTime
public import PersistentPhylogeny.AddressLists
public import PersistentPhylogeny.QueueScan
public import PersistentPhylogeny.QueueStep
public import PersistentPhylogeny.QueueLoop
public import PersistentPhylogeny.QueuePlan
public import PersistentPhylogeny.Discovery
public import PersistentPhylogeny.DiscoveryPrefix
public import PersistentPhylogeny.RankTable
public import PersistentPhylogeny.ChildRanks
public import PersistentPhylogeny.ChildSearch
public import PersistentPhylogeny.IntervalCrossing
public import PersistentPhylogeny.ForestOwners
public import PersistentPhylogeny.ForestSearch
public import PersistentPhylogeny.RunState
public import PersistentPhylogeny.RowClasses
public import PersistentPhylogeny.RunQueue
public import PersistentPhylogeny.Containers
public import PersistentPhylogeny.Growth
public import PersistentPhylogeny.Refine
public import PersistentPhylogeny.RunLabels
public import PersistentPhylogeny.LiveRecords
public import PersistentPhylogeny.RunMemory
public import PersistentPhylogeny.RecordBank
public import PersistentPhylogeny.RunOrder
public import PersistentPhylogeny.RunPrefix
public import PersistentPhylogeny.FastPrep
public import PersistentPhylogeny.DenseCosts
public import PersistentPhylogeny.ClockRace
public import PersistentPhylogeny.Online
public import PersistentPhylogeny.RunPass
public import PersistentPhylogeny.RunLoop
public import PersistentPhylogeny.EmitRun
public import PersistentPhylogeny.WholeRun
public import PersistentPhylogeny.OrderRun
public import PersistentPhylogeny.Expanded
public import PersistentPhylogeny.FullBlocks
public import PersistentPhylogeny.FullGains
public import PersistentPhylogeny.FullLists
public import PersistentPhylogeny.FullCounts
public import PersistentPhylogeny.FullInput
public import PersistentPhylogeny.Karp

@[expose] public section

/-!
# Selected specifications for the unrestricted problem

These statements use the definitions in PersistentPhylogeny.Spec.
They omit arbitrary loss families, oracle complexity and machine costs.
- **Theorem 1, unrestricted case** (`Theorem1Stmt`, `Theorem1ZeroRootStmt`): Deterministic recognition and
  constructive realization of general rooted binary 1-Dollo persistent phylogeny (including
  initially active characters) returning a valid `CompactTree` with at most `2 * m` edges.
- **Lemma 2** (`Lemma2Stmt`): Paired-columns equivalence `HasPersistentTree ↔ Phi`.
- **Lemma 3** (`Lemma3Stmt`): Forcing rule `(A_i, B_i) = (D ∪ S_i, D \ S_i)`.
- **Theorem 4, unrestricted equivalence** (`Theorem4Stmt`): Extension by laminar closure
  `Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q`.
- **Corollary 6** (`Corollary6Stmt`): Red-black reduction equivalence
  `HasRedBlackReduction P R ↔ Phi P R`.
-/

namespace PersistentPhylogeny.SpecGate

/-- **Theorem 1, unrestricted case** (Exact recognition + constructive tree with at most `2 * m` edges,
including initially active characters). -/
def Theorem1Stmt : Prop :=
  ∃ (alg : ∀ (n m : ℕ) (initActive : Fin m → Bool),
      (Fin n → Fin m → Bool) → Option (CompactTree n m initActive)),
    ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
      ((alg n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
      (∀ T : CompactTree n m initActive, alg n m initActive M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)

/-- **Theorem 1, unrestricted case (Zero-Root Specialization)**. -/
def Theorem1ZeroRootStmt : Prop :=
  ∃ (alg : ∀ (n m : ℕ), (Fin n → Fin m → Bool) →
      Option (CompactTree n m (fun _ => false))),
    ∀ (n m : ℕ) (M : Fin n → Fin m → Bool),
      ((alg n m M).isSome ↔ HasZeroRootPersistentTree n m M) ∧
      (∀ T : CompactTree n m (fun _ => false), alg n m M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)

/-- **Lemma 2** (Paired columns with initially active characters). -/
def Lemma2Stmt : Prop :=
  ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasPersistentTree n m initActive M ↔
      Phi (inactiveSupports initActive M) (activeZeroSets initActive M)

/-- **Lemma 3** (Forcing rule). -/
def Lemma3Stmt : Prop :=
  ∀ (n : ℕ) (F Q : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
    IsCompletion F Q B →
    ∀ D ∈ Q, ∀ S ∈ F, Crosses D S → S ∪ B S = D ∪ S ∧ B S = D \ S

/-- **Theorem 4, unrestricted equivalence** (Extension by laminar closure). -/
def Theorem4Stmt : Prop :=
  ∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q

/-- **Corollary 6** (Successful red-black reduction equivalence). -/
def Corollary6Stmt : Prop :=
  ∀ (n : ℕ) (P R : Finset (Finset (Fin n))),
    HasRedBlackReduction P R ↔ Phi P R

end PersistentPhylogeny.SpecGate

/-! Closed statements for the indexed model, decision trees, search and budget constructions.
Each equality below expands a specification without rewriting the mathematical statement. -/

namespace PersistentPhylogeny.SpecGate

section
open Counterexamples

theorem theorem1_main_rfl :
    Theorem1Stmt =
    (∃ (alg : ∀ (n m : ℕ) (initActive : Fin m → Bool),
      (Fin n → Fin m → Bool) → Option (CompactTree n m initActive)),
    ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
      ((alg n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
      (∀ T : CompactTree n m initActive, alg n m initActive M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)) := rfl

theorem theorem1_zero_root_rfl :
    Theorem1ZeroRootStmt =
    (∃ (alg : ∀ (n m : ℕ), (Fin n → Fin m → Bool) →
      Option (CompactTree n m (fun _ => false))),
    ∀ (n m : ℕ) (M : Fin n → Fin m → Bool),
      ((alg n m M).isSome ↔ HasZeroRootPersistentTree n m M) ∧
      (∀ T : CompactTree n m (fun _ => false), alg n m M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)) := rfl

def theorem1_full_polytimeStmt : Prop :=
  ∀ {n m : ℕ} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ((recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
    (∀ T, recognize n m initActive M = some T → T.Valid M ∧ T.numEdges ≤ 2 * m) ∧
    let st := (recognizeTraced n m initActive M).2
    st.outerIters ≤ 2 * m ∧
    st.trialCount ≤ m ^ 2 ∧
    st.maxRedCard ≤ 2 * n ∧
    st.maxClosureCard ≤ 2 * n ∧
    st.bitOps ≤ 32 * n ^ 3 * m ^ 3

theorem theorem1_full_polytime_rfl :
    theorem1_full_polytimeStmt =
    (∀ {n m : ℕ} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ((recognize n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
    (∀ T, recognize n m initActive M = some T → T.Valid M ∧ T.numEdges ≤ 2 * m) ∧
    let st := (recognizeTraced n m initActive M).2
    st.outerIters ≤ 2 * m ∧
    st.trialCount ≤ m ^ 2 ∧
    st.maxRedCard ≤ 2 * n ∧
    st.maxClosureCard ≤ 2 * n ∧
    st.bitOps ≤ 32 * n ^ 3 * m ^ 3) := rfl

theorem lemma2_main_rfl :
    Lemma2Stmt =
    (∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasPersistentTree n m initActive M ↔
      Phi (inactiveSupports initActive M) (activeZeroSets initActive M)) := rfl

theorem lemma3_main_rfl :
    Lemma3Stmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))) (B : Finset (Fin n) → Finset (Fin n)),
    IsCompletion F Q B →
    ∀ D ∈ Q, ∀ S ∈ F, Crosses D S → S ∪ B S = D ∪ S ∧ B S = D \ S) := rfl

def laminar_card_bound_mainStmt : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))) (_hlam : Laminar H) (_hne : ∀ A ∈ H, A.Nonempty),
    H.card ≤ 2 * n - 1

theorem laminar_card_bound_main_rfl :
    laminar_card_bound_mainStmt =
    (∀ (n : ℕ) (H : Finset (Finset (Fin n))) (_hlam : Laminar H) (_hne : ∀ A ∈ H, A.Nonempty),
    H.card ≤ 2 * n - 1) := rfl

theorem theorem4_main_rfl :
    Theorem4Stmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q) := rfl

def theorem4_close_mainStmt : Prop :=
  ∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome

theorem theorem4_close_main_rfl :
    theorem4_close_mainStmt =
    (∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ (close F Q).isSome) := rfl

theorem corollary6_main_rfl :
    Corollary6Stmt =
    (∀ (n : ℕ) (P R : Finset (Finset (Fin n))),
    HasRedBlackReduction P R ↔ Phi P R) := rfl

def lemma7_mainStmt : Prop :=
  ∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoBlack : W ∉ restrictEdges P W) (_hnoRed : W ∉ restrictEdges R W) (_hphi : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
      (∀ S ∈ restrictEdges P W, B S ⊆ W) ∧
      ∃ x₀ ∈ W,
        let q := ordinarySignature (restrictEdges P W) x₀
        q.Nonempty ∧
        (∀ y ∈ W, (ordinarySignature (restrictEdges P W) y).Nonempty →
          ordinarySignature (restrictEdges P W) y ⊆ q →
          ordinarySignature (restrictEdges P W) y = q) ∧
        (∀ S ∈ q, S ∪ B S = W)

theorem lemma7_main_rfl :
    lemma7_mainStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoBlack : W ∉ restrictEdges P W) (_hnoRed : W ∉ restrictEdges R W) (_hphi : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ B : Finset (Fin n) → Finset (Fin n),
      IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧
      (∀ S ∈ restrictEdges P W, B S ⊆ W) ∧
      ∃ x₀ ∈ W,
        let q := ordinarySignature (restrictEdges P W) x₀
        q.Nonempty ∧
        (∀ y ∈ W, (ordinarySignature (restrictEdges P W) y).Nonempty →
          ordinarySignature (restrictEdges P W) y ⊆ q →
          ordinarySignature (restrictEdges P W) y = q) ∧
        (∀ S ∈ q, S ∪ B S = W)) := rfl

def two_sweep_necessity_mainStmt : Prop :=
  let F := Finset.univ.image fiveRowSupports
    let D0 : Finset (Fin 5) := {2, 4}
    let H1 := ({D0} : Finset (Finset (Fin 5))) ∪ forcedSets F {D0}
    HasZeroRootPersistentTree 5 4 (matrixOfSupports fiveRowSupports) ∧
    Laminar H1 ∧ H1.card = 5 ∧ close F {D0} = none

theorem two_sweep_necessity_main_rfl :
    two_sweep_necessity_mainStmt =
    (let F := Finset.univ.image fiveRowSupports
    let D0 : Finset (Fin 5) := {2, 4}
    let H1 := ({D0} : Finset (Finset (Fin 5))) ∪ forcedSets F {D0}
    HasZeroRootPersistentTree 5 4 (matrixOfSupports fiveRowSupports) ∧
    Laminar H1 ∧ H1.card = 5 ∧ close F {D0} = none) := rfl

def prop74_4x3_mainStmt : Prop :=
  HasZeroRootPersistentTree 4 3 (matrixOfSupports tiny4x3Supports) ∧
    Phi ({({1, 3} : Finset (Fin 4)), {2, 3}}) {({3} : Finset (Fin 4))} ∧
    Phi ({({2, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {2}} ∧
    Phi ({({1, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {1}}

theorem prop74_4x3_main_rfl :
    prop74_4x3_mainStmt =
    (HasZeroRootPersistentTree 4 3 (matrixOfSupports tiny4x3Supports) ∧
    Phi ({({1, 3} : Finset (Fin 4)), {2, 3}}) {({3} : Finset (Fin 4))} ∧
    Phi ({({2, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {2}} ∧
    Phi ({({1, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {1}}) := rfl

def prop74_6x4_mainStmt : Prop :=
  HasZeroRootPersistentTree 6 4 (matrixOfSupports sixRowSupports) ∧
    (∀ i, Disjoint (sixRowLosses1 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses1 i) ∪
      Finset.univ.image sixRowLosses1) ∧
    (∀ i, Disjoint (sixRowLosses2 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses2 i) ∪
      Finset.univ.image sixRowLosses2)

theorem prop74_6x4_main_rfl :
    prop74_6x4_mainStmt =
    (HasZeroRootPersistentTree 6 4 (matrixOfSupports sixRowSupports) ∧
    (∀ i, Disjoint (sixRowLosses1 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses1 i) ∪
      Finset.univ.image sixRowLosses1) ∧
    (∀ i, Disjoint (sixRowLosses2 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses2 i) ∪
      Finset.univ.image sixRowLosses2)) := rfl

def shortcut_5x5_6x6_mainStmt : Prop :=
  HasZeroRootPersistentTree 5 5 (matrixOfSupports shortcut5x5Supports) ∧
    HasZeroRootPersistentTree 6 6 (matrixOfSupports shortcut6x6Supports)

theorem shortcut_5x5_6x6_main_rfl :
    shortcut_5x5_6x6_mainStmt =
    (HasZeroRootPersistentTree 5 5 (matrixOfSupports shortcut5x5Supports) ∧
    HasZeroRootPersistentTree 6 6 (matrixOfSupports shortcut6x6Supports)) := rfl

def infeasible_path_red123_mainStmt : Prop :=
  ¬ Phi ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}}) {({0, 1, 2} : Finset (Fin 4))}

theorem infeasible_path_red123_main_rfl :
    infeasible_path_red123_mainStmt =
    (¬ Phi ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}}) {({0, 1, 2} : Finset (Fin 4))}) := rfl

def infeasible_H0_mainStmt : Prop :=
  ¬ HasZeroRootPersistentTree 4 4 (matrixOfSupports H0Supports)

theorem infeasible_H0_main_rfl :
    infeasible_H0_mainStmt =
    (¬ HasZeroRootPersistentTree 4 4 (matrixOfSupports H0Supports)) := rfl

def activeCalls_exact_mainStmt : Prop :=
  ∀ (k : ℕ),
    activeCalls k = 3 * 2 ^ k - 2

theorem activeCalls_exact_main_rfl :
    activeCalls_exact_mainStmt =
    (∀ (k : ℕ),
    activeCalls k = 3 * 2 ^ k - 2) := rfl

def Kk_feasible_all_k_mainStmt : Prop :=
  ∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4 * k) (5 + 3 * k) (matrixOfSupports (KkSupports k))

theorem Kk_feasible_all_k_main_rfl :
    Kk_feasible_all_k_mainStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4 * k) (5 + 3 * k) (matrixOfSupports (KkSupports k))) := rfl

def Jk_red123_infeasible_all_k_mainStmt : Prop :=
  ∀ (k : ℕ),
    let F := (Finset.univ.filter (fun c : Fin (5 + 3 * k) => c.val < 3 + 3 * k)).image (KkSupports k)
    let D : Finset (Fin (5 + 4 * k)) := Finset.univ.filter (fun r => r.val < 3)
    ¬ Phi F {D}

theorem Jk_red123_infeasible_all_k_main_rfl :
    Jk_red123_infeasible_all_k_mainStmt =
    (∀ (k : ℕ),
    let F := (Finset.univ.filter (fun c : Fin (5 + 3 * k) => c.val < 3 + 3 * k)).image (KkSupports k)
    let D : Finset (Fin (5 + 4 * k)) := Finset.univ.filter (fun r => r.val < 3)
    ¬ Phi F {D}) := rfl

def exists_2cnf_majority_mainStmt : Prop :=
  ∀ {p q : ℕ} (φ : List (Clause2 (p + q))) {x₁ x₂ x₃ : Fin p → Bool} (_h1 : Exists2CNFRel p q φ x₁) (_h2 : Exists2CNFRel p q φ x₂) (_h3 : Exists2CNFRel p q φ x₃),
    Exists2CNFRel p q φ (maj3 x₁ x₂ x₃)

theorem exists_2cnf_majority_main_rfl :
    exists_2cnf_majority_mainStmt =
    (∀ {p q : ℕ} (φ : List (Clause2 (p + q))) {x₁ x₂ x₃ : Fin p → Bool} (_h1 : Exists2CNFRel p q φ x₁) (_h2 : Exists2CNFRel p q φ x₂) (_h3 : Exists2CNFRel p q φ x₃),
    Exists2CNFRel p q φ (maj3 x₁ x₂ x₃)) := rfl

def three_arms_not_2cnf_mainStmt : Prop :=
  ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) ∧
    ¬ ThreeArmsLossProj (fun _ => true) ∧
    ∀ (q : ℕ) (φ : List (Clause2 (3 + q))),
      ¬ (∀ v : Fin 3 → Bool, Exists2CNFRel 3 q φ v ↔ ThreeArmsLossProj v)

theorem three_arms_not_2cnf_main_rfl :
    three_arms_not_2cnf_mainStmt =
    (ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) ∧
    ¬ ThreeArmsLossProj (fun _ => true) ∧
    ∀ (q : ℕ) (φ : List (Clause2 (3 + q))),
      ¬ (∀ v : Fin 3 → Bool, Exists2CNFRel 3 q φ v ↔ ThreeArmsLossProj v)) := rfl

def four_arms_helly_mainStmt : Prop :=
  ¬ HasZeroRootPersistentTree 5 4 (matrixOfSupports fourArmsSupports) ∧
    ∀ drop : Fin 4,
      Phi ((Finset.univ.erase drop).image fourArmsSupports) ∅

theorem four_arms_helly_main_rfl :
    four_arms_helly_mainStmt =
    (¬ HasZeroRootPersistentTree 5 4 (matrixOfSupports fourArmsSupports) ∧
    ∀ drop : Fin 4,
      Phi ((Finset.univ.erase drop).image fourArmsSupports) ∅) := rfl

def nonvacuity_recognize_yes_and_noStmt : Prop :=
  (recognize 4 3 (fun _ => false) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 3 (fun i => decide (i = 0)) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 4 (fun _ => false) (matrixOfSupports H0Supports)).isSome = false

theorem nonvacuity_recognize_yes_and_no_rfl :
    nonvacuity_recognize_yes_and_noStmt =
    ((recognize 4 3 (fun _ => false) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 3 (fun i => decide (i = 0)) (matrixOfSupports tiny4x3Supports)).isSome = true ∧
    (recognize 4 4 (fun _ => false) (matrixOfSupports H0Supports)).isSome = false) := rfl

end

section

def lemma5_i_componentsStmt : Prop :=
  ∀ {n : ℕ} (P R : Finset (Finset (Fin n))),
    Phi P R ↔ ∀ W ∈ activeComponents (P ∪ R), Phi (restrictEdges P W) (restrictEdges R W)

theorem lemma5_i_components_rfl :
    lemma5_i_componentsStmt =
    (∀ {n : ℕ} (P R : Finset (Finset (Fin n))),
    Phi P R ↔ ∀ W ∈ activeComponents (P ∪ R), Phi (restrictEdges P W) (restrictEdges R W)) := rfl

def lemma5_ii_redStmt : Prop :=
  ∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWR : W ∈ R) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi P (R.erase W)

theorem lemma5_ii_red_rfl :
    lemma5_ii_redStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWR : W ∈ R) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi P (R.erase W)) := rfl

def lemma5_ii_blackStmt : Prop :=
  ∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWP : W ∈ P) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi (P.erase W) R

theorem lemma5_ii_black_rfl :
    lemma5_ii_blackStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hWP : W ∈ P) (_hW : W ∈ activeComponents (P ∪ R)),
    Phi P R ↔ Phi (P.erase W) R) := rfl

def lemma5_iii_full_gainStmt : Prop :=
  ∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoRed : W ∉ restrictEdges R W) {B : Finset (Fin n) → Finset (Fin n)} (_hcomp : IsCompletion (restrictEdges P W) (restrictEdges R W) B) (_hBin : ∀ S ∈ restrictEdges P W, B S ⊆ W),
    ∃ S ∈ restrictEdges P W, S ∪ B S = W ∧ B S = W \ S

theorem lemma5_iii_full_gain_rfl :
    lemma5_iii_full_gainStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hnoRed : W ∉ restrictEdges R W) {B : Finset (Fin n) → Finset (Fin n)} (_hcomp : IsCompletion (restrictEdges P W) (restrictEdges R W) B) (_hBin : ∀ S ∈ restrictEdges P W, B S ⊆ W),
    ∃ S ∈ restrictEdges P W, S ∪ B S = W ∧ B S = W \ S) := rfl

def lemma5_iv_localStmt : Prop :=
  ∀ {n : ℕ} {P_W R_W : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hP : ∀ T ∈ P_W, T ⊆ W) (_hR : ∀ D ∈ R_W, D ⊆ W) (_hS : S ∈ P_W),
    (∃ B, IsCompletion P_W R_W B ∧ S ∪ B S = W) ↔
    Phi (P_W.erase S) (if (W \ S).Nonempty then insert (W \ S) R_W else R_W)

theorem lemma5_iv_local_rfl :
    lemma5_iv_localStmt =
    (∀ {n : ℕ} {P_W R_W : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hP : ∀ T ∈ P_W, T ⊆ W) (_hR : ∀ D ∈ R_W, D ⊆ W) (_hS : S ∈ P_W),
    (∃ B, IsCompletion P_W R_W B ∧ S ∪ B S = W) ↔
    Phi (P_W.erase S) (if (W \ S).Nonempty then insert (W \ S) R_W else R_W)) := rfl

def lemma5_iv_globalStmt : Prop :=
  ∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hSP : S ∈ P) (_hSne : S.Nonempty) (_hSW : S ⊆ W),
    Phi (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R) ↔
      (∀ W' ∈ activeComponents (P ∪ R), W' ≠ W →
        Phi (restrictEdges P W') (restrictEdges R W')) ∧
      (∃ B, IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧ S ∪ B S = W)

theorem lemma5_iv_global_rfl :
    lemma5_iv_globalStmt =
    (∀ {n : ℕ} {P R : Finset (Finset (Fin n))} {W S : Finset (Fin n)} (_hW : W ∈ activeComponents (P ∪ R)) (_hSP : S ∈ P) (_hSne : S.Nonempty) (_hSW : S ⊆ W),
    Phi (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R) ↔
      (∀ W' ∈ activeComponents (P ∪ R), W' ≠ W →
        Phi (restrictEdges P W') (restrictEdges R W')) ∧
      (∃ B, IsCompletion (restrictEdges P W) (restrictEdges R W) B ∧ S ∪ B S = W)) := rfl

end

section
open Hereditary

def forcingStmt : Prop :=
  ∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q : Family n} {L : Rule ι n} {i : ι} {D : Rows n} (_w : Witness F S Q L B) (_hD : D ∈ events F S B Q) (_hi : i ∈ F) (_hx : Crosses D (S i)),
    S i ∪ B i = D ∪ S i ∧ B i = D \ S i

theorem forcing_rfl :
    forcingStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q : Family n} {L : Rule ι n} {i : ι} {D : Rows n} (_w : Witness F S Q L B) (_hD : D ∈ events F S B Q) (_hi : i ∈ F) (_hx : Crosses D (S i)),
    S i ∪ B i = D ∪ S i ∧ B i = D \ S i) := rfl

def interior_leStmt : Prop :=
  ∀ {n : ℕ} {H : Family n} {M : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (E : Rows n),
    interior H M E ⊆ E

theorem interior_le_rfl :
    interior_leStmt =
    (∀ {n : ℕ} {H : Family n} {M : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (E : Rows n),
    interior H M E ⊆ E) := rfl

def projected_pairStmt : Prop :=
  ∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (b : Rows n) (_hd : Disjoint b A),
    interior H M (A ∪ b) ⊆ A ∪ b ∧ interior H M b ⊆ b ∧
      interior H M (A ∪ b) \ interior H M b = A

theorem projected_pair_rfl :
    projected_pairStmt =
    (∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (b : Rows n) (_hd : Disjoint b A),
    interior H M (A ∪ b) ⊆ A ∪ b ∧ interior H M b ⊆ b ∧
      interior H M (A ∪ b) \ interior H M b = A) := rfl

def interior_unionStmt : Prop :=
  ∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (E : Rows n),
    A ∪ interior H M E = interior H M (A ∪ E)

theorem interior_union_rfl :
    interior_unionStmt =
    (∀ {n : ℕ} {H : Family n} {M A : Rows n} (_hl : Laminar H) (_hs : ∀ x : Fin n, ({x} : Rows n) ∈ H) (_hm : 1 < M.card) (_ha : A ⊆ M) (_hmin : ∀ X ∈ H, A ⊆ X → M ⊆ X) (_hnc : ∀ X ∈ H, ¬ Crosses X A) (E : Rows n),
    A ∪ interior H M E = interior H M (A ∪ E)) := rfl

def extension_containmentStmt : Prop :=
  ∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q H : Family n} {L : Rule ι n} (_hd : Downward F L) (_w : Witness F S ∅ L B) (_he : checkedClose F S Q L = some H),
    ∃ B', Witness F S Q L B' ∧ ∀ i ∈ F, Shrinks H (S i) (B i) (B' i)

theorem extension_containment_rfl :
    extension_containmentStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {S B : ι → Rows n} {Q H : Family n} {L : Rule ι n} (_hd : Downward F L) (_w : Witness F S ∅ L B) (_he : checkedClose F S Q L = some H),
    ∃ B', Witness F S Q L B' ∧ ∀ i ∈ F, Shrinks H (S i) (B i) (B' i)) := rfl

def extensionStmt : Prop :=
  ∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ Feasible F S ∅ L ∧ (checkedClose F S Q L).isSome

theorem extension_rfl :
    extensionStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ Feasible F S ∅ L ∧ (checkedClose F S Q L).isSome) := rfl

def pairwiseStmt : Prop :=
  ∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ ∀ R ⊆ Q, R.card ≤ 2 → Feasible F S R L

theorem pairwise_rfl :
    pairwiseStmt =
    (∀ {ι : Type} {n : ℕ} {F : Finset ι} {L : Rule ι n} (_hd : Downward F L) (S : ι → Rows n) (Q : Family n),
    Feasible F S Q L ↔ ∀ R ⊆ Q, R.card ≤ 2 → Feasible F S R L) := rfl

def nonhereditaryStmt : Prop :=
  ¬ Downward Finset.univ badRule ∧
    Feasible Finset.univ badSupports ∅ badRule ∧
    (checkedClose Finset.univ badSupports {{0,1,2}} badRule).isSome ∧
    ¬ Feasible Finset.univ badSupports {{0,1,2}} badRule

theorem nonhereditary_rfl :
    nonhereditaryStmt =
    (¬ Downward Finset.univ badRule ∧
    Feasible Finset.univ badSupports ∅ badRule ∧
    (checkedClose Finset.univ badSupports {{0,1,2}} badRule).isSome ∧
    ¬ Feasible Finset.univ badSupports {{0,1,2}} badRule) := rfl

end

section
open Hereditary

def reconstructStmt : Prop :=
  ∀ {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (_hf : Feasible (inactive A) (support M) (activeZeroSets A M) L),
    ∃ T : CompactTree n m A, Output M L T

theorem reconstruct_rfl :
    reconstructStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {M : Fin n → Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (_hf : Feasible (inactive A) (support M) (activeZeroSets A M) L),
    ∃ T : CompactTree n m A, Output M L T) := rfl

def hereditary_pairsStmt : Prop :=
  ∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool),
    TreeExists A M L ↔ Feasible (inactive A) (support M) (activeZeroSets A M) L

theorem hereditary_pairs_rfl :
    hereditary_pairsStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool),
    TreeExists A M L ↔ Feasible (inactive A) (support M) (activeZeroSets A M) L) := rfl

end

section
open Hereditary

def short_listStmt : Prop :=
  ∀ {n m : ℕ} {F : Finset (Fin m)} (_hF : F.Nonempty) (S : Fin m → Rows n),
    (∃ i ∈ F, Quiet F S (S i)) ∨
    (∃ i ∈ F, ∃ W, S i ⊂ W ∧ (S i).Nonempty ∧ Quiet F S W ∧ Quiet F S (W \ S i)) ∨
    ∃ D, Offers F S D

theorem short_list_rfl :
    short_listStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} (_hF : F.Nonempty) (S : Fin m → Rows n),
    (∃ i ∈ F, Quiet F S (S i)) ∨
    (∃ i ∈ F, ∃ W, S i ⊂ W ∧ (S i).Nonempty ∧ Quiet F S W ∧ Quiet F S (W \ S i)) ∨
    ∃ D, Offers F S D) := rfl

end

section
open Hereditary Decision

def linear_queriesStmt : Prop :=
  ∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Solver F S Q

theorem linear_queries_rfl :
    linear_queriesStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Solver F S Q) := rfl

end

section
open Hereditary Decision

def reconstruction_queriesStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ∃ t : Decision (Query m n) (Option (CompactTree n m A)),
    ∀ L, Downward (inactive A) L →
      let r := run (Function.uncurry L) t
      r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧ ∀ T, r.2 = some T → Output M L T

theorem reconstruction_queries_rfl :
    reconstruction_queriesStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    ∃ t : Decision (Query m n) (Option (CompactTree n m A)),
    ∀ L, Downward (inactive A) L →
      let r := run (Function.uncurry L) t
      r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧ ∀ T, r.2 = some T → Output M L T) := rfl

end

section
open Uniform Hereditary Decision

def synthesisStmt : Prop :=
  ∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Meets F S Q (synthesize F S Q)

theorem synthesis_rfl :
    synthesisStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Meets F S Q (synthesize F S Q)) := rfl

def uniform_reconstructionStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L

theorem uniform_reconstruction_rfl :
    uniform_reconstructionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 4*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L) := rfl

end

section
open Hereditary

def three_row_lowerStmt : Prop :=
  ∀ (m : ℕ) (t : Decision (Fin (m+1) × Rows 3) Bool) (_correct : ∀ f, Downward Finset.univ (Function.curry f) → ((Decision.run f t).2 = true ↔ Feasible Finset.univ anchor ∅ (Function.curry f))),
    m ≤ (Decision.run allow3 t).1.length

theorem three_row_lower_rfl :
    three_row_lowerStmt =
    (∀ (m : ℕ) (t : Decision (Fin (m+1) × Rows 3) Bool) (_correct : ∀ f, Downward Finset.univ (Function.curry f) → ((Decision.run f t).2 = true ↔ Feasible Finset.univ anchor ∅ (Function.curry f))),
    m ≤ (Decision.run allow3 t).1.length) := rfl

end

section
open Decision

def agreeStmt : Prop :=
  ∀ {X Y : Type} (t : Decision X Y) (f g : X → Bool) (_h : ∀ x ∈ (run f t).1, f x = g x),
    run f t = run g t

theorem agree_rfl :
    agreeStmt =
    (∀ {X Y : Type} (t : Decision X Y) (f g : X → Bool) (_h : ∀ x ∈ (run f t).1, f x = g x),
    run f t = run g t) := rfl

def sensitiveStmt : Prop :=
  ∀ {X Y : Type} {I : Type} [Fintype I] (t : Decision X Y) (f : X → Bool) (q : I → X) (_hq : Function.Injective q) (g : I → X → Bool) (_same : ∀ i x, x ≠ q i → f x = g i x) (_opposite : ∀ i, (run f t).2 ≠ (run (g i) t).2),
    Fintype.card I ≤ (run f t).1.length

theorem sensitive_rfl :
    sensitiveStmt =
    (∀ {X Y : Type} {I : Type} [Fintype I] (t : Decision X Y) (f : X → Bool) (q : I → X) (_hq : Function.Injective q) (g : I → X → Bool) (_same : ∀ i x, x ≠ q i → f x = g i x) (_opposite : ∀ i, (run f t).2 ≠ (run (g i) t).2),
    Fintype.card I ≤ (run f t).1.length) := rfl

end

section
open Hereditary

def connected_unionStmt : Prop :=
  ∀ {n : ℕ} {H : Family n} {A C : Rows n} (_hl : Laminar H) (_he : ∅ ∈ H) (_ha : Difference H A) (_hc : Difference H C) (_hm : (A ∩ C).Nonempty),
    Difference H (A ∪ C)

theorem connected_union_rfl :
    connected_unionStmt =
    (∀ {n : ℕ} {H : Family n} {A C : Rows n} (_hl : Laminar H) (_he : ∅ ∈ H) (_ha : Difference H A) (_hc : Difference H C) (_hm : (A ∩ C).Nonempty),
    Difference H (A ∪ C)) := rfl

end

section
open Ordinary Hereditary

def Trace.preserveStmt : Prop :=
  ∀ {n : ℕ} {P R K q P' R' : Family n} {W : Rows n} {B : Rows n → Rows n} (_ht : Trace q P R P' R') (_h : Follows W K q B P R) (_hl : Laminar K),
    Phi P' R'

theorem Trace.preserve_rfl :
    Trace.preserveStmt =
    (∀ {n : ℕ} {P R K q P' R' : Family n} {W : Rows n} {B : Rows n → Rows n} (_ht : Trace q P R P' R') (_h : Follows W K q B P R) (_hl : Laminar K),
    Phi P' R') := rfl

end

section
open Ordinary Hereditary

def safetyStmt : Prop :=
  ∀ {n : ℕ} {P R : Family n} {W : Rows n} (_hw : W ∈ activeComponents (P ∪ R)) (_hp : W ∉ restrictEdges P W) (_hr : W ∉ restrictEdges R W) (_h : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ x, Safe (restrictEdges P W) W x ∧
      AllOrders (ordinarySignature (restrictEdges P W) x) (restrictEdges P W) (restrictEdges R W)

theorem safety_rfl :
    safetyStmt =
    (∀ {n : ℕ} {P R : Family n} {W : Rows n} (_hw : W ∈ activeComponents (P ∪ R)) (_hp : W ∉ restrictEdges P W) (_hr : W ∉ restrictEdges R W) (_h : Phi (restrictEdges P W) (restrictEdges R W)),
    ∃ x, Safe (restrictEdges P W) W x ∧
      AllOrders (ordinarySignature (restrictEdges P W) x) (restrictEdges P W) (restrictEdges R W)) := rfl

def retry_iffStmt : Prop :=
  ∀ {n : ℕ} (k : ℕ) (P R : Family n) (_hk : 2 * P.card + R.card < k),
    retry k P R ↔ Phi P R

theorem retry_iff_rfl :
    retry_iffStmt =
    (∀ {n : ℕ} (k : ℕ) (P R : Family n) (_hk : 2 * P.card + R.card < k),
    retry k P R ↔ Phi P R) := rfl

def full_retriesStmt : Prop :=
  ∀ {n : ℕ} (P R : Family n),
    retry (2 * P.card + R.card + 1) P R ↔ HasRedBlackReduction P R

theorem full_retries_rfl :
    full_retriesStmt =
    (∀ {n : ℕ} (P R : Family n),
    retry (2 * P.card + R.card + 1) P R ↔ HasRedBlackReduction P R) := rfl

end

section
open Search

def branchingStmt : Prop :=
  candidates tiny true = [[7]] ∧ play tiny 7 = plain [10,12] [8] ∧
    candidates (play tiny 7) true = [[10],[12]] ∧
    play (play tiny 7) 10 = plain [] ∧ play (play tiny 7) 12 = plain [] ∧
    play hiddenFour 7 = play tiny 7 ∧ candidates hiddenFour true = [[7],[14]] ∧
    candidates (play (plain [3,13,23]) 23) true = [[3],[13]] ∧
    candidates (play (plain [15,6,12]) 15) true = [[6],[12]] ∧
    play (plain [3,6]) 3 = plain []

theorem branching_rfl :
    branchingStmt =
    (candidates tiny true = [[7]] ∧ play tiny 7 = plain [10,12] [8] ∧
    candidates (play tiny 7) true = [[10],[12]] ∧
    play (play tiny 7) 10 = plain [] ∧ play (play tiny 7) 12 = plain [] ∧
    play hiddenFour 7 = play tiny 7 ∧ candidates hiddenFour true = [[7],[14]] ∧
    candidates (play (plain [3,13,23]) 23) true = [[3],[13]] ∧
    candidates (play (plain [15,6,12]) 15) true = [[6],[12]] ∧
    play (plain [3,6]) 3 = plain []) := rfl

def nondegenerateStmt : Prop :=
  candidates hiddenFive true = [[29]] ∧
    candidates (play hiddenFive 29) true = [[3],[12]] ∧
    degenerate hiddenFive = false ∧ degenerate (play hiddenFive 29) = false ∧
    candidates large true = [[59]] ∧ play large 59 = plain [7,14,28] [4] ∧
    degenerate large = false ∧ degenerate (play large 59) = false ∧
    candidates (play large 59) true = [[7],[28]] ∧
    parts (batch large [59,7]) = [plain [14,28] [24,4]] ∧
    parts (batch large [59,28]) = [plain [7,14] [3,4]] ∧
    batch large [59,7,14] = plain [] ∧ batch large [59,28,14] = plain []

theorem nondegenerate_rfl :
    nondegenerateStmt =
    (candidates hiddenFive true = [[29]] ∧
    candidates (play hiddenFive 29) true = [[3],[12]] ∧
    degenerate hiddenFive = false ∧ degenerate (play hiddenFive 29) = false ∧
    candidates large true = [[59]] ∧ play large 59 = plain [7,14,28] [4] ∧
    degenerate large = false ∧ degenerate (play large 59) = false ∧
    candidates (play large 59) true = [[7],[28]] ∧
    parts (batch large [59,7]) = [plain [14,28] [24,4]] ∧
    parts (batch large [59,28]) = [plain [7,14] [3,4]] ∧
    batch large [59,7,14] = plain [] ∧ batch large [59,28,14] = plain []) := rfl

def split_exampleStmt : Prop :=
  candidates splitGraph true = [[15],[126]] ∧
    parts (play splitGraph 15) = [plain [6,12],plain [48,96]] ∧
    candidates (plain [6,12]) true = [[6],[12]] ∧
    candidates (plain [48,96]) true = [[48],[96]]

theorem split_example_rfl :
    split_exampleStmt =
    (candidates splitGraph true = [[15],[126]] ∧
    parts (play splitGraph 15) = [plain [6,12],plain [48,96]] ∧
    candidates (plain [6,12]) true = [[6],[12]] ∧
    candidates (plain [48,96]) true = [[48],[96]]) := rfl

def empty_activeStmt : Prop :=
  candidates star true = [[3],[5],[9]] ∧
    (candidates star true).all (fun q => (candidates (batch star q) true).isEmpty) = true ∧
    candidates (play star 3) false = [[5],[9]] ∧
    safe (skeleton (play star 3) true) 1 = true ∧
    batch (skeleton (play star 3) true) [5,9] = plain [] ∧
    batch (skeleton (play star 3) true) [9,5] = plain []

theorem empty_active_rfl :
    empty_activeStmt =
    (candidates star true = [[3],[5],[9]] ∧
    (candidates star true).all (fun q => (candidates (batch star q) true).isEmpty) = true ∧
    candidates (play star 3) false = [[5],[9]] ∧
    safe (skeleton (play star 3) true) 1 = true ∧
    batch (skeleton (play star 3) true) [5,9] = plain [] ∧
    batch (skeleton (play star 3) true) [9,5] = plain []) := rfl

def shortcutStmt : Prop :=
  maximal batchFive.black = [24,15] ∧ maximal batchSix.black = [56,47,31] ∧
    degenerate batchFive = true ∧ degenerate batchSix = true ∧
    (∀ q ∈ (maximal batchFive.black).permutations', batch batchFive q = stuck) ∧
    (∀ q ∈ (maximal batchSix.black).permutations', batch batchSix q = stuck) ∧
    reducible 3 stuck = false

theorem shortcut_rfl :
    shortcutStmt =
    (maximal batchFive.black = [24,15] ∧ maximal batchSix.black = [56,47,31] ∧
    degenerate batchFive = true ∧ degenerate batchSix = true ∧
    (∀ q ∈ (maximal batchFive.black).permutations', batch batchFive q = stuck) ∧
    (∀ q ∈ (maximal batchSix.black).permutations', batch batchSix q = stuck) ∧
    reducible 3 stuck = false) := rfl

def transition_tableStmt : Prop :=
  ∀ (red : Bool),
    trials (seed red) = [] ∧
    trials (layer red) = [[exposed red, companion], [middle red]] ∧
    trials (middle red) = [[exposed red]]

theorem transition_table_rfl :
    transition_tableStmt =
    (∀ (red : Bool),
    trials (seed red) = [] ∧
    trials (layer red) = [[exposed red, companion], [middle red]] ∧
    trials (middle red) = [[exposed red]]) := rfl

def visitsStmt : Prop :=
  ∀ (red : Bool) (k fuel : ℕ) (_hf : 2*k < fuel),
    visit fuel (nest red k) = (false,3*2^k-2)

theorem visits_rfl :
    visitsStmt =
    (∀ (red : Bool) (k fuel : ℕ) (_hf : 2*k < fuel),
    visit fuel (nest red k) = (false,3*2^k-2)) := rfl

def cap_ordersStmt : Prop :=
  candidates cap true = [[15],[24]] ∧ degenerate cap = true ∧
    parts (batch cap [24,15]) = [exposed true] ∧
    parts (batch cap [15,24]) = [exposed true] ∧
    parts (batch cap [24]) = [exposed true]

theorem cap_orders_rfl :
    cap_ordersStmt =
    (candidates cap true = [[15],[24]] ∧ degenerate cap = true ∧
    parts (batch cap [24,15]) = [exposed true] ∧
    parts (batch cap [15,24]) = [exposed true] ∧
    parts (batch cap [24]) = [exposed true]) := rfl

def positive_first_trialStmt : Prop :=
  ∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4*k) (5 + 3*k)
      (Counterexamples.matrixOfSupports (Counterexamples.KkSupports k)) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      firstTrial k q = (false,3*2^k-2) ∧ 2^k ≤ (firstTrial k q).2

theorem positive_first_trial_rfl :
    positive_first_trialStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5 + 4*k) (5 + 3*k)
      (Counterexamples.matrixOfSupports (Counterexamples.KkSupports k)) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      firstTrial k q = (false,3*2^k-2) ∧ 2^k ≤ (firstTrial k q).2) := rfl

end

section
open Ordinary Hereditary

def batches_specStmt : Prop :=
  ∀ {n : ℕ} (q : Family n) (post : BatchTest n) (P R : Family n),
    batches q post P R = true ↔
      ∀ p r, Trace q P R p r → Disjoint p q → post p r = true

theorem batches_spec_rfl :
    batches_specStmt =
    (∀ {n : ℕ} (q : Family n) (post : BatchTest n) (P R : Family n),
    batches q post P R = true ↔
      ∀ p r, Trace q P R p r → Disjoint p q → post p r = true) := rfl

def candidate_specStmt : Prop :=
  ∀ {n : ℕ} (P : Family n) (W : Rows n) (x : Fin n),
    candidate P W x = true ↔ Safe P W x

theorem candidate_spec_rfl :
    candidate_specStmt =
    (∀ {n : ℕ} (P : Family n) (W : Rows n) (x : Fin n),
    candidate P W x = true ↔ Safe P W x) := rfl

def enumerate_specStmt : Prop :=
  ∀ {n : ℕ} (k : ℕ) (P R : Family n),
    enumerate k P R = true ↔ retry k P R

theorem enumerate_spec_rfl :
    enumerate_specStmt =
    (∀ {n : ℕ} (k : ℕ) (P R : Family n),
    enumerate k P R = true ↔ retry k P R) := rfl

def executable_retriesStmt : Prop :=
  ∀ {n : ℕ} (P R : Family n),
    enumerate (2 * P.card + R.card + 1) P R = true ↔ HasRedBlackReduction P R

theorem executable_retries_rfl :
    executable_retriesStmt =
    (∀ {n : ℕ} (P R : Family n),
    enumerate (2 * P.card + R.card + 1) P R = true ↔ HasRedBlackReduction P R) := rfl

end

section
open Search Counterexamples

def layer_cellsStmt : Prop :=
  ∀ {k : ℕ} (j : Fin k) (a : Fin 3) (r : Fin (5+4*k)),
    data k r ⟨3+3*j.val+a.val,by omega⟩ = true ↔ pattern j.val a.val r.val

theorem layer_cells_rfl :
    layer_cellsStmt =
    (∀ {k : ℕ} (j : Fin k) (a : Fin 3) (r : Fin (5+4*k)),
    data k r ⟨3+3*j.val+a.val,by omega⟩ = true ↔ pattern j.val a.val r.val) := rfl

def packed_inputStmt : Prop :=
  ∀ (k : ℕ),
    readCap (data k) = cap ∧ stack (data k) = nest true k

theorem packed_input_rfl :
    packed_inputStmt =
    (∀ (k : ℕ),
    readCap (data k) = cap ∧ stack (data k) = nest true k) := rfl

def matrix_callsStmt : Prop :=
  ∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (data k) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      matrixTrial (data k) q = (false,3*2^k-2) ∧ 2^k ≤ (matrixTrial (data k) q).2

theorem matrix_calls_rfl :
    matrix_callsStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (data k) ∧
    ∀ q ∈ ([[24],[24,15],[15,24]] : List (List ℕ)),
      matrixTrial (data k) q = (false,3*2^k-2) ∧ 2^k ≤ (matrixTrial (data k) q).2) := rfl

def matrix_recurrenceStmt : Prop :=
  ∀ (k : ℕ),
    (matrixTrial (data (k+1)) [24]).2 = 2*(matrixTrial (data k) [24]).2 + 2

theorem matrix_recurrence_rfl :
    matrix_recurrenceStmt =
    (∀ (k : ℕ),
    (matrixTrial (data (k+1)) [24]).2 = 2*(matrixTrial (data k) [24]).2 + 2) := rfl

end

section
open Blocks Counterexamples Hereditary

def arms_okStmt : Prop :=
  ∀ c, Valid threeArmsSupports (armsLoss c)

theorem arms_ok_rfl :
    arms_okStmt =
    (∀ c, Valid threeArmsSupports (armsLoss c)) := rfl

def arms_countStmt : Prop :=
  ∀ c i, (armsLoss c i).card = if c = i then 2 else 1

theorem arms_count_rfl :
    arms_countStmt =
    (∀ c i, (armsLoss c i).card = if c = i then 2 else 1) := rfl

def arms_tableStmt : Prop :=
  ∀ (B : Colour → Rows 4),
    Valid threeArmsSupports B ↔ ∃ c, B = armsLoss c

theorem arms_table_rfl :
    arms_tableStmt =
    (∀ (B : Colour → Rows 4),
    Valid threeArmsSupports B ↔ ∃ c, B = armsLoss c) := rfl

def loss_projectionStmt : Prop :=
  ∀ (x : Triple),
    Project threeArmsSupports lossBits x ↔ x ∈ lossPatterns

theorem loss_projection_rfl :
    loss_projectionStmt =
    (∀ (x : Triple),
    Project threeArmsSupports lossBits x ↔ x ∈ lossPatterns) := rfl

def gain_projectionStmt : Prop :=
  ∀ (x : Triple),
    Project gains inclusionBits x ↔ x ∈ gainPatterns

theorem gain_projection_rfl :
    gain_projectionStmt =
    (∀ (x : Triple),
    Project gains inclusionBits x ↔ x ∈ gainPatterns) := rfl

def negative_projectionStmt : Prop :=
  ∀ (x : Triple),
    Project negative negativeBits x ↔ x ≠ (true,true,true)

theorem negative_projection_rfl :
    negative_projectionStmt =
    (∀ (x : Triple),
    Project negative negativeBits x ↔ x ≠ (true,true,true)) := rfl

def obstructionsStmt : Prop :=
  Obstruct (Project threeArmsSupports lossBits) ∧
    Obstruct (Project gains inclusionBits) ∧ Obstruct (Project negative negativeBits)

theorem obstructions_rfl :
    obstructionsStmt =
    (Obstruct (Project threeArmsSupports lossBits) ∧
    Obstruct (Project gains inclusionBits) ∧ Obstruct (Project negative negativeBits)) := rfl

end

section
open UnitBudget Counterexamples Hereditary Blocks

def zeroStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 0 ↔ Feasible Finset.univ S ∅ (cap n g 0)

theorem zero_rfl :
    zeroStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 0 ↔ Feasible Finset.univ S ∅ (cap n g 0)) := rfl

def request_iffStmt : Prop :=
  ∀ {n m : ℕ} {L : Rule (Fin m) n} (_hd : Downward Finset.univ L) (S : Fin m → Rows n) (z : Fin m → Bool),
    Feasible Finset.univ S (requests S z) L ↔
      ∃ B, Witness Finset.univ S ∅ L B ∧ ∀ i, z i = true → B i = ∅

theorem request_iff_rfl :
    request_iffStmt =
    (∀ {n m : ℕ} {L : Rule (Fin m) n} (_hd : Downward Finset.univ L) (S : Fin m → Rows n) (z : Fin m → Bool),
    Feasible Finset.univ S (requests S z) L ↔
      ∃ B, Witness Finset.univ S ∅ L B ∧ ∀ i, z i = true → B i = ∅) := rfl

def quadraticStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (pairGrid m).length = m*m ∧ (formula S g).length ≤ 2*m*m

theorem quadratic_rfl :
    quadraticStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (pairGrid m).length = m*m ∧ (formula S g).length ≤ 2*m*m) := rfl

def unitStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 1 ↔ Feasible Finset.univ S ∅ (cap n g 1) ∧ SAT (formula S g)

theorem unit_rfl :
    unitStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    Shared S g 1 ↔ Feasible Finset.univ S ∅ (cap n g 1) ∧ SAT (formula S g)) := rfl

end

section
open UnitBudget Hereditary

def cap_downStmt : Prop :=
  ∀ {m : ℕ} (n : ℕ) (g : Graph m) (b : ℕ),
    Downward Finset.univ (cap n g b)

theorem cap_down_rfl :
    cap_downStmt =
    (∀ {m : ℕ} (n : ℕ) (g : Graph m) (b : ℕ),
    Downward Finset.univ (cap n g b)) := rfl

end

section
open Greedy Hereditary

def some_trialStmt : Prop :=
  ∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} (_hd : Downward F L) (_hf : F.Nonempty) (_h : Feasible F S ∅ L),
    ∃ i ∈ F, test F S L i = true

theorem some_trial_rfl :
    some_trialStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} (_hd : Downward F L) (_hf : F.Nonempty) (_h : Feasible F S ∅ L),
    ∃ i ∈ F, test F S L i = true) := rfl

def retireStmt : Prop :=
  ∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} {i : Fin m} (_hd : Downward F L) (_hi : i ∈ F) (_ht : test F S L i = true),
    Feasible F S ∅ L ↔ Feasible (F.erase i) S ∅ L

theorem retire_rfl :
    retireStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {S : Fin m → Rows n} {L : Rule (Fin m) n} {i : Fin m} (_hd : Downward F L) (_hi : i ∈ F) (_ht : test F S L i = true),
    Feasible F S ∅ L ↔ Feasible (F.erase i) S ∅ L) := rfl

def loop_specStmt : Prop :=
  ∀ {n m : ℕ} {F : Finset (Fin m)} {L : Rule (Fin m) n} (k : ℕ) (_hd : Downward F L) (_hk : F.card < k) (S : Fin m → Rows n),
    ((loop k S L F).1 = true ↔ Feasible F S ∅ L) ∧ (loop k S L F).2 ≤ F.card * m

theorem loop_spec_rfl :
    loop_specStmt =
    (∀ {n m : ℕ} {F : Finset (Fin m)} {L : Rule (Fin m) n} (k : ℕ) (_hd : Downward F L) (_hk : F.card < k) (S : Fin m → Rows n),
    ((loop k S L F).1 = true ↔ Feasible F S ∅ L) ∧ (loop k S L F).2 ≤ F.card * m) := rfl

def recognize_capsStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (L : Rule (Fin m) n) (_hd : Downward Finset.univ L),
    ((loop (m+1) S L Finset.univ).1 = true ↔ Feasible Finset.univ S ∅ L) ∧
      (loop (m+1) S L Finset.univ).2 ≤ m*m

theorem recognize_caps_rfl :
    recognize_capsStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (L : Rule (Fin m) n) (_hd : Downward Finset.univ L),
    ((loop (m+1) S L Finset.univ).1 = true ↔ Feasible Finset.univ S ∅ L) ∧
      (loop (m+1) S L Finset.univ).2 ≤ m*m) := rfl

end

section
open Sweeps Hereditary

def sweeps_specStmt : Prop :=
  ∀ {n m : ℕ} (F H : Family n) (k : ℕ) (_hf : F.card ≤ m) (_hl : Laminar H) (_hn : ∀ d ∈ H, d.Nonempty),
    (sweeps F k H).1 = closeLoop F k H ∧ (sweeps F k H).2 ≤ k * roundCost n m

theorem sweeps_spec_rfl :
    sweeps_specStmt =
    (∀ {n m : ℕ} (F H : Family n) (k : ℕ) (_hf : F.card ≤ m) (_hl : Laminar H) (_hn : ∀ d ∈ H, d.Nonempty),
    (sweeps F k H).1 = closeLoop F k H ∧ (sweeps F k H).2 ≤ k * roundCost n m) := rfl

def check_specStmt : Prop :=
  ∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hq : Q.card ≤ 2),
    (check F S Q L).1 = (checkedClose F S Q L).isSome ∧
      (check F S Q L).2 ≤ checkCost n m

theorem check_spec_rfl :
    check_specStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hq : Q.card ≤ 2),
    (check F S Q L).1 = (checkedClose F S Q L).isSome ∧
      (check F S Q L).2 ≤ checkCost n m) := rfl

end

section
open BudgetWork Hereditary UnitBudget

def retire_specStmt : Prop :=
  ∀ {n m : ℕ} (k : ℕ) (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n),
    (retireLoop k S L F).1 = (Greedy.loop k S L F).1 ∧
    (retireLoop k S L F).2 ≤ k * (m * pickCost n m)

theorem retire_spec_rfl :
    retire_specStmt =
    (∀ {n m : ℕ} (k : ℕ) (F : Finset (Fin m)) (S : Fin m → Rows n) (L : Rule (Fin m) n),
    (retireLoop k S L F).1 = (Greedy.loop k S L F).1 ∧
    (retireLoop k S L F).2 ≤ k * (m * pickCost n m)) := rfl

def pairs_specStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (compilePairs S g).1 = formula S g ∧ (compilePairs S g).2 ≤ pairCost n m

theorem pairs_spec_rfl :
    pairs_specStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (compilePairs S g).1 = formula S g ∧ (compilePairs S g).2 ≤ pairCost n m) := rfl

def polynomial_scansStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((runSmall S g b).1 = true ↔ Shared S g b) ∧
    (runSmall S g b).2 ≤ totalCost n m

theorem polynomial_scans_rfl :
    polynomial_scansStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((runSmall S g b).1 = true ↔ Shared S g b) ∧
    (runSmall S g b).2 ≤ totalCost n m) := rfl

end

section
open Elimination Counterexamples UnitBudget

def buffer_specStmt : Prop :=
  ∀ {m : ℕ} (t : Table m) (layer : Address m → Gate m),
    (cells t layer).card = (m*2)*(m*2) ∧ buffer t layer = materialize t layer

theorem buffer_spec_rfl :
    buffer_specStmt =
    (∀ {m : ℕ} (t : Table m) (layer : Address m → Gate m),
    (cells t layer).card = (m*2)*(m*2) ∧ buffer t layer = materialize t layer) := rfl

def buffered_eqStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    buffered φ = solve φ

theorem buffered_eq_rfl :
    buffered_eqStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    buffered φ = solve φ) := rfl

def buffered_specStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    ((buffered φ).1 = true ↔ SAT φ) ∧
    (buffered φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)

theorem buffered_spec_rfl :
    buffered_specStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    ((buffered φ).1 = true ↔ SAT φ) ∧
    (buffered φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

end

section
open SmallBudget Hereditary UnitBudget Elimination

def small_correctStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    let r := decideSmall S g b
    (r.1 = true ↔ Shared S g b) ∧
    r.2.1 ≤ 2*m*m ∧
    r.2.2 ≤ (m*2)*(m*2)*(6*(2*m*m)+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)

theorem small_correct_rfl :
    small_correctStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    let r := decideSmall S g b
    (r.1 = true ↔ Shared S g b) ∧
    r.2.1 ≤ 2*m*m ∧
    r.2.2 ≤ (m*2)*(m*2)*(6*(2*m*m)+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

end

section
open Minimize Hereditary

def sweep_specStmt : Prop :=
  ∀ {n : ℕ} (f : Mask n → Bool × ℕ) (k : ℕ) (_hm : ∀ C B, Below C B → (f C).1 = true → (f B).1 = true) (_hc : ∀ C, (f C).2 ≤ k) (xs : List (Cell n)) (B : Mask n) (_hb : (f B).1 = true),
    let z := sweep f xs B
    Below z.1 B ∧ (f z.1).1 = true ∧ z.2 ≤ xs.length*k ∧
    ∀ C, Below C z.1 → (f C).1 = true → ∀ p ∈ xs, p.2 ∈ z.1 p.1 → p.2 ∈ C p.1

theorem sweep_spec_rfl :
    sweep_specStmt =
    (∀ {n : ℕ} (f : Mask n → Bool × ℕ) (k : ℕ) (_hm : ∀ C B, Below C B → (f C).1 = true → (f B).1 = true) (_hc : ∀ C, (f C).2 ≤ k) (xs : List (Cell n)) (B : Mask n) (_hb : (f B).1 = true),
    let z := sweep f xs B
    Below z.1 B ∧ (f z.1).1 = true ∧ z.2 ≤ xs.length*k ∧
    ∀ C, Below C z.1 → (f C).1 = true → ∀ p ∈ xs, p.2 ∈ z.1 p.1 → p.2 ∈ C p.1) := rfl

def trial_specStmt : Prop :=
  ∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) (B : Mask n),
    ((trial A M L B).1 = true ↔
      Feasible (inactive A) (support M) (activeZeroSets A M) (limited M L B)) ∧
    (trial A M L B).2 ≤ m*m+1

theorem trial_spec_rfl :
    trial_specStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} {L : Rule (Fin m) n} (_hd : Downward (inactive A) L) (M : Fin n → Fin m → Bool) (B : Mask n),
    ((trial A M L B).1 = true ↔
      Feasible (inactive A) (support M) (activeZeroSets A M) (limited M L B)) ∧
    (trial A M L B).2 ≤ m*m+1) := rfl

def build_specStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    ((build A M L).1.isSome ↔ TreeExists A M L) ∧
    (∀ T, (build A M L).1 = some T → Output M L T) ∧
    (build A M L).2 ≤ (m*n+1)*(m*m+1)

theorem build_spec_rfl :
    build_specStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    ((build A M L).1.isSome ↔ TreeExists A M L) ∧
    (∀ T, (build A M L).1 = some T → Output M L T) ∧
    (build A M L).2 ≤ (m*n+1)*(m*m+1)) := rfl

end

section
open Elimination Counterexamples UnitBudget

def compile_correctStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    Possible (initial φ).1 ↔ SAT φ

theorem compile_correct_rfl :
    compile_correctStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    Possible (initial φ).1 ↔ SAT φ) := rfl

def eliminate_iffStmt : Prop :=
  ∀ {m : ℕ} (t : Table m) (i : Fin m),
    Possible (materialize t (eliminate i)).1 ↔ Possible t

theorem eliminate_iff_rfl :
    eliminate_iffStmt =
    (∀ {m : ℕ} (t : Table m) (i : Fin m),
    Possible (materialize t (eliminate i)).1 ↔ Possible t) := rfl

def solve_correctStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).1 = true ↔ SAT φ

theorem solve_correct_rfl :
    solve_correctStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).1 = true ↔ SAT φ) := rfl

def gate_countStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)

theorem gate_count_rfl :
    gate_countStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    (solve φ).2 =
      (m*2)*(m*2)*(6*φ.length+1) + m*((m*2)*(m*2)*19) + (2*(m*m)+1)) := rfl

def budget_oneStmt : Prop :=
  ∀ {m : ℕ} {n : ℕ} (S : Fin m → Hereditary.Rows n) (g : Graph m),
    Shared S g 1 ↔ Hereditary.Feasible Finset.univ S ∅ (cap n g 1) ∧
      (solve (formula S g)).1 = true

theorem budget_one_rfl :
    budget_oneStmt =
    (∀ {m : ℕ} {n : ℕ} (S : Fin m → Hereditary.Rows n) (g : Graph m),
    Shared S g 1 ↔ Hereditary.Feasible Finset.univ S ∅ (cap n g 1) ∧
      (solve (formula S g)).1 = true) := rfl

end

section
open Matching Blocks Counterexamples

def perfectStmt : Prop :=
  ∀ {e : ℕ} (c : Column e),
    mate (mate c) = c ∧ mate c ≠ c

theorem perfect_rfl :
    perfectStmt =
    (∀ {e : ℕ} (c : Column e),
    mate (mate c) = c ∧ mate c ≠ c) := rfl

def forwardStmt : Prop :=
  ∀ {v e d : ℕ} (G : Ends v e) (_hd : 1 ≤ d) (_h : Colourable G),
    Budget G d

theorem forward_rfl :
    forwardStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (_hd : 1 ≤ d) (_h : Colourable G),
    Budget G d) := rfl

def reverseStmt : Prop :=
  ∀ {v e d : ℕ} (G : Ends v e) (_h : Budget G d),
    Colourable G

theorem reverse_rfl :
    reverseStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (_h : Budget G d),
    Colourable G) := rfl

def cell_specStmt : Prop :=
  ∀ {v e d : ℕ} (G : Ends v e) (r : Row v e d) (c : Column e),
    ((writeCell G r c).1 = true ↔ r ∈ supports G d c) ∧ (writeCell G r c).2 ≤ 2

theorem cell_spec_rfl :
    cell_specStmt =
    (∀ {v e d : ℕ} (G : Ends v e) (r : Row v e d) (c : Column e),
    ((writeCell G r c).1 = true ↔ r ∈ supports G d c) ∧ (writeCell G r c).2 ≤ 2) := rfl

def reductionStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    Colourable G ↔ Budget G (b-1)

theorem reduction_rfl :
    reductionStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    Colourable G ↔ Budget G (b-1)) := rfl

def binary_supportsStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (i : Column e),
    (supports G 1 i).card = 2

theorem binary_supports_rfl :
    binary_supportsStmt =
    (∀ {v e : ℕ} (G : Ends v e) (i : Column e),
    (supports G 1 i).card = 2) := rfl

def dense_workStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (∑ r : Row v e d, ∑ c : Column e, ((writeCell G r c).2 + 1)) +
      Fintype.card (Column e) ≤
      (v*4 + e*3*(2*d+1)) * ((e*3*2*2)*3) + e*3*2*2

theorem dense_work_rfl :
    dense_workStmt =
    (∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (∑ r : Row v e d, ∑ c : Column e, ((writeCell G r c).2 + 1)) +
      Fintype.card (Column e) ≤
      (v*4 + e*3*(2*d+1)) * ((e*3*2*2)*3) + e*3*2*2) := rfl

def multiplicityStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (_hd : DegreeFour G) (d : ℕ) (c : Column e),
    (Finset.univ.filter (fun a => supports G d a = supports G d c)).card ≤ 4

theorem multiplicity_rfl :
    multiplicityStmt =
    (∀ {v e : ℕ} (G : Ends v e) (_hd : DegreeFour G) (d : ℕ) (c : Column e),
    (Finset.univ.filter (fun a => supports G d a = supports G d c)).card ≤ 4) := rfl

def dimensionsStmt : Prop :=
  ∀ (v e d : ℕ),
    Fintype.card (Row v e d) = v * 4 + (e * 3) * (2 * d + 1) ∧
    Fintype.card (Column e) = e * 3 * 2 * 2

theorem dimensions_rfl :
    dimensionsStmt =
    (∀ (v e d : ℕ),
    Fintype.card (Row v e d) = v * 4 + (e * 3) * (2 * d + 1) ∧
    Fintype.card (Column e) = e * 3 * 2 * 2) := rfl

end

section
open Joint Blocks Counterexamples

def distinctStmt : Prop :=
  ∀ (k : ℕ),
    Function.Injective (star (k := k))

theorem distinct_rfl :
    distinctStmt =
    (∀ (k : ℕ),
    Function.Injective (star (k := k))) := rfl

def realizeStmt : Prop :=
  ∀ {k : ℕ} (c : Code k),
    Valid star (losses c) ∧
    (fun i => (losses c i).card) = vector c

theorem realize_rfl :
    realizeStmt =
    (∀ {k : ℕ} (c : Code k),
    Valid star (losses c) ∧
    (fun i => (losses c i).card) = vector c) := rfl

def antichainStmt : Prop :=
  ∀ {k : ℕ} {c d : Code k} (_h : ∀ i, vector c i ≤ vector d i),
    c = d

theorem antichain_rfl :
    antichainStmt =
    (∀ {k : ℕ} {c d : Code k} (_h : ∀ i, vector c i ≤ vector d i),
    c = d) := rfl

def adversaryStmt : Prop :=
  ∀ (k : ℕ) (_hk : 0 < k) (t : Decision (Address k) Bool) (_hc : ∀ f, Legal f → ((Decision.run f t).2 = true ↔ Solves f)),
    ∃ f : Address k → Bool, Legal f ∧ ¬ Solves f ∧ 3^k ≤ (Decision.run f t).1.length

theorem adversary_rfl :
    adversaryStmt =
    (∀ (k : ℕ) (_hk : 0 < k) (t : Decision (Address k) Bool) (_hc : ∀ f, Legal f → ((Decision.run f t).2 = true ↔ Solves f)),
    ∃ f : Address k → Bool, Legal f ∧ ¬ Solves f ∧ 3^k ≤ (Decision.run f t).1.length) := rfl

end

section
open Intervals Hereditary

def trim_correctStmt : Prop :=
  ∀ {lo hi a b : ℕ} (_ha : lo ≤ a) (_hb : b ≤ hi) (es : List Mark) (p : ℕ → ℤ) (_ho : Ordered lo hi es p),
    let r := trim a b es (p a)
    Ordered a b r.rest (shift p a) ∧
    ∀ i, a ≤ i → i ≤ b →
      (sweep i es (p i)).1 =
        weight (shift p a i) r.lead + (sweep i r.rest (shift p a i)).1

theorem trim_correct_rfl :
    trim_correctStmt =
    (∀ {lo hi a b : ℕ} (_ha : lo ≤ a) (_hb : b ≤ hi) (es : List Mark) (p : ℕ → ℤ) (_ho : Ordered lo hi es p),
    let r := trim a b es (p a)
    Ordered a b r.rest (shift p a) ∧
    ∀ i, a ≤ i → i ≤ b →
      (sweep i es (p i)).1 =
        weight (shift p a i) r.lead + (sweep i r.rest (shift p a i)).1) := rfl

def differenceStmt : Prop :=
  ∀ {α : Type} [DecidableEq α] {rank : α → ℕ} {A B : Finset α} (_ha : Interval rank A) (_hb : Interval rank B),
    TwoRuns rank (A \ B)

theorem difference_rfl :
    differenceStmt =
    (∀ {α : Type} [DecidableEq α] {rank : α → ℕ} {A B : Finset α} (_ha : Interval rank A) (_hb : Interval rank B),
    TwoRuns rank (A \ B)) := rfl

def two_runsStmt : Prop :=
  ∀ {n : ℕ} (P : Family n) (_h : Phi P ∅),
    ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ S ∈ P, TwoRuns r S

theorem two_runs_rfl :
    two_runsStmt =
    (∀ {n : ℕ} (P : Family n) (_h : Phi P ∅),
    ∃ r : Fin n → ℕ, Function.Injective r ∧ ∀ S ∈ P, TwoRuns r S) := rfl

def halve_specStmt : Prop :=
  ∀ (fuel lo hi : ℕ) (es : List Mark) (g : ℕ) (_hlt : lo < hi) (_hf : hi-lo ≤ fuel) (_ho : Ordered lo hi es (fun _ => 0)) (_hs : Sparse lo hi es) (_hh : misses es g hi ≤ 1),
    First es g lo hi (halve fuel lo hi es g).1 ∧ (halve fuel lo hi es g).2 ≤ 27 * (hi-lo)

theorem halve_spec_rfl :
    halve_specStmt =
    (∀ (fuel lo hi : ℕ) (es : List Mark) (g : ℕ) (_hlt : lo < hi) (_hf : hi-lo ≤ fuel) (_ho : Ordered lo hi es (fun _ => 0)) (_hs : Sparse lo hi es) (_hh : misses es g hi ≤ 1),
    First es g lo hi (halve fuel lo hi es g).1 ∧ (halve fuel lo hi es g).2 ≤ 27 * (hi-lo)) := rfl

def prefix_resultStmt : Prop :=
  ∀ (k : ℕ) (es : List Mark) (g : ℕ) (_ho : Ordered 0 k es (fun _ => 0)) (_hs : Sparse 0 k es),
    let r := firstPrefix k es g
    r.2 ≤ 1 + 31*k ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ k → 1 < misses es g i
    | some j => First es g 0 k j)

theorem prefix_result_rfl :
    prefix_resultStmt =
    (∀ (k : ℕ) (es : List Mark) (g : ℕ) (_ho : Ordered 0 k es (fun _ => 0)) (_hs : Sparse 0 k es),
    let r := firstPrefix k es g
    r.2 ≤ 1 + 31*k ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ k → 1 < misses es g i
    | some j => First es g 0 k j)) := rfl

def label_prefixStmt : Prop :=
  ∀ {d : ℕ} (labels : List (Rows d)) (es : List Mark) (g : ℕ) (_h : Encodes labels es g),
    let uncovered := fun i => (Finset.univ \ ((labels.take i).toFinset.biUnion id)).card
    let r := firstPrefix labels.length es g
    r.2 ≤ 1 + 31 * labels.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ labels.length → 1 < uncovered i
    | some j => j < labels.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)

theorem label_prefix_rfl :
    label_prefixStmt =
    (∀ {d : ℕ} (labels : List (Rows d)) (es : List Mark) (g : ℕ) (_h : Encodes labels es g),
    let uncovered := fun i => (Finset.univ \ ((labels.take i).toFinset.biUnion id)).card
    let r := firstPrefix labels.length es g
    r.2 ≤ 1 + 31 * labels.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ labels.length → 1 < uncovered i
    | some j => j < labels.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)) := rfl

end

section
open Certificates Blocks Hereditary UnitBudget Matching

def verify_specStmt : Prop :=
  ∀ {α ι : Type} [DecidableEq α] {rs : List α} (_hr : Enum rs) (cs : List ι) (_hc : ∀ i, i ∈ cs) (S B : ι → Finset α) (g : ι → ι → Bool) (b : ℕ),
    ((verify rs cs S B g b).1 = true ↔
      Valid S B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b) ∧
    (verify rs cs S B g b).2 = cs.length * (cs.length * (15 * rs.length))

theorem verify_spec_rfl :
    verify_specStmt =
    (∀ {α ι : Type} [DecidableEq α] {rs : List α} (_hr : Enum rs) (cs : List ι) (_hc : ∀ i, i ∈ cs) (S B : ι → Finset α) (g : ι → ι → Bool) (b : ℕ),
    ((verify rs cs S B g b).1 = true ↔
      Valid S B ∧ ∀ i j, g i j = true → (B i).card + (B j).card ≤ b) ∧
    (verify rs cs S B g b).2 = cs.length * (cs.length * (15 * rs.length))) := rfl

def certificateStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    (Shared S g b ↔ ∃ B, (verify (List.finRange n) (List.finRange m) S B g b).1 = true) ∧
    ∀ B, (verify (List.finRange n) (List.finRange m) S B g b).2 = m * (m * (15*n))

theorem certificate_rfl :
    certificateStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    (Shared S g b ↔ ∃ B, (verify (List.finRange n) (List.finRange m) S B g b).1 = true) ∧
    ∀ B, (verify (List.finRange n) (List.finRange m) S B g b).2 = m * (m * (15*n))) := rfl

def matching_certificateStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b) (rows : List (Row v e (b-1))) (cols : List (Column e)) (_hr : Enum rows) (_hc : Enum cols),
    (Colourable G ↔ ∃ B, (verify rows cols (supports G (b-1)) B links b).1 = true) ∧
    ∀ B, (verify rows cols (supports G (b-1)) B links b).2 =
      cols.length * (cols.length * (15 * rows.length))

theorem matching_certificate_rfl :
    matching_certificateStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b) (rows : List (Row v e (b-1))) (cols : List (Column e)) (_hr : Enum rows) (_hc : Enum cols),
    (Colourable G ↔ ∃ B, (verify rows cols (supports G (b-1)) B links b).1 = true) ∧
    ∀ B, (verify rows cols (supports G (b-1)) B links b).2 =
      cols.length * (cols.length * (15 * rows.length))) := rfl

end

section
open Intervals Hereditary

def encodingStmt : Prop :=
  ∀ {d : ℕ} (ss : List (Rows d)),
    Encodes ss (pack 0 Finset.univ ss).1 (pack 0 Finset.univ ss).2

theorem encoding_rfl :
    encodingStmt =
    (∀ {d : ℕ} (ss : List (Rows d)),
    Encodes ss (pack 0 Finset.univ ss).1 (pack 0 Finset.univ ss).2) := rfl

def select_correctStmt : Prop :=
  ∀ {d : ℕ} (ss : List (Rows d)),
    let uncovered := fun i => (Finset.univ \ ((ss.take i).toFinset.biUnion id)).card
    let r := selectPrefix ss
    r.2 ≤ 1 + 31 * ss.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ ss.length → 1 < uncovered i
    | some j => j < ss.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)

theorem select_correct_rfl :
    select_correctStmt =
    (∀ {d : ℕ} (ss : List (Rows d)),
    let uncovered := fun i => (Finset.univ \ ((ss.take i).toFinset.biUnion id)).card
    let r := selectPrefix ss
    r.2 ≤ 1 + 31 * ss.length ∧
    (match r.1 with
    | none => ∀ i, 0 < i → i ≤ ss.length → 1 < uncovered i
    | some j => j < ss.length ∧ uncovered (j+1) ≤ 1 ∧
        ∀ i, 0 < i → i ≤ j → 1 < uncovered i)) := rfl

end

section
open Transport Hereditary Decision

def trafficStmt : Prop :=
  ∀ {n m : ℕ} {A : Fin m → Bool} (L : Rule (Fin m) n) (t : Decision (Query m n) (Option (CompactTree n m A))),
    (transmit L t).2 = (run (Function.uncurry L) t).2 ∧
    (transmit L t).1.length = (run (Function.uncurry L) t).1.length * (n+1) +
      (output (run (Function.uncurry L) t).2).length

theorem traffic_rfl :
    trafficStmt =
    (∀ {n m : ℕ} {A : Fin m → Bool} (L : Rule (Fin m) n) (t : Decision (Query m n) (Option (CompactTree n m A))),
    (transmit L t).2 = (run (Function.uncurry L) t).2 ∧
    (transmit L t).1.length = (run (Function.uncurry L) t).1.length * (n+1) +
      (output (run (Function.uncurry L) t).2).length) := rfl

def wire_boundStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L) (_hn : 0 < n) (_hm : 0 < m),
    let r := transmit L (Uniform.algorithm A M)
    r.1.length ≤ 13*n*m ∧ (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → Output M L T

theorem wire_bound_rfl :
    wire_boundStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool) (L : Rule (Fin m) n) (_hd : Downward (inactive A) L) (_hn : 0 < n) (_hm : 0 < m),
    let r := transmit L (Uniform.algorithm A M)
    r.1.length ≤ 13*n*m ∧ (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → Output M L T) := rfl

end

section
open Intervals Hereditary

def holes_iffStmt : Prop :=
  ∀ {n : ℕ} (r : Fin n → ℕ) (S : Rows n),
    Interval r (hull r S \ S) ↔ TwoRuns r S

theorem holes_iff_rfl :
    holes_iffStmt =
    (∀ {n : ℕ} (r : Fin n → ℕ) (S : Rows n),
    Interval r (hull r S \ S) ↔ TwoRuns r S) := rfl

def inspect_specStmt : Prop :=
  ∀ {n : ℕ} (r : Fin n → ℕ) (f : Fin n → Bool) (S : Rows n) (_hf : ∀ x, f x = true ↔ x ∈ S),
    ((inspect r f).1 = true ↔ TwoRuns r S) ∧ (inspect r f).2 ≤ 7*n

theorem inspect_spec_rfl :
    inspect_specStmt =
    (∀ {n : ℕ} (r : Fin n → ℕ) (f : Fin n → Bool) (S : Rows n) (_hf : ∀ x, f x = true ↔ x ∈ S),
    ((inspect r f).1 = true ↔ TwoRuns r S) ∧ (inspect r f).2 ≤ 7*n) := rfl

def order_checkStmt : Prop :=
  ∀ {n m : ℕ} (r : Fin n → ℕ) (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let v := scanOrder r A M (List.finRange m)
    (v.1 = true ↔ ∀ i ∈ inactive A, TwoRuns r (support M i)) ∧ v.2 ≤ 7*n*m

theorem order_check_rfl :
    order_checkStmt =
    (∀ {n m : ℕ} (r : Fin n → ℕ) (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let v := scanOrder r A M (List.finRange m)
    (v.1 = true ↔ ∀ i ∈ inactive A, TwoRuns r (support M i)) ∧ v.2 ≤ 7*n*m) := rfl

end

section
open Search

def decode_layersStmt : Prop :=
  ∀ {k : ℕ} (j : Fin k) (a : Fin 3),
    (∀ r : Fin (4+4*k), decode (cycleLayer (cycleData k) j a) j.val r.val =
      cycleData k r ⟨4+3*j.val+a.val,by omega⟩) ∧
    (∀ r : Fin (5+4*k), decode (project (data k) j a) j.val r.val =
      data k r ⟨3+3*j.val+a.val,by omega⟩)

theorem decode_layers_rfl :
    decode_layersStmt =
    (∀ {k : ℕ} (j : Fin k) (a : Fin 3),
    (∀ r : Fin (4+4*k), decode (cycleLayer (cycleData k) j a) j.val r.val =
      cycleData k r ⟨4+3*j.val+a.val,by omega⟩) ∧
    (∀ r : Fin (5+4*k), decode (project (data k) j a) j.val r.val =
      data k r ⟨3+3*j.val+a.val,by omega⟩)) := rfl

def cycle_impossibleStmt : Prop :=
  ∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k)

theorem cycle_impossible_rfl :
    cycle_impossibleStmt =
    (∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k)) := rfl

def cycle_callsStmt : Prop :=
  ∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k) ∧
    cycleSearch (cycleData k) = (false,3*2^k-2) ∧ 2^k ≤ (cycleSearch (cycleData k)).2

theorem cycle_calls_rfl :
    cycle_callsStmt =
    (∀ (k : ℕ),
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (cycleData k) ∧
    cycleSearch (cycleData k) = (false,3*2^k-2) ∧ 2^k ≤ (cycleSearch (cycleData k)).2) := rfl

def cycle_recurrenceStmt : Prop :=
  ∀ (k : ℕ),
    (cycleSearch (cycleData 0)).2 = 1 ∧
    (cycleSearch (cycleData (k+1))).2 = 2*(cycleSearch (cycleData k)).2 + 2

theorem cycle_recurrence_rfl :
    cycle_recurrenceStmt =
    (∀ (k : ℕ),
    (cycleSearch (cycleData 0)).2 = 1 ∧
    (cycleSearch (cycleData (k+1))).2 = 2*(cycleSearch (cycleData k)).2 + 2) := rfl

end

section
open Encoding Matching

def sizesStmt : Prop :=
  ∀ (v e d : ℕ),
    (rows v e d).length = v*4 + (e*3)*(2*d+1) ∧ (columns e).length = e*3*2*2

theorem sizes_rfl :
    sizesStmt =
    (∀ (v e d : ℕ),
    (rows v e d).length = v*4 + (e*3)*(2*d+1) ∧ (columns e).length = e*3*2*2) := rfl

def encode_specStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (b : ℕ),
    (∀ i, readEntry i (encode G b).1 = (supports G (b-1) i,mate i)) ∧
    (encode G b).2 ≤ (e*3*2*2) * ((v*4+(e*3)*(2*(b-1)+1))*3+1)

theorem encode_spec_rfl :
    encode_specStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ),
    (∀ i, readEntry i (encode G b).1 = (supports G (b-1) i,mate i)) ∧
    (encode G b).2 ≤ (e*3*2*2) * ((v*4+(e*3)*(2*(b-1)+1))*3+1)) := rfl

def encoded_reductionStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    (Colourable G ↔ ∃ B, (checkEncoded G b B).1 = true) ∧
    (∀ i, mate (mate (e := e) i) = i ∧ mate i ≠ i) ∧
    (∀ B, (checkEncoded G b B).2 =
      (e*3*2*2) * ((e*3*2*2) * (15*(v*4+(e*3)*(2*(b-1)+1)))))

theorem encoded_reduction_rfl :
    encoded_reductionStmt =
    (∀ {v e : ℕ} (G : Ends v e) (b : ℕ) (_hb : 2 ≤ b),
    (Colourable G ↔ ∃ B, (checkEncoded G b B).1 = true) ∧
    (∀ i, mate (mate (e := e) i) = i ∧ mate i ≠ i) ∧
    (∀ B, (checkEncoded G b B).2 =
      (e*3*2*2) * ((e*3*2*2) * (15*(v*4+(e*3)*(2*(b-1)+1)))))) := rfl

end

section
open Intervals Hereditary

def inactive_projectionStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasZeroRootPersistentTree n m (masked A M) ↔ Phi (inactiveSupports A M) ∅

theorem inactive_projection_rfl :
    inactive_projectionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    HasZeroRootPersistentTree n m (masked A M) ↔ Phi (inactiveSupports A M) ∅) := rfl

def one_callStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let answer := recognize n m (fun _ => false) (masked A M)
    (answer.isSome ↔ Phi (inactiveSupports A M) ∅) ∧
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome → ∃ r : Fin n → ℕ, Function.Injective r ∧
      ∀ i ∈ inactive A, TwoRuns r (support M i))

theorem one_call_rfl :
    one_callStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool),
    let answer := recognize n m (fun _ => false) (masked A M)
    (answer.isSome ↔ Phi (inactiveSupports A M) ∅) ∧
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome → ∃ r : Fin n → ℕ, Function.Injective r ∧
      ∀ i ∈ inactive A, TwoRuns r (support M i))) := rfl

end

section
open Probes Blocks Counterexamples Hereditary

def rectangleStmt : Prop :=
  ∀ (n m : ℕ) (t : Decision (Fin (n+4) × Fin (m+3)) Bool) (_hc : Correct t),
    n * m ≤ (Decision.run (Function.uncurry (matrixOfSupports (base n m))) t).1.length

theorem rectangle_rfl :
    rectangleStmt =
    (∀ (n m : ℕ) (t : Decision (Fin (n+4) × Fin (m+3)) Bool) (_hc : Correct t),
    n * m ≤ (Decision.run (Function.uncurry (matrixOfSupports (base n m))) t).1.length) := rfl

def cell_lowerStmt : Prop :=
  ∀ (n m : ℕ) (_hn : 5 ≤ n) (_hm : 4 ≤ m) (t : Decision (Fin n × Fin m) Bool) (_hc : Correct t),
    ∃ M, HasZeroRootPersistentTree n m M ∧
      (n - 4) * (m - 3) ≤ (Decision.run (Function.uncurry M) t).1.length

theorem cell_lower_rfl :
    cell_lowerStmt =
    (∀ (n m : ℕ) (_hn : 5 ≤ n) (_hm : 4 ≤ m) (t : Decision (Fin n × Fin m) Bool) (_hc : Correct t),
    ∃ M, HasZeroRootPersistentTree n m M ∧
      (n - 4) * (m - 3) ≤ (Decision.run (Function.uncurry M) t).1.length) := rfl

end

section
open Direct Hereditary

def direct_offersStmt : Prop :=
  ∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (h : F.Nonempty),
    Good F S (choose F S h)

theorem direct_offers_rfl :
    direct_offersStmt =
    (∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (h : F.Nonempty),
    Good F S (choose F S h)) := rfl

end

section
open Hereditary

def plan_specStmt : Prop :=
  ∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Test F (plan F S Q).1 S Q (plan F S Q).2

theorem plan_spec_rfl :
    plan_specStmt =
    (∀ {n m : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n),
    Test F (plan F S Q).1 S Q (plan F S Q).2) := rfl

end

section
open Direct Hereditary

def direct_solverStmt : Prop :=
  ∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hd : Downward F L),
    LegalLog F S (exec L (program F S Q)).1 ∧
    ((exec L (program F S Q)).2 = true ↔ Feasible F S Q L) ∧
    (exec L (program F S Q)).1.length ≤ 3 * F.card

theorem direct_solver_rfl :
    direct_solverStmt =
    (∀ {m n : ℕ} (F : Finset (Fin m)) (S : Fin m → Rows n) (Q : Family n) (L : Rule (Fin m) n) (_hd : Downward F L),
    LegalLog F S (exec L (program F S Q)).1 ∧
    ((exec L (program F S Q)).2 = true ↔ Feasible F S Q L) ∧
    (exec L (program F S Q)).1.length ≤ 3 * F.card) := rfl

end

section
open Uniform Hereditary Decision

def direct_reconstructionStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 3*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L

theorem direct_reconstruction_rfl :
    direct_reconstructionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Fin n → Fin m → Bool)
    (L : Rule (Fin m) n) (_hd : Downward (inactive A) L),
    let r := run (Function.uncurry L) (algorithm A M)
    r.1.length ≤ 3*m ∧ LegalLog (inactive A) (support M) r.1 ∧
      (r.2.isSome ↔ TreeExists A M L) ∧
      ∀ T, r.2 = some T → T.numEdges ≤ 2*m ∧ ∃ h : T.Valid M, Respects (T.toGeneral h) L) := rfl

end

section
open Search

def flat_visitStmt : Prop :=
  ∀ (fuel : ℕ) (g : Graph) (_hg : g.hidden = 0),
    flat true fuel [g] = visit fuel [g]

theorem flat_visit_rfl :
    flat_visitStmt =
    (∀ (fuel : ℕ) (g : Graph) (_hg : g.hidden = 0),
    flat true fuel [g] = visit fuel [g]) := rfl

def ordinary_seed_countStmt : Prop :=
  ∀ (k : ℕ),
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = matrixTrial (data 0) [24] ∧
    (initialTrial false (k+3) (readAll (data 0)) [24]).2 ≠ 3*2^0-2

theorem ordinary_seed_count_rfl :
    ordinary_seed_countStmt =
    (∀ (k : ℕ),
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = matrixTrial (data 0) [24] ∧
    (initialTrial false (k+3) (readAll (data 0)) [24]).2 ≠ 3*2^0-2) := rfl

def ordinary_cycle_countStmt : Prop :=
  ∀ (k : ℕ),
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    cycleSearch (cycleData 1) = (false,4) ∧
    (flat false (k+3) [readAll (cycleData 1)]).2 ≠ 3*2^1-2

theorem ordinary_cycle_count_rfl :
    ordinary_cycle_countStmt =
    (∀ (k : ℕ),
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    cycleSearch (cycleData 1) = (false,4) ∧
    (flat false (k+3) [readAll (cycleData 1)]).2 ≠ 3*2^1-2) := rfl

end

section
open BitVerifier Hereditary Blocks Certificates UnitBudget

def bit_certificateStmt : Prop :=
  ∀ {α ι : Type} [DecidableEq α] (rs : List α) (cs : List ι) (_hr : Enum rs) (_hc : Enum cs)
    (S B : Matrix α ι) (g : Adj ι) (b : ℕ),
    ((run (code b) rs cs S B g).1 = true ↔
      Valid (decode rs S) (decode rs B) ∧
        ∀ i j, g i j = true → (decode rs B i).card + (decode rs B j).card ≤ b) ∧
    (run (code b) rs cs S B g).2 =
      2+cs.length*((2+cs.length*((code b).work rs.length+4))+4)

theorem bit_certificate_rfl :
    bit_certificateStmt =
    (∀ {α ι : Type} [DecidableEq α] (rs : List α) (cs : List ι) (_hr : Enum rs) (_hc : Enum cs)
    (S B : Matrix α ι) (g : Adj ι) (b : ℕ),
    ((run (code b) rs cs S B g).1 = true ↔
      Valid (decode rs S) (decode rs B) ∧
        ∀ i j, g i j = true → (decode rs B i).card + (decode rs B j).card ≤ b) ∧
    (run (code b) rs cs S B g).2 =
      2+cs.length*((2+cs.length*((code b).work rs.length+4))+4)) := rfl

def shared_encodingStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    problem b (Fin n) (Fin m) (List.finRange n) (encode S) g ↔ Shared S g b

theorem shared_encoding_rfl :
    shared_encodingStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    problem b (Fin n) (Fin m) (List.finRange n) (encode S) g ↔ Shared S g b) := rfl

def in_npStmt : Prop :=
  ∀ (b : ℕ),
    InNP (problem b)

theorem in_np_rfl :
    in_npStmt =
    (∀ (b : ℕ),
    InNP (problem b)) := rfl

end

section
open BitReduction Matching BitVerifier

def writer_workStmt : Prop :=
  ∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (writeMatrix G d).1.length = colCount e * rowCount v e d ∧
    (writeGraph G).1.length = colCount e * colCount e ∧
    (writeMatrix G d).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e d * 17) + (1+colCount e * colCount e * 19)

theorem writer_work_rfl :
    writer_workStmt =
    (∀ {v e : ℕ} (G : Ends v e) (d : ℕ),
    (writeMatrix G d).1.length = colCount e * rowCount v e d ∧
    (writeGraph G).1.length = colCount e * colCount e ∧
    (writeMatrix G d).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e d * 17) + (1+colCount e * colCount e * 19)) := rfl

def degree_four_karpStmt : Prop :=
  ∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    InNP (problem b) ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) (Encoding.rows v e (b-1))
      (outputMatrix G (b-1)) (outputGraph G)) ∧
    (∀ c z, outputGraph G c z = true ↔ z = mate c) ∧
    (∀ c, mate (mate (e := e) c) = c ∧ mate c ≠ c) ∧
    (∀ c, (Finset.univ.filter (fun a =>
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) a =
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c)).card ≤ 4) ∧
    (b = 2 → ∀ c, (decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c).card = 2) ∧
    (writeMatrix G (b-1)).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e (b-1) * 17) + (1+colCount e * colCount e * 19)

theorem degree_four_karp_rfl :
    degree_four_karpStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    InNP (problem b) ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) (Encoding.rows v e (b-1))
      (outputMatrix G (b-1)) (outputGraph G)) ∧
    (∀ c z, outputGraph G c z = true ↔ z = mate c) ∧
    (∀ c, mate (mate (e := e) c) = c ∧ mate c ≠ c) ∧
    (∀ c, (Finset.univ.filter (fun a =>
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) a =
      decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c)).card ≤ 4) ∧
    (b = 2 → ∀ c, (decode (Encoding.rows v e (b-1)) (outputMatrix G (b-1)) c).card = 2) ∧
    (writeMatrix G (b-1)).2 + (writeGraph G).2 ≤
      (1+colCount e * rowCount v e (b-1) * 17) + (1+colCount e * colCount e * 19)) := rfl

end

section
open WordMasks Hereditary

def addressed_bitStmt : Prop :=
  ∀ {n : ℕ} (a : Rows n) (x y : Fin n) (b : Bool),
    load (write a x b).1 y = (if y = x then b else (load a y).1,1) ∧ (write a x b).2 = 1

theorem addressed_bit_rfl :
    addressed_bitStmt =
    (∀ {n : ℕ} (a : Rows n) (x y : Fin n) (b : Bool),
    load (write a x b).1 y = (if y = x then b else (load a y).1,1) ∧ (write a x b).2 = 1) := rfl

end

section
open WordMasks Hereditary UnitBudget

def mask_closureStmt : Prop :=
  ∀ {n m : ℕ} (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (a c : Rows n),
    ((check F S g b a c).1 = (checkedClose F S {a,c} (cap n g b)).isSome) ∧
    (check F S g b a c).2 ≤ checkCost n m

theorem mask_closure_rfl :
    mask_closureStmt =
    (∀ {n m : ℕ} (F : Rows m) (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (a c : Rows n),
    ((check F S g b a c).1 = (checkedClose F S {a,c} (cap n g b)).isSome) ∧
    (check F S g b a c).2 ≤ checkCost n m) := rfl

end

section
open WordMasks Hereditary UnitBudget

def mask_greedyStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    ((decideCaps S g b).1 = true ↔ Feasible Finset.univ S ∅ (cap n g b)) ∧
    (decideCaps S g b).2 ≤ capsCost n m

theorem mask_greedy_rfl :
    mask_greedyStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ),
    ((decideCaps S g b).1 = true ↔ Feasible Finset.univ S ∅ (cap n g b)) ∧
    (decideCaps S g b).2 ≤ capsCost n m) := rfl

end

section
open WordSAT UnitBudget Counterexamples

def table_satStmt : Prop :=
  ∀ {m : ℕ} (φ : List (Clause2 m)),
    ((decideSAT φ).1 = true ↔ SAT φ) ∧ (decideSAT φ).2 ≤ satCost m φ.length

theorem table_sat_rfl :
    table_satStmt =
    (∀ {m : ℕ} (φ : List (Clause2 m)),
    ((decideSAT φ).1 = true ↔ SAT φ) ∧ (decideSAT φ).2 ≤ satCost m φ.length) := rfl

end

section
open WordBudget UnitBudget Hereditary

def word_clausesStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (clauses S g).1 = formula S g ∧ (clauses S g).2 ≤ formulaCost n m

theorem word_clauses_rfl :
    word_clausesStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m),
    (clauses S g).1 = formula S g ∧ (clauses S g).2 ≤ formulaCost n m) := rfl

def word_smallStmt : Prop :=
  ∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((recognizeBits S g b).1 = true ↔ Shared S g b) ∧
    (recognizeBits S g b).2 ≤ polynomial n m

theorem word_small_rfl :
    word_smallStmt =
    (∀ {n m : ℕ} (S : Fin m → Rows n) (g : Graph m) (b : ℕ) (_hb : b ≤ 1),
    ((recognizeBits S g b).1 = true ↔ Shared S g b) ∧
    (recognizeBits S g b).2 ≤ polynomial n m) := rfl

end


section
open SparseGraph

def sparse_componentsStmt : Prop :=
  ∀ (d : ℕ) (A : List Label) (_hd : Bounded d A),
    (sparse d A).1.length ≤ d+A.length ∧
    (buildGraph d A).2 ≤ 4 + 28*d + 41*A.length ∧
    (∀ i j a, (j,a) ∈ (buildGraph d A).1 i → a ∈ A ∧ a.has i ∧ a.has j) ∧
    ∀ x y, Path (Adjacent (buildGraph d A).1) x y ↔ Path (SameLabel A) x y

theorem sparse_components_rfl :
    sparse_componentsStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A),
    (sparse d A).1.length ≤ d+A.length ∧
    (buildGraph d A).2 ≤ 4 + 28*d + 41*A.length ∧
    (∀ i j a, (j,a) ∈ (buildGraph d A).1 i → a ∈ A ∧ a.has i ∧ a.has j) ∧
    ∀ x y, Path (Adjacent (buildGraph d A).1) x y ↔ Path (SameLabel A) x y) := rfl

end


section
open Hierarchy Hereditary

def hierarchy_updateStmt : Prop :=
  ∀ {n : ℕ} (M : Rows n) (t : Forest n) (_hm : M.Nonempty) (_v : Valid t)
    (_hall : rows t = Finset.univ) (_hl : Laminar (nodes t)),
    (update M t).2 ≤ 8+n*5+32*weight t ∧
    ((update M t).1.isSome ↔ ∀ d ∈ nodes t, ¬ Crosses M d) ∧
    ∀ u, (update M t).1 = some u →
      Valid u ∧ rows u = Finset.univ ∧ nodes u = insert M (nodes t) ∧ Laminar (nodes u) ∧
      weight u ≤ weight t+1 ∧ (M ∈ nodes t → weight u ≤ weight t)

theorem hierarchy_update_rfl :
    hierarchy_updateStmt =
    (∀ {n : ℕ} (M : Rows n) (t : Forest n) (_hm : M.Nonempty) (_v : Valid t)
    (_hall : rows t = Finset.univ) (_hl : Laminar (nodes t)),
    (update M t).2 ≤ 8+n*5+32*weight t ∧
    ((update M t).1.isSome ↔ ∀ d ∈ nodes t, ¬ Crosses M d) ∧
    ∀ u, (update M t).1 = some u →
      Valid u ∧ rows u = Finset.univ ∧ nodes u = insert M (nodes t) ∧ Laminar (nodes u) ∧
      weight u ≤ weight t+1 ∧ (M ∈ nodes t → weight u ≤ weight t)) := rfl

end

section
open Hierarchy Hereditary

def hierarchy_scheduleStmt : Prop :=
  ∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty),
    (build xs).2 ≤ 2+6*n+xs.length*(10+69*n) ∧
    ((build xs).1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ u, (build xs).1 = some u → Valid u ∧ rows u = Finset.univ ∧
      nodes u = Finset.univ.image atom ∪ xs.toFinset ∧ weight u ≤ 2*n-1

theorem hierarchy_schedule_rfl :
    hierarchy_scheduleStmt =
    (∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty),
    (build xs).2 ≤ 2+6*n+xs.length*(10+69*n) ∧
    ((build xs).1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ u, (build xs).1 = some u → Valid u ∧ rows u = Finset.univ ∧
      nodes u = Finset.univ.image atom ∪ xs.toFinset ∧ weight u ≤ 2*n-1) := rfl

end

section
open EndpointBank SparseGraph Intervals

def endpoint_encodingStmt : Prop :=
  ∀ (d : ℕ) (ls : List Label),
    let r := prepared d ls
    Ordered 0 ls.length r.rest (fun _ => 0) ∧ Sparse 0 ls.length r.rest ∧
      r.visits ≤ d+4*ls.length ∧ ∀ i ≤ ls.length, misses r.rest r.lead i = gaps ls i 0 d

theorem endpoint_encoding_rfl :
    endpoint_encodingStmt =
    (∀ (d : ℕ) (ls : List Label),
    let r := prepared d ls
    Ordered 0 ls.length r.rest (fun _ => 0) ∧ Sparse 0 ls.length r.rest ∧
      r.visits ≤ d+4*ls.length ∧ ∀ i ≤ ls.length, misses r.rest r.lead i = gaps ls i 0 d) := rfl

def endpoint_prefixStmt : Prop :=
  ∀ (d : ℕ) (ls : List Label),
    let out := find d ls
    out.2 ≤ 44+40*d+1136*ls.length ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)

theorem endpoint_prefix_rfl :
    endpoint_prefixStmt =
    (∀ (d : ℕ) (ls : List Label),
    let out := find d ls
    out.2 ≤ 44+40*d+1136*ls.length ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)) := rfl

end

section
open EncodedTime WordMasks BitVerifier Matching BitReduction

def deterministic_smallStmt : Prop :=
  ∀ {n m : ℕ} (b : ℕ) (_hb : b ≤ 1) (S : Matrix (Fin n) (Fin m))
    (g : Adj (Fin m)),
    (∀ i x, load (decode (List.finRange n) S i) x = (S i x,1)) ∧
    ((decideEncoded b S g).1 = true ↔ problem b (Fin n) (Fin m) (List.finRange n) S g) ∧
    (decideEncoded b S g).2 ≤ 4096*(n+m+1)^6

theorem deterministic_small_rfl :
    deterministic_smallStmt =
    (∀ {n m : ℕ} (b : ℕ) (_hb : b ≤ 1) (S : Matrix (Fin n) (Fin m))
    (g : Adj (Fin m)),
    (∀ i x, load (decode (List.finRange n) S i) x = (S i x,1)) ∧
    ((decideEncoded b S g).1 = true ↔ problem b (Fin n) (Fin m) (List.finRange n) S g) ∧
    (decideEncoded b S g).2 ≤ 4096*(n+m+1)^6) := rfl

def encoded_colouringStmt : Prop :=
  ∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e)
    (_hd : DegreeFour G),
    let d := b-1
    let rs := Encoding.rows v e d
    let cs := Encoding.columns e
    InNP (problem b) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).1 = true) ∧
    (writeMatrix G d).2+(writeGraph G).2 ≤ (4096+1224*d)*(v+e+1)^2 ∧
    ∀ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).2 ≤
      256*(rs.length+1)*(cs.length+1)*(cs.length+1)

theorem encoded_colouring_rfl :
    encoded_colouringStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e)
    (_hd : DegreeFour G),
    let d := b-1
    let rs := Encoding.rows v e d
    let cs := Encoding.columns e
    InNP (problem b) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).1 = true) ∧
    (writeMatrix G d).2+(writeGraph G).2 ≤ (4096+1224*d)*(v+e+1)^2 ∧
    ∀ B, (run (code b) rs cs (outputMatrix G d) B (outputGraph G)).2 ≤
      256*(rs.length+1)*(cs.length+1)*(cs.length+1)) := rfl

end

section
open AddressLists Matching BitVerifier BitReduction

def counted_reductionStmt : Prop :=
  ∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    let t := produce G (b-1)
    let rs := t.1.1
    let cs := t.1.2.1
    let S := fun i x => atBit t.1.2.2.1 (i,x)
    let g := fun i j => atBit t.1.2.2.2 (i,j)
    Certificates.Enum rs ∧ Certificates.Enum cs ∧
    InNP (problem b) ∧
    t.2 ≤ (8192+4096*(b-1))*(v+e+1)^2 ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) rs S g) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs S B g).1 = true) ∧
    ∀ B, (run (code b) rs cs S B g).2 ≤ 256*(rs.length+1)*(cs.length+1)*(cs.length+1)

theorem counted_reduction_rfl :
    counted_reductionStmt =
    (∀ {v e : ℕ} (b : ℕ) (_hb : 2 ≤ b) (G : Ends v e) (_hd : DegreeFour G),
    let t := produce G (b-1)
    let rs := t.1.1
    let cs := t.1.2.1
    let S := fun i x => atBit t.1.2.2.1 (i,x)
    let g := fun i j => atBit t.1.2.2.2 (i,j)
    Certificates.Enum rs ∧ Certificates.Enum cs ∧
    InNP (problem b) ∧
    t.2 ≤ (8192+4096*(b-1))*(v+e+1)^2 ∧
    (Colourable G ↔ problem b (Row v e (b-1)) (Column e) rs S g) ∧
    (Colourable G ↔ ∃ B, (run (code b) rs cs S B g).1 = true) ∧
    ∀ B, (run (code b) rs cs S B g).2 ≤ 256*(rs.length+1)*(cs.length+1)*(cs.length+1)) := rfl

end

section
open QueueScan Hereditary

def queue_trialStmt : Prop :=
  ∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)),
    Test F (trial F S Q).1 S Q.toFinset (trial F S Q).2

theorem queue_trial_rfl :
    queue_trialStmt =
    (∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n)),
    Test F (trial F S Q).1 S Q.toFinset (trial F S Q).2) := rfl

def queue_resourcesStmt : Prop :=
  ∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n))
    (_hn : 0 < n) (_hm : 0 < m) (_hq : Q.length ≤ m) (L : Rule (Fin m) n) (_hd : Downward F L),
    let r := execute F S Q
    let log := exec L (answer r.result).2
    r.work ≤ 920*n*m*min n m ∧ (n+3)*r.peak ≤ 16*n*m ∧
    log.1.length+(answer r.result).1.card ≤ F.card ∧ LegalLog F S log.1 ∧
    (log.2 = true ↔ (checkedClose F S Q.toFinset L).isSome)

theorem queue_resources_rfl :
    queue_resourcesStmt =
    (∀ {m n : ℕ} (F : Rows m) (S : Fin m → Rows n) (Q : List (Rows n))
    (_hn : 0 < n) (_hm : 0 < m) (_hq : Q.length ≤ m) (L : Rule (Fin m) n) (_hd : Downward F L),
    let r := execute F S Q
    let log := exec L (answer r.result).2
    r.work ≤ 920*n*m*min n m ∧ (n+3)*r.peak ≤ 16*n*m ∧
    log.1.length+(answer r.result).1.card ≤ F.card ∧ LegalLog F S log.1 ∧
    (log.2 = true ↔ (checkedClose F S Q.toFinset L).isSome)) := rfl

end

section
open Search

def flat_policy_countsStmt : Prop :=
  ∀ (k : ℕ),
    [24] ∈ candidates (readAll (data 0)) false ∧
    [24] ∈ candidates (readAll (data 0)) true ∧
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = (false,1) ∧
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    flat true (k+3) [readAll (cycleData 1)] = (false,4)

theorem flat_policy_counts_rfl :
    flat_policy_countsStmt =
    (∀ (k : ℕ),
    [24] ∈ candidates (readAll (data 0)) false ∧
    [24] ∈ candidates (readAll (data 0)) true ∧
    initialTrial false (k+3) (readAll (data 0)) [24] = (false,5) ∧
    initialTrial true (k+3) (readAll (data 0)) [24] = (false,1) ∧
    flat false (k+3) [readAll (cycleData 1)] = (false,5) ∧
    flat true (k+3) [readAll (cycleData 1)] = (false,4)) := rfl

end


section
open Discovery SparseGraph EndpointBank

def discovery_orderStmt : Prop :=
  ∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let r := explore d A a
    r.work ≤ 16+66*d+79*A.length ∧ r.labels.length ≤ 1+2*(d+A.length) ∧
    Grows A (fun y => y = a.left.lo) r.labels ∧
    (∀ y, y ∈ r.seen ↔ Path (SameLabel A) a.left.lo y) ∧
    ∀ y ∈ r.seen, ∃ b ∈ r.labels, b.has y

theorem discovery_order_rfl :
    discovery_orderStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let r := explore d A a
    r.work ≤ 16+66*d+79*A.length ∧ r.labels.length ≤ 1+2*(d+A.length) ∧
    Grows A (fun y => y = a.left.lo) r.labels ∧
    (∀ y, y ∈ r.seen ↔ Path (SameLabel A) a.left.lo y) ∧
    ∀ y ∈ r.seen, ∃ b ∈ r.labels, b.has y) := rfl

def discovery_prefixStmt : Prop :=
  ∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let ls := (explore d A a).labels
    let out := select d A a
    out.2 ≤ 1198+2378*d+2351*A.length ∧
    Grows A (fun y => y = a.left.lo) ls ∧
    (∀ y, Path (SameLabel A) a.left.lo y → ∃ b ∈ ls, b.has y) ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)

theorem discovery_prefix_rfl :
    discovery_prefixStmt =
    (∀ (d : ℕ) (A : List Label) (_hd : Bounded d A) (a : Label) (_ha : a ∈ A),
    let ls := (explore d A a).labels
    let out := select d A a
    out.2 ≤ 1198+2378*d+2351*A.length ∧
    Grows A (fun y => y = a.left.lo) ls ∧
    (∀ y, Path (SameLabel A) a.left.lo y → ∃ b ∈ ls, b.has y) ∧
    (match out.1 with
     | none => ∀ i, 0 < i → i ≤ ls.length → 1 < gaps ls i 0 d
     | some j => j < ls.length ∧ gaps ls (j+1) 0 d ≤ 1 ∧
         ∀ i, 0 < i → i ≤ j → 1 < gaps ls i 0 d)) := rfl

end

section
open RankTable SparseGraph

def rank_projectionStmt : Prop :=
  ∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := project R n A
    b.2 ≤ 6+9*n+26*A.length ∧ b.1.length ≤ A.length ∧ Bounded (before R n) b.1 ∧
    (∀ j < before R n, ∃ x < n, R x = true ∧ before R x = j) ∧
    (∀ z, z ∈ b.1 ↔ ∃ a ∈ A, mapped (make R n).1 a = some z) ∧
    ∀ a ∈ A, ∀ x, R x = true →
      ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
        a.has x)

theorem rank_projection_rfl :
    rank_projectionStmt =
    (∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := project R n A
    b.2 ≤ 6+9*n+26*A.length ∧ b.1.length ≤ A.length ∧ Bounded (before R n) b.1 ∧
    (∀ j < before R n, ∃ x < n, R x = true ∧ before R x = j) ∧
    (∀ z, z ∈ b.1 ↔ ∃ a ∈ A, mapped (make R n).1 a = some z) ∧
    ∀ a ∈ A, ∀ x, R x = true →
      ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
        a.has x)) := rfl

end

section
open ChildRanks RankTable SparseGraph

def child_labelsStmt : Prop :=
  ∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let R := (sweep f n).marked
    let b := projectChildren f A
    b.2.2 ≤ 12+25*n+26*A.length ∧ b.1.length ≤ A.length ∧
    b.2.1 = before R n ∧ b.2.1 ≤ n ∧ Bounded b.2.1 b.1 ∧
    (∀ x, R x = true ↔ x < n ∧ First f x) ∧
    ∀ i : Fin n, (∃ x < n, f x = some i) →
      ∃ x < n, f x = some i ∧ R x = true ∧
        ∀ a ∈ A, Multiple f a → (∀ j, ¬ Crosses (cell f j) (supportOf n a)) →
          ∀ y : Fin n, f y.val = some i →
            ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
              a.has y.val)

theorem child_labels_rfl :
    child_labelsStmt =
    (∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let R := (sweep f n).marked
    let b := projectChildren f A
    b.2.2 ≤ 12+25*n+26*A.length ∧ b.1.length ≤ A.length ∧
    b.2.1 = before R n ∧ b.2.1 ≤ n ∧ Bounded b.2.1 b.1 ∧
    (∀ x, R x = true ↔ x < n ∧ First f x) ∧
    ∀ i : Fin n, (∃ x < n, f x = some i) →
      ∃ x < n, f x = some i ∧ R x = true ∧
        ∀ a ∈ A, Multiple f a → (∀ j, ¬ Crosses (cell f j) (supportOf n a)) →
          ∀ y : Fin n, f y.val = some i →
            ((∃ z ∈ b.1, mapped (make R n).1 a = some z ∧ z.id = a.id ∧ z.has (before R x)) ↔
              a.has y.val)) := rfl

end

section
open ChildRanks SparseGraph

def child_searchStmt : Prop :=
  ∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let b := projectChildren f A
    let out := search f A
    out.2 ≤ 1217+2403*n+2377*A.length ∧
    Bounded b.2.1 b.1 ∧ Result b.2.1 out.1 b.1

theorem child_search_rfl :
    child_searchStmt =
    (∀ {n : ℕ} (f : Owners n) (A : List Label) (_ha : Bounded n A),
    let b := projectChildren f A
    let out := search f A
    out.2 ≤ 1217+2403*n+2377*A.length ∧
    Bounded b.2.1 b.1 ∧ Result b.2.1 out.1 b.1) := rfl

end

section
open IntervalCrossing RankTable ChildRanks SparseGraph

def interval_crossingsStmt : Prop :=
  ∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := crossings R n A
    b.2 = 10+19*n+63*A.length ∧
    b.1 = (A.filter fun a => decide (Crosses (IntervalCrossing.clade n R) (supportOf n a))).map Label.id

theorem interval_crossings_rfl :
    interval_crossingsStmt =
    (∀ (R : Marks) (n : ℕ) (A : List Label) (_ha : Bounded n A),
    let b := crossings R n A
    b.2 = 10+19*n+63*A.length ∧
    b.1 = (A.filter fun a => decide (Crosses (IntervalCrossing.clade n R) (supportOf n a))).map Label.id) := rfl

end

section
open ForestOwners Hierarchy ChildRanks

def forest_ownersStmt : Prop :=
  ∀ {n : ℕ} (t : Forest n) (_h : Valid t),
    let b := owners t
    b.2 ≤ 20*weight t+1 ∧
    (∀ x : Fin n, x ∉ rows t → b.1 x.val = none) ∧
    (∀ x ∈ rows t, ∃ i : Fin n, b.1 x.val = some i ∧ i ∈ cell b.1 i ∧ cell b.1 i ∈ tops t) ∧
    ∀ i, (cell b.1 i).Nonempty → cell b.1 i ∈ nodes t

theorem forest_owners_rfl :
    forest_ownersStmt =
    (∀ {n : ℕ} (t : Forest n) (_h : Valid t),
    let b := owners t
    b.2 ≤ 20*weight t+1 ∧
    (∀ x : Fin n, x ∉ rows t → b.1 x.val = none) ∧
    (∀ x ∈ rows t, ∃ i : Fin n, b.1 x.val = some i ∧ i ∈ cell b.1 i ∧ cell b.1 i ∈ tops t) ∧
    ∀ i, (cell b.1 i).Nonempty → cell b.1 i ∈ nodes t) := rfl

end

section
open ForestOwners Hierarchy Hereditary SparseGraph

def forest_searchStmt : Prop :=
  ∀ {n : ℕ} (t : Forest n) (_h : Valid t) (A : List Label) (_ha : Bounded n A),
    (query t A).2 ≤ 1220+2405*n+20*weight t+2377*A.length ∧ ExactAt t A (query t A).1

theorem forest_search_rfl :
    forest_searchStmt =
    (∀ {n : ℕ} (t : Forest n) (_h : Valid t) (A : List Label) (_ha : Bounded n A),
    (query t A).2 ≤ 1220+2405*n+20*weight t+2377*A.length ∧ ExactAt t A (query t A).1) := rfl

def install_searchStmt : Prop :=
  ∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty)
    (A : List Label) (_ha : Bounded n A),
    let u := installAndSearch xs A
    u.2 ≤ 1226+2451*n+xs.length*(10+69*n)+2377*A.length ∧
    (u.1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ v, u.1 = some v → ∃ t, (build xs).1 = some t ∧
      nodes t = Finset.univ.image atom ∪ xs.toFinset ∧ ExactAt t A v

theorem install_search_rfl :
    install_searchStmt =
    (∀ {n : ℕ} (xs : List (Rows n)) (_hx : ∀ a ∈ xs, a.Nonempty)
    (A : List Label) (_ha : Bounded n A),
    let u := installAndSearch xs A
    u.2 ≤ 1226+2451*n+xs.length*(10+69*n)+2377*A.length ∧
    (u.1.isSome ↔ Laminar xs.toFinset) ∧
    ∀ v, u.1 = some v → ∃ t, (build xs).1 = some t ∧
      nodes t = Finset.univ.image atom ∪ xs.toFinset ∧ ExactAt t A v) := rfl

end

section
open Run Hereditary SparseGraph

def profile_countStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m),
    (countRows M).1 = (profiles M).card ∧ (countRows M).2 ≤ 2+24*(n*m)

theorem profile_count_rfl :
    profile_countStmt =
    (∀ {n m : ℕ} (M : Bank n m),
    (countRows M).1 = (profiles M).card ∧ (countRows M).2 ≤ 2+24*(n*m)) := rfl

end

section
open Run Hereditary SparseGraph

def redirect_specStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (d : Rows n)
    (_a : Base M s) (_b : Base M (after M s d)) (S : Rows n),
    locate (after M s d).H S = redirect (locate s.H S) S d

theorem redirect_spec_rfl :
    redirect_specStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (d : Rows n)
    (_a : Base M s) (_b : Base M (after M s d)) (S : Rows n),
    locate (after M s d).H S = redirect (locate s.H S) S d) := rfl

end

section
open Run Hereditary SparseGraph

def proposalsStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n))
    (_b : Base M s) (_o : OpenNode M s W) (_a : Order M s W l),
    Refinements M s (propose s W l)

theorem proposals_rfl :
    proposalsStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (W : Rows n) (l : List (Rows n))
    (_b : Base M s) (_o : OpenNode M s W) (_a : Order M s W l),
    Refinements M s (propose s W l)) := rfl

end

section
open Run Hereditary SparseGraph

def input_labelsStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (_ht : FitsInput u M F)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let A := table u M F
    Bounded n A ∧ A.length ≤ m*(if u.sparse then 1 else n) ∧
    (∀ z ∈ A, (∃ i ∈ F, payload M z = support M i) ∧
      ∀ x, z.has (u.rank x) → x ∈ payload M z) ∧
    ∀ i ∈ F, ∀ x ∈ support M i, ∀ y ∈ support M i, Path (SameLabel A) (u.rank x) (u.rank y)

theorem input_labels_rfl :
    input_labelsStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (_ht : FitsInput u M F)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let A := table u M F
    Bounded n A ∧ A.length ≤ m*(if u.sparse then 1 else n) ∧
    (∀ z ∈ A, (∃ i ∈ F, payload M z = support M i) ∧
      ∀ x, z.has (u.rank x) → x ∈ payload M z) ∧
    ∀ i ∈ F, ∀ x ∈ support M i, ∀ y ∈ support M i, Path (SameLabel A) (u.rank x) (u.rank y)) := rfl

end

section
open Run Hereditary SparseGraph IntervalCrossing

def record_flagsStmt : Prop :=
  ∀ {n : ℕ} (u : Layout n) (S d : Rows n) (z : Label)
    (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    let p := RankTable.make (marks u d) n
    let q := RankTable.make (invert (marks u d)) n
    p.2+q.2 = 4+18*n ∧ (test p.1 q.1 n z).2 ≤ 63 ∧
    ((test p.1 q.1 n z).1 = true ↔ Crosses d S) ∧
    ((inside q.1 z).1 = false ↔ S ⊆ d)

theorem record_flags_rfl :
    record_flagsStmt =
    (∀ {n : ℕ} (u : Layout n) (S d : Rows n) (z : Label)
    (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    let p := RankTable.make (marks u d) n
    let q := RankTable.make (invert (marks u d)) n
    p.2+q.2 = 4+18*n ∧ (test p.1 q.1 n z).2 ≤ 63 ∧
    ((test p.1 q.1 n z).1 = true ↔ Crosses d S) ∧
    ((inside q.1 z).1 = false ↔ S ⊆ d)) := rfl

end

section
open Run Hereditary SparseGraph IntervalCrossing

def complement_lookupStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m)
    (W S : Rows n) (z : Label) (_b : Base M s) (_h : Local M s W S)
    (_hp : S.Nonempty) (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    (successors (marks u W) n n).2 = 2+9*n ∧
    (S.card = W.card ∨ oneChild u s.H W z S.card = true ↔ S ∈ s.H ∨ W \ S ∈ s.H)

theorem complement_lookup_rfl :
    complement_lookupStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m)
    (W S : Rows n) (z : Label) (_b : Base M s) (_h : Local M s W S)
    (_hp : S.Nonempty) (_hb : z.left.hi < n ∧ z.right.hi < n)
    (_he : ∀ x, z.has (u.rank x) ↔ x ∈ S),
    (successors (marks u W) n n).2 = 2+9*n ∧
    (S.card = W.card ∨ oneChild u s.H W z S.card = true ↔ S ∈ s.H ∨ W \ S ∈ s.H)) := rfl

end

section
open Run Hereditary SparseGraph

def forest_insertStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (t : Hierarchy.Forest n)
    (d : Rows n) (_h : Represents s t) (_hd : d.Nonempty),
    (Hierarchy.update d t).2 ≤ 8+69*n ∧
    ((Hierarchy.update d t).1.isSome = true ↔ Fits s d) ∧
    ∀ v, (Hierarchy.update d t).1 = some v → Represents (after M s d) v

theorem forest_insert_rfl :
    forest_insertStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (t : Hierarchy.Forest n)
    (d : Rows n) (_h : Represents s t) (_hd : d.Nonempty),
    (Hierarchy.update d t).2 ≤ 8+69*n ∧
    ((Hierarchy.update d t).1.isSome = true ↔ Fits s d) ∧
    ∀ v, (Hierarchy.update d t).1 = some v → Represents (after M s d) v) := rfl

end

section
open Run Hereditary SparseGraph

def bank_capacityStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (ds : List (Rows n))
    (t : Store n m) (l : List (Rows n)) (q : ℕ)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_a : Base M s)
    (_len : ds.length ≤ m) (_sat : ∀ x ∈ ds, Saturated M x)
    (_p : Checkpoint M s ds t l q),
    Base M t ∧ l.length+2*t.live.card ≤ ds.length+2*s.live.card ∧
    q+t.live.card = s.live.card ∧ footprint t l q ≤ privateWords n m

theorem bank_capacity_rfl :
    bank_capacityStmt =
    (∀ {n m : ℕ} (M : Bank n m) (s : Store n m) (ds : List (Rows n))
    (t : Store n m) (l : List (Rows n)) (q : ℕ)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_a : Base M s)
    (_len : ds.length ≤ m) (_sat : ∀ x ∈ ds, Saturated M x)
    (_p : Checkpoint M s ds t l q),
    Base M t ∧ l.length+2*t.live.card ≤ ds.length+2*s.live.card ∧
    q+t.live.card = s.live.card ∧ footprint t l q ≤ privateWords n m) := rfl

end

section
open Run Hereditary SparseGraph

def live_directoryStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (s : Store n m)
    (R : Directory n m) (W d : Rows n) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_h : Accurate M s R),
    Accurate M (initial A n) (initDir A M) ∧
    localIds R W = assigned M s W ∧ batchIds u M s R W = easy M s W ∧
    Accurate M (rest M s W) (remove R (batchIds u M s R W)) ∧
    (s.live.filter (fun i => (flags u M d i).1 = true)) = crossed M s d ∧
    (Saturated M d → Fits s d → Accurate M (after M s d) (refresh u M d R))

theorem live_directory_rfl :
    live_directoryStmt =
    (∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (s : Store n m)
    (R : Directory n m) (W d : Rows n) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_h : Accurate M s R),
    Accurate M (initial A n) (initDir A M) ∧
    localIds R W = assigned M s W ∧ batchIds u M s R W = easy M s W ∧
    Accurate M (rest M s W) (remove R (batchIds u M s R W)) ∧
    (s.live.filter (fun i => (flags u M d i).1 = true)) = crossed M s d ∧
    (Saturated M d → Fits s d → Accurate M (after M s d) (refresh u M d R))) := rfl

end

section
open Run Hereditary SparseGraph

def interval_cutStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (l : List Label) (_h : Exact u M l)
    (U : Rows n) (_pos : U.Nonempty) (_hc : U ⊆ cover (l.map (payload M))),
    let d := pad u U
    let result := EndpointBank.find (n+1) (d++l)
    result.2 ≤ 84+1176*n+1136*l.length ∧
    ∃ p T q, l.map (payload M) = p++T::q ∧
      result.1 = some (d.length+p.length) ∧ cut U ∅ (l.map (payload M)) = (cover p,T)

theorem interval_cut_rfl :
    interval_cutStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (l : List Label) (_h : Exact u M l)
    (U : Rows n) (_pos : U.Nonempty) (_hc : U ⊆ cover (l.map (payload M))),
    let d := pad u U
    let result := EndpointBank.find (n+1) (d++l)
    result.2 ≤ 84+1176*n+1136*l.length ∧
    ∃ p T q, l.map (payload M) = p++T::q ∧
      result.1 = some (d.length+p.length) ∧ cut U ∅ (l.map (payload M)) = (cover p,T)) := rfl

end

section
open Run Hereditary SparseGraph

def sparse_preparationStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_o : OpenNode M s W),
    (sparseChoices u M s W).1 = prepare u M s W ∧
    (sparseChoices u M s W).2 ≤ 12288*(n+m)

theorem sparse_preparation_rfl :
    sparse_preparationStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (s : Store n m) (W : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = true)
    (_fit : FitsInput u M s.live) (_b : Base M s) (_o : OpenNode M s W),
    (sparseChoices u M s W).1 = prepare u M s W ∧
    (sparseChoices u M s W).2 ≤ 12288*(n+m)) := rfl

end

section
open Run Hereditary SparseGraph

def dense_cutStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (U : Rows n) (l : List Label) (_pos : U.Nonempty),
    let a := fetchCut M U l Finset.univ ∅
    a.1 = cut U ∅ (l.map (payload M)) ∧
      a.2 ≤ 2+16*l.length+16*(n*m)

theorem dense_cut_rfl :
    dense_cutStmt =
    (∀ {n m : ℕ} (M : Bank n m) (U : Rows n) (l : List Label) (_pos : U.Nonempty),
    let a := fetchCut M U l Finset.univ ∅
    a.1 = cut U ∅ (l.map (payload M)) ∧
      a.2 ≤ 2+16*l.length+16*(n*m)) := rfl

end

section
open Run Hereditary SparseGraph

def dense_preparationStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (U V : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = false)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let r := searchLabels n (table u M F)
    r.1.map (payload M) = sequence u M F ∧
    r.2+(fetchCut M U r.1 Finset.univ ∅).2+(fetchCut M V r.1 Finset.univ ∅).2
      ≤ 1024*((n+m)*min n m)

theorem dense_preparation_rfl :
    dense_preparationStmt =
    (∀ {n m : ℕ} (u : Layout n) (M : Bank n m) (F : Rows m) (U V : Rows n)
    (_hn : 0 < n) (_hm : 0 < m) (_hu : u.sparse = false)
    (_hp : ∀ i ∈ F, (support M i).Nonempty),
    let r := searchLabels n (table u M F)
    r.1.map (payload M) = sequence u M F ∧
    r.2+(fetchCut M U r.1 Finset.univ ∅).2+(fetchCut M V r.1 Finset.univ ∅).2
      ≤ 1024*((n+m)*min n m)) := rfl

end

section
open Run Hereditary SparseGraph

def online_raceStmt : Prop :=
  ∀ {n m : ℕ} (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (D : List (Rows n)) (k : ℕ),
    let ws := D.map (fun d => spawn M s [d])
    let js := D.map (fun d => launch M s [d])
    online L k ws = clock L js k 0 ∧
    ∀ c, atTick c (ws.map describe) = atTick c js

theorem online_race_rfl :
    online_raceStmt =
    (∀ {n m : ℕ} (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (D : List (Rows n)) (k : ℕ),
    let ws := D.map (fun d => spawn M s [d])
    let js := D.map (fun d => launch M s [d])
    online L k ws = clock L js k 0 ∧
    ∀ c, atTick c (ws.map describe) = atTick c js) := rfl

end

section
open Run Hereditary SparseGraph

def whole_loopStmt : Prop :=
  ∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_hd : Downward (inactive A) L)
    (_fit : FitsInput u M (inactive A)),
    let j := start u A M L
    LegalLog (inactive A) (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
    j.ticks ≤ 400*(n*m) ∧
    (j.out = none → ¬ TreeExists A M L) ∧
    ∀ t, j.out = some t → solution A M L t

theorem whole_loop_rfl :
    whole_loopStmt =
    (∀ {n m : ℕ} (u : Layout n) (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_sm : Small M) (_hd : Downward (inactive A) L)
    (_fit : FitsInput u M (inactive A)),
    let j := start u A M L
    LegalLog (inactive A) (support M) j.qs ∧ n*j.qs.length ≤ j.ticks ∧
    j.ticks ≤ 400*(n*m) ∧
    (j.out = none → ¬ TreeExists A M L) ∧
    ∀ t, j.out = some t → solution A M L t) := rfl

end

section
open Run Hereditary SparseGraph

def emissionStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (_hd : Downward (inactive A) L) (_h : solution A M L s),
    let T := buildCompactTree A M (loss s.H)
    let p := printTree A M s.H
    Output M L T ∧ p.parent = T.parent ∧ p.last = T.rowVertex ∧
      p.work ≤ 2+n+2*m+2*m*(12+12*n)

theorem emission_rfl :
    emissionStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n) (s : Store n m)
    (_hd : Downward (inactive A) L) (_h : solution A M L s),
    let T := buildCompactTree A M (loss s.H)
    let p := printTree A M s.H
    Output M L T ∧ p.parent = T.parent ∧ p.last = T.rowVertex ∧
      p.work ≤ 2+n+2*m+2*m*(12+12*n)) := rfl

end

section
open Run Hereditary SparseGraph

def whole_denseStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let r := execute (dense n) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m*min n m) ∧ r.space ≤ 4096*(n*m)

theorem whole_dense_rfl :
    whole_denseStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (L : Rule (Fin m) n)
    (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let r := execute (dense n) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m*min n m) ∧ r.space ≤ 4096*(n*m)) := rfl

end

section
open Run Hereditary SparseGraph

def whole_intervalStmt : Prop :=
  ∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L)
    (_fit : ∀ i ∈ inactive A, Intervals.TwoRuns (fun x => (ρ x).val) (support M i)),
    let r := execute (ordered ρ) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m) ∧ r.space ≤ 4096*(n*m)

theorem whole_interval_rfl :
    whole_intervalStmt =
    (∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L)
    (_fit : ∀ i ∈ inactive A, Intervals.TwoRuns (fun x => (ρ x).val) (support M i)),
    let r := execute (ordered ρ) A M L
    Complete M L r ∧ r.queries.length ≤ 400*m ∧
    r.work ≤ 6600000*(n*m) ∧ r.space ≤ 4096*(n*m)) := rfl

end

section
open Run Hereditary SparseGraph

def checked_orderStmt : Prop :=
  ∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let z := checked ρ A M L
    z.2 ≤ 6600007*(n*m) ∧
    (z.1.isSome = true ↔ ∀ i ∈ inactive A,
      Intervals.TwoRuns (fun x => (ρ x).val) (support M i)) ∧
    ∀ r, z.1 = some r → Complete M L r ∧ r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m)

theorem checked_order_rfl :
    checked_orderStmt =
    (∀ {n m : ℕ} (ρ : Fin n ≃ Fin n) (A : Fin m → Bool) (M : Bank n m)
    (L : Rule (Fin m) n) (_hn : 0 < n) (_hm : 0 < m) (_hd : Downward (inactive A) L),
    let z := checked ρ A M L
    z.2 ≤ 6600007*(n*m) ∧
    (z.1.isSome = true ↔ ∀ i ∈ inactive A,
      Intervals.TwoRuns (fun x => (ρ x).val) (support M i)) ∧
    ∀ r, z.1 = some r → Complete M L r ∧ r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m)) := rfl

end

section
open Run Hereditary SparseGraph

def one_call_runStmt : Prop :=
  ∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (_hn : 0 < n) (_hm : 0 < m),
    let answer := recognize n m (fun _ => false) (Intervals.masked A M)
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome = true → ∃ ρ : Fin n ≃ Fin n,
      ∀ L, Downward (inactive A) L →
        let z := checked ρ A M L
        z.2 ≤ 6600007*(n*m) ∧ ∃ r, z.1 = some r ∧ Complete M L r ∧
          r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m))

theorem one_call_run_rfl :
    one_call_runStmt =
    (∀ {n m : ℕ} (A : Fin m → Bool) (M : Bank n m) (_hn : 0 < n) (_hm : 0 < m),
    let answer := recognize n m (fun _ => false) (Intervals.masked A M)
    (answer = none → ∀ L, ¬ TreeExists A M L) ∧
    (answer.isSome = true → ∃ ρ : Fin n ≃ Fin n,
      ∀ L, Downward (inactive A) L →
        let z := checked ρ A M L
        z.2 ≤ 6600007*(n*m) ∧ ∃ r, z.1 = some r ∧ Complete M L r ∧
          r.queries.length ≤ 400*m ∧ r.space ≤ 4096*(n*m))) := rfl

end

section
open Expanded Counterexamples

def expanded_activeStmt : Prop :=
  ∀ (k : ℕ),
    Fails true (F 0) 1 ∧ Fails true (F (k+1)) (2*activeCalls k+2) ∧
    Fails true (F k) (3*2^k-2) ∧
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (Search.cycleData k)

theorem expanded_active_rfl :
    expanded_activeStmt =
    (∀ (k : ℕ),
    Fails true (F 0) 1 ∧ Fails true (F (k+1)) (2*activeCalls k+2) ∧
    Fails true (F k) (3*2^k-2) ∧
    ¬ HasZeroRootPersistentTree (4+4*k) (4+3*k) (Search.cycleData k)) := rfl

end

section
open Expanded Counterexamples

def expanded_ordinaryStmt : Prop :=
  ∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (Search.data k) ∧
    FailedTrial false (K k) (star (width k)) (ordinaryCalls k) ∧
    2^k ≤ ordinaryCalls k ∧ ordinaryCalls 0 = 5 ∧
    Search.initialTrial false 3 (Search.readAll (Search.data 0)) [24] = (false,5)

theorem expanded_ordinary_rfl :
    expanded_ordinaryStmt =
    (∀ (k : ℕ),
    HasZeroRootPersistentTree (5+4*k) (5+3*k) (Search.data k) ∧
    FailedTrial false (K k) (star (width k)) (ordinaryCalls k) ∧
    2^k ≤ ordinaryCalls k ∧ ordinaryCalls 0 = 5 ∧
    Search.initialTrial false 3 (Search.readAll (Search.data 0)) [24] = (false,5)) := rfl

end

section
open Expanded Counterexamples

def full_inputsStmt : Prop :=
  ∀ (k : ℕ),
    Reads (F k) (Search.cycleData k) ∧ Reads (K k) (Search.data k) ∧
    Fails true (F k) (3*2^k-2) ∧
    ∃ n, 2^k ≤ n ∧ FailedTrial false (K k) (star (width k)) n

theorem full_inputs_rfl :
    full_inputsStmt =
    (∀ (k : ℕ),
    Reads (F k) (Search.cycleData k) ∧ Reads (K k) (Search.data k) ∧
    Fails true (F k) (3*2^k-2) ∧
    ∃ n, 2^k ≤ n ∧ FailedTrial false (K k) (star (width k)) n) := rfl

end

section
open Karp BitVerifier

def graph_karpStmt : Prop :=
  ∀ (t : ℕ),
    InNP (problem (t+2)) ∧
    ∀ x : Input,
      let b := t+2
      let z := reduce b x
      MatchingFormat b z.1 ∧
      volume z.1 ≤ Karp.quadratic b x ∧ z.2 ≤ Karp.quadratic b x ∧
      (Graph3Colorable x → SharedPairwise b z.1) ∧
      (SharedPairwise b z.1 → Graph3Colorable x) ∧
      (Graph3Colorable x ↔ ∃ B, (run (code b) z.1.1 z.1.2.1
        (bits z.1) B (edges z.1)).1 = true)

theorem graph_karp_rfl :
    graph_karpStmt =
    (∀ (t : ℕ),
    InNP (problem (t+2)) ∧
    ∀ x : Input,
      let b := t+2
      let z := reduce b x
      MatchingFormat b z.1 ∧
      volume z.1 ≤ Karp.quadratic b x ∧ z.2 ≤ Karp.quadratic b x ∧
      (Graph3Colorable x → SharedPairwise b z.1) ∧
      (SharedPairwise b z.1 → Graph3Colorable x) ∧
      (Graph3Colorable x ↔ ∃ B, (run (code b) z.1.1 z.1.2.1
        (bits z.1) B (edges z.1)).1 = true)) := rfl

end

end PersistentPhylogeny.SpecGate
