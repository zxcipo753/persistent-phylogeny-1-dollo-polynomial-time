module

public import PersistentPhylogeny.Spec

@[expose] public section

/-!
# Independent Spec-Gate for `A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure`

This module imports ONLY `PersistentPhylogeny.Spec` (zero internal proof modules) and
states every headline theorem of the manuscript directly in textbook terms on
`GeneralPersistentTree`, `CompactTree`, `Phi`, `HasLaminarClosure`, and
`HasRedBlackReduction`:
- **Theorem 1** (`Theorem1Stmt`, `Theorem1ZeroRootStmt`): Deterministic recognition and
  constructive realization of general rooted binary 1-Dollo persistent phylogeny (including
  initially active characters) returning a valid `CompactTree` with at most `2 * m` edges.
- **Lemma 2** (`Lemma2Stmt`): Paired-columns equivalence `HasPersistentTree ↔ Phi`.
- **Lemma 3** (`Lemma3Stmt`): Forcing rule `(A_i, B_i) = (D ∪ S_i, D \ S_i)`.
- **Theorem 4** (`Theorem4Stmt`): Extension by laminar closure
  `Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q`.
- **Corollary 6** (`Corollary6Stmt`): Red-black reduction equivalence
  `HasRedBlackReduction P R ↔ Phi P R`.
-/

namespace PersistentPhylogeny.SpecGate

/-- **Theorem 1** (Exact recognition + constructive tree with at most `2 * m` edges,
including initially active characters). -/
def Theorem1Stmt : Prop :=
  ∃ (alg : ∀ (n m : ℕ) (initActive : Fin m → Bool),
      (Fin n → Fin m → Bool) → Option (CompactTree n m initActive)),
    ∀ (n m : ℕ) (initActive : Fin m → Bool) (M : Fin n → Fin m → Bool),
      ((alg n m initActive M).isSome ↔ HasPersistentTree n m initActive M) ∧
      (∀ T : CompactTree n m initActive, alg n m initActive M = some T →
        T.Valid M ∧ T.numEdges ≤ 2 * m)

/-- **Theorem 1 (Zero-Root Specialization)**. -/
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

/-- **Theorem 4** (Extension by laminar closure). -/
def Theorem4Stmt : Prop :=
  ∀ (n : ℕ) (F Q : Finset (Finset (Fin n))),
    Phi F Q ↔ Phi F ∅ ∧ HasLaminarClosure F Q

/-- **Corollary 6** (Successful red-black reduction equivalence). -/
def Corollary6Stmt : Prop :=
  ∀ (n : ℕ) (P R : Finset (Finset (Fin n))),
    HasRedBlackReduction P R ↔ Phi P R

end PersistentPhylogeny.SpecGate
