module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Textbook Specification for General 1-Dollo Persistent Phylogeny

This standalone specification module defines, with zero internal proof dependencies:
1. Arbitrary `n × m` binary character matrices `M : Fin n → Fin m → Bool` together with
   a set of initially active characters `initActive : Fin m → Bool`.
2. General rooted 1-Dollo persistent phylogenies (`GeneralPersistentTree`) on an arbitrary
   finite vertex set `V` (allowing internal/root row labels, repeated rows, and unobserved
   ancestral vertices, with single-bit edge events and global 1-gain / 1-loss budgets).
3. The paper's compact tree representation (`CompactTree`, Section 1) and its verified
   embedding into `GeneralPersistentTree`.
4. Set crossing, compatibility, laminarity, laminar completions `Phi F Q`, and declarative
   laminar closure `HasLaminarClosure F Q`.
5. Hypergraph connected components and red-black reduction (`HasRedBlackReduction`).
-/

namespace PersistentPhylogeny

/-! ### 1. Signed Events and General Rooted 1-Dollo Persistent Phylogenies -/

/-- A signed character event on character `char : Fin m`:
`isGain = true` denotes a gain (`0 → 1`) and `isGain = false` denotes a loss (`1 → 0`). -/
structure Event (m : ℕ) where
  char : Fin m
  isGain : Bool
  deriving DecidableEq, Repr

/-- A general rooted 1-Dollo persistent phylogeny on an arbitrary finite vertex set `V`
for `n` taxa (rows) and `m` binary characters with root state `initActive`.

Every non-root edge changes exactly one character bit (in the direction specified by its
signed event), each initially inactive character is gained at most once and lost at most once
over the entire tree (with any loss necessarily below the gain), each initially active
character is never gained and lost at most once, and every row is placed at some vertex
(internal vertices, the root, and repeated placements are all allowed). -/
structure GeneralPersistentTree (V : Type) [Fintype V] [DecidableEq V]
    (n m : ℕ) (initActive : Fin m → Bool) where
  root : V
  parent : V → Option V
  depth : V → ℕ
  parent_root : parent root = none
  parent_ne_root : ∀ v : V, v ≠ root → (parent v).isSome
  depth_root : depth root = 0
  depth_parent : ∀ v p : V, parent v = some p → depth p < depth v
  state : V → Fin m → Bool
  state_root : ∀ i : Fin m, state root i = initActive i
  edgeEvent : ∀ v : V, v ≠ root → Event m
  edge_transition : ∀ (v : V) (hv : v ≠ root) (p : V), parent v = some p →
    (∀ i : Fin m, i ≠ (edgeEvent v hv).char → state v i = state p i) ∧
    (if (edgeEvent v hv).isGain then
      state p (edgeEvent v hv).char = false ∧ state v (edgeEvent v hv).char = true
     else
      state p (edgeEvent v hv).char = true ∧ state v (edgeEvent v hv).char = false)
  no_gain_if_active : ∀ (v : V) (hv : v ≠ root),
    initActive (edgeEvent v hv).char = true → (edgeEvent v hv).isGain = false
  unique_event : ∀ (v₁ : V) (hv₁ : v₁ ≠ root) (v₂ : V) (hv₂ : v₂ ≠ root),
    edgeEvent v₁ hv₁ = edgeEvent v₂ hv₂ → v₁ = v₂
  rowVertex : Fin n → V

/-- A persistent tree realizes binary character matrix `M` when every row `r` sits at a vertex
carrying exact state vector `M r`. -/
def GeneralPersistentTree.Realizes {V : Type} [Fintype V] [DecidableEq V]
    {n m : ℕ} {initActive : Fin m → Bool}
    (T : GeneralPersistentTree V n m initActive) (M : Fin n → Fin m → Bool) : Prop :=
  ∀ (r : Fin n) (i : Fin m), T.state (T.rowVertex r) i = M r i

/-- Number of edges (non-root vertices) of a general rooted persistent tree. -/
def GeneralPersistentTree.numEdges {V : Type} [Fintype V] [DecidableEq V]
    {n m : ℕ} {initActive : Fin m → Bool}
    (_T : GeneralPersistentTree V n m initActive) : ℕ :=
  Fintype.card V - 1

/-- Existence of a general rooted 1-Dollo persistent phylogeny realizing `(M, initActive)`. -/
def HasPersistentTree (n m : ℕ) (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (T : GeneralPersistentTree V n m initActive), T.Realizes M

/-- Zero-root specialization (`initActive = fun _ => false`). -/
def HasZeroRootPersistentTree (n m : ℕ) (M : Fin n → Fin m → Bool) : Prop :=
  HasPersistentTree n m (fun _ => false) M

/-! ### 2. Compact Tree Representation (Section 1 Output Format) -/

/-- Compact representation of a rooted 1-Dollo persistent phylogeny:
root is vertex `0 : Fin (numEdges + 1)`, each non-root vertex `e.succ` has parent
`parent e < e.succ` and incoming signed event `event e`, and each row `r : Fin n`
is mapped to `rowVertex r : Fin (numEdges + 1)`. -/
structure CompactTree (n m : ℕ) (initActive : Fin m → Bool) where
  numEdges : ℕ
  parent : Fin numEdges → Fin (numEdges + 1)
  parent_lt : ∀ e : Fin numEdges, (parent e).val ≤ e.val
  event : Fin numEdges → Event m
  rowVertex : Fin n → Fin (numEdges + 1)

/-- Auxiliary state computation along the root-to-vertex path in a `CompactTree`. -/
def CompactTree.stateAux {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) : (v : ℕ) → v < T.numEdges + 1 → Fin m → Bool
  | 0, _ => initActive
  | k + 1, hk =>
    let e : Fin T.numEdges := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let p := T.parent e
    have hp : p.val < k + 1 := Nat.lt_succ_of_le (T.parent_lt e)
    let ps := T.stateAux p.val (Nat.lt_trans hp hk)
    fun i => if i = (T.event e).char then (T.event e).isGain else ps i
termination_by v => v

/-- State vector at vertex `v` of a `CompactTree`, determined uniquely by events on the
path from the root `0`. -/
def CompactTree.state {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) (v : Fin (T.numEdges + 1)) : Fin m → Bool :=
  T.stateAux v.val v.isLt

@[simp]
lemma CompactTree.state_zero {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) (i : Fin m) :
    T.state ⟨0, Nat.zero_lt_succ T.numEdges⟩ i = initActive i := by
  simp [CompactTree.state, CompactTree.stateAux]

lemma CompactTree.state_succ {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) (e : Fin T.numEdges) (i : Fin m) :
    T.state e.succ i =
      if i = (T.event e).char then (T.event e).isGain else T.state (T.parent e) i := by
  simp [CompactTree.state, CompactTree.stateAux, Fin.succ]

/-- Validity of a `CompactTree` as a rooted 1-Dollo persistent phylogeny realizing `M`. -/
structure CompactTree.Valid {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) (M : Fin n → Fin m → Bool) : Prop where
  legal_flip : ∀ e : Fin T.numEdges,
    if (T.event e).isGain then
      initActive (T.event e).char = false ∧
      T.state (T.parent e) (T.event e).char = false
    else
      T.state (T.parent e) (T.event e).char = true
  unique_event : Function.Injective T.event
  realizes : ∀ (r : Fin n) (i : Fin m), T.state (T.rowVertex r) i = M r i

/-- Every valid `CompactTree` defines a `GeneralPersistentTree` on `Fin (T.numEdges + 1)`
with `T.numEdges` edges. -/
def CompactTree.toGeneral {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) {M : Fin n → Fin m → Bool}
    (hT : T.Valid M) :
    GeneralPersistentTree (Fin (T.numEdges + 1)) n m initActive where
  root := ⟨0, Nat.zero_lt_succ T.numEdges⟩
  parent := fun v =>
    if hv : v.val = 0 then none
    else some (T.parent ⟨v.val - 1, by omega⟩)
  depth := fun v => v.val
  parent_root := by simp
  parent_ne_root := by
    intro v hv
    have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    simp [h0]
  depth_root := rfl
  depth_parent := by
    intro v p hp
    by_cases h0 : v.val = 0
    · simp [h0] at hp
    · simp only [h0, ↓reduceDIte, Option.some.injEq] at hp
      subst hp
      have hlt := T.parent_lt ⟨v.val - 1, by omega⟩
      dsimp at hlt ⊢
      omega
  state := T.state
  state_root := T.state_zero
  edgeEvent := fun v hv =>
    T.event ⟨v.val - 1, by
      have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
      omega⟩
  edge_transition := by
    intro v hv p hp
    have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    simp only [h0, ↓reduceDIte, Option.some.injEq] at hp
    let e : Fin T.numEdges := ⟨v.val - 1, by omega⟩
    have hv_eq : v = e.succ := by
      apply Fin.ext
      dsimp [e, Fin.succ]
      omega
    have hp_eq : p = T.parent e := hp.symm
    have hstep : ∀ i, T.state v i =
        if i = (T.event e).char then (T.event e).isGain else T.state (T.parent e) i := by
      intro i
      rw [hv_eq]
      exact T.state_succ e i
    rw [hp_eq]
    constructor
    · intro i hi
      change i ≠ (T.event e).char at hi
      rw [hstep i]
      simp [hi]
    · have hfl := hT.legal_flip e
      cases hg : (T.event e).isGain with
      | false =>
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
        refine ⟨hfl, ?_⟩
        rw [hstep (T.event e).char]
        simp [hg]
      | true =>
        simp only [hg, ↓reduceIte] at hfl ⊢
        refine ⟨hfl.2, ?_⟩
        rw [hstep (T.event e).char]
        simp [hg]
  no_gain_if_active := by
    intro v hv hact
    have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    let e : Fin T.numEdges := ⟨v.val - 1, by omega⟩
    have hfl := hT.legal_flip e
    cases hg : (T.event e).isGain with
    | false => rfl
    | true =>
      simp only [hg, ↓reduceIte] at hfl
      rw [hfl.1] at hact
      contradiction
  unique_event := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h0₁ : v₁.val ≠ 0 := fun h => hv₁ (Fin.ext h)
    have h0₂ : v₂.val ≠ 0 := fun h => hv₂ (Fin.ext h)
    have hinj := hT.unique_event heq
    have hval : v₁.val - 1 = v₂.val - 1 := congrArg Fin.val hinj
    exact Fin.ext (by omega)
  rowVertex := T.rowVertex

lemma CompactTree.toGeneral_realizes {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) {M : Fin n → Fin m → Bool} (hT : T.Valid M) :
    (T.toGeneral hT).Realizes M :=
  hT.realizes

lemma CompactTree.toGeneral_hasPersistentTree {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) {M : Fin n → Fin m → Bool} (hT : T.Valid M) :
    HasPersistentTree n m initActive M :=
  ⟨Fin (T.numEdges + 1), inferInstance, inferInstance, T.toGeneral hT, T.toGeneral_realizes hT⟩

lemma CompactTree.toGeneral_numEdges {n m : ℕ} {initActive : Fin m → Bool}
    (T : CompactTree n m initActive) {M : Fin n → Fin m → Bool} (hT : T.Valid M) :
    (T.toGeneral hT).numEdges = T.numEdges := by
  simp [GeneralPersistentTree.numEdges, Fintype.card_fin]

/-! ### 3. Supports, Crossing, Laminarity, and Completions `Φ(F, Q)` -/

/-- Two finite sets `D, S` cross if `D ∩ S`, `D \ S`, and `S \ D` are all nonempty. -/
def Crosses {α : Type*} [DecidableEq α] (D S : Finset α) : Prop :=
  (D ∩ S).Nonempty ∧ (D \ S).Nonempty ∧ (S \ D).Nonempty

instance instDecidableCrosses {α : Type*} [DecidableEq α] (D S : Finset α) :
    Decidable (Crosses D S) := by
  unfold Crosses
  infer_instance

/-- Two finite sets are compatible if they do not cross. -/
def Compatible {α : Type*} [DecidableEq α] (D S : Finset α) : Prop :=
  ¬ Crosses D S

instance instDecidableCompatible {α : Type*} [DecidableEq α] (D S : Finset α) :
    Decidable (Compatible D S) := by
  unfold Compatible
  infer_instance

/-- A family of finite sets is laminar if no two of its members cross. -/
def Laminar {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, ¬ Crosses A B

instance instDecidableLaminar {α : Type*} [DecidableEq α] (H : Finset (Finset α)) :
    Decidable (Laminar H) := by
  unfold Laminar
  infer_instance

/-- Support `S_i ⊆ Fin n` of character `i` in binary matrix `M`. -/
def support {n m : ℕ} (M : Fin n → Fin m → Bool) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun r => M r i = true)

/-- Zero set `U \ S_i` of character `i` in binary matrix `M`. -/
def zeroSet {n m : ℕ} (M : Fin n → Fin m → Bool) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun r => M r i = false)

/-- Family of supports of all initially inactive characters. -/
def inactiveSupports {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter (fun i => initActive i = false)).image (support M)

/-- Family of zero sets of all initially active characters. -/
def activeZeroSets {n m : ℕ} (initActive : Fin m → Bool)
    (M : Fin n → Fin m → Bool) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter (fun i => initActive i = true)).image (zeroSet M)

/-- A loss assignment `B` witnesses `Φ(F, Q)` when every `B S` is disjoint from `S`
and `Q ∪ {S ∪ B S, B S : S ∈ F}` is laminar. -/
def IsCompletion {n : ℕ} (F Q : Finset (Finset (Fin n)))
    (B : Finset (Fin n) → Finset (Fin n)) : Prop :=
  (∀ S ∈ F, Disjoint (B S) S) ∧
  Laminar (Q ∪ F.image (fun S => S ∪ B S) ∪ F.image B)

/-- `Φ(F, Q)`: there exists a laminar paired-column completion of supports `F`
compatible with prescribed clades `Q`. -/
def Phi {n : ℕ} (F Q : Finset (Finset (Fin n))) : Prop :=
  ∃ B : Finset (Fin n) → Finset (Fin n), IsCompletion F Q B

/-- Declarative laminar closure existence: there exists a laminar family `H` containing
all nonempty sets in `Q` and closed under the forcing rule `(D ∪ S, D \ S)` for every
`D ∈ H` crossing `S ∈ F`. -/
def HasLaminarClosure {n : ℕ} (F Q : Finset (Finset (Fin n))) : Prop :=
  ∃ H : Finset (Finset (Fin n)),
    (∀ D ∈ Q, D.Nonempty → D ∈ H) ∧
    Laminar H ∧
    (∀ D ∈ H, ∀ S ∈ F, Crosses D S → (D ∪ S) ∈ H ∧ (D \ S) ∈ H)

/-! ### 4. Connected Components and Red-Black Reduction (Section 4) -/

/-- One-step hyperedge adjacency between rows `x, y : Fin n` in hypergraph `E`. -/
def HyperAdj {n : ℕ} (E : Finset (Finset (Fin n))) (x y : Fin n) : Prop :=
  ∃ e ∈ E, x ∈ e ∧ y ∈ e

/-- Hypergraph reachability (reflexive-transitive closure of `HyperAdj E`). -/
def HyperReach {n : ℕ} (E : Finset (Finset (Fin n))) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (HyperAdj E)

/-- The connected component (row set) of `x` in the hypergraph `E`. -/
noncomputable def componentOf {n : ℕ} (E : Finset (Finset (Fin n))) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => HyperReach E x y)

/-- All connected components of `E` that contain at least one nonempty hyperedge of `E`. -/
noncomputable def activeComponents {n : ℕ} (E : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter (fun x => ∃ e ∈ E, x ∈ e)).image (componentOf E)

/-- Successful red-black reduction relation (Corollary 6, Bonizzoni et al. / Section 4):
starting from black pending supports `P` and red loss requirements `R`, one can either
(1) clear a universal red edge `W` of its current component, or
(2) realize a black support `S ∈ P` in its current component `W` by deleting `S` and
adding `W \ S` (if nonempty) as a red edge, until no nonempty edges remain. -/
inductive HasRedBlackReduction {n : ℕ} :
    Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop
  | empty (P R : Finset (Finset (Fin n))) :
      (∀ S ∈ P, S = ∅) → (∀ D ∈ R, D = ∅) → HasRedBlackReduction P R
  | deleteUniversalRed (P R : Finset (Finset (Fin n))) (W : Finset (Fin n)) :
      W ∈ R → W.Nonempty → W ∈ activeComponents (P ∪ R) →
      HasRedBlackReduction P (R.erase W) →
      HasRedBlackReduction P R
  | realizeBlack (P R : Finset (Finset (Fin n))) (S W : Finset (Fin n)) :
      S ∈ P → S.Nonempty → W ∈ activeComponents (P ∪ R) → S ⊆ W →
      HasRedBlackReduction (P.erase S) (if (W \ S).Nonempty then insert (W \ S) R else R) →
      HasRedBlackReduction P R

end PersistentPhylogeny
