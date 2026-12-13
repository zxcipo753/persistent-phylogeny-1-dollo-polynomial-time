module

public import PersistentPhylogeny.Algorithm
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Explicit Constructions, Infinite Families, and Obstructions (Sections 4–8)

Formalizes the concrete examples, infinite families, and Boolean-projection obstructions
from Sections 4–8 of the paper using kernel-checked proofs only:
1. **Section 4 (`five_row_two_sweep_necessity`)**: Feasible 5-row instance `{12, 13, 124, 145}`
   where imposing loss `35` passes the first propagation sweep (leaving 5 laminar sets) yet
   fails laminar closure on the second sweep.
2. **Section 5 (`prop74_4x3_counterexample`, `prop74_6x4_two_continuations`)**:
   Dimension-minimal `4 × 3` and `6 × 4` counterexamples to unique next safe source.
3. **Section 6 (`shortcut_5x5_counterexample`, `shortcut_6x6_counterexample`,
   `infeasible_path_with_red123`)**: Feasible degenerate-skeleton inputs whose batch shortcut
   produces the infeasible residual `({12, 14, 34}, {123})`.
4. **Section 7 (`infeasible_H0`, `activeCalls_closed_form`, `Kk_feasible_all_k`,
   `Jk_with_red123_infeasible_all_k`)**: Infeasibility of `H₀`, exact recurrence
   `C_k = 3 * 2^k - 2`, and uniform realizability of the infinite family `K_k` (dimension
   `(5 + 4k) × (5 + 3k)`) for ALL `k : ℕ`, together with infeasibility of `(J_k, {123})`.
5. **Section 8 (`exists_2cnf_closed_under_majority`, `three_arms_not_exists_2cnf`,
   `four_arms_helly_failure`)**: Existential 2-CNF majority closure, exact 3-arm loss-bit
   projection `{110, 011, 101}` refuting direct existential 2-CNF representability, and
   4-arm failure of the 3-wise Helly property.
-/

namespace PersistentPhylogeny.Counterexamples

/-! ### Helper: Build Matrix from List of Support Sets -/

/-- Build an `n × m` binary matrix whose `i`-th column has support `cols i`. -/
def matrixOfSupports {n m : ℕ} (cols : Fin m → Finset (Fin n)) : Fin n → Fin m → Bool :=
  fun r i => decide (r ∈ cols i)

lemma support_matrixOfSupports {n m : ℕ} (cols : Fin m → Finset (Fin n)) (i : Fin m) :
    support (matrixOfSupports cols) i = cols i := by
  ext r
  simp [support, matrixOfSupports]

lemma inactiveSupports_zeroRoot_matrixOfSupports {n m : ℕ} (cols : Fin m → Finset (Fin n)) :
    inactiveSupports (fun _ : Fin m => false) (matrixOfSupports cols) =
      Finset.univ.image cols := by
  ext S
  simp [inactiveSupports, support_matrixOfSupports]

/-- Build a zero-root tree witness directly from explicit disjoint laminar loss sets `losses`. -/
lemma hasZeroRoot_of_explicit_losses {n m : ℕ}
    (cols losses : Fin m → Finset (Fin n))
    (hdisj : ∀ i : Fin m, Disjoint (losses i) (cols i))
    (hlam : Laminar (Finset.univ.image (fun i => cols i ∪ losses i) ∪ Finset.univ.image losses)) :
    HasZeroRootPersistentTree n m (matrixOfSupports cols) := by
  classical
  rw [lemma2_zero_root]
  have himg : Finset.univ.image (support (matrixOfSupports cols)) = Finset.univ.image cols := by
    ext S; simp [support_matrixOfSupports]
  rw [himg]
  let B : Finset (Fin n) → Finset (Fin n) := fun S =>
    if h : ∃ i : Fin m, cols i = S then losses (Classical.choose h) else ∅
  refine ⟨B, ?_, ?_⟩
  · intro S hS
    have hex : ∃ i : Fin m, cols i = S := by
      rcases Finset.mem_image.mp hS with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    have hB : B S = losses (Classical.choose hex) := by simp [B, hex]
    have hsp : cols (Classical.choose hex) = S := Classical.choose_spec hex
    generalize Classical.choose hex = i at hB hsp
    rw [hB, ← hsp]
    exact hdisj i
  · apply hlam.mono
    intro X hX
    simp only [Finset.empty_union] at hX
    rcases Finset.mem_union.mp hX with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
      have hex : ∃ i : Fin m, cols i = S := by
        rcases Finset.mem_image.mp hS with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      have hB : B S = losses (Classical.choose hex) := by simp [B, hex]
      have hsp : cols (Classical.choose hex) = S := Classical.choose_spec hex
      generalize Classical.choose hex = i at hB hsp
      rw [hB, ← hsp]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨S, hS, rfl⟩
      have hex : ∃ i : Fin m, cols i = S := by
        rcases Finset.mem_image.mp hS with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      have hB : B S = losses (Classical.choose hex) := by simp [B, hex]
      generalize Classical.choose hex = i at hB
      rw [hB]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-! ### 1. Section 4: Five-Row Second-Sweep Necessity (`12, 13, 124, 145`) -/

def fiveRowSupports : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 1, 3}
  | 3 => {0, 3, 4}

def fiveRowLosses : Fin 4 → Finset (Fin 5)
  | 0 => {3, 4}
  | 1 => {1, 3, 4}
  | 2 => {4}
  | 3 => {1}

/-- Section 4: The five-row matrix `12, 13, 124, 145` is feasible (witnessed by losses
`45, 245, 5, 2`), and trying full gain `124` (loss `35`) passes the first sweep of
`forcedSets` (yielding 5 compatible clades) yet fails `close` on the second sweep. -/
theorem five_row_two_sweep_necessity :
    let F := Finset.univ.image fiveRowSupports
    let D0 : Finset (Fin 5) := {2, 4}
    let H1 := ({D0} : Finset (Finset (Fin 5))) ∪ forcedSets F {D0}
    HasZeroRootPersistentTree 5 4 (matrixOfSupports fiveRowSupports) ∧
    Laminar H1 ∧ H1.card = 5 ∧ close F {D0} = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasZeroRoot_of_explicit_losses fiveRowSupports fiveRowLosses
      (by decide) (by decide)
  · decide
  · decide
  · decide

/-! ### 2. Section 5: Counterexamples to Proposition 74 (Dual Safe Sources) -/

def tiny4x3Supports : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {1, 3}
  | 2 => {2, 3}

def tiny4x3LossesX : Fin 3 → Finset (Fin 4)
  | 0 => {3}
  | 1 => {2}
  | 2 => ∅

def tiny4x3LossesY : Fin 3 → Finset (Fin 4)
  | 0 => {3}
  | 1 => ∅
  | 2 => {1}

/-- Section 5.2: The dimension-minimal `4 × 3` matrix (`123, 24, 34`) is feasible and,
after realizing `A = 123` (producing red `{4}`), BOTH remaining supports `X = 24` and
`Y = 34` extend to valid completions (with losses `{3}` and `{2}` respectively). -/
theorem prop74_4x3_counterexample :
    HasZeroRootPersistentTree 4 3 (matrixOfSupports tiny4x3Supports) ∧
    Phi ({({1, 3} : Finset (Fin 4)), {2, 3}}) {({3} : Finset (Fin 4))} ∧
    Phi ({({2, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {2}} ∧
    Phi ({({1, 3} : Finset (Fin 4))}) {({3} : Finset (Fin 4)), {1}} := by
  refine ⟨hasZeroRoot_of_explicit_losses tiny4x3Supports tiny4x3LossesX (by decide) (by decide),
    ?_, ?_, ?_⟩
  · refine ⟨fun S => if S = {1, 3} then {2} else ∅, by decide, by decide⟩
  · refine ⟨fun _ => ∅, by decide, by decide⟩
  · refine ⟨fun _ => ∅, by decide, by decide⟩

def sixRowSupports : Fin 4 → Finset (Fin 6)
  | 0 => {0, 1, 3, 4, 5}
  | 1 => {0, 1, 2}
  | 2 => {1, 2, 3}
  | 3 => {2, 3, 4}

def sixRowLosses1 : Fin 4 → Finset (Fin 6)
  | 0 => {2}
  | 1 => {3, 4}
  | 2 => {4}
  | 3 => ∅

def sixRowLosses2 : Fin 4 → Finset (Fin 6)
  | 0 => {2}
  | 1 => ∅
  | 2 => {0}
  | 3 => {0, 1}

/-- Section 5.3: The 6-row nondegenerate example `(12456, 123, 234, 345)` admits both
competing continuations `(3, 45, 5, ∅)` and `(3, ∅, 1, 12)`. -/
theorem prop74_6x4_two_continuations :
    HasZeroRootPersistentTree 6 4 (matrixOfSupports sixRowSupports) ∧
    (∀ i, Disjoint (sixRowLosses1 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses1 i) ∪
      Finset.univ.image sixRowLosses1) ∧
    (∀ i, Disjoint (sixRowLosses2 i) (sixRowSupports i)) ∧
    Laminar (Finset.univ.image (fun i => sixRowSupports i ∪ sixRowLosses2 i) ∪
      Finset.univ.image sixRowLosses2) := by
  refine ⟨hasZeroRoot_of_explicit_losses sixRowSupports sixRowLosses1 (by decide) (by decide),
    by decide, by decide, by decide, by decide⟩

/-! ### 3. Section 6: Degenerate Shortcut Failure Counterexamples -/

def shortcut5x5Supports : Fin 5 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 3}
  | 2 => {2, 3}
  | 3 => {3, 4}
  | 4 => {0, 1, 2, 3}

def shortcut5x5Losses : Fin 5 → Finset (Fin 5)
  | 0 => {2, 3, 4}
  | 1 => {2, 4}
  | 2 => {4}
  | 3 => {2}
  | 4 => {4}

def shortcut6x6Supports : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1}
  | 1 => {0, 3}
  | 2 => {2, 3}
  | 3 => {3, 4, 5}
  | 4 => {0, 1, 2, 3, 5}
  | 5 => {0, 1, 2, 3, 4}

def shortcut6x6Losses : Fin 6 → Finset (Fin 6)
  | 0 => {2, 3, 4, 5}
  | 1 => {2, 4, 5}
  | 2 => {4, 5}
  | 3 => {2}
  | 4 => {4}
  | 5 => {5}

/-- The residual component `({12, 14, 34}, {123})` on 4 rows is infeasible: `123` crosses
both `14` and `34`, forcing crossing losses `23` and `12`. -/
theorem infeasible_path_with_red123 :
    ¬ Phi ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}}) {({0, 1, 2} : Finset (Fin 4))} := by
  intro hphi
  have hcl := ((theorem4_extension_close _ _).mp hphi).2
  have hnone : close ({({0, 1} : Finset (Fin 4)), {0, 3}, {2, 3}})
      {({0, 1, 2} : Finset (Fin 4))} = none := by decide
  rw [hnone] at hcl
  simp at hcl

/-- Section 6.2: Both the `5 × 5` two-maximal-character and `6 × 6` three-maximal-character
degenerate-skeleton instances are feasible. -/
theorem shortcut_5x5_and_6x6_feasible :
    HasZeroRootPersistentTree 5 5 (matrixOfSupports shortcut5x5Supports) ∧
    HasZeroRootPersistentTree 6 6 (matrixOfSupports shortcut6x6Supports) :=
  ⟨hasZeroRoot_of_explicit_losses shortcut5x5Supports shortcut5x5Losses (by decide) (by decide),
   hasZeroRoot_of_explicit_losses shortcut6x6Supports shortcut6x6Losses (by decide) (by decide)⟩

/-! ### 4. Section 7: Infeasible `H₀`, Exact Call Count `3·2^k - 2`, and Infinite Family `K_k` -/

def H0Supports : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 3}
  | 3 => {2, 3}

/-- Section 7.2: The 4-cycle `H₀ = {12, 13, 24, 34}` has no 1-Dollo persistent phylogeny. -/
theorem infeasible_H0 : ¬ HasZeroRootPersistentTree 4 4 (matrixOfSupports H0Supports) := by
  intro hT
  have hrec := (theorem1_correctness (fun _ : Fin 4 => false)
    (matrixOfSupports H0Supports)).1.mpr hT
  have hnone : recognize 4 4 (fun _ : Fin 4 => false) (matrixOfSupports H0Supports) = none := by
    decide
  rw [hnone] at hrec
  simp at hrec

/-- Exact active-list recursive call recurrence `C_0 = 1`, `C_k = 2 C_{k-1} + 2` (Section 7.2). -/
def activeCalls : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * activeCalls k + 2

/-- Closed form `C_k = 3 * 2^k - 2` for all `k : ℕ`. -/
theorem activeCalls_closed_form (k : ℕ) : activeCalls k = 3 * 2 ^ k - 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [activeCalls, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow' : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-! #### Infinite Realizable Family `K_k` on `N = 5 + 4k` Rows and `5 + 3k` Columns (All `k : ℕ`) -/

/-- Tail interval `I_j = {r : Fin N | j ≤ r.val}` (0-based version of `{j+1, ..., N}`). -/
def tailSet (N j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun r : Fin N => j ≤ r.val)

/-- Prefix interval `[t] = {r : Fin N | r.val < t}` (0-based version of `{1, ..., t}`). -/
def prefSet (N t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun r : Fin N => r.val < t)

/-- Exact support of column `c : Fin (5 + 3 * k)` of the Section 7.3 instance `K_k`
on `N = 5 + 4 * k` rows (0-based indexing: row `0` = row 1, ..., row `N-1` = row N):
- columns `0, 1, 2`: base `{0, 1}`, `{0, 3}`, `{2, 3}` (i.e. `12, 14, 34`),
- for each layer `j ∈ {0, ..., k - 1}` (appended to `t = 4 + 4j` rows), 3 columns `3 + 3j + r`:
  - `r = 0`: `[t + 2]` (`prefSet N (4 + 4j + 2)`),
  - `r = 1`: `{t + 1, t + 2}` (0-based indices `4 + 4j + 1`, `4 + 4j + 2`, i.e. 1-based `{t+2, t+3}`),
  - `r = 2`: `{t + 2, t + 3}` (0-based indices `4 + 4j + 2`, `4 + 4j + 3`, i.e. 1-based `{t+3, t+4}`),
- column `3 + 3k`: `X_* = tailSet N 3` (`[N] \ {1, 2, 3}`),
- column `4 + 3k`: `T = prefSet N (N - 1)` (`[N - 1]`). -/
def KkSupports (k : ℕ) (c : Fin (5 + 3 * k)) : Finset (Fin (5 + 4 * k)) :=
  let N := 5 + 4 * k
  if c.val = 0 then Finset.univ.filter (fun r : Fin N => r.val = 0 ∨ r.val = 1)
  else if c.val = 1 then Finset.univ.filter (fun r : Fin N => r.val = 0 ∨ r.val = 3)
  else if c.val = 2 then Finset.univ.filter (fun r : Fin N => r.val = 2 ∨ r.val = 3)
  else if c.val < 3 + 3 * k then
    let j := (c.val - 3) / 3
    let rem := (c.val - 3) % 3
    let t := 4 + 4 * j
    if rem = 0 then prefSet N (t + 2)
    else if rem = 1 then Finset.univ.filter (fun r : Fin N => r.val = t + 1 ∨ r.val = t + 2)
    else Finset.univ.filter (fun r : Fin N => r.val = t + 2 ∨ r.val = t + 3)
  else if c.val = 3 + 3 * k then tailSet N 3
  else prefSet N (N - 1)

/-- Uniform laminar loss assignment for `K_k` (exact table in Section 7.3, lines 1036–1053). -/
def KkLosses (k : ℕ) (c : Fin (5 + 3 * k)) : Finset (Fin (5 + 4 * k)) :=
  let N := 5 + 4 * k
  if c.val = 0 then tailSet N 2
  else if c.val = 1 then Finset.univ.filter (fun r : Fin N => r.val = 2 ∨ 4 ≤ r.val)
  else if c.val = 2 then tailSet N 4
  else if c.val < 3 + 3 * k then
    let j := (c.val - 3) / 3
    let rem := (c.val - 3) % 3
    let t := 4 + 4 * j
    if rem = 0 then tailSet N (t + 2)
    else if rem = 1 then tailSet N (t + 3)
    else tailSet N (t + 4)
  else if c.val = 3 + 3 * k then Finset.univ.filter (fun r : Fin N => r.val = 2)
  else tailSet N (N - 1)

/-- Every set in the uniform certificate of `K_k` belongs to one of four simple classes:
(a) `tailSet N p` with `4 ≤ p`, (b) `{2}` (singleton `3`), (c) `{2} ∪ tailSet N 4`,
(d) `tailSet N 2`, (e) `{0} ∪ tailSet N 2`, or (f) `Finset.univ`.
These form a laminar family for EVERY `k : ℕ`! -/
private def IsKkCertSet (k : ℕ) (X : Finset (Fin (5 + 4 * k))) : Prop :=
  let N := 5 + 4 * k
  (∃ p, 4 ≤ p ∧ X = tailSet N p) ∨
  X = Finset.univ.filter (fun r : Fin N => r.val = 2) ∨
  X = Finset.univ.filter (fun r : Fin N => r.val = 2 ∨ 4 ≤ r.val) ∨
  X = tailSet N 2 ∨
  X = Finset.univ.filter (fun r : Fin N => r.val = 0 ∨ 2 ≤ r.val) ∨
  X = Finset.univ

private lemma kkCertSet_not_crosses (k : ℕ) {X Y : Finset (Fin (5 + 4 * k))}
    (hX : IsKkCertSet k X) (hY : IsKkCertSet k Y) : ¬ Crosses X Y := by
  -- Helper: containment relations among all 6 classes
  have htail_sub : ∀ {a b}, b ≤ a → tailSet (5 + 4 * k) a ⊆ tailSet (5 + 4 * k) b := by
    intro a b hab r hr
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    omega
  have htail_in_c : ∀ {p}, 4 ≤ p →
      tailSet (5 + 4 * k) p ⊆ Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 2 ∨ 4 ≤ r.val) := by
    intro p hp r hr
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    right; omega
  have htail_disj_b : ∀ {p}, 4 ≤ p →
      Disjoint (tailSet (5 + 4 * k) p) (Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 2)) := by
    intro p hp
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  have hb_sub_c : Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 2) ⊆
      Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 2 ∨ 4 ≤ r.val) := by
    intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; left; exact hr
  have hc_sub_d : Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 2 ∨ 4 ≤ r.val) ⊆
      tailSet (5 + 4 * k) 2 := by
    intro r hr; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  have hd_sub_e : tailSet (5 + 4 * k) 2 ⊆
      Finset.univ.filter (fun r : Fin (5 + 4 * k) => r.val = 0 ∨ 2 ≤ r.val) := by
    intro r hr; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; right; exact hr
  -- Case split on X and Y
  rcases hX with ⟨p, hp, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
  rcases hY with ⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · by_cases hpq : p ≤ q
    · exact not_crosses_of_superset (htail_sub hpq)
    · exact not_crosses_of_subset (htail_sub (by omega))
  · exact not_crosses_of_disjoint (htail_disj_b hp)
  · exact not_crosses_of_subset (htail_in_c hp)
  · exact not_crosses_of_subset (Finset.Subset.trans (htail_in_c hp) hc_sub_d)
  · exact not_crosses_of_subset (Finset.Subset.trans (Finset.Subset.trans (htail_in_c hp) hc_sub_d) hd_sub_e)
  · exact not_crosses_univ_right _
  · exact not_crosses_of_disjoint (htail_disj_b hq).symm
  · exact not_crosses_self _
  · exact not_crosses_of_subset hb_sub_c
  · exact not_crosses_of_subset (Finset.Subset.trans hb_sub_c hc_sub_d)
  · exact not_crosses_of_subset (Finset.Subset.trans (Finset.Subset.trans hb_sub_c hc_sub_d) hd_sub_e)
  · exact not_crosses_univ_right _
  · exact not_crosses_of_superset (htail_in_c hq)
  · exact not_crosses_of_superset hb_sub_c
  · exact not_crosses_self _
  · exact not_crosses_of_subset hc_sub_d
  · exact not_crosses_of_subset (Finset.Subset.trans hc_sub_d hd_sub_e)
  · exact not_crosses_univ_right _
  · exact not_crosses_of_superset (Finset.Subset.trans (htail_in_c hq) hc_sub_d)
  · exact not_crosses_of_superset (Finset.Subset.trans hb_sub_c hc_sub_d)
  · exact not_crosses_of_superset hc_sub_d
  · exact not_crosses_self _
  · exact not_crosses_of_subset hd_sub_e
  · exact not_crosses_univ_right _
  · exact not_crosses_of_superset (Finset.Subset.trans (Finset.Subset.trans (htail_in_c hq) hc_sub_d) hd_sub_e)
  · exact not_crosses_of_superset (Finset.Subset.trans (Finset.Subset.trans hb_sub_c hc_sub_d) hd_sub_e)
  · exact not_crosses_of_superset (Finset.Subset.trans hc_sub_d hd_sub_e)
  · exact not_crosses_of_superset hd_sub_e
  · exact not_crosses_self _
  · exact not_crosses_univ_right _
  · exact not_crosses_univ_left _
  · exact not_crosses_univ_left _
  · exact not_crosses_univ_left _
  · exact not_crosses_univ_left _
  · exact not_crosses_univ_left _
  · exact not_crosses_univ_left _

/-- **Section 7.3 (Uniform Realizability of `K_k` for ALL `k : ℕ`)**:
For every `k : ℕ`, the `(5 + 4k) × (5 + 3k)` matrix `K_k` admits a zero-root 1-Dollo
persistent phylogeny. -/
theorem Kk_feasible_all_k (k : ℕ) :
    HasZeroRootPersistentTree (5 + 4 * k) (5 + 3 * k) (matrixOfSupports (KkSupports k)) := by
  apply hasZeroRoot_of_explicit_losses (KkSupports k) (KkLosses k)
  · -- Disjointness of KkLosses k c and KkSupports k c
    intro c
    rw [Finset.disjoint_left]
    intro r hrL hrS
    unfold KkLosses at hrL
    unfold KkSupports at hrS
    dsimp only at hrL hrS
    split_ifs at hrL hrS <;>
      simp only [tailSet, prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hrL hrS <;>
      omega
  · -- Show every gain and loss belongs to IsKkCertSet k
    have hloss_cert : ∀ c : Fin (5 + 3 * k), IsKkCertSet k (KkLosses k c) := by
      intro c
      unfold KkLosses
      dsimp only
      split_ifs with h0 h1 h2 hlt hr0 hr1 h3
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨4, by omega, rfl⟩
      · exact Or.inl ⟨4 + 4 * ((c.val - 3) / 3) + 2, by omega, rfl⟩
      · exact Or.inl ⟨4 + 4 * ((c.val - 3) / 3) + 3, by omega, rfl⟩
      · exact Or.inl ⟨4 + 4 * ((c.val - 3) / 3) + 4, by omega, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨5 + 4 * k - 1, by omega, rfl⟩
    have hgain_cert : ∀ c : Fin (5 + 3 * k), IsKkCertSet k (KkSupports k c ∪ KkLosses k c) := by
      intro c
      unfold KkSupports KkLosses
      dsimp only
      split_ifs with h0 h1 h2 hlt hr0 hr1 h3
      · right; right; right; right; right
        ext r; simp only [tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      · right; right; right; right; left
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · right; right; right; left
        ext r; simp only [tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · right; right; right; right; right
        ext r; simp only [prefSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      · left
        refine ⟨4 + 4 * ((c.val - 3) / 3) + 1, by omega, ?_⟩
        ext r; simp only [tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · left
        refine ⟨4 + 4 * ((c.val - 3) / 3) + 2, by omega, ?_⟩
        ext r; simp only [tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · right; right; right; left
        ext r; simp only [tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · right; right; right; right; right
        ext r; simp only [prefSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    intro X hX Y hY
    have hXc : IsKkCertSet k X := by
      rcases Finset.mem_union.mp hX with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩; exact hgain_cert c
      · rcases Finset.mem_image.mp h2 with ⟨c, _, rfl⟩; exact hloss_cert c
    have hYc : IsKkCertSet k Y := by
      rcases Finset.mem_union.mp hY with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩; exact hgain_cert c
      · rcases Finset.mem_image.mp h2 with ⟨c, _, rfl⟩; exact hloss_cert c
    exact kkCertSet_not_crosses k hXc hYc

/-- **Section 7.3 (Infeasibility of `J_k` with red `123` for ALL `k : ℕ`)**:
Imposing `D = {0, 1, 2}` (`123`) on any family containing the base supports `{0, 1}, {0, 3}, {2, 3}`
of `K_k` (or `J_k`) is infeasible for every `k : ℕ`! -/
theorem Jk_with_red123_infeasible_all_k (k : ℕ) :
    let F := (Finset.univ.filter (fun c : Fin (5 + 3 * k) => c.val < 3 + 3 * k)).image (KkSupports k)
    let D : Finset (Fin (5 + 4 * k)) := Finset.univ.filter (fun r => r.val < 3)
    ¬ Phi F {D} := by
  intro F D hphi
  rcases hphi with ⟨B, hdisj, hlam⟩
  -- Pull out columns 1 ({0, 3}) and 2 ({2, 3}), both in F and both crossing D = {0, 1, 2}
  let c1 : Fin (5 + 3 * k) := ⟨1, by omega⟩
  let c2 : Fin (5 + 3 * k) := ⟨2, by omega⟩
  have hS1_F : KkSupports k c1 ∈ F :=
    Finset.mem_image.mpr ⟨c1, Finset.mem_filter.mpr ⟨Finset.mem_univ c1, by dsimp [c1]; omega⟩, rfl⟩
  have hS2_F : KkSupports k c2 ∈ F :=
    Finset.mem_image.mpr ⟨c2, Finset.mem_filter.mpr ⟨Finset.mem_univ c2, by dsimp [c2]; omega⟩, rfl⟩
  have hD_in : D ∈ ({D} : Finset _) := Finset.mem_singleton_self D
  let r0 : Fin (5 + 4 * k) := ⟨0, by omega⟩
  let r1 : Fin (5 + 4 * k) := ⟨1, by omega⟩
  let r2 : Fin (5 + 4 * k) := ⟨2, by omega⟩
  let r3 : Fin (5 + 4 * k) := ⟨3, by omega⟩
  have hcr1 : Crosses D (KkSupports k c1) := by
    refine ⟨⟨r0, ?_⟩, ⟨r1, ?_⟩, ⟨r3, ?_⟩⟩ <;>
      simp [D, KkSupports, c1, r0, r1, r3]
  have hcr2 : Crosses D (KkSupports k c2) := by
    refine ⟨⟨r2, ?_⟩, ⟨r0, ?_⟩, ⟨r3, ?_⟩⟩ <;>
      simp [D, KkSupports, c2, r0, r2, r3]
  have hB1 : B (KkSupports k c1) = D \ KkSupports k c1 :=
    (lemma3_completion ⟨hdisj, hlam⟩ hD_in hS1_F hcr1).2
  have hB2 : B (KkSupports k c2) = D \ KkSupports k c2 :=
    (lemma3_completion ⟨hdisj, hlam⟩ hD_in hS2_F hcr2).2
  have hB1_in : B (KkSupports k c1) ∈ {D} ∪ F.image (fun S => S ∪ B S) ∪ F.image B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hS1_F, rfl⟩)
  have hB2_in : B (KkSupports k c2) ∈ {D} ∪ F.image (fun S => S ∪ B S) ∪ F.image B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hS2_F, rfl⟩)
  have hnc := hlam _ hB1_in _ hB2_in
  apply hnc
  rw [hB1, hB2]
  refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩, ⟨r0, ?_⟩⟩ <;>
    simp [D, KkSupports, c1, c2, r0, r1, r2]

/-! ### 5. Section 8: Existential 2-CNF Majority Obstruction and Four-Arm Helly Failure -/

/-- Boolean majority of three bits. -/
def maj3Bit (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

/-- Coordinatewise majority of three Boolean vectors. -/
def maj3 {p : ℕ} (x y z : Fin p → Bool) : Fin p → Bool :=
  fun i => maj3Bit (x i) (y i) (z i)

/-- A Boolean literal `(var, pos)` over `Fin v`: evaluates to `x var` if `pos = true`,
and `!x var` if `pos = false`. -/
structure Lit (v : ℕ) where
  var : Fin v
  pos : Bool
  deriving DecidableEq

def Lit.eval {v : ℕ} (l : Lit v) (x : Fin v → Bool) : Bool :=
  if l.pos then x l.var else !(x l.var)

/-- A 2-CNF clause `(l₁ ∨ l₂)` (covering unit clauses via `l₁ = l₂`). -/
structure Clause2 (v : ℕ) where
  l₁ : Lit v
  l₂ : Lit v
  deriving DecidableEq

def Clause2.eval {v : ℕ} (cl : Clause2 v) (x : Fin v → Bool) : Bool :=
  cl.l₁.eval x || cl.l₂.eval x

/-- Existential 2-CNF relation on `p` visible variables with `q` existential auxiliary variables
and clause list `φ`. -/
def Exists2CNFRel (p q : ℕ) (φ : List (Clause2 (p + q))) (x : Fin p → Bool) : Prop :=
  ∃ y : Fin q → Bool, ∀ cl ∈ φ, cl.eval (Fin.append x y) = true

lemma lit_eval_maj3 {v : ℕ} (l : Lit v) (x y z : Fin v → Bool) :
    l.eval (maj3 x y z) = maj3Bit (l.eval x) (l.eval y) (l.eval z) := by
  unfold Lit.eval maj3 maj3Bit
  cases l.pos <;> cases x l.var <;> cases y l.var <;> cases z l.var <;> rfl

lemma clause2_eval_maj3 {v : ℕ} (cl : Clause2 v) (x y z : Fin v → Bool)
    (hx : cl.eval x = true) (hy : cl.eval y = true) (hz : cl.eval z = true) :
    cl.eval (maj3 x y z) = true := by
  unfold Clause2.eval at hx hy hz ⊢
  rw [lit_eval_maj3, lit_eval_maj3]
  cases h1x : cl.l₁.eval x <;> cases h1y : cl.l₁.eval y <;> cases h1z : cl.l₁.eval z <;>
  cases h2x : cl.l₂.eval x <;> cases h2y : cl.l₂.eval y <;> cases h2z : cl.l₂.eval z <;>
  simp_all [maj3Bit]

/-- **Section 8 (Majority Obstruction Theorem)**: Every relation defined by a 2-CNF formula
with arbitrarily many existential auxiliary variables is closed under coordinatewise majority. -/
theorem exists_2cnf_closed_under_majority {p q : ℕ} (φ : List (Clause2 (p + q)))
    {x₁ x₂ x₃ : Fin p → Bool}
    (h1 : Exists2CNFRel p q φ x₁) (h2 : Exists2CNFRel p q φ x₂) (h3 : Exists2CNFRel p q φ x₃) :
    Exists2CNFRel p q φ (maj3 x₁ x₂ x₃) := by
  rcases h1 with ⟨y₁, hy₁⟩
  rcases h2 with ⟨y₂, hy₂⟩
  rcases h3 with ⟨y₃, hy₃⟩
  refine ⟨maj3 y₁ y₂ y₃, ?_⟩
  have happ : Fin.append (maj3 x₁ x₂ x₃) (maj3 y₁ y₂ y₃) =
      maj3 (Fin.append x₁ y₁) (Fin.append x₂ y₂) (Fin.append x₃ y₃) := by
    ext i
    simp only [maj3, Fin.append]
    refine Fin.addCases ?_ ?_ i
    · intro a; simp [Fin.addCases_left, maj3]
    · intro b; simp [Fin.addCases_right, maj3]
  intro cl hcl
  rw [happ]
  exact clause2_eval_maj3 cl _ _ _ (hy₁ cl hcl) (hy₂ cl hcl) (hy₃ cl hcl)

/-- Three-arm supports `12, 13, 14` on 4 rows (Section 8). -/
def threeArmsSupports : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}

/-- Projected loss-bit relation `([3 ∈ B₁], [4 ∈ B₂], [2 ∈ B₃])` (0-based: `2 ∈ B₀, 3 ∈ B₁, 1 ∈ B₂`)
over all laminar completions of the three arms `12, 13, 14`. -/
def ThreeArmsLossProj (v : Fin 3 → Bool) : Prop :=
  ∃ B : Finset (Fin 4) → Finset (Fin 4),
    IsCompletion (Finset.univ.image threeArmsSupports) ∅ B ∧
    v 0 = decide ((2 : Fin 4) ∈ B {0, 1}) ∧
    v 1 = decide ((3 : Fin 4) ∈ B {0, 2}) ∧
    v 2 = decide ((1 : Fin 4) ∈ B {0, 3})

/-- **Section 8 (Three-Arm Exact Projection & Non-2-CNF Theorem)**:
The exact three-arm loss-bit projection contains `110`, `011`, and `101`, does NOT contain
their coordinatewise majority `111`, and therefore has NO existential 2-CNF representation
with ANY number of auxiliary variables `q`. -/
theorem three_arms_not_exists_2cnf :
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) ∧
    ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) ∧
    ¬ ThreeArmsLossProj (fun _ => true) ∧
    ∀ (q : ℕ) (φ : List (Clause2 (3 + q))),
      ¬ (∀ v : Fin 3 → Bool, Exists2CNFRel 3 q φ v ↔ ThreeArmsLossProj v) := by
  have h110 : ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => true | 2 => false) := by
    refine ⟨fun S => if S = {0, 1} then {2, 3} else if S = {0, 2} then {3} else {2},
      ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have h011 : ThreeArmsLossProj (fun i => match i with | 0 => false | 1 => true | 2 => true) := by
    refine ⟨fun S => if S = {0, 1} then {3} else if S = {0, 2} then {1, 3} else {1},
      ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have h101 : ThreeArmsLossProj (fun i => match i with | 0 => true | 1 => false | 2 => true) := by
    refine ⟨fun S => if S = {0, 1} then {2} else if S = {0, 2} then {1} else {1, 2},
      ⟨by decide, by decide⟩, by decide, by decide, by decide⟩
  have hno111 : ¬ ThreeArmsLossProj (fun _ => true) := by
    rintro ⟨B, ⟨hdisj, hlam⟩, h0, h1, h2⟩
    have h2B0 : (2 : Fin 4) ∈ B {0, 1} := of_decide_eq_true h0.symm
    have h3B1 : (3 : Fin 4) ∈ B {0, 2} := of_decide_eq_true h1.symm
    have h1B2 : (1 : Fin 4) ∈ B {0, 3} := of_decide_eq_true h2.symm
    -- Obtain the full-component gain (must be univ) among {0,1}, {0,2}, {0,3}
    -- Directly: B S ⊆ univ \ S, so each B S has at most 4 possible subsets; check contradiction!
    have hF0 : ({0, 1} : Finset (Fin 4)) ∈ Finset.univ.image threeArmsSupports :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    have hF1 : ({0, 2} : Finset (Fin 4)) ∈ Finset.univ.image threeArmsSupports :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    have hF2 : ({0, 3} : Finset (Fin 4)) ∈ Finset.univ.image threeArmsSupports :=
      Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩
    have hd0 := hdisj _ hF0
    have hd1 := hdisj _ hF1
    have hd2 := hdisj _ hF2
    -- Any subset S of Fin 4 disjoint from {a, b} containing c must be {c} or {c, d}
    have fin4_cases : ∀ (S : Finset (Fin 4)) (a b c d : Fin 4),
        Disjoint S {a, b} → c ∈ S → ({a, b, c, d} : Finset (Fin 4)) = Finset.univ →
        S = {c} ∨ S = {c, d} := by
      intro S a b c d hdj hc hall
      have hsub : S ⊆ {c, d} := by
        intro x hx
        have hx_u : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hall]; exact Finset.mem_univ x
        have hnx := Finset.disjoint_left.mp hdj hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u hnx ⊢
        tauto
      by_cases hd : d ∈ S
      · right
        apply Finset.Subset.antisymm hsub
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · left
        ext x
        constructor
        · intro hx
          have := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hd
        · intro hx
          rw [Finset.mem_singleton.mp hx]; exact hc
    have hB0_cases : B {0, 1} = {2} ∨ B {0, 1} = {2, 3} :=
      fin4_cases (B {0, 1}) 0 1 2 3 hd0 h2B0 (by decide)
    have hB1_cases : B {0, 2} = {3} ∨ B {0, 2} = {1, 3} := by
      rcases fin4_cases (B {0, 2}) 0 2 3 1 hd1 h3B1 (by decide) with h | h
      · exact Or.inl h
      · right; rw [h]; decide
    have hB2_cases : B {0, 3} = {1} ∨ B {0, 3} = {1, 2} :=
      fin4_cases (B {0, 3}) 0 3 1 2 hd2 h1B2 (by decide)
    have hlam6 : Laminar
        {({0, 1} : Finset (Fin 4)) ∪ B {0, 1}, {0, 2} ∪ B {0, 2}, {0, 3} ∪ B {0, 3},
         B {0, 1}, B {0, 2}, B {0, 3}} := by
      apply hlam.mono
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF0, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF1, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF2, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF0, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hF2, rfl⟩)
    rcases hB0_cases with hB0 | hB0 <;>
    rcases hB1_cases with hB1 | hB1 <;>
    rcases hB2_cases with hB2 | hB2 <;>
    · rw [hB0, hB1, hB2] at hlam6
      revert hlam6
      decide
  refine ⟨h110, h011, h101, hno111, ?_⟩
  intro q φ hiff
  have hm := exists_2cnf_closed_under_majority φ
    ((hiff _).mpr h110) ((hiff _).mpr h011) ((hiff _).mpr h101)
  have hmaj_eq : maj3 (fun i : Fin 3 => match i with | 0 => true | 1 => true | 2 => false)
      (fun i : Fin 3 => match i with | 0 => false | 1 => true | 2 => true)
      (fun i : Fin 3 => match i with | 0 => true | 1 => false | 2 => true) =
      (fun _ : Fin 3 => true) := by
    ext i; fin_cases i <;> decide
  rw [hmaj_eq] at hm
  exact hno111 ((hiff _).mp hm)

/-- Section 8 (Local Consistency / Failure of 3-Wise Helly Property):
On 5 rows, the four arms `{0,1}, {0,2}, {0,3}, {0,4}` are infeasible together,
whereas every 3-element subfamily is feasible. -/
def fourArmsSupports : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {0, 4}

theorem four_arms_helly_failure :
    ¬ HasZeroRootPersistentTree 5 4 (matrixOfSupports fourArmsSupports) ∧
    ∀ drop : Fin 4,
      Phi ((Finset.univ.erase drop).image fourArmsSupports) ∅ := by
  constructor
  · intro hT
    have hrec := (theorem1_correctness (fun _ : Fin 4 => false)
      (matrixOfSupports fourArmsSupports)).1.mpr hT
    have hnone : recognize 5 4 (fun _ : Fin 4 => false) (matrixOfSupports fourArmsSupports) = none := by
      decide
    rw [hnone] at hrec
    simp at hrec
  · intro drop
    fin_cases drop
    · refine ⟨fun S => if S = {0, 2} then {3, 4} else if S = {0, 3} then {4} else {3},
        by decide, by decide⟩
    · refine ⟨fun S => if S = {0, 1} then {3, 4} else if S = {0, 3} then {4} else {3},
        by decide, by decide⟩
    · refine ⟨fun S => if S = {0, 1} then {2, 4} else if S = {0, 2} then {4} else {2},
        by decide, by decide⟩
    · refine ⟨fun S => if S = {0, 1} then {2, 3} else if S = {0, 2} then {3} else {2},
        by decide, by decide⟩

end PersistentPhylogeny.Counterexamples
