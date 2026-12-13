# A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu** · Version 2.0.0 · December 13, 2026  
[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Supplementary Python verifier](verify_1dollo_polytime.py)

> **Quadruple-Kernel Lean 4 Formalization Verified:** `Lean 4.35.0 --wfail + leanchecker + leanchecker-paranoid + Rust nanoda_bin · 0 sorry · 7,965 declarations · 5 native rfl Spec-Gates`

## Lean 4 Formalization (100% End-to-End Quadruple-Kernel Verified)

All main theorems, polynomial complexity bounds, explicit counterexample families, exponential branching counts, and Boolean majority/Helly obstructions in the preprint are formally machine-checked end to end in **Lean 4 (`leanprover/lean4:v4.35.0`)** across **10 Lean files (6,238 lines)** with **`0 sorry`**, **`0 admit`**, **`0 custom axioms`**, **`0 native_decide`**, **`0 unsafe`**, and **`0` compiler warnings**. Every one of the 28 exported top-level declarations depends solely on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and passes independent quadruple-kernel replay:

| Checker | Scope | Result |
| --- | --- | --- |
| Source audit (`check_lean.py`) | 10 Lean files (6,238 lines) | PASS (0 forbidden constructs) |
| `lake --wfail build PersistentPhylogeny PersistentPhylogeny.MainTheorem` | Lean `v4.35.0` full library | PASS (0 warnings) |
| `#print axioms` | 28 exported top-level theorems & gates | PASS (`propext`, `Classical.choice`, `Quot.sound` only) |
| `leanexport` | 7,262 exported declarations (40,906,029 bytes) | PASS (`sha256=570128f10feaaf1e0df7d5ee6374a6f51d36967cf23c1628ebc40a062b5e4a4e`) |
| `leanchecker --from-export` | Complete exported proof environment | PASS (0 errors) |
| `leanchecker-paranoid --from-export` | Complete exported proof environment | PASS (0 errors) |
| Rust `nanoda_bin` (4 threads) | 7,965 checked declarations | PASS (0 errors, 2.1 s; full suite 37.9 s) |

### Key Verified Declarations and 5 Native `rfl` Specification Gates

| Declaration (`PersistentPhylogeny.MainTheorem.*`) | Role | Source | Axioms |
| --- | --- | --- | --- |
| `theorem1_main`, `theorem1_zero_root`, `theorem1_full_polytime` | Theorem 1: exact recognition, $\le 2m$ edges, $\le 32n^3m^3$ bit operations, $O(nm+n^2)$ working space | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `lemma2_main`, `lemma3_main`, `laminar_card_bound_main` | Lemma 2 (paired columns), Lemma 3 (forcing rule), $2n-1$ laminar bound | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `theorem4_main`, `theorem4_close_main` | Theorem 4: extension by laminar closure (declarative and computable `close`) | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `corollary6_main`, `lemma7_main` | Corollary 6 (red-black reduction), Lemma 7 (ordinary-list completeness) | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `two_sweep_necessity_main`, `prop74_4x3_main`, `prop74_6x4_main`, `shortcut_5x5_6x6_main`, `infeasible_path_red123_main`, `infeasible_H0_main`, `activeCalls_exact_main`, `Kk_feasible_all_k_main`, `Jk_red123_infeasible_all_k_main`, `exists_2cnf_majority_main`, `three_arms_not_2cnf_main`, `four_arms_helly_main` | Sections 5–9 explicit families, $C_k = 3\cdot 2^k - 2$, all-$k$ realizability/infeasibility, majority/2-CNF & Helly obstructions | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Quot.sound` (and `Classical.choice` where classical) |
| `spec_gate_rfl_theorem1`, `spec_gate_rfl_lemma2`, `spec_gate_rfl_lemma3`, `spec_gate_rfl_theorem4`, `spec_gate_rfl_corollary6` | 5 definitional `rfl` Spec-Gates against standalone [SpecGate.lean](lean/PersistentPhylogeny/SpecGate.lean) | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `nonvacuity_recognize_yes_and_no` | Concrete decidable non-vacuity check (zero-root YES, initially-active YES, `H₀` NO) | [MainTheorem.lean](lean/PersistentPhylogeny/MainTheorem.lean) | `propext`, `Classical.choice`, `Quot.sound` |

### One-Command Lean 4 Quadruple-Kernel Reproduction

With Lean `v4.35.0` (`elan`), `leanexport`, `leanchecker`, `leanchecker-paranoid`, and `nanoda_bin` installed:

```sh
cd lean && python3 check_lean.py --report nanoda_report.txt
```

See [lean/nanoda_report.txt](lean/nanoda_report.txt) for the full recorded verification transcript.

## Overview

Given a binary matrix, can its rows occur in a rooted tree where each character is gained at most once and lost at most once across the whole tree? The usual root is all zero. A specified subset of characters may also start active and can then only be lost. A row may label the root or an internal vertex, and several rows may share a vertex.

## Results

- **Theorem 1** gives a deterministic algorithm for arbitrary $n\times m$ matrices. For $n,m\geq 1$ it uses $O(n^3m^3)$ worst-case time and $O(nm+n^2)$ space including the compact output. It constructs a tree with at most $2m$ single-event edges on success, without backtracking.
- **Theorem 4 on laminar closure** characterizes when a realizable family is compatible with additional prescribed clades. If a support $S$ crosses a required clade $D$, the gain must be $D\cup S$ and the loss must be $D\setminus S$. Iterating this rule either produces a crossing or certifies extendibility. The algorithm tests all pending supports before committing to a component-wide gain. A bare prescription constrains the hierarchy and need not carry an event in the output tree.
- **Sections 6–8** examine Proposition 74, Algorithm 2 and Theorem 75 using the [HTML numbering of arXiv:1611.01017v2](https://arxiv.org/html/1611.01017v2). A four-row instance has two safe next sources. On six rows both choices leave connected, nonempty reducible components without universals. A separate star example has a safe species in the active skeleton even though filtering by ordinary sources leaves the active list empty.
- **The degenerate-skeleton shortcut** fails in both batch orders on five rows and in all six orders of three maximal characters on six rows. These examples count distinct projected profiles. Lemma 7 proves completeness of the ordinary list with full retries and no shortcut. Layered examples force exponentially many recursive visits on realizable inputs under an allowed trial order. The [published maximal-graph result](https://doi.org/10.1007/s11047-025-10039-4) concerns incomparable supports.
- **Section 9** gives three projections of completions that fail majority closure, ruling out direct 2-CNF representations of those relations even with existential auxiliary variables.

## Reproduce the finite checks

Use Python 3.9 or later. The verifier uses only the standard library. Run the shorter deterministic suite from the repository root.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_1dollo_polytime.py --fast
```

Run the full suite to reproduce the coverage tables in Section 10.

```sh
OMP_NUM_THREADS=1 python3 -W error -I -B verify_1dollo_polytime.py
```

Both modes print `PASS` on success and raise an exception on a failed check. Both check the two six-row examples, replay the exact five-column event order and both branches in Section 7, and verify each of the seven loss tuples in the Section 9 table.

The full suite compares the recognizer with tree enumeration, paired-column completion and two red-black reduction conventions. It replays the constructed trees, checks 33,124 and 57,344 prescribed-clade cases in two overlapping experiments, and compares source-list rules on 5,000 connected non-maximal samples with seed `161101017`. The reported samples used Python 3.9.7. The filtered active search runs through $k=8$ on both layered families and the ordinary search through $k=4$ on the realizable family. On the latter family the program checks a lower bound on total recursive calls. Section 8 proves the bound on visits to the failed base.

## Read a certificate

Column masks store row 1 in the least significant bit. For example, the three masks below encode the supports $\{1,2\}$, $\{1,3\}$ and $\{1,4\}$.

```python
from verify_1dollo_polytime import greedy, make_tree, valid_loss, valid_tree

columns = (0b0011, 0b0101, 0b1001)
losses = greedy(4, columns)
if losses is None:
    raise ValueError("No realization")
tree = make_tree(4, columns, losses)
print(valid_loss(4, columns, losses), valid_tree(4, columns, tree))
```

Each gain mask is the bitwise union of its support and loss masks. The compact tree uses a root state vector, one parent and signed event per non-root vertex, and one vertex index per row. The Python interface infers the root state from the column order. Vertex 0 is the root. Edge $j$ creates vertex $j$, and a positive or negative one-based character index denotes a gain or loss.

Pass the zero masks of initially active characters as `fixed=` to all four functions, leaving only initially inactive supports in `columns`. The active bits follow the inactive ones and start at one. Each nonempty active zero set supplies a loss edge. All masks must lie between zero and $2^n-1$, inclusive.

## Repository layout

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Manuscript, proofs, counterexamples, coverage tables, formalization summary and bibliography |
| [main.pdf](main.pdf) | Compiled preprint PDF |
| [lean/](lean/) | Complete Lean 4 formalization (10 `.lean` files, 6,238 lines), `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, [check_lean.py](lean/check_lean.py), and [nanoda_report.txt](lean/nanoda_report.txt) |
| [verify_1dollo_polytime.py](verify_1dollo_polytime.py) | Constructive recognizer, independent decision procedures and finite checks |
| [README.md](README.md) | Overview and reproduction instructions |
| [CITATION.cff](CITATION.cff) | Machine-readable citation and preferred manuscript citation |
| [.zenodo.json](.zenodo.json) | Preprint deposit metadata |

## Citation

Qian Peng and Peiwei Wu. [*A Polynomial-Time Algorithm for General 1-Dollo Persistent Phylogeny via Laminar Closure*](https://github.com/zxcipo753/persistent-phylogeny-1-dollo-polynomial-time). Preprint, December 13, 2026. Zenodo concept DOI: [10.5281/zenodo.25116759](https://doi.org/10.5281/zenodo.25116759).
