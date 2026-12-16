# Quadruple-Kernel Verification Report: `PersistentPhylogeny`

- **Status**: **4/4 QUADRUPLE-KERNEL PASS** (`status: replay_pass`, `kernel_replay: passed`)
- **Manuscript**: *General 1-Dollo Persistent Phylogeny with Hereditary Loss Constraints* (`_refs/main.tex`)
- **Toolchain**: `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
- **Mathlib revision**: `56a005855ea17e0b0958f73ec801ae140b0a1679`

## Source Inventory & Integrity

| Metric | Value |
| --- | ---: |
| Lean source files (including root `PersistentPhylogeny.lean`) | 102 |
| Total Lean source lines | 30,966 |
| Registered headline propositions (`SpecGate` + `Audit` `rfl` gates) | 204 |
| Definition-pinned algorithm & encoding modules | 64 |
| Export targets (including `Audit.verified_bundle`) | 822 |
| Preserved pinned core files & toolchain/manifest pins | 10 / 10 |
| Forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `set_option linter.*`, etc.) | 0 |

## Atomic 4/4 Quadruple-Kernel Replay Results

All four kernel checks (Lean 4.35.0, `leanchecker`, `leanchecker-paranoid`, and independent Rust `nanoda_bin`) verified the exact same NDJSON proof export generated from `PersistentPhylogeny.Audit` in a single atomic run (`check_lean.py --require-complete --threads 8`, elapsed `147.1s`):

1. **Kernel 1 — Lean 4.35.0 Warning-Strict Build & Axiom Audit**:
   - Command: `lake --wfail build PersistentPhylogeny PersistentPhylogeny.Audit`
   - Result: **PASS** (`1119/1119` jobs, `0` errors, `0` warnings).
   - `#print axioms` on all `822/822` export targets: **PASS** (`800` targets depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`; `22` targets depend on no axioms). Full transcript saved in `audit_4k_pass/axioms_report.txt`.
2. **NDJSON Export (`leanexport PersistentPhylogeny.Audit -- <822 targets>`)**:
   - Export size: `99,143,073` bytes (`1,921,592` lines, `12,235` exported top-level declarations: `7,931` theorems, `3,911` definitions, `384` inductives, `4` quotients, `3` standard axioms, `2` Lean core stdlib opaques `String.Internal.append` and `Lean.opaqueId`).
   - Permitted axioms in export: `Classical.choice`, `Quot.sound`, `propext` ONLY.
   - Uncompressed NDJSON SHA-256: `9b1727c31d7c2a22d5cdbab74e396fa4babdd79a6d4720b02100f6abc0ab255a`
   - Gzipped archive: `audit_4k_pass/persistent_phylogeny_25pp_export.ndjson.gz` (`15 MiB`, SHA-256 `f327aeb8cdfe929d8e76be316cbc0fb5a20a2fb54b27a3c0a1b5ab4ee62bf544`).
3. **Kernel 2 — `leanchecker --from-export`**:
   - Result: **PASS** (`Lean default kernel accepts the solution`).
4. **Kernel 3 — `leanchecker-paranoid --from-export`**:
   - Result: **PASS** (`Lean default kernel accepts the solution`).
5. **Kernel 4 — Stock Rust `nanoda_bin`**:
   - Result: **PASS** (`Checked 13112 declarations with no errors`; permitted axioms strictly `propext`, `Quot.sound`, `Classical.choice`). Full transcript saved in `audit_4k_pass/nanoda_report.txt`.

## Verification Artifacts

- `audit_4k_pass/lean_audit_report.json` — machine-readable atomic replay report
- `audit_4k_pass/audit_summary.txt` — human-readable replay summary
- `audit_4k_pass/axioms_report.txt` — full `#print axioms` transcript across all 822 export targets
- `audit_4k_pass/nanoda_report.txt` — full stock Rust `nanoda_bin` transcript
- `audit_4k_pass/persistent_phylogeny_25pp_export.ndjson.gz` — deterministic gzipped NDJSON proof export

## Scope & Transparency Notes

- All 204 registered statements, including whole-run Theorem 1 (`WholeRun.whole_dense`, `Online.online_race`, `EmitRun.emission`), all-depth full-mask branching (`Expanded.expanded_active`, `Expanded.expanded_ordinary`, `Expanded.full_inputs`), Theorem 8 shared budgets (`EncodedTime.deterministic_small`, `Karp.graph_karp`, `Joint.adversary`), and Theorem 9 supplied-order execution, cell-probe lower bound, and order existence upon unrestricted success (`WholeRun.whole_interval`, `OrderRun.checked_order`, `OrderRun.one_call_run`, `Probes.cell_lower`), are formally proved and verified across all four checks.
- Four transparent scope/refinement boundaries remain documented in `check_lean.py` (`OPEN_WORK`) and `COVERAGE.md`: block-cost accounting vs word-array bit representation, big-step expanded-mask semantics vs `Nat`-bitmask `Search.flat` at arbitrary depth, `Finset`-level `childSize` lookup inside `LiveRecords.complement_lookup`, and analytic linear-time tree-traversal extraction of the two-interval order in Theorem 9 (Lean proves existence of a valid order after unrestricted success). The compressed export archive (`persistent_phylogeny_25pp_export.ndjson.gz`) is attached to the GitHub `v3.0.0` release.
- Lean 4.35.0 reserved-keyword/disambiguation adjustments from the pre-compilation draft were strictly syntactic with zero semantic changes: `UnitBudget.variables` -> `UnitBudget.pairGrid`, `Hierarchy.seal` -> `Hierarchy.closeCut`, qualified `IntervalCrossing.clade`, qualified `Karp.quadratic`, and root-qualified `@PersistentPhylogeny.lemma5_*` inside `Audit.lean`.
