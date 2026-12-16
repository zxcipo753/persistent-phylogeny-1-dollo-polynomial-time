"""Regression tests for the Python audit, requiring no toolchain or network."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import check_lean as audit


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        for name in ("PersistentPhylogeny.lean", "lean-toolchain", "lake-manifest.json", "check_lean.py"):
            shutil.copyfile(ROOT / name, self.path / name)
        shutil.copytree(ROOT / "PersistentPhylogeny", self.path / "PersistentPhylogeny")

    def test_cli_without_path(self):
        result = subprocess.run(
            [sys.executable, "-B", "check_lean.py", "--static-only", "--require-complete",
             "--threads", "2", "--report", "summary.txt", "--json-out", "result.json",
             "--nanoda-out", "rust.txt", "--axioms-out", "axioms.txt", "--archive", "proof.gz"],
            cwd=self.path, env={**os.environ, "PATH": ""}, capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        report = json.loads((self.path / "result.json").read_text())
        self.assertEqual(report["status"], "static_pass")
        self.assertEqual(report["kernel_replay"], "not run")
        self.assertFalse(report["paper_complete"])
        self.assertEqual(len(report["outstanding"]), len(audit.OPEN_WORK))
        self.assertEqual(report["source"]["checked_models"], len(audit.MODEL_DEFINITIONS))
        self.assertEqual(report["source"]["forbidden_hits"], 0)
        self.assertEqual(report["source"]["checked_specs"], len(audit.HEADLINES))
        self.assertEqual(report["source"]["checked_targets"], len(audit.EXPORT_TARGETS))
        self.assertTrue((self.path / "summary.txt").is_file())
        for name in ("rust.txt", "axioms.txt", "proof.gz"):
            self.assertFalse((self.path / name).exists())

    def test_reject_edits(self):
        edits = [
            ("Retries", "end PersistentPhylogeny.Ordinary",
             "theorem unregistered : True := by trivial\nend PersistentPhylogeny.Ordinary"),
            ("Joint", "3^k ≤", "0^k ≤"),
            ("Joint", "end PersistentPhylogeny.Blocks", "end Wrong"),
            ("Audit", "theorem verified_bundle :", "theorem verified_bundle (h : False) :"),
            ("Audit", "   unit,\n", ""),
            ("Audit", "#print axioms PersistentPhylogeny.Audit.verified_bundle", ""),
            ("SpecGate", "theorem cell_lower_rfl", "theorem cell_lower_wrong"),
            ("SpecGate", "3^k ≤", "0^k ≤"),
            ("Audit", " := rfl", " := by rfl"),
            ("Matching", "theorem multiplicity", "theorem vanish"),
            ("Matching", "public import PersistentPhylogeny.Joint",
             "public import PersistentPhylogeny.Audit"),
            ("Matching", "public import PersistentPhylogeny.Joint",
             "public import PersistentPhylogeny.Missing"),
            ("Algorithm", "module", "module\n-- altered"),
            ("QueueLoop", "k+r.work", "0+r.work"),
            ("QueueLoop", "max b r.peak", "min b r.peak"),
            ("Uniform", "Direct.withList", "Direct.program"),
            ("Direct", "QueueScan.trial F S [d j]", "QueueScan.trial F S []"),
            ("WordGreedy", "let t := select (trial F S g b) (List.finRange m)", ""),
            ("WordSAT", "=> fetch t (x,y)", "=> (false,0)"),
            ("BitVerifier", "(S i x,1)", "(S i x,0)"),
            ("AddressLists", "rs.2+cs.2+a.2+b.2", "rs.2+cs.2"),
            ("FlatRetries", "candidates g active", "candidates g true"),
            ("EndpointPrefix", "20*t.visits", "0*t.visits"),
            ("ForestOwners", "let b := paint a.1 f t", "let b := paint none f t"),
            ("ForestSearch", "let q := query t A", "let q := query t []"),
            ("RankTable", "p (s.hi+1)", "p s.hi"),
            ("ChildRanks", "let fresh := !(u.seen i)", "let fresh := true"),
            ("ChildSearch", "Discovery.select d (a::xs) a", "Discovery.select d xs a"),
            ("IntervalCrossing", "probe p (s.hi+1) t.lo", "probe p s.hi t.lo"),
            ("Discovery", "a::r.labels", "r.labels"),
            ("DiscoveryPrefix", "EndpointBank.find d r.labels", "EndpointBank.find d A"),
            ("Hierarchy", "a.work+b.work+14", "a.work+14"),
            ("EncodedTime", "(decideEncoded b S g).2 ≤ 4096*(n+m+1)^6", "(decideEncoded b S g).2 ≤ 4096*(n+m+1)^7"),
            ("Audit", "   queue_trial,", ""),
            ("SpecGate", "endpoint_encoding_rfl", "endpoint_encoding_other"),
            ("BitVerifier", "rw [(h B).2]", r"rw [(h B).2]\n    change"),
            ("Decision", "module", "module\n#check ((Nat.succ 0)"),
        ]
        forbidden = (
            "sorry", "admit", "theorem t : True := by native_decide", "sorryAx", "unsafe def a := 8",
            "private axiom g : False", '@[extern "ext"]', "@[implemented_by other]",
            "set_option /- nested /- comment -/ -/ linter.unusedVariables false",
        )
        edits.extend(("Decision", "module", "module\n" + token + "\n") for token in forbidden)
        for module, old, new in edits:
            with self.subTest(module=module, change=new):
                file = self.path / "PersistentPhylogeny" / (module + ".lean")
                original = file.read_text(encoding="utf-8")
                self.assertIn(old, original)
                try:
                    file.write_text(original.replace(old, new, 1), encoding="utf-8")
                    with self.assertRaises(RuntimeError):
                        audit.scan_sources(self.path, True)
                finally:
                    file.write_text(original, encoding="utf-8")

    def test_unreachable(self):
        file = self.path / "PersistentPhylogeny" / "Orphan.lean"
        file.write_text("module\n\n@[expose] public section\n")
        with self.assertRaisesRegex(RuntimeError, "Unreachable"):
            audit.scan_sources(self.path, True)

    def test_pins(self):
        for name in ("lean-toolchain", "lake-manifest.json"):
            file = self.path / name
            original = file.read_bytes()
            try:
                file.write_bytes(original + b"\n")
                with self.assertRaisesRegex(RuntimeError, "Changed pin"):
                    audit.scan_sources(self.path, True)
            finally:
                file.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
