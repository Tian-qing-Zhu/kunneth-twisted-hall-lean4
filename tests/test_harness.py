"""Unit tests for the v2 formalization verification harness of KunnethTwistedHall."""

from __future__ import annotations

import json
import unittest
from pathlib import Path

from harness.audit import audit_static
from harness.dag import validate_dag
from harness.freeze import verify_freeze_lock

ROOT = Path(__file__).resolve().parents[1]


class TestKunnethTwistedHallHarness(unittest.TestCase):
    def test_dag_valid_and_complete(self) -> None:
        report = validate_dag(ROOT)
        self.assertTrue(report.ok, msg=f"DAG errors: {report.errors}")
        dag = json.loads((ROOT / "blueprint" / "dag.json").read_text(encoding="utf-8"))
        nodes = dag["nodes"]
        self.assertEqual(len(nodes), 49)
        proved = [
            n for n in nodes if n["kind"] in {"theorem", "proposition", "lemma", "corollary", "example"}
        ]
        self.assertEqual(len(proved), 37)
        self.assertTrue(all(n["status"] == "proved" for n in proved))
        defs = [n for n in nodes if n["kind"] == "definition"]
        self.assertEqual(len(defs), 6)
        exts = [n for n in nodes if n["kind"] == "external_hypothesis"]
        self.assertEqual(len(exts), 6)

    def test_freeze_lock_intact(self) -> None:
        res = verify_freeze_lock(ROOT)
        self.assertTrue(res.ok, msg=f"Freeze lock violations: {res.violations}")
        self.assertEqual(res.checked_files, 6)

    def test_static_hygiene_and_strict_pda(self) -> None:
        report = audit_static(ROOT, strict_pda=True)
        self.assertTrue(report.ok, msg=f"Static audit errors: {report.errors}")


if __name__ == "__main__":
    unittest.main()
