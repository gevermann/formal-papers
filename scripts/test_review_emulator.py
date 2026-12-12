#!/usr/bin/env python3
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Unit tests for `scripts/review_emulator.py`."""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import review_emulator as re_mod  # noqa: E402


def _write_clean_package(root: Path) -> Path:
    pkg = root / "arxiv" / "2601.00001"
    papers = pkg / "Papers" / "arxiv_2601_00001"
    papers.mkdir(parents=True)
    src = pkg / ".source"
    src.mkdir(parents=True)
    (src / ".arxiv_version").write_text("v1\n", encoding="utf-8")
    (src / "main.tex").write_text(
        "\\documentclass{article}\n"
        "\\begin{document}\n"
        "\\begin{theorem}\\label{thm:main} Main theorem. \\end{theorem}\n"
        "\\end{document}\n",
        encoding="utf-8",
    )
    (pkg / "formalization.yaml").write_text(
        'version: "v0.4"\n'
        'project:\n  name: "arxiv-2601-00001"\n  description: "Test"\n'
        '  authors:\n    - "Test"\n  license: "Apache-2.0"\n'
        'sources:\n  - title: "Sample Paper"\n    authors:\n      - "Alice Author"\n'
        '    id: "arxiv:2601.00001"\n    type: "article"\n    relationship: "formalizes"\n'
        '    license: "CC-BY-4.0"\n    license_url: "https://creativecommons.org/licenses/by/4.0/"\n'
        '    author_endorsement: "not-contacted"\n    year: 2026\n'
        '    url: "https://arxiv.org/abs/2601.00001v1"\n'
        '    source_category: "arxiv"\n    arxiv: "2601.00001"\n    arxiv_version: "v1"\n'
        'automation:\n  methods:\n    - method: "autonomous"\n'
        'status:\n  sorry_count: 0\n  sorry_in_definitions: 0\n'
        '  scope: "partial orders and lattice theory"\n'
        '  main_results:\n    - declaration: "Papers.arxiv_2601_00001.thm_main"\n'
        '      file: "Papers/arxiv_2601_00001/Main.lean"\n      sorry_count: 0\n'
        'review:\n  status: "agent-reviewed"\n',
        encoding="utf-8",
    )
    (pkg / "README.md").write_text(
        "# Formalization\n\n"
        "> This formalization is of `arXiv:2601.00001v1` — see [`formalization.yaml`](formalization.yaml).\n\n"
        "## Source & Attribution\n\n"
        "Adapted (AI-generated Lean 4 formalization) from Alice Author, *Sample Paper* "
        "(<https://arxiv.org/abs/2601.00001v1>), Copyright (c) 2026 Alice Author, licensed under CC BY 4.0 "
        "(https://creativecommons.org/licenses/by/4.0/), provided without warranties. "
        "Modifications: mathematical statements and proofs translated and formalized in Lean 4; "
        "no endorsement by the original author is implied.\n\n"
        "## Formalization Notes\n\n"
        "- Constructive source proof uses `Classical.choice` in `thm_main`.\n",
        encoding="utf-8",
    )
    (papers / "Main.lean").write_text(
        "/- CC BY 4.0 attribution -/\nmodule\npublic section\n"
        "namespace Papers.arxiv_2601_00001\n"
        "/-- `thm:main`: handles `(0.1 : ℝ)` and `foo_iff.1` cleanly. -/\n"
        "theorem thm_main : True := by simp\n"
        "end Papers.arxiv_2601_00001\n",
        encoding="utf-8",
    )
    (papers / "NonVacuity.lean").write_text(
        "/- CC BY 4.0 attribution -/\nmodule\npublic section\n"
        "namespace Papers.arxiv_2601_00001\n"
        "theorem witness_ok : True := thm_main\n"
        "end Papers.arxiv_2601_00001\n",
        encoding="utf-8",
    )
    return pkg


class TestReviewEmulator(unittest.TestCase):
    def test_clean_package_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            findings = re_mod.emulate_review(pkg)
            self.assertEqual(findings, [])

    def test_coverage_token_matching_and_missing_source(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / ".source" / "main.tex").write_text(
                "\\documentclass{article}\n\\begin{document}\n"
                "\\begin{theorem}\\label{thm:1} One. \\end{theorem}\n"
                "\\begin{proposition}\\label{prop:missing_side} Extra. \\end{proposition}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8") + "\n-- TODO: prop:missing_side\ntheorem thm10 : True := trivial\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            msgs = "\n".join(f.message for f in findings)
            self.assertIn("thm:1", msgs)
            self.assertIn("prop:missing_side", msgs)

            bad_src = re_mod.emulate_review(pkg, source_dir=pkg / "nonexistent")
            self.assertTrue(any("not found" in f.message for f in bad_src))

    def test_passthrough_and_forward_heuristics(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8")
                + "\ntheorem lemma_2_4_forward : True := trivial\n"
                + "theorem pass_through (h : True) : True := h\n"
                + "theorem ok_app (h : Nat) : Nat := Nat.succ h\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            msgs = "\n".join(f.message for f in findings)
            self.assertIn("lemma_2_4_forward", msgs)
            self.assertIn("pass_through", msgs)
            self.assertNotIn("ok_app", msgs)

    def test_char_literal_does_not_mask_sorry_and_empty_nonvacuity_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / "Papers" / "arxiv_2601_00001" / "NonVacuity.lean").write_text(
                "/- CC BY 4.0 attribution -/\nmodule\npublic section\n", encoding="utf-8"
            )
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8")
                + "\ndef q : Char := '\"'\npublic axiom badAx : False\ntheorem bad : False := by sorry\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            msgs = "\n".join(f.message for f in findings)
            self.assertIn("NonVacuity.lean", msgs)
            self.assertIn("sorry", msgs)
            self.assertIn("axiom", msgs)

    def test_malformed_yaml_and_missing_pkg_and_lake_timeout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / "formalization.yaml").write_text(
                'version: "v0.4"\nstatus: invalid\n', encoding="utf-8"
            )
            findings = re_mod.emulate_review(pkg)
            self.assertTrue(any(f.pillar == "docs-and-attribution" for f in findings))
            self.assertEqual(re_mod.main([str(Path(tmp) / "missing_dir")]), 1)

            with mock.patch.object(re_mod.subprocess, "run", side_effect=FileNotFoundError("lake")):
                gate_findings = re_mod.run_lake_gates(pkg, re_mod._find_lean_files(pkg))
                self.assertEqual(len(gate_findings), 1)
                self.assertIn("could not run", gate_findings[0].message)

    def test_detects_bot_patterns_import_all_expose_upper_and_bad_paths(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                "/- CC BY 4.0 attribution (foo.tex:12) -/\nmodule\nimport all Mathlib\n"
                "@[expose] public section\n"
                "namespace Papers.arxiv_2601_00001\n"
                "theorem bound_upper : True := by\n  change True\n  simp [True.intro]\n  ring\n"
                "end Papers.arxiv_2601_00001\n",
                encoding="utf-8",
            )
            (pkg / "README.md").write_text(
                (pkg / "README.md").read_text(encoding="utf-8")
                + "\nSee `Papers/arxiv_2601_00001/Missing.lean`.\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            msgs = "\n".join(f.message for f in findings)
            self.assertIn("import all", msgs)
            self.assertIn("@[expose] public section", msgs)
            self.assertIn("bound_upper", msgs)
            self.assertIn("Missing.lean", msgs)
            self.assertIn(".tex", msgs)


if __name__ == "__main__":
    unittest.main()
