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
        'sources:\n  - title: "Test"\n    authors:\n      - "A"\n'
        '    id: "arxiv:2601.00001"\n    type: "article"\n    relationship: "formalizes"\n'
        '    license: "CC-BY-4.0"\n    license_url: "https://creativecommons.org/licenses/by/4.0/"\n'
        '    author_endorsement: "not-contacted"\n    year: 2026\n'
        '    url: "https://arxiv.org/abs/2601.00001v1"\n'
        '    source_category: "arxiv"\n    arxiv: "2601.00001"\n    arxiv_version: "v1"\n'
        'automation:\n  methods:\n    - method: "autonomous"\n'
        'status:\n  sorry_count: 0\n  sorry_in_definitions: 0\n'
        '  main_results:\n    - declaration: "Papers.arxiv_2601_00001.thm_main"\n'
        '      file: "Papers/arxiv_2601_00001/Main.lean"\n      sorry_count: 0\n'
        'review:\n  status: "agent-reviewed"\n',
        encoding="utf-8",
    )
    (pkg / "README.md").write_text(
        "# Formalization\n\n"
        "> This formalization is of `arXiv:2601.00001v1` — see [`formalization.yaml`](formalization.yaml).\n\n"
        "## Source & Attribution\n\n"
        "- **License:** CC-BY-4.0\n",
        encoding="utf-8",
    )
    (papers / "Main.lean").write_text(
        "/- CC BY 4.0 attribution -/\nmodule\npublic section\n"
        "namespace Papers.arxiv_2601_00001\n"
        "/-- `thm:main` -/\n"
        "theorem thm_main : True := trivial\n"
        "end Papers.arxiv_2601_00001\n",
        encoding="utf-8",
    )
    (papers / "NonVacuity.lean").write_text(
        "/- CC BY 4.0 attribution -/\nmodule\npublic section\n"
        "namespace Papers.arxiv_2601_00001\n"
        "example : True := thm_main\n"
        "end Papers.arxiv_2601_00001\n",
        encoding="utf-8",
    )
    return pkg


class TestReviewEmulator(unittest.TestCase):
    def test_clean_package_has_zero_findings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            findings = re_mod.emulate_review(pkg)
            self.assertEqual(findings, [])

    def test_detects_omitted_tex_result(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / ".source" / "main.tex").write_text(
                "\\documentclass{article}\n\\begin{document}\n"
                "\\begin{theorem}\\label{thm:main} Main. \\end{theorem}\n"
                "\\begin{proposition}\\label{prop:missing_side} Extra. \\end{proposition}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            pillars = {(f.pillar, f.severity) for f in findings}
            self.assertIn(("suitability-and-scope", "error"), pillars)
            self.assertTrue(any("prop:missing_side" in f.message for f in findings))

    def test_detects_forward_only_equivalence(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8")
                + "\ntheorem lemma_2_4_forward : True := trivial\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            self.assertTrue(any("lemma_2_4_forward" in f.message for f in findings))

    def test_detects_raw_axiom_and_missing_nonvacuity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / "Papers" / "arxiv_2601_00001" / "NonVacuity.lean").unlink()
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8") + "\naxiom badAx : False\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            msgs = "\n".join(f.message for f in findings)
            self.assertIn("NonVacuity.lean", msgs)
            self.assertIn("axiom", msgs)

    def test_detects_docs_and_quality_issues(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pkg = _write_clean_package(Path(tmp))
            (pkg / "README.md").write_text(
                "# Title\nUses propext and Classical.choice.\n", encoding="utf-8"
            )
            main_lean = pkg / "Papers" / "arxiv_2601_00001" / "Main.lean"
            main_lean.write_text(
                main_lean.read_text(encoding="utf-8")
                + "\ndef pairFirst (x : Nat × Nat) : Nat := x.1\n",
                encoding="utf-8",
            )
            findings = re_mod.emulate_review(pkg)
            pillars = {f.pillar for f in findings}
            self.assertIn("docs-and-attribution", pillars)
            self.assertIn("reuse-and-quality", pillars)


if __name__ == "__main__":
    unittest.main()
