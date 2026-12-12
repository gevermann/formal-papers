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

"""Local 4-pillar PR review emulator (`formal-papers-bot` preflight) for Formal Papers.

Checks a standalone work package (e.g. `formal-papers-2026/arxiv/2602.17651`) before
opening or updating a PR, emitting findings in the same `[pillar]` + `Fix:` format
used by `formal-papers-bot`:
  - `[suitability-and-scope]`
  - `[faithfulness]`
  - `[docs-and-attribution]`
  - `[reuse-and-quality]`

Usage:
  python3 scripts/review_emulator.py <package_dir> [--source DIR] [--full] [--json] [--strict]
"""

from __future__ import annotations

import argparse
import dataclasses
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Sequence

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import formalization_yaml as fy  # noqa: E402
import lean_source  # noqa: E402
import tex_outline  # noqa: E402


CORE_TEX_KINDS = frozenset({"Theorem", "Lemma", "Proposition", "Corollary", "Claim"})


@dataclasses.dataclass(frozen=True)
class Finding:
    """Single emulated review finding."""

    pillar: str
    severity: str  # "error" or "warning"
    path: str
    line: int
    message: str
    fix: str

    def format_bot(self) -> str:
        loc = f"{self.path}:{self.line}" if self.line > 0 else self.path
        return (
            f"[{self.severity.upper()}] {loc}\n"
            f"**[{self.pillar}]** {self.message}\n\n"
            f"**Fix:** {self.fix}\n"
        )

    def to_dict(self) -> dict[str, Any]:
        return dataclasses.asdict(self)


def _rel(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def _find_lean_files(pkg_dir: Path) -> list[Path]:
    """Find all `.lean` files in `pkg_dir` outside `.lake/`."""
    return sorted(
        p for p in pkg_dir.rglob("*.lean")
        if p.is_file() and ".lake" not in p.parts
    )


def _strip_lean(text: str) -> str:
    """Strip Lean comments and strings while preserving line breaks."""
    return lean_source.strip_comments_and_strings(text)


def _as_dict(val: Any) -> dict[str, Any]:
    return val if isinstance(val, dict) else {}


def _as_list(val: Any) -> list[Any]:
    return val if isinstance(val, list) else []


def _formalized_source(yaml_doc: dict[str, Any]) -> dict[str, Any]:
    sources = _as_list(yaml_doc.get("sources"))
    for src in sources:
        d = _as_dict(src)
        if d.get("relationship") == "formalizes":
            return d
    return _as_dict(sources[0]) if sources else {}


def _extract_decl_info(lean_files: list[Path]) -> tuple[set[str], set[str], str]:
    """Return all declaration names, theorem/lemma names, and docstrings (`/-- ... -/`)."""
    all_decls: set[str] = set()
    thm_decls: set[str] = set()
    docstrings: list[str] = []
    decl_re = re.compile(
        r"^\s*(?:(?:private|protected|public|noncomputable|unsafe)\s+|@\[[^\]]+\]\s+)*"
        r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([A-Za-z0-9_.']+)",
        re.M,
    )
    for p in lean_files:
        raw = p.read_text(encoding="utf-8", errors="replace")
        stripped = _strip_lean(raw)
        docstrings.extend(re.findall(r"/--[\s\S]*?-/", raw))
        for m in decl_re.finditer(stripped):
            kind, name = m.group(1), m.group(2)
            all_decls.add(name)
            if kind in {"theorem", "lemma"}:
                thm_decls.add(name)
    return all_decls, thm_decls, "\n".join(docstrings)


def _label_matches(label: str, docstrings: str, decl_names: set[str], main_decls: list[str]) -> bool:
    """Match a TeX label as a whole token in docstrings, declarations, or YAML `main_results`."""
    bare = label.split(":", 1)[-1]
    lbl_pat = re.compile(rf"(?<![\w:]){re.escape(label)}(?![\w:])", re.I)
    if lbl_pat.search(docstrings):
        return True
    if len(bare) >= 4:
        bare_norm = re.sub(r"[^a-z0-9]+", "", bare.lower())
        if re.search(rf"(?<![\w:]){re.escape(bare)}(?![\w:])", docstrings, re.I):
            return True
        for d in decl_names:
            d_norm = re.sub(r"[^a-z0-9]+", "", d.lower())
            if bare_norm == d_norm or f"_{bare.lower()}" in d.lower() or f"{bare.lower()}_" in d.lower():
                return True
        for yd in main_decls:
            leaf = yd.rsplit(".", 1)[-1]
            if bare_norm == re.sub(r"[^a-z0-9]+", "", leaf.lower()):
                return True
    return False


def check_suitability_and_scope(
    pkg_dir: Path,
    lean_files: list[Path],
    yaml_doc: dict[str, Any],
    source_dir: Path | None,
    explicit_source: bool,
) -> list[Finding]:
    findings: list[Finding] = []
    readme_path = pkg_dir / "README.md"
    readme_text = readme_path.read_text(encoding="utf-8", errors="replace") if readme_path.is_file() else ""
    yaml_path = pkg_dir / "formalization.yaml"

    all_decls, thm_decls, docstrings = _extract_decl_info(lean_files)
    status_dict = _as_dict(yaml_doc.get("status"))
    main_results = _as_list(status_dict.get("main_results"))
    main_decls = [str(_as_dict(item).get("declaration", "")) for item in main_results]

    # 1. Partial scope / explicit out-of-scope claims in README or formalization.yaml
    scope_val = str(status_dict.get("scope") or "").strip()
    if re.match(r"^partial(?:\s*[:\-]|\s+formalization\b)", scope_val, re.I):
        findings.append(
            Finding(
                pillar="suitability-and-scope",
                severity="warning",
                path=_rel(yaml_path, pkg_dir),
                line=1,
                message=(
                    "`status.scope` declares a partial formalization (`" + scope_val[:100] + "`). "
                    "`formal-papers-bot` rejects partial formalizations that omit formalizable compiled results."
                ),
                fix=(
                    "Formalize all formalizable compiled theorems/propositions/lemmas in `Papers/`, "
                    "parameterizing only unrefereed preprints or open conjectures as explicit `: Prop` hypotheses."
                ),
            )
        )

    for idx, line in enumerate(readme_text.splitlines(), 1):
        if re.search(r"\b(out of scope|left out of scope|omitted from)\b", line, re.I) and not re.search(
            r"\b(preprint|conjecture|unrefereed|open problem)\b", line, re.I
        ):
            findings.append(
                Finding(
                    pillar="suitability-and-scope",
                    severity="warning",
                    path=_rel(readme_path, pkg_dir),
                    line=idx,
                    message=f"`README.md` mentions omitted/out-of-scope content: `{line.strip()}`",
                    fix=(
                        "Verify whether the referenced result is a formalizable compiled statement in the "
                        "source paper; if so, formalize it under `Papers/` and update `README.md` and `formalization.yaml`."
                    ),
                )
            )

    # 2. Compiled .tex statements vs Lean / formalization.yaml coverage
    if source_dir is None or not source_dir.is_dir():
        msg = (
            f"Explicit `--source` directory not found: `{source_dir}`; source coverage check skipped."
            if explicit_source
            else "No `.source/` directory found; compiled `.tex` coverage check skipped."
        )
        findings.append(
            Finding(
                pillar="suitability-and-scope",
                severity="warning",
                path=".",
                line=0,
                message=msg,
                fix="Stage `.source/` via `prepare_source.py` or pass `--source <dir>`.",
            )
        )
    else:
        try:
            main_tex = tex_outline.detect_main_tex(source_dir)
            outline = tex_outline.outline_paper(source_dir, main_tex, paper_label=pkg_dir.name)
        except Exception as exc:
            findings.append(
                Finding(
                    pillar="suitability-and-scope",
                    severity="warning",
                    path=_rel(source_dir, pkg_dir),
                    line=0,
                    message=f"Could not outline `.tex` source (`{exc}`); source coverage check incomplete.",
                    fix="Verify the staged `.tex` entry point in `.source/`.",
                )
            )
            outline = {}

        missing_inputs = _as_list(outline.get("missing_inputs"))
        if missing_inputs:
            findings.append(
                Finding(
                    pillar="suitability-and-scope",
                    severity="warning",
                    path=_rel(source_dir, pkg_dir),
                    line=0,
                    message=f"Incomplete `.tex` outline; missing `\\input` files: {', '.join(map(str, missing_inputs[:5]))}.",
                    fix="Ensure all compiled `.tex` chapters are staged in `.source/` before running coverage checks.",
                )
            )

        unlabelled: list[str] = []
        for st in _as_list(outline.get("items")):
            if not isinstance(st, dict) or st.get("item_type") != "statement":
                continue
            kind = str(st.get("kind", ""))
            if kind not in CORE_TEX_KINDS:
                continue
            labels = [str(l).strip() for l in _as_list(st.get("labels")) if str(l).strip()]
            tex_file = str(st.get("file", ".source"))
            tex_line = int(st.get("start_line") or 0)
            if not labels:
                unlabelled.append(f"{kind}@{tex_file}:{tex_line}")
                continue
            if not any(_label_matches(lbl, docstrings, all_decls, main_decls) for lbl in labels):
                findings.append(
                    Finding(
                        pillar="suitability-and-scope",
                        severity="warning",
                        path=_rel(yaml_path if yaml_path.is_file() else pkg_dir, pkg_dir),
                        line=1,
                        message=(
                            f"Compiled {kind} `{labels[0]}` ({tex_file}:{tex_line}) was not matched in "
                            "`Papers/**/*.lean` docstrings/declarations or `formalization.yaml` `status.main_results`."
                        ),
                        fix=(
                            f"Ensure `{labels[0]}` is formalized under `Papers/`, cited in its Lean docstring, "
                            "and listed in `formalization.yaml` `status.main_results`."
                        ),
                    )
                )
        if unlabelled:
            sample = ", ".join(unlabelled[:4])
            suffix = ", ..." if len(unlabelled) > 4 else ""
            findings.append(
                Finding(
                    pillar="suitability-and-scope",
                    severity="warning",
                    path=_rel(source_dir, pkg_dir),
                    line=0,
                    message=f"{len(unlabelled)} unlabelled core TeX statement(s) ({sample}{suffix}) cannot be label-matched automatically.",
                    fix="Verify manually that each unlabelled statement is covered in `Papers/` and `README.md`.",
                )
            )

    # 3. Half-formalized equivalences (*_forward without *_converse) & one-sided bounds (*_upper without *_lower)
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for idx, line in enumerate(stripped.splitlines(), 1):
            m = re.match(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)_forward\b", line)
            if m:
                stem = m.group(1)
                if f"{stem}_converse" not in thm_decls and stem not in thm_decls:
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="warning",
                            path=_rel(p, pkg_dir),
                            line=idx,
                            message=(
                                f"`{stem}_forward` has no matching `{stem}_converse` or `{stem}` equivalence theorem."
                            ),
                            fix=(
                                f"If the source statement is an `iff`, prove `{stem}_converse` and expose `{stem}` (`↔`)."
                            ),
                        )
                    )
            m_up = re.match(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)_upper\b", line)
            if m_up:
                stem = m_up.group(1)
                if f"{stem}_lower" not in thm_decls and stem not in thm_decls:
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="warning",
                            path=_rel(p, pkg_dir),
                            line=idx,
                            message=(
                                f"`{stem}_upper` has no matching `{stem}_lower` or two-sided `{stem}` theorem."
                            ),
                            fix=(
                                f"If the source theorem is two-sided, formalize `{stem}_lower` and `{stem}`."
                            ),
                        )
                    )

    # 4. Pass-through / tautological conclusion-projection theorems
    passthrough_re = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)([\s\S]*?):=\s*(?:by\s+exact\s+|by\s*\n\s*exact\s+)?([A-Za-z0-9_']+)[ \t]*(?:\n|$)",
        re.M,
    )
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for m in passthrough_re.finditer(stripped):
            decl, sig, target = m.group(1), m.group(2), m.group(3)
            if target in {"by", "trivial", "rfl"} or target in all_decls:
                continue
            binders = set(re.findall(r"[\(\{]([A-Za-z0-9_']+(?:\s+[A-Za-z0-9_']+)*)\s*:", sig))
            binder_names = {tok for grp in binders for tok in grp.split()}
            if target in binder_names:
                line_no = stripped[: m.start()].count("\n") + 1
                findings.append(
                    Finding(
                        pillar="suitability-and-scope",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=line_no,
                        message=(
                            f"`{decl}` directly returns hypothesis parameter `{target}` "
                            "without substantive proof steps."
                        ),
                        fix=(
                            f"Ensure `{decl}` proves its conclusion from the paper's actual assumptions/constructions "
                            "rather than taking its own conclusion as a parameter."
                        ),
                    )
                )

    # 5. External-theorem / unproved-prerequisite hypothesis binders (e.g. `habc`, `hcon23*`)
    ext_hyp_re = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)([\s\S]*?):=\s*(?:by\b|$)",
        re.M,
    )
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for m in ext_hyp_re.finditer(stripped):
            decl, sig = m.group(1), m.group(2)
            for hm in re.finditer(
                r"\(([A-Za-z0-9_']+)\s*:\s*[^)]*(?:MasonStothers|Prop28|step_or_|→[^)]*\.det\s*≠\s*0)",
                sig,
            ):
                line_no = stripped[: m.start()].count("\n") + 1
                findings.append(
                    Finding(
                        pillar="suitability-and-scope",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=line_no,
                        message=(
                            f"`{decl}` takes an unproved external/published prerequisite parameter `{hm.group(1)}`; "
                            "`formal-papers-bot` rejects theorems that parameterize cited prerequisites instead of proving them."
                        ),
                        fix=(
                            f"Formalize the underlying prerequisite in `Papers/` (or as a valid `PaperLib` `megatheorem`) "
                            f"and remove `{hm.group(1)}` from `{decl}`."
                        ),
                    )
                )

    return findings


def check_faithfulness(
    pkg_dir: Path,
    lean_files: list[Path],
    yaml_doc: dict[str, Any],
    source_dir: Path | None,
) -> list[Finding]:
    findings: list[Finding] = []
    if not lean_files:
        findings.append(
            Finding(
                pillar="faithfulness",
                severity="error",
                path=".",
                line=0,
                message="No `.lean` files found in package.",
                fix="Add Lean 4 modules under `Papers/<mod_id>/`.",
            )
        )
        return findings

    # 1. NonVacuity.lean check
    nonvac_files = [p for p in lean_files if p.name == "NonVacuity.lean"]
    witness_re = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:example|theorem|lemma|instance|def)\b",
        re.M,
    )
    if not nonvac_files:
        findings.append(
            Finding(
                pillar="faithfulness",
                severity="warning",
                path="Papers",
                line=1,
                message="No `NonVacuity.lean` module found; verify unconditional joint-hypothesis witnesses exist.",
                fix="Add `NonVacuity.lean` instantiating headline structures/predicates unconditionally.",
            )
        )
    else:
        nv_raw = nonvac_files[0].read_text(encoding="utf-8", errors="replace")
        nv_stripped = _strip_lean(nv_raw)
        if not witness_re.search(nv_stripped):
            findings.append(
                Finding(
                    pillar="faithfulness",
                    severity="error",
                    path=_rel(nonvac_files[0], pkg_dir),
                    line=1,
                    message="`NonVacuity.lean` contains no `example`, `theorem`, `lemma`, `instance`, or `def` witness.",
                    fix="Populate `NonVacuity.lean` with concrete unconditional joint-hypothesis witnesses.",
                )
            )
        elif re.search(r"\b(?:Fin\s+1|Unit|PUnit|Measure\.dirac\s+0)\b", nv_stripped):
            findings.append(
                Finding(
                    pillar="faithfulness",
                    severity="warning",
                    path=_rel(nonvac_files[0], pkg_dir),
                    line=1,
                    message="`NonVacuity.lean` references `Fin 1`, `Unit`, `PUnit`, or `Measure.dirac 0`; verify witnesses are non-degenerate.",
                    fix="Ensure headline witnesses use non-trivial types (`n ≥ 2` / non-singleton spaces) rather than `Fin 1` or `Unit`.",
                )
            )

    # 2. Forbidden axioms, sorry, admit, native_decide, bv_decide, unsafe/extern/debug
    forbidden_patterns = (
        (re.compile(r"\baxiom\b"), "Raw `axiom` declaration is forbidden; parameterize external/unrefereed inputs as explicit `: Prop` hypotheses."),
        (re.compile(r"\b(?:sorry|admit|sorryAx)\b"), "`sorry`/`admit`/`sorryAx` is forbidden in committed Formal Papers modules."),
        (re.compile(r"\bnative_decide\b|\bdecide\s*\+\s*native\b|\bbv_decide\b"), "`native_decide`/`bv_decide` is forbidden; prove via standard Lean axioms."),
        (re.compile(r"\bLean\.(?:ofReduceBool|trustCompiler)\b|\bdebug\.skipKernelTC\b"), "Kernel-bypassing declarations/options are forbidden."),
    )
    for p in lean_files:
        masked = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for idx, line in enumerate(masked.splitlines(), 1):
            for pat, msg in forbidden_patterns:
                if pat.search(line):
                    findings.append(
                        Finding(
                            pillar="faithfulness",
                            severity="error",
                            path=_rel(p, pkg_dir),
                            line=idx,
                            message=msg,
                            fix="Replace with a complete proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).",
                        )
                    )

    # 3. Source arXiv version parity with .source/.arxiv_version
    if source_dir is not None and (source_dir / ".arxiv_version").is_file():
        staged_ver = (source_dir / ".arxiv_version").read_text(encoding="utf-8", errors="replace").strip()
        src_entry = _formalized_source(yaml_doc)
        yaml_ver = str(src_entry.get("arxiv_version", "")).strip()
        if staged_ver and not yaml_ver:
            findings.append(
                Finding(
                    pillar="faithfulness",
                    severity="error",
                    path="formalization.yaml",
                    line=1,
                    message=f"`.source/.arxiv_version` is `{staged_ver}` but `sources[*].arxiv_version` is missing.",
                    fix=f"Set `arxiv_version: \"{staged_ver}\"` in `formalization.yaml`.",
                )
            )
        elif staged_ver and yaml_ver and staged_ver.lstrip("v") != yaml_ver.lstrip("v"):
            findings.append(
                Finding(
                    pillar="faithfulness",
                    severity="error",
                    path="formalization.yaml",
                    line=1,
                    message=f"`arxiv_version` is `{yaml_ver}` but `.source/.arxiv_version` is `{staged_ver}`.",
                    fix=f"Update `formalization.yaml` (and `README.md`) to match the exact staged version `{staged_ver}`.",
                )
            )

    return findings


def check_docs_and_attribution(
    pkg_dir: Path,
    lean_files: list[Path],
    yaml_doc: dict[str, Any],
    yaml_errors: list[str],
) -> list[Finding]:
    findings: list[Finding] = []
    readme_path = pkg_dir / "README.md"
    yaml_path = pkg_dir / "formalization.yaml"

    if not yaml_path.is_file():
        findings.append(
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path="formalization.yaml",
                line=1,
                message="Missing `formalization.yaml`.",
                fix="Generate or restore `formalization.yaml` (`v0.4`) via `scripts/new_work.py`.",
            )
        )
    else:
        for err in yaml_errors:
            findings.append(
                Finding(
                    pillar="docs-and-attribution",
                    severity="error",
                    path="formalization.yaml",
                    line=1,
                    message=f"`formalization.yaml` validation error: {err}",
                    fix="Fix the invalid field in `formalization.yaml` and re-run `scripts/formalization_yaml.py validate`.",
                )
            )
        for idx, item in enumerate(_as_list(_as_dict(yaml_doc.get("status")).get("main_results"))):
            rel_f = str(_as_dict(item).get("file", "")).strip()
            if rel_f and not (pkg_dir / rel_f).is_file():
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="error",
                        path="formalization.yaml",
                        line=1,
                        message=f"`status.main_results[{idx}].file` references non-existent `{rel_f}`.",
                        fix=f"Update `status.main_results[{idx}].file` to the existing `.lean` module path.",
                    )
                )

    src_entry = _formalized_source(yaml_doc)
    src_lic = str(src_entry.get("license", ""))
    if "CC-BY" in src_lic.upper() or "CC BY" in src_lic.upper() or "CC0" in src_lic.upper():
        for p in lean_files:
            head = "\n".join(p.read_text(encoding="utf-8", errors="replace").splitlines()[:25])
            if "CC BY" not in head and "CC-BY" not in head and "CC0" not in head:
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="error",
                        path=_rel(p, pkg_dir),
                        line=1,
                        message=f"Source license is `{src_lic}`, but `{p.name}` lacks a `CC BY` / `CC0` attribution header.",
                        fix="Add the required source-paper attribution comment header at the top of the `.lean` file.",
                    )
                )

    if not readme_path.is_file():
        findings.append(
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path="README.md",
                line=1,
                message="Missing `README.md`.",
                fix="Create `README.md` with the canonical version notice, `## Source & Attribution`, `## Scope`, and `## Main Results`.",
            )
        )
        return findings

    readme_text = readme_path.read_text(encoding="utf-8", errors="replace")
    top_lines = "\n".join(readme_text.splitlines()[:15])
    if "> This formalization is of" not in top_lines:
        findings.append(
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path="README.md",
                line=1,
                message="Missing canonical source-version blockquote (`> This formalization is of ...`) at top of `README.md`.",
                fix="Add the canonical `> This formalization is of ...` blockquote linking `formalization.yaml` near the top of `README.md`.",
            )
        )
    if "## Source & Attribution" not in readme_text:
        findings.append(
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path="README.md",
                line=1,
                message="Missing `## Source & Attribution` section in `README.md`.",
                fix="Add `## Source & Attribution` with title, authors, source URL, and license attribution.",
            )
        )
    elif yaml_doc:
        try:
            attr_errs = fy.check_readme_cc_attribution_from_yaml(readme_text, yaml_doc, slug=pkg_dir.name)
            for err in attr_errs:
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="error",
                        path="README.md",
                        line=1,
                        message=f"Attribution check failed: {err}",
                        fix="Include the required CC attribution details (author, title, license URL, modified-work notice) in `README.md`.",
                    )
                )
        except Exception as exc:
            findings.append(
                Finding(
                    pillar="docs-and-attribution",
                    severity="warning",
                    path="README.md",
                    line=1,
                    message=f"Could not run `check_readme_cc_attribution_from_yaml`: {exc}",
                    fix="Verify `README.md` attribution manually.",
                )
            )

    # Detect hand-authored axiom inventories in README.md (allowing constructive-proof Classical.choice disclosures).
    for idx, line in enumerate(readme_text.splitlines(), 1):
        if re.search(r"\b(propext|Quot\.sound|sorryAx)\b", line) or re.search(
            r"\baxioms?\s*(used|footprint)?\s*[:=]\s*(`?\[|Classical\.choice)", line, re.I
        ):
            findings.append(
                Finding(
                    pillar="docs-and-attribution",
                    severity="error",
                    path="README.md",
                    line=idx,
                    message=f"Hand-authored axiom list in `README.md`: `{line.strip()}`.",
                    fix="Omit hand-authored axiom lists from `README.md`; axioms are tracked solely via `status.axioms` in `formalization.yaml`.",
                )
            )
        for ref_m in re.finditer(r"\b(Papers/[A-Za-z0-9_./-]+\.lean)\b", line):
            ref_path = ref_m.group(1)
            if not (pkg_dir / ref_path).is_file():
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="error",
                        path="README.md",
                        line=idx,
                        message=f"`README.md` references non-existent file `{ref_path}`.",
                        fix=f"Update `{ref_path}` in `README.md` to the actual file path.",
                    )
                )

    # Check for leaked local .tex filenames/line numbers in Lean docstrings/comments
    for p in lean_files:
        raw = p.read_text(encoding="utf-8", errors="replace")
        for idx, line in enumerate(raw.splitlines(), 1):
            if re.search(r"\b[A-Za-z0-9_-]+\.tex(?::\d+)?\b", line):
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message="Lean comment/docstring references an uncommitted `.tex` filename/line number.",
                        fix="Cite theorem/section numbers (e.g. `Theorem 1.2`, `Section 3`) instead of `.tex` filenames.",
                    )
                )

    return findings


def check_reuse_and_quality(pkg_dir: Path, lean_files: list[Path]) -> list[Finding]:
    findings: list[Finding] = []
    proj_re = re.compile(r"(?<![0-9.])\.[12](?![0-9])")
    boundary_re = re.compile(
        r"^(?:(?:private|protected|public|noncomputable|unsafe)\s+|@\[[^\]]+\]\s+)*"
        r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|example|end)\b"
    )

    for p in lean_files:
        raw = p.read_text(encoding="utf-8", errors="replace")
        raw_lines = raw.splitlines()
        masked_lines = _strip_lean(raw).splitlines()

        if len(raw_lines) > 1500:
            findings.append(
                Finding(
                    pillar="reuse-and-quality",
                    severity="error",
                    path=_rel(p, pkg_dir),
                    line=1501,
                    message=f"File has {len(raw_lines)} lines, exceeding the 1500-line limit (`style.longFile`).",
                    fix="Split the module into smaller focused submodules.",
                )
            )

        for idx, line in enumerate(raw_lines, 1):
            if (
                not line.startswith("import ")
                and not line.startswith("public import ")
                and "http://" not in line
                and "https://" not in line
                and len(line) > 100
            ):
                findings.append(
                    Finding(
                        pillar="reuse-and-quality",
                        severity="error",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message=f"Line exceeds 100 columns ({len(line)} chars).",
                        fix="Wrap the line to ≤ 100 columns.",
                    )
                )

            if re.match(r"^\s*import\s+all\b", line):
                findings.append(
                    Finding(
                        pillar="reuse-and-quality",
                        severity="error",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message="`import all` bypasses Lean 4 module encapsulation.",
                        fix="Promote genuinely needed declarations to `public` or refactor instead of using `import all`.",
                    )
                )

            if re.match(r"^\s*@\[expose\]\s+public\s+section\b", line):
                findings.append(
                    Finding(
                        pillar="reuse-and-quality",
                        severity="error",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message="Blanket `@[expose] public section` is forbidden.",
                        fix="Use plain `public section` and apply `@[expose]` per declaration only where kernel reduction is needed.",
                    )
                )

            if re.match(r"^\s*public\s+import\s+Mathlib\.Tactic\.", line):
                findings.append(
                    Finding(
                        pillar="reuse-and-quality",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message=f"Tactic import should be private (`import`), not `public import`: `{line.strip()}`.",
                        fix="Change `public import` to `import` for proof-only tactic dependencies.",
                    )
                )

        for idx, line in enumerate(masked_lines, 1):
            if re.match(r"^\s*(?:·\s+)?change\b", line):
                findings.append(
                    Finding(
                        pillar="reuse-and-quality",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=idx,
                        message="`change` tactic relies on definitional unfolding.",
                        fix="Prefer explicit `rw`/`have`/`dsimp` lemmas over undocumented `change` defeq steps.",
                    )
                )
            if idx < len(masked_lines) and re.match(r"^\s*(?:·\s+)?simp(?:\s+only)?\s+\[[^\]]+\]\s*$", line):
                nxt = masked_lines[idx].strip()
                if nxt and not nxt.startswith(("·", "theorem", "lemma", "def", "end", "--", "/-")):
                    if re.match(r"^(?:ring|norm_num|linarith|nlinarith|omega|positivity|aesop|exact|rw)\b", nxt):
                        findings.append(
                            Finding(
                                pillar="reuse-and-quality",
                                severity="warning",
                                path=_rel(p, pkg_dir),
                                line=idx,
                                message="Non-terminal `simp [...]` leaves intermediate goals to a closing tactic.",
                                fix="Replace non-terminal `simp` with `simp only [...]` or `simpa [...] using ...`.",
                            )
                        )

        proj_lines = [
            idx for idx, line in enumerate(masked_lines, 1)
            if proj_re.search(line) and not re.search(r"_iff\.[12]\b", line)
        ]
        if proj_lines:
            sample = ", ".join(str(ln) for ln in proj_lines[:5])
            suffix = ", ..." if len(proj_lines) > 5 else ""
            findings.append(
                Finding(
                    pillar="reuse-and-quality",
                    severity="warning",
                    path=_rel(p, pkg_dir),
                    line=proj_lines[0],
                    message=(
                        f"Positional `.1`/`.2` projections found at {len(proj_lines)} line(s) "
                        f"(lines {sample}{suffix})."
                    ),
                    fix=(
                        "Replace tuple/conjunction `.1`/`.2` with `obtain ⟨..., ...⟩` destructuring, "
                        "`.left`/`.right` (or `.mp`/`.mpr` for `Iff`), and `.val` for `Fin`."
                    ),
                )
            )

        decl_starts: list[tuple[int, str]] = []
        for idx, line in enumerate(masked_lines, 1):
            m = boundary_re.match(line)
            if m:
                decl_starts.append((idx, m.group(1)))
        for k, (start_line, kind) in enumerate(decl_starts):
            if kind in {"theorem", "lemma"}:
                end_line = decl_starts[k + 1][0] if k + 1 < len(decl_starts) else len(masked_lines) + 1
                span = end_line - start_line
                if span >= 65:
                    findings.append(
                        Finding(
                            pillar="reuse-and-quality",
                            severity="warning",
                            path=_rel(p, pkg_dir),
                            line=start_line,
                            message=f"Large theorem/lemma block (~{span} lines) may contain inlineable helper lemmas.",
                            fix="Consider factoring reusable steps into small private helper lemmas.",
                        )
                    )

    return findings


def _discover_module_names(pkg_dir: Path, lean_files: list[Path]) -> list[str]:
    mods: list[str] = []
    for p in lean_files:
        try:
            rel = p.relative_to(pkg_dir).with_suffix("")
        except ValueError:
            continue
        if rel.parts and rel.parts[0] == "Papers":
            mods.append(".".join(rel.parts))
    return mods


def run_lake_gates(pkg_dir: Path, lean_files: list[Path]) -> list[Finding]:
    """Optionally run deterministic Lean/Lake gates in `pkg_dir`."""
    findings: list[Finding] = []
    mods = _discover_module_names(pkg_dir, lean_files)
    cmds: list[tuple[list[str], str]] = [
        (["lake", "build", "--no-ansi", "-q"], "build"),
        (["lake", "exe", "runLinter", "--no-build"], "runLinter"),
    ]
    if mods:
        cmds.append((["lake", "exe", "module-system", *mods], "module-system"))
    cmds.append((["lake", "exe", "axioms", "--root", "Papers"], "axioms"))

    for cmd, label in cmds:
        try:
            proc = subprocess.run(cmd, cwd=pkg_dir, capture_output=True, text=True, timeout=600)
        except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
            findings.append(
                Finding(
                    pillar="faithfulness" if label == "axioms" else "reuse-and-quality",
                    severity="error",
                    path=".",
                    line=0,
                    message=f"`{' '.join(cmd)}` could not run: {exc}",
                    fix=f"Ensure `lake` is installed and `{label}` completes cleanly.",
                )
            )
            if label == "build":
                break
            continue
        if proc.returncode != 0:
            snippet = (proc.stdout + "\n" + proc.stderr).strip().splitlines()[-15:]
            findings.append(
                Finding(
                    pillar="faithfulness" if label == "axioms" else "reuse-and-quality",
                    severity="error",
                    path=".",
                    line=0,
                    message=f"`{' '.join(cmd)}` failed (exit {proc.returncode}):\n" + "\n".join(snippet),
                    fix=f"Fix all `{label}` errors before opening or updating the PR.",
                )
            )
            if label == "build":
                break
    return findings


def emulate_review(
    pkg_dir: Path,
    source_dir: Path | None = None,
    run_lake: bool = False,
) -> list[Finding]:
    pkg_dir = pkg_dir.resolve()
    if not pkg_dir.is_dir():
        return [
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path=str(pkg_dir),
                line=0,
                message=f"Package directory does not exist: `{pkg_dir}`.",
                fix="Pass a valid standalone work package directory.",
            )
        ]

    explicit_source = source_dir is not None
    if source_dir is None and (pkg_dir / ".source").is_dir():
        source_dir = pkg_dir / ".source"
    lean_files = _find_lean_files(pkg_dir)
    yaml_path = pkg_dir / "formalization.yaml"

    yaml_doc: dict[str, Any] = {}
    yaml_errors: list[str] = []
    if yaml_path.is_file():
        try:
            loaded, yaml_errors = fy.validate_formalization_yaml_file(
                yaml_path, require_landed_clean=False, require_intake_license=True, is_root=False
            )
            yaml_doc = _as_dict(loaded)
        except Exception as exc:
            yaml_errors = [str(exc)]

    findings: list[Finding] = []
    findings.extend(check_suitability_and_scope(pkg_dir, lean_files, yaml_doc, source_dir, explicit_source))
    findings.extend(check_faithfulness(pkg_dir, lean_files, yaml_doc, source_dir))
    findings.extend(check_docs_and_attribution(pkg_dir, lean_files, yaml_doc, yaml_errors))
    findings.extend(check_reuse_and_quality(pkg_dir, lean_files))
    if run_lake:
        findings.extend(run_lake_gates(pkg_dir, lean_files))
    return findings


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Emulate formal-papers-bot 4-pillar PR review locally.")
    parser.add_argument("package_dir", help="Path to standalone work package (e.g. arxiv/2602.17651)")
    parser.add_argument("--source", help="Path to staged .tex source dir (defaults to <package_dir>/.source)")
    parser.add_argument("--full", action="store_true", help="Also run `lake build`, `runLinter`, `module-system`, and `axioms`.")
    parser.add_argument("--json", action="store_true", help="Emit JSON report.")
    parser.add_argument("--strict", action="store_true", help="Exit 1 on warnings as well as errors.")
    args = parser.parse_args(argv)

    pkg_dir = Path(args.package_dir)
    source_dir = Path(args.source) if args.source else None
    findings = emulate_review(pkg_dir, source_dir=source_dir, run_lake=args.full)

    if args.json:
        print(json.dumps({"findings": [f.to_dict() for f in findings]}, indent=2))
    else:
        if not findings:
            print("review_emulator: 0 heuristic findings (not a substitute for formal-papers-bot review).")
        else:
            for f in findings:
                print(f.format_bot())
            errs = sum(1 for f in findings if f.severity == "error")
            warns = sum(1 for f in findings if f.severity == "warning")
            print(f"Summary: {errs} error(s), {warns} warning(s).")

    if any(f.severity == "error" for f in findings):
        return 1
    if args.strict and findings:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
