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

try:
    import formalization_yaml as fy  # type: ignore
except Exception:  # pragma: no cover
    fy = None

try:
    import lean_source  # type: ignore
except Exception:  # pragma: no cover
    lean_source = None

try:
    import tex_outline  # type: ignore
except Exception:  # pragma: no cover
    tex_outline = None


PILLARS = (
    "suitability-and-scope",
    "faithfulness",
    "docs-and-attribution",
    "reuse-and-quality",
)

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
    papers_dir = pkg_dir / "Papers"
    if not papers_dir.is_dir():
        return []
    return sorted(p for p in papers_dir.rglob("*.lean") if p.is_file())


def _strip_lean(text: str) -> str:
    """Strip Lean comments and strings while preserving line breaks."""
    if lean_source is not None and hasattr(lean_source, "strip_comments_and_strings"):
        return lean_source.strip_comments_and_strings(text)
    return text


def _as_dict(val: Any) -> dict[str, Any]:
    return val if isinstance(val, dict) else {}


def _as_list(val: Any) -> list[Any]:
    return val if isinstance(val, list) else []


def _normalize_token(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", s.lower())


def _extract_decl_bodies(lean_files: list[Path]) -> tuple[set[str], str]:
    """Return declared theorem/lemma/def names and stripped non-import code."""
    decl_names: set[str] = set()
    code_chunks: list[str] = []
    for p in lean_files:
        raw = p.read_text(encoding="utf-8", errors="replace")
        stripped = _strip_lean(raw)
        code_chunks.append(raw)
        for m in re.finditer(
            r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|structure|class|inductive)\s+([A-Za-z0-9_']+)",
            stripped,
            re.M,
        ):
            decl_names.add(m.group(1))
    return decl_names, "\n".join(code_chunks)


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

    decl_names, all_lean_raw = _extract_decl_bodies(lean_files)
    decl_norms = [_normalize_token(d) for d in decl_names]
    status_dict = _as_dict(yaml_doc.get("status"))
    main_results = _as_list(status_dict.get("main_results"))
    main_decls = [str(item.get("declaration", "")) for item in main_results if isinstance(item, dict)]
    main_decls_norm = [_normalize_token(d) for d in main_decls]

    # Match labels only against docstrings/comments/decl names (never raw import paths).
    doc_comments = "\n".join(
        re.findall(r"/--[\s\S]*?-/|--[^\n]*", all_lean_raw)
    )
    doc_norm = _normalize_token(doc_comments)

    # 1. Partial scope / explicit out-of-scope claims in README or formalization.yaml
    scope_val = str(status_dict.get("scope") or "")
    if "partial" in scope_val.lower():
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
                    "parameterizing only unrefereed preprints or open conjectures as explicit `: Prop` hypotheses, "
                    "and remove any partial/out-of-scope omission."
                ),
            )
        )

    for idx, line in enumerate(readme_text.splitlines(), 1):
        if re.search(r"\b(out of scope|left out of scope|omitted from|not formalized)\b", line, re.I):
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
    if explicit_source and (source_dir is None or not source_dir.is_dir()):
        findings.append(
            Finding(
                pillar="suitability-and-scope",
                severity="warning",
                path=".",
                line=0,
                message=f"Explicit `--source` directory not found: `{source_dir}`; source coverage check skipped.",
                fix="Pass a valid `--source` directory containing the staged `.tex` files.",
            )
        )
    elif source_dir is not None and source_dir.is_dir() and tex_outline is not None:
        try:
            main_tex = tex_outline.detect_main_tex(source_dir)
            outline = tex_outline.outline_paper(source_dir, main_tex, paper_label=pkg_dir.name)
            missing_inputs = outline.get("missing_inputs") or []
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
            items = outline.get("items", []) if isinstance(outline, dict) else []
            for st in items:
                if st.get("item_type") != "statement":
                    continue
                kind = str(st.get("kind", ""))
                if kind not in CORE_TEX_KINDS:
                    continue
                labels = [str(l).strip() for l in (st.get("labels") or []) if str(l).strip()]
                tex_file = str(st.get("file", ".source"))
                tex_line = int(st.get("start_line") or 0)
                if not labels:
                    if not decl_names:
                        findings.append(
                            Finding(
                                pillar="suitability-and-scope",
                                severity="warning",
                                path="formalization.yaml",
                                line=1,
                                message=f"Unlabelled {kind} at {tex_file}:{tex_line} cannot be matched automatically.",
                                fix="Cite the statement by section/title in its Lean docstring and `README.md`.",
                            )
                        )
                    continue
                label = labels[0]
                bare = label.split(":", 1)[-1]
                lbl_norm = _normalize_token(label)
                bare_norm = _normalize_token(bare)
                in_doc = (lbl_norm in doc_norm) or (len(bare_norm) >= 5 and bare_norm in doc_norm)
                in_decl = any(lbl_norm in dn or (len(bare_norm) >= 4 and bare_norm in dn) for dn in decl_norms)
                in_yaml = any(lbl_norm in yn or (len(bare_norm) >= 4 and bare_norm in yn) for yn in main_decls_norm)
                if not (in_doc or in_decl or in_yaml):
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="error",
                            path=_rel(yaml_path if yaml_path.is_file() else pkg_dir, pkg_dir),
                            line=1,
                            message=(
                                f"Compiled {kind} `{label}` ({tex_file}:{tex_line}) does not appear in "
                                "`Papers/**/*.lean` docstrings/declarations or `formalization.yaml` `status.main_results`."
                            ),
                            fix=(
                                f"Formalize `{label}` under `Papers/`, cite `{label}` in its Lean docstring, "
                                "and add its declaration to `formalization.yaml` `status.main_results` and `README.md`."
                            ),
                        )
                    )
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

    # 3. Half-formalized equivalences (*_forward without *_converse or unsuffixed iff)
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for idx, line in enumerate(stripped.splitlines(), 1):
            m = re.match(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)_forward\b", line)
            if m:
                stem = m.group(1)
                if f"{stem}_converse" not in decl_names and stem not in decl_names:
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="error",
                            path=_rel(p, pkg_dir),
                            line=idx,
                            message=(
                                f"Only `{stem}_forward` is formalized, omitting `{stem}_converse` and the full equivalence `{stem}`."
                            ),
                            fix=(
                                f"Prove `{stem}_converse` and expose `{stem}` as the full equivalence (`↔`), "
                                "then update `README.md` and `formalization.yaml`."
                            ),
                        )
                    )

    # 4. Pass-through / tautological conclusion-projection theorems:
    # Only flag when the proof term literally applies one of the theorem's own hypothesis binders.
    decl_sig_re = re.compile(
        r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)([^\n]*?):=\s*(?:by\s+exact\s+)?([A-Za-z0-9_']+)\b(.*)$"
    )
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        for idx, line in enumerate(stripped.splitlines(), 1):
            m = decl_sig_re.match(line)
            if not m:
                continue
            decl, sig, target, rest = m.group(1), m.group(2), m.group(3), m.group(4)
            if target == "by" or target in decl_names:
                continue
            binders = set(re.findall(r"\(([A-Za-z0-9_']+)\s*:", sig))
            if target in binders and not rest.strip().startswith(":="):
                findings.append(
                    Finding(
                        pillar="suitability-and-scope",
                        severity="warning",
                        path=_rel(p, pkg_dir),
                        line=idx,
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

    return findings


def check_faithfulness(
    pkg_dir: Path,
    lean_files: list[Path],
    yaml_doc: dict[str, Any],
    source_dir: Path | None,
) -> list[Finding]:
    findings: list[Finding] = []
    papers_dir = pkg_dir / "Papers"

    # 1. Non-vacuity witness check (either non-empty NonVacuity.lean or `example` / witness in package)
    nonvac_files = [p for p in lean_files if p.name == "NonVacuity.lean"]
    has_witness = False
    for p in lean_files:
        stripped = _strip_lean(p.read_text(encoding="utf-8", errors="replace"))
        if re.search(r"^\s*(?:example\b|(?:noncomputable\s+)?def\s+\w*[Ww]itness\w*)", stripped, re.M):
            has_witness = True
            break
    if lean_files and (not nonvac_files and not has_witness):
        findings.append(
            Finding(
                pillar="faithfulness",
                severity="error",
                path=_rel(papers_dir if papers_dir.exists() else pkg_dir, pkg_dir),
                line=1,
                message="Missing `NonVacuity.lean` or unconditional non-degenerate joint-hypothesis witness.",
                fix="Add `NonVacuity.lean` (or an unconditional `example`/witness) instantiating headline predicates.",
            )
        )
    elif nonvac_files and not has_witness:
        findings.append(
            Finding(
                pillar="faithfulness",
                severity="error",
                path=_rel(nonvac_files[0], pkg_dir),
                line=1,
                message="`NonVacuity.lean` exists but contains no `example` or witness definition.",
                fix="Populate `NonVacuity.lean` with concrete unconditional joint-hypothesis witnesses.",
            )
        )

    # 2. Forbidden axioms, sorry, admit, native_decide, Lean.ofReduceBool, Lean.trustCompiler
    forbidden_patterns = (
        (re.compile(r"^\s*(?:private\s+)?axiom\b"), "Raw `axiom` declaration is forbidden; parameterize external/unrefereed inputs as explicit `: Prop` hypotheses."),
        (re.compile(r"\b(?:sorry|admit)\b"), "`sorry`/`admit` is forbidden in committed Formal Papers modules."),
        (re.compile(r"\bnative_decide\b"), "`native_decide` (`Lean.ofReduceBool`) is forbidden; prove via standard Lean axioms."),
        (re.compile(r"\bLean\.(?:ofReduceBool|trustCompiler)\b"), "Compiler-trusting axioms are forbidden."),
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
        sources = _as_list(yaml_doc.get("sources"))
        yaml_ver = str(_as_dict(sources[0]).get("arxiv_version", "")).strip() if sources else ""
        if staged_ver and yaml_ver and staged_ver != yaml_ver:
            findings.append(
                Finding(
                    pillar="faithfulness",
                    severity="error",
                    path="formalization.yaml",
                    line=1,
                    message=f"`sources[0].arxiv_version` is `{yaml_ver}` but `.source/.arxiv_version` is `{staged_ver}`.",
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
    if "> This formalization is of" not in readme_text:
        findings.append(
            Finding(
                pillar="docs-and-attribution",
                severity="error",
                path="README.md",
                line=1,
                message="Missing canonical source-version blockquote (`> This formalization is of ...`) at top of `README.md`.",
                fix="Add the canonical `> This formalization is of ...` blockquote linking `formalization.yaml`.",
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
    elif fy is not None and hasattr(fy, "check_readme_cc_attribution_from_yaml") and yaml_doc:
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
        except Exception:
            pass

    # Detect hand-authored axiom inventories in README.md (allowing constructive-proof Classical.choice disclosures).
    for idx, line in enumerate(readme_text.splitlines(), 1):
        if re.search(r"\b(propext|Quot\.sound|sorryAx)\b", line) or re.search(
            r"\baxioms?\s*(used|footprint)?\s*[:=]\s*\[", line, re.I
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

    sources = _as_list(yaml_doc.get("sources"))
    src_lic = str(_as_dict(sources[0]).get("license", "")) if sources else ""
    if "CC-BY" in src_lic.upper() or "CC0" in src_lic.upper():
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

    return findings


def check_reuse_and_quality(pkg_dir: Path, lean_files: list[Path]) -> list[Finding]:
    findings: list[Finding] = []
    proj_re = re.compile(r"\.[12](?:[^0-9]|$)")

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
            if not line.startswith("import ") and not line.startswith("public import ") and len(line) > 100:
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

        proj_lines = [idx for idx, line in enumerate(masked_lines, 1) if proj_re.search(line)]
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
                        "Replace tuple/conjunction `.1`/`.2` with `obtain ⟨..., ...⟩` destructuring "
                        "or `.left`/`.right` (and use `.val` for `Fin`)."
                    ),
                )
            )

        decl_starts: list[tuple[int, str]] = []
        for idx, line in enumerate(masked_lines, 1):
            m = re.match(
                r"^(?:private\s+|protected\s+)?(?:theorem|lemma|def|structure|class|inductive|end)\b",
                line,
            )
            if m:
                decl_starts.append((idx, m.group(0)))
        for k, (start_line, head) in enumerate(decl_starts):
            if "theorem" in head or "lemma" in head:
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


def run_lake_gates(pkg_dir: Path) -> list[Finding]:
    """Optionally run deterministic Lean/Lake gates in `pkg_dir`."""
    findings: list[Finding] = []
    cmds = (
        (["lake", "build", "--no-ansi", "-q"], "build"),
        (["lake", "exe", "runLinter", "--no-build"], "runLinter"),
        (["lake", "exe", "module-system"], "module-system"),
        (["lake", "exe", "axioms", "--root", "Papers"], "axioms"),
    )
    for cmd, label in cmds:
        proc = subprocess.run(cmd, cwd=pkg_dir, capture_output=True, text=True)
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
    return findings


def emulate_review(
    pkg_dir: Path,
    source_dir: Path | None = None,
    run_lake: bool = False,
) -> list[Finding]:
    pkg_dir = pkg_dir.resolve()
    explicit_source = source_dir is not None
    if source_dir is None and (pkg_dir / ".source").is_dir():
        source_dir = pkg_dir / ".source"
    lean_files = _find_lean_files(pkg_dir)
    yaml_path = pkg_dir / "formalization.yaml"

    yaml_doc: dict[str, Any] = {}
    yaml_errors: list[str] = []
    if yaml_path.is_file() and fy is not None and hasattr(fy, "validate_formalization_yaml_file"):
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
        findings.extend(run_lake_gates(pkg_dir))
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
            print("review_emulator: 0 findings across all 4 pillars.")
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
