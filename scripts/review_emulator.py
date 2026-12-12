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


def _strip_lean_comments_and_strings(text: str) -> str:
    """Lightweight mask preserving line numbers for heuristic scans."""
    out = list(text)
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
            else:
                out[i] = " "
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                out[i] = out[i + 1] = " "
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                out[i] = out[i + 1] = " "
                block_depth -= 1
                i += 2
            else:
                if ch != "\n":
                    out[i] = " "
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out[i] = " "
                if nxt != "\n":
                    out[i + 1] = " "
                i += 2
            elif ch == '"':
                out[i] = " "
                in_string = False
                i += 1
            else:
                if ch != "\n":
                    out[i] = " "
                i += 1
            continue
        if ch == "-" and nxt == "-":
            out[i] = out[i + 1] = " "
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            out[i] = out[i + 1] = " "
            block_depth = 1
            i += 2
        elif ch == '"':
            out[i] = " "
            in_string = True
            i += 1
        else:
            i += 1
    return "".join(out)


def _parse_yaml_basic(yaml_path: Path) -> dict[str, Any]:
    """Parse `formalization.yaml` using `formalization_yaml.py` or a minimal fallback."""
    if fy is not None and hasattr(fy, "load_formalization_yaml_file"):
        try:
            data = fy.load_formalization_yaml_file(yaml_path)
            if isinstance(data, dict):
                return data
        except Exception:
            pass
    # Minimal fallback for standalone tests without PyYAML.
    text = yaml_path.read_text(encoding="utf-8", errors="replace")
    doc: dict[str, Any] = {}
    m_scope = re.search(r'^\s*scope:\s*"([^"]*)"', text, re.M)
    if m_scope:
        doc.setdefault("status", {})["scope"] = m_scope.group(1)
    m_ver = re.search(r'^\s*arxiv_version:\s*"([^"]*)"', text, re.M)
    if m_ver:
        doc.setdefault("sources", [{}])[0]["arxiv_version"] = m_ver.group(1)
    m_lic = re.search(r'^\s*license:\s*"([^"]*)"', text, re.M)
    if m_lic:
        doc.setdefault("sources", [{}])[0]["license"] = m_lic.group(1)
    decls = re.findall(r'^\s*-\s*declaration:\s*"([^"]+)"', text, re.M)
    if decls:
        doc.setdefault("status", {})["main_results"] = [{"declaration": d} for d in decls]
    return doc


def _normalize_token(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", s.lower())


def check_suitability_and_scope(
    pkg_dir: Path,
    lean_files: list[Path],
    yaml_doc: dict[str, Any],
    source_dir: Path | None,
) -> list[Finding]:
    findings: list[Finding] = []
    readme_path = pkg_dir / "README.md"
    readme_text = readme_path.read_text(encoding="utf-8", errors="replace") if readme_path.is_file() else ""
    yaml_path = pkg_dir / "formalization.yaml"

    all_lean_raw = "\n".join(p.read_text(encoding="utf-8", errors="replace") for p in lean_files)
    all_lean_norm = _normalize_token(all_lean_raw)
    readme_norm = _normalize_token(readme_text)
    main_results = (yaml_doc.get("status") or {}).get("main_results") or []
    main_decls = [str(item.get("declaration", "")) for item in main_results if isinstance(item, dict)]
    main_decls_norm = " ".join(_normalize_token(d) for d in main_decls)

    # 1. Partial scope / explicit out-of-scope claims in README or formalization.yaml
    scope_val = str((yaml_doc.get("status") or {}).get("scope") or "")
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
    if source_dir is not None and source_dir.is_dir() and tex_outline is not None:
        try:
            main_tex = tex_outline.detect_main_tex(source_dir)
            outline = tex_outline.outline_paper(source_dir, main_tex, paper_label=pkg_dir.name)
            items = outline.get("items", []) if isinstance(outline, dict) else []
            for st in items:
                if st.get("item_type") != "statement":
                    continue
                kind = str(st.get("kind", ""))
                if kind not in CORE_TEX_KINDS:
                    continue
                labels = [str(l).strip() for l in (st.get("labels") or []) if str(l).strip()]
                if not labels:
                    continue
                label = labels[0]
                # Strip prefix like thm:, lem:, prop:, cor:, clm:
                bare = label.split(":", 1)[-1]
                lbl_norm = _normalize_token(label)
                bare_norm = _normalize_token(bare)
                in_lean = (lbl_norm in all_lean_norm) or (len(bare_norm) >= 4 and bare_norm in all_lean_norm)
                in_yaml = (lbl_norm in main_decls_norm) or (len(bare_norm) >= 4 and bare_norm in main_decls_norm)
                if not in_lean and not in_yaml:
                    tex_file = str(st.get("file", ".source"))
                    tex_line = int(st.get("start_line") or 0)
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="error",
                            path=_rel(yaml_path if yaml_path.is_file() else pkg_dir, pkg_dir),
                            line=1,
                            message=(
                                f"Compiled {kind} `{label}` ({tex_file}:{tex_line}) does not appear in "
                                "`Papers/**/*.lean` or `formalization.yaml` `status.main_results`."
                            ),
                            fix=(
                                f"Formalize `{label}` under `Papers/`, cite `{label}` in its Lean docstring, "
                                "and add its declaration to `formalization.yaml` `status.main_results` and `README.md`."
                            ),
                        )
                    )
        except Exception:
            pass

    # 3. Half-formalized equivalences (*_forward without *_converse or unsuffixed iff)
    decl_names = set(re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", all_lean_raw, re.M))
    for p in lean_files:
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        for idx, line in enumerate(lines, 1):
            m = re.match(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)_forward\b", line)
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

    # 4. Pass-through / tautological conclusion-projection theorems
    passthrough_re = re.compile(
        r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+).*?:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.']+)\s+[^\n]*$"
    )
    for p in lean_files:
        text = p.read_text(encoding="utf-8", errors="replace")
        masked = _strip_lean_comments_and_strings(text)
        lines = masked.splitlines()
        for idx, line in enumerate(lines, 1):
            m = passthrough_re.match(line)
            if m and not line.strip().startswith("--"):
                decl, target = m.group(1), m.group(2)
                # Ignore standard one-line wrapper corollaries referencing another proved theorem in the package
                if target not in decl_names and "." not in target and target not in {"rfl", "trivial", "le_rfl"}:
                    findings.append(
                        Finding(
                            pillar="suitability-and-scope",
                            severity="warning",
                            path=_rel(p, pkg_dir),
                            line=idx,
                            message=(
                                f"`{decl}` appears to project a single hypothesis parameter `{target}` directly "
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

    # 1. NonVacuity.lean check
    has_nonvacuity = any(p.name == "NonVacuity.lean" for p in lean_files)
    if lean_files and not has_nonvacuity:
        findings.append(
            Finding(
                pillar="faithfulness",
                severity="error",
                path=_rel(papers_dir if papers_dir.exists() else pkg_dir, pkg_dir),
                line=1,
                message="Missing `NonVacuity.lean` with unconditional non-degenerate joint-hypothesis witnesses.",
                fix="Add `NonVacuity.lean` instantiating headline structures/predicates unconditionally.",
            )
        )

    # 2. Forbidden axioms, sorry, native_decide, Lean.ofReduceBool, Lean.trustCompiler
    forbidden_patterns = (
        (re.compile(r"^\s*(?:private\s+)?axiom\b"), "Raw `axiom` declaration is forbidden; parameterize external/unrefereed inputs as explicit `: Prop` hypotheses."),
        (re.compile(r"\bsorry\b"), "`sorry` is forbidden in committed Formal Papers modules."),
        (re.compile(r"\bnative_decide\b"), "`native_decide` (`Lean.ofReduceBool`) is forbidden; prove via standard Lean axioms."),
        (re.compile(r"\bLean\.(?:ofReduceBool|trustCompiler)\b"), "Compiler-trusting axioms are forbidden."),
    )
    for p in lean_files:
        masked = _strip_lean_comments_and_strings(p.read_text(encoding="utf-8", errors="replace"))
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
        sources = yaml_doc.get("sources") or []
        yaml_ver = str(sources[0].get("arxiv_version", "")).strip() if sources and isinstance(sources[0], dict) else ""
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
    elif fy is not None and hasattr(fy, "validate_formalization_yaml"):
        try:
            errs = fy.validate_formalization_yaml(yaml_doc, is_root=False)
            for err in errs:
                findings.append(
                    Finding(
                        pillar="docs-and-attribution",
                        severity="error",
                        path="formalization.yaml",
                        line=1,
                        message=f"`formalization.yaml` schema/validation error: {err}",
                        fix="Fix the invalid field in `formalization.yaml` and re-run `scripts/formalization_yaml.py validate`.",
                    )
                )
        except Exception:
            pass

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
    for idx, line in enumerate(readme_text.splitlines(), 1):
        if re.search(r"\b(propext|Classical\.choice|Quot\.sound|sorryAx)\b", line):
            findings.append(
                Finding(
                    pillar="docs-and-attribution",
                    severity="error",
                    path="README.md",
                    line=idx,
                    message=f"Hand-authored axiom name in `README.md`: `{line.strip()}`.",
                    fix="Omit hand-authored axiom lists from `README.md`; axioms are tracked solely via `status.axioms` in `formalization.yaml`.",
                )
            )

    sources = yaml_doc.get("sources") or []
    src_lic = str(sources[0].get("license", "")) if sources and isinstance(sources[0], dict) else ""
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
        masked_lines = _strip_lean_comments_and_strings(raw).splitlines()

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

        # Monolithic proof detector (>= 50 lines between theorem/lemma `:= by` and next top-level decl)
        decl_starts: list[tuple[int, str]] = []
        for idx, line in enumerate(masked_lines, 1):
            m = re.match(r"^(?:private\s+)?(?:theorem|lemma|def|structure|class|inductive|end)\b(?:\s+([A-Za-z0-9_']+))?", line)
            if m:
                decl_starts.append((idx, m.group(0)))
        for k, (start_line, head) in enumerate(decl_starts):
            if head.startswith("theorem") or head.startswith("lemma") or "theorem" in head or "lemma" in head:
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
    if source_dir is None and (pkg_dir / ".source").is_dir():
        source_dir = pkg_dir / ".source"
    lean_files = _find_lean_files(pkg_dir)
    yaml_path = pkg_dir / "formalization.yaml"
    yaml_doc = _parse_yaml_basic(yaml_path) if yaml_path.is_file() else {}

    findings: list[Finding] = []
    findings.extend(check_suitability_and_scope(pkg_dir, lean_files, yaml_doc, source_dir))
    findings.extend(check_faithfulness(pkg_dir, lean_files, yaml_doc, source_dir))
    findings.extend(check_docs_and_attribution(pkg_dir, lean_files, yaml_doc))
    findings.extend(check_reuse_and_quality(pkg_dir, lean_files))
    if run_lake:
        findings.extend(run_lake_gates(pkg_dir))
    return findings


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Emulate formal-papers-bot 4-pillar PR review locally.")
    parser.add_argument("package_dir", help="Path to standalone work package (e.g. arxiv/2602.17651)")
    parser.add_argument("--source", help="Path to staged .tex source dir (defaults to <package_dir>/.source)")
    parser.add_argument("--full", action="store_true", help="Also run `lake build`, `runLinter`, and `axioms`.")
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
