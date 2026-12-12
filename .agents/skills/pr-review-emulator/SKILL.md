---
name: pr-review-emulator
description: Emulates formal-papers-bot's 4-pillar PR review locally before opening or updating a PR so contributors can iteratively find and fix suitability-and-scope, faithfulness, docs-and-attribution, and reuse-and-quality issues.
---

# Local PR Review Emulator (`pr-review-emulator`)

Run `scripts/review_emulator.py` and the 4-pillar iterative review loop **before** opening or updating a PR on `google-deepmind/formal-papers` or `google-deepmind/formal-papers-<period>`.

## 1. Run the Local Bot Emulator

From inside a standalone work package (e.g. `formal-papers-2026/arxiv/2602.17651`):

```bash
FP_DIR="$(for d in .lake/packages/PaperLib .lake/packages/FormalPapers .lake/packages/formal-papers ../..; do [ -f "$d/scripts/review_emulator.py" ] && printf '%s\n' "$d" && break; done)"
[ -n "$FP_DIR" ] && python3 "$FP_DIR/scripts/review_emulator.py" .
```

Add `--full` to also run `lake build --no-ansi -q`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --root Papers`, `--strict` to fail on heuristic warnings as well as errors, or `--json` for machine-readable output.

## 2. Iterative Fix Loop (4 Pillars)

Use `review_emulator.py` as a fast preflight (not a substitute for `formal-papers-bot` review) and manually verify the remaining items:

1. **`[suitability-and-scope]`**
   - Formalize **every** formalizable compiled `Theorem`, `Lemma`, `Proposition`, `Corollary`, and `Claim` in `.source` (do not declare a partial scope or omit sections unless they are unrefereed preprints or open conjectures).
   - Never assume a theorem's conclusion as a hypothesis (`step_or_aiowf : ... → conclusion`), take unproved theorem inequalities as `structure` fields, take published prerequisites (`[VW03]`, `[Con23]`) as unproved theorem parameters, prove only `*_forward` without `*_converse`/`↔`, or prove only `*_upper` without `*_lower`.
2. **`[faithfulness]`**
   - Parameterize unrefereed preprints and open conjectures as explicit `: Prop` hypotheses (and document them under `## Conditional Hypotheses` in `README.md`); never introduce raw `axiom`s, `sorry`, `admit`, or `native_decide`.
   - Manually verify all Mathlib totalizations (`/ 0`, `ℕ` subtraction, `Real.log`, `Real.sqrt`, `sSup`/`sInf`, `tsum`, `deriv`) are guarded and provide non-degenerate unconditional witnesses in `NonVacuity.lean` (avoiding `Fin 1`, `Unit`, `Measure.dirac 0`).
   - Ensure `formalization.yaml` `sources[*].arxiv_version` matches `.source/.arxiv_version`.
3. **`[docs-and-attribution]`**
   - Keep the canonical `> This formalization is of ...` blockquote, `## Source & Attribution`, and `CC BY*`/`CC0` headers in every `.lean` file.
   - Verify every file path in `formalization.yaml` (`status.main_results[*].file`) and `README.md` exists, and never leak uncommitted `.tex` filenames/line numbers in Lean docstrings.
   - Omit hand-authored axiom lists from `README.md`; let `scripts/pre_commit.py` machine-stamp `status.axioms` in `formalization.yaml`.
4. **`[reuse-and-quality]`**
   - Search upstream (`scripts/search_paper_lib.py`) before defining custom structures/lemmas.
   - Never use `import all` or blanket `@[expose] public section`; mark proof-only imports private (`import`, not `public import`) and keep internal helpers `private`.
   - Eliminate positional `.1`/`.2` projections (especially `.2.1`/`.2.2` chains), undocumented `change` tactics, non-terminal bare `simp`, `> 100`-column lines (non-URL), `> 1500`-line files, and large monolithic proofs.
