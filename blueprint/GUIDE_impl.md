# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mxx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false, unprovable or has an unused hypothesis, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first; sibling projects
(read only: `/data/lean/papers-lean/MR1612330`, `MR1949832`, `MR2006561`; same author, Apache-2.0) may be copied with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.
Mechanics as in `GUIDE_blueprint.md` (own worktree, `scripts/lbuild`, commit often, stage by name, no push), attribution line
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
Final report: per declaration proved / not proved (why), statement problems, last build lines, check_statements output.
