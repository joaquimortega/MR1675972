# Guide for blueprint authors
Read `blueprint/README.md` (binding), `Defs.lean`, `Statements.lean`, and the paper pages (Read tool on the PDF).
For each module: (1) `blueprint/Mxx_Name.md`; (2) `CanonicalHomotopy/Name.lean` (or folder), all statements, definitions implemented,
proofs `sorry`. Cheaper models will prove every `sorry` from your document alone.
**The document**: header (depends on / provides); overview and differences from the paper; one subsection per declaration with the
complete proof (all constants, cases, measurability/integrability, exact library lemma names checked by grep); the Lean statements;
NOTEBOOK candidates (mistakes, typos, gaps, simplifications in the paper: page, printed form, correction, justification);
Requests. Split into helpers of ≤ ~60 Lean lines each, all stated in the scaffold.
**The scaffold**: statements true, faithful, with minimal hypotheses; constants `∃ C, ∀ …` with the right dependencies. Move your
pinned statements verbatim from `Statements.lean` into your file (delete them there). Code against the interface contract: if you need
a declaration of another module not yet available, state it as you expect it in your document (section Requests), and use a local
`sorry`ed copy in a file `CanonicalHomotopy/Stub/<Yourname>.lean` that the coordinator will remove at integration. For the hardest or most
doubtful steps, actually prove the Lean (a "spike"): proofs you complete stay.
**Mechanics**: work only in your worktree; build with `scripts/lbuild CanonicalHomotopy.Name` (memory-capped; never plain `lake build`, never
`lake update/clean/cache`); never modify `.lake/packages` or sibling projects. Do not edit `Defs.lean`,
`blueprint/README.md`. Scratch files in a private subdirectory of your worktree's `scratch/` (gitignored). Stage files by name; commit on your
branch, message ending `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`; do not push. Commit often (a usage limit may interrupt you).
**Final report** (short): files, main declarations, what is already proved, doubts, requests, NOTEBOOK candidates one line each, last build lines.
**This project**: this machine is shared with other formalizations: at most the two `scripts/lbuild` slots, never touch other directories.
Check doubtful identities numerically or in exact arithmetic before writing them; scripts must finish in about a minute (split cases, run them in
parallel with `OMP_NUM_THREADS=2`). If a pinned statement is false, stop on it and report the counterexample.
