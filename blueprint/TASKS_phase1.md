# Phase 1: blueprint authors (A–F) and paper auditor (P)
Everyone: read `GUIDE_blueprint.md` and `README.md` first. You work alone in your worktree `../wt-ch/bp-<X>` on branch `bp/bp-<X>`. `/data/lean/papers-lean/MR1675972/scratch/numerics` holds
the coordinator's checks (read only; copy what you need into your own `scratch/`). Never edit `Defs.lean`, `README.md` or the pinned statements; report problems.
Do the spikes first, commit often, build with `scripts/lbuild CanonicalHomotopy.<File>`: builds are serialized, so build single modules, not the whole library.
Delete from `Statements.lean` the statements you move to your files. Cite Mathlib/Tau Ceti lemma names only after grepping them.
* **A**: M01 Fibre, M02 Adjoint. Spikes: change of frame for `formInner` (Cauchy–Binet); the space `L2 ρ α`. M02 is the API for everybody: write its interface first and commit it.
* **B**: M03 HilbertComplex, M09 UpDown. Spike: `prop41_i` (fibre integral, constants).
* **C**: M04 PolyForms, M05 BallL2. Spikes: (H3), spectral gap (finite-dimensional symmetric operator, triangular, eigenvalues in the list ⇒ lower bound).
* **D**: M06 Regularity. Spikes: (R2), (R4), the transfer lemma to `EuclideanSpace`.
* **E**: M07 BoundaryKernel, M08 InteriorKernel. Spikes: the identity for ∂̄*κ, general q; the fibre integral m_{γ,j,k} as a hypergeometric function.
* **F**: M10 DDbar, M11 Remarks. Spikes: existence and uniqueness behind `opK`, `opQ`; `theorem63_c1`, `theorem63_c2` from Prop 6.2 and the homotopy formula. State the claims of Remarks 2 and 4
  after checking them.
* **P**: read the whole printed paper against the scan (render pages with pdftoppm) and list every mistake, typo, gap, unproved claim, ambiguity and possible simplification in `NOTEBOOK.md`:
  number N-xx, page, printed text, correction, justification, type (erratum/gap/typo/clarification/simplification), checked how. Verify each by hand or computation; list rejected candidates too.
  Candidates found by the coordinator, to be verified and not taken on trust: Γ(α) at α = 0 in Thms 5.1, 5.2; m' on p. 263 (index of m); the factor in h^b at q = 0 and the sign of the log;
  Remark 4, n = 1, sign of ζ-z; Remark 3, Ω_{n-q} for (0,q+1)-forms and c_q; missing factor n+α after (6.2); labels (6.4)/(6.5) and signs in the proof of Thm 6.3; orthogonality in degree 0 in
  the proof of Thm 6.1; Lemma 3.5 for general P with the anisotropic norm; the sketch of Thm 5.2; missing d·ζ and factors in the formula for the kernel on p. 263; "Theorem 4.1", "Proposition 7.1",
  "Proposition 6.5", "(5.1)" as cross references; (5.4) unlabelled; simplification: polynomial Hodge theory of the README. Then make `fixed/original.tex`: `literature/mats2.tex` changed to agree with the *print*
  (local file, gitignored; do not commit it), compiling with pdflatex, and list the preprint/print differences in `reviews/preprint_vs_print.md`.
