# Review 16, part 1: removal of `CH.Solvable` (Theorem 2.2, module M14), final state

Object: the working tree of the branch `solvable` against HEAD (e630310). The review of the plan (`rv15_M14.md`) was not used.

## Verdict

**Accept after small corrections.** The mathematics and the Lean are right: `theorem22` is a faithful form of Theorem 2.2 with (2.3), the eleven theorems lost exactly the hypothesis `Solvable`, all 83 main
results use only the three standard axioms, and the comparator accepts them. No blocker. The two major findings are texts: a wrong source path in an adapted file, and old statements in two blueprint documents.

## Findings

### Blockers

None.

### Major

**1. `CanonicalHomotopy/Solvability/ThreeWeight.lean`, lines 1–5 and 28–30: the source is named with a path that does not exist, and without its authors and licence.**
The docstring says `PaperLib/Analysis/SeveralComplexVariablesDbar/DbarNeumannCompactness/WeightedDbarSolvability.lean`. At commit da9b15a the file is in
`PaperLib/Analysis/SeveralComplexVariables/DbarNeumannCompactness/` (`VENDORED.md` has it right). This is the only file of `CanonicalHomotopy/` that contains adapted text of
others, and its header names only J. Ortega-Cerdà.
Fix, in the header (after the line `Authors:`):
```
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
```
and in the docstring:
```
The proof is adapted from `exists_weak_dbar_three_weight_two_region` of the repository
google-deepmind/formal-papers (The Formal Papers Authors, Apache 2.0 license; commit da9b15a), file
`PaperLib/Analysis/SeveralComplexVariables/DbarNeumannCompactness/WeightedDbarSolvability.lean`.
```

**2. `blueprint/M03_HilbertComplex.md` and `blueprint/M12_Boundary.md`: the statements still have the removed hypothesis.**
The README says that the blueprint contains the Lean statements. Places: M03 lines 334, 343, 390, 408, 458, 463, 483, 493, 504; M12 line 1081; and M03 lines 55–56 ("from the
hypothesis `Solvable`") and 339.
Fix: delete ` (hs : Solvable ρ α)` in the nine statements of M03 and ` (hs : Solvable ρ 1)` in M12. M03, line 56: "`K_α` is bounded by the closed graph theorem, from the theorem
`solvable` of M14 (existence of solutions; the estimate is not needed)." M03, line 339: "For `q+1`, `solvable` (M14) gives …".
In `blueprint/README.md`, module table, row M03, column "Depends": `M02` → `M02, M14`.

### Minor

**3. `lakefile.toml`: the library `PaperLib` cannot be built by its name.** `lake build PaperLib` fails: "no such file or directory … PaperLib.lean". `lake build`, `lake build CHSolution` and the comparator work, because they import the
modules one by one. Fix: in the `[[lean_lib]]` of `PaperLib` add `globs = ["PaperLib.+"]` (not tested, since I edit only this file), and build it once by its name.

**4. `README.md` line 24 and `blueprint/README.md` line 10: "with the constant 1/α" is said of `solvable_ball`, whose statement has no constant.** The bound is `IsCanonical.norm_le`
(also in the list of main results, and not named in the README).
Fix, README: "`theorem22`, `solvable`; for the ball also `solvable_ball`, by a different proof, and `IsCanonical.norm_le` (`‖K_α‖² ≤ 1/α`)".
Blueprint: "Ball: `solvable_ball`, by a different proof; it gives `‖K_α‖² ≤ 1/α` (`IsCanonical.norm_le`)".

**5. `README.md`, "Quality checks": two sentences describe the state before M14.**
(a) "15 proofs are still between 51 and 67 lines, mostly in `Boundary/` and `Adjoint/`". With the same count (lines of the proof, without the statement) there are now 21, up to 74
lines. The six new ones: `exists_isWeakDbar_of_levi_add` 74, `exists_sq_norm_pairing_le` 73, `exists_isWeakDbar_level` 70, `exists_isWeakDbar_of_forall_nat` 67,
`exists_le_re_betaMatrix` 53, `exists_minimal_isWeakDbar` 52.
(b) "The Mathlib style linters are on in `lakefile.toml`": only for the library `CanonicalHomotopy`, not for `PaperLib`, which has 25 proofs of more than 50 lines (the longest, 1009).
Fix: (a) "21 proofs of `CanonicalHomotopy/` are still between 51 and 74 lines, mostly in `Boundary/`, `Adjoint/` and `Solvability/`."
(b) add at the end of the item on linters: "The vendored files of `PaperLib/` keep the style of their source: these linters are not applied to them."
Before keeping "the Batteries environment linters report nothing", run them again on the new files. I did not run them.

**6. `formalization.yaml`: PaperLib, M14 and its reviews are missing.**
* `acknowledgements`. Fix: "Built on Mathlib and on Tau Ceti (hypergeometric functions, Jacobi polynomials, Sobolev spaces). The weighted L² estimate behind Theorem 2.2 comes from PaperLib,
  by The Formal Papers Authors (Google DeepMind), Apache 2.0; ten of its files are in PaperLib/ (see VENDORED.md). Verification used comparator."
* `automation.prompting_notes`, after "were done in a second wave, in the same order." Fix: add "The proof of Theorem 2.2 on a general domain (M14) came last; it removed the hypothesis
  CH.Solvable from six main results: CH.exists_isCanonical, CH.prop37, CH.exists_isGreen, CH.IsGreen.box_eq, CH.IsGreen.of_box and CH.theorem43_canonical_one."
* `review.reviewers`. Fix: add `- "Independent Claude agents (Theorem 2.2: plan, reviews/rv15_M14.md; result, reviews/rv16_part1_final.md)"`.
* `fidelity.divergences`, item 9 (differences in the proofs). Fix: add "Theorem 2.2 by the L² method of Hörmander and of Donnelly–Fefferman, instead of integral formulas;".

**7. `blueprint/M14_Solvability.md`: parts of it are still the plan, although `blueprint/README.md` (§2) says that M01–M14 "describe the proofs as they are".** Section 7 corrects
sections 2 and 3 without changing them, and two references are to `scratch/`, which is not in the repository.
* Line 5: "for every defining function `ρ`, …" → add "and for `f` with `‖f‖_{α+1} < ∞` (see §5)".
* Line 35: "`HilbertComplex` will import it" → "`HilbertComplex` (M03) imports it".
* Lines 74–75: "A copy of that file is the starting point; the source must be named in the header." → "`ThreeWeight.lean` is adapted from that file and names it."
* Line 81: delete "; compiled in `scratch/rv15/Checks.lean`".
* Line 85: "Steps 1–3, for fixed `k`, are compiled in `scratch/rv15/Transplant.lean` (710 lines; to be cut into lemmas of at most 100 lines)." → "Steps 1–3, for fixed `k`, are in `ThreeWeight.lean`."
* Line 93: "and the weight `W`" → "and the weight `φ`: for each `k` the factor `e^B` is removed first". Line 94: `∫_U |u|² e^{-W} ≤ (1+δ)I₀` → `∫_U |u|² e^{-φ} ≤ (1+δ)∫_U H e^{-φ}`, and
  "`u ∈ L²(U)` since `W ≤ 2B`" → "since `φ ≤ B`".
* Lines 109–114: replace by "Hilbert space `E = PiLp 2 (fun _ : Finset (Fin n) ↦ Lp ℂ 2 (volume.restrict U))`. `N ⊂ E`: the `h` of degree `q` with `∂̄(e^{φ/2}h) = 0` weakly on `U`; it is
  closed, because `h ↦ ∑_j ± ∫_U h_{J\j} e^{φ/2} ∂̄_jη` is continuous for each test function `η`. Let `w = u - e^{φ/2}P_N(e^{-φ/2}u)`. Then `∂̄w = f`, and `w ⊥` closed forms in `L²(e^{-φ})`."
* Lines 122–123 and 127–128: `H_F = e^{2ψ}(√H + √κ|u|)²` → `H_F = e^{2ψ}(H/(1-√κ) + √κ|u|²)`; step 6 → "`∫H_F e^{-φ-ψ} = Y²/(1-√κ) + √κX²`, `Y² = ∫H e^{ψ-φ}`. Hence
  `X² ≤ (1+δ)(Y²/(1-√κ) + √κX²)` for all `δ > 0`, and `(1-√κ)²X² ≤ Y²`, since `X < ∞` (`ψ - φ` is bounded on `U` and `u ∈ L²(U)`)."
* Then delete the first two items of section 7, and section 6 (the texts are now in the NOTEBOOK).

**8. `blueprint/M02_Adjoint.md`, lines 604, 616, 734: `IsWeakDbar.smooth_mul` no longer exists.** It is replaced by `IsWeakDbar.contDiffOn_mul`, which is more general. Fix: change the name, and in the statement
`{ζ} (hζ : ContDiff ℝ ∞ ζ)` → `(hζ : ContDiffOn ℝ ∞ ζ D)`; line 616: "for `ζ` smooth on `D`".

**9. `blueprint/M05_BallL2.md`, line 168.** "The estimate (2.3) itself … is not proved here" can be read as "not in the library". Fix: "… is not proved in this module; it is `theorem22` (M14)."

**10. Two docstrings speak of an assumption that no longer exists.** `HilbertComplex/Canonical.lean` line 49, "The projection on `𝒦_α` exists, without any assumption of solvability"; `Boundary/Theorem43.lean`
line 74 (and M12 line 1076), "no hypothesis of solvability is needed in this direction". They are true, but they suggest that other theorems have it.
Fix: "The projection on `𝒦_α` exists. This does not use Theorem 2.2." and "`(K_1 f)~|_b = K_b f̃|_b`. This direction does not use Theorem 2.2."

**11. Duplicates among the private lemmas of M14.**
* `betaMatrix_add_const`: `Solvability.lean` line 211 and `Hormander.lean` line 263, the same statement. Fix: remove `private` in `Hormander.lean`, delete the other.
* `isWeakDbar_mono` (`Solvability.lean` lines 165–180) proves again `setIntegral_mul_of_tsupport_subset` and `setIntegral_mul_dzbar_of_tsupport_subset` of `Hormander.lean`. Fix: put in `Hormander.lean`, after
  `isWeakDbar_iff_integral`, this lemma (compiled in `scratch/rv16/Mono.lean`), and delete the old one:
  ```lean
  /-- A weak equation restricts to smaller sets. -/
  theorem IsWeakDbar.mono {D : Set (Fin n → ℂ)} (h : IsWeakDbar D u f) (hUD : U ⊆ D) : IsWeakDbar U u f :=
    isWeakDbar_iff_integral.2 fun η h1 h2 h3 ↦
      isWeakDbar_iff_integral.1 h η h1 h2 (h3.trans hUD)
  ```
* `sq_norm_sum_mul_conj_le` (`DonnellyFefferman.lean` line 233) is `sq_norm_formInner_one_le` (`Curvature.lean` line 213) after `formInner_one`. Fix: make the second one public and use
  `by simpa only [formInner_one] using sq_norm_formInner_one_le x y` for the first.

**12. Useless hypotheses and conclusions.**
* `locallyIntegrableOn_of_memLp_two` (`DonnellyFefferman.lean` line 52) does not need `hU : IsOpen U`. Fix: the proof
  `locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable one_le_two)`, the same term that `Hormander.lean` uses, and no `hU`.
* `ThreeWeight.exists_weak_dbar_three_weight`: the conclusions `ContinuousOn φ₁ U` and `∀ z ∈ U, W z ≤ φ₁ z` are dropped (`-, -`) by its only user, `exists_three_weight`. Fix: delete them there and in the pattern, and
  "and at least `W`" in the docstring.

**13. Names and docstrings in `Solvability/`.**
* `memLp_and_integral_le_of_weighted_open` (`Hormander.lean` line 458) has no bound of an integral in its conclusion. Fix: `memLp_of_weighted_open`.
* `exists_sq_norm_pairing_le` (`Curvature.lean` line 289): "The right-hand side is `t^{1-α}` times the integrand of `‖f‖²_{α+1}`". The right-hand side also has the factors `C` and `levi`, and `model` is only comparable
  to the integrand. Fix: "The factor `model ρ 2 z f` is `t^{1-α} model ρ (α + 1) z f`, and `model ρ (α + 1)` is comparable to the integrand of `‖f‖²_{α+1}`."
* `Solvability.lean` line 247: two blank lines together. Fix: leave one.

**14. `CanonicalHomotopy/Defs.lean`, module docstring: "It is copied verbatim into `CHChallenge.lean`".** The new generator copies only the definitions that the statements use: `opMB` is not in the challenge file. The 86
others are there with the same text. Fix: "The definitions that the main theorems use are copied into `CHChallenge.lean`, so it must stay free of project imports."

**15. `.gitignore`: `scripts/__pycache__/` is untracked and not ignored.** `git add scripts` would publish compiled files. Fix: add the line `__pycache__/`.

Optional: the table of the README can say "for `‖f‖_{α+1} < ∞`" in the row of Theorem 2.2; now it is said only under "Hypotheses and limits", just below.

## What was checked, and how

### 1. Statements
* **Theorem 2.2** against the scan (p. 250) and `mats2.tex` line 418: "Suppose that α > 0. For any ∂̄-closed (0,q+1)-form f in L²_loc there is a form u such that ∂̄u = f, and ‖u‖²_α ≤ C‖f‖²_{α+1}".
  `theorem22` has: every defining function, every `n`, `α > 0`, every `q`; `C` is chosen before `q`, `f` and `u`; `u` of degree `q`, in `L²_α`; the equation in the sense of distributions; `ip ρ α u u` is the paper's
  `‖u‖²_α`, with the constant `Γ(n+α)/(2ⁿπⁿΓ(α))`. The inequality cannot hold by the convention that the integral of a non-integrable function is `0`: `MemL2` is a hypothesis for `f` and a conclusion for `u`.
* **Not vacuous.** Compiled in `scratch/rv16/Checks.lean`: the instance for the ball of every dimension, and, for every defining function, that `∂̄v` satisfies the hypotheses on `f` when `v` is smooth up to the boundary.
* **What is left out** is only the case `f ∈ L²_loc`, `‖f‖_{α+1} = ∞`. This is said in the docstring, README (limits), yaml (scope and item 3), blueprint README, M14 §5 and N-14. N-122 refers only to the estimate. The
  challenge file has no docstrings for theorems.
* **`solvable`** proves `Solvable ρ α` for the unchanged definition: `Defs.lean` is identical to HEAD. The unfolded statement was compiled with `Iff.rfl`.
* **Lost hypothesis**: the output of `check_statements.py HEAD .` was read line by line. The eleven theorems of the list keep their names, and the only difference is the binder `(hs : Solvable ρ α)` (`ρ 1` in
  `theorem43_canonical_one`). No `variable`, `include` or `omit` changed.
* **Other public statements**: the script reports 12 differences. The twelfth is the removal of `IsWeakDbar.smooth_mul` (finding 8); it is not a main result. In the challenge file only `theorem22` and `solvable` are new, and six theorems lose `hs`.
* `challenge.json`, `config.json` and the yaml have the same 83 names; each file named in the yaml contains its theorem; `literature_dependencies` is left only for the two theorems with `SolvableB`.

### 2. Lean
* `scratch/rv16/Ax.lean` (by `scripts/lbuild --file`; run again at the end): the 83 theorems depend exactly on `propext`, `Classical.choice`, `Quot.sound`.
* No `sorry`, `axiom`, `native_decide`, `set_option`, `nolint`, `unsafe` or `implemented_by` in `CanonicalHomotopy/`, `PaperLib/`, `CHSolution.lean` or the lakefile.
* `scripts/lbuild CanonicalHomotopy PaperLib CHChallenge CHSolution`: no warning except the 83 `sorry` of the challenge file; the only error is that of finding 3.
* `comparator/last_run.log`, a run of the authors that ended during this review with the present files: "Lean default kernel accepts the solution. Your solution is okay!".

### 3. `PaperLib/`
* The 42 files of the local copy of `PaperLib` and its `LICENSE` have the git hashes of commit `da9b15ab…` on GitHub. So the commit is right. The licence is Apache 2.0; the repository has no `NOTICE` file and
  its files have no copyright header, so nothing had to be kept from them.
* `diff` file by file: five of the ten files are identical and five differ, as `VENDORED.md` says; the five carry the notice.
* In `CompoundBridge`, `SmoothExhaustion`, `WeylRegularity` and `WeightedSpace` the differences are the notice, imports, the module docstring and whole deleted blocks. A script compared each declaration that is kept with the
  original: no difference in 222 declarations of the nine files other than `CompoundApriori`.
* The deleted declarations (12, 4, 16 and 3) all need files that are not copied, directly or through another deleted one, or are private lemmas used only by those. The text of `VENDORED.md` is true.
* `CompoundApriori`: the changes are the ones described (`a`, `b`, `hab`, with `0 ≤ a` and `0 ≤ b`; `4` → `2b`; `2` → `a`), and `compound_three_weight_curvature_est` is removed.
* `PaperLib` is imported only by `Solvability/Hormander.lean` and `Solvability/ThreeWeight.lean`. No axiom is copied.

### 4. Texts
All lines with "Solvable", "solvab", "2.2", "(2.3)", "smooth_mul", 81/83 and M13/M14 in README, yaml, NOTEBOOK, blueprint and docstrings were read. The count 83 is right everywhere. N-14 and N-122 are right. The remark in M14 §0 on the constant
(`Cb² - 2b + 1 < α`, best `b = 1/C`, `α > 1 - 1/C`) was computed again and is right.

### 5. Quality
Every public declaration of `Solvability/` and `Solvability.lean` is used at least once outside its own proof, except the main result. The mathematics of the four parts was read: no use of a bound that depends on `s` in the final constant
(`C₀((1-√κ)²)⁻¹`, `κ = 1/(α+1)`), no division by `|∂̄ρ|²` (critical points of `ρ`), and the absorption uses `X < ∞`, which holds since `X` is a real integral of an integrable function (`hiX`).

Not checked: the Batteries environment linters; the changes in `scripts/`, except the use of `check_statements.py`.
Files of this review: `scratch/rv16/` (`Ax.lean`, `Checks.lean`, `Mono.lean`, `decl.py`).

## Applied

All findings 1–15 were applied. The files before the changes are in `scratch/before_rv16/` (local).

1. `ThreeWeight.lean`: authors and licence of PaperLib in the header and the docstring; the source path is corrected.
2. M03 (nine statements and two sentences) and M12 (one statement, and "(hs, h0)" in one proof): `hs` removed; blueprint README, row M03: depends on M02, M14. The eleventh theorem,
   `IsCanonicalAdj.isClosedL2`, has no statement with `hs` in the blueprint. Also one sentence of M09 ("Theorem 2.2 is not used").
3. `lakefile.toml`: `globs = ["PaperLib.+"]`; `scripts/lbuild PaperLib` and the default build work.
4. `README.md` and blueprint README: the constant `1/α` is now said of `IsCanonical.norm_le`; the row of Theorem 2.2 has "for `‖f‖_{α+1} < ∞`" (the optional point).
5. `README.md`, "Quality checks": new numbers from `scripts/long_proofs.py 50`, which counts whole declarations: 54 declarations of `CanonicalHomotopy/` have more than 50 lines, the longest 86
   (so the numbers differ from the 21 and 74 above, which count proofs only). The linter sentence names the library. `#lint in CanonicalHomotopy` passes (14 linters, 0 errors).
6. `formalization.yaml`: the four additions.
7. `blueprint/M14_Solvability.md`: sections 1–4 describe the proofs as they are in Lean; no reference to `scratch/`; the NOTEBOOK and implementation sections are gone.
8. M02: `IsWeakDbar.contDiffOn_mul` with `ContDiffOn ℝ ∞ ζ D`.
9. M05: "not proved in this module; it is `theorem22` (M14)".
10. The two docstrings (also the copy in M12).
11. `betaMatrix_add_const` and `sq_norm_formInner_one_le` are public and used; `IsWeakDbar.mono` is in `Hormander.lean` and replaces `isWeakDbar_mono`.
12. `locallyIntegrableOn_of_memLp_two` without `hU`; two conclusions of `exists_weak_dbar_three_weight` deleted.
13. `memLp_of_weighted_open`; the docstring of `exists_sq_norm_pairing_le`; the blank line.
14. `Defs.lean`: the module docstring.
15. `.gitignore`: `__pycache__/`.
