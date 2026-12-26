# rv22: referee report on the module `Omitted` (M16), final form

Reviewed: `CanonicalHomotopy/Omitted/*.lean` (18 main theorems, `Omitted/Defs.lean`), `blueprint/M16_Omitted.md`, and the changes in README, NOTEBOOK (N-14, 26, 69, 81, 82, 132), `blueprint/README.md`,
`formalization.yaml`, `CHChallenge.lean`, `comparator/`. Compared with the printed pages 247, 250, 253, 261–265, 270. The report on the plan (rv21) was read only after the statements had been judged.

**Verdict: accept.** No blocker, no major, 8 minors. No statement was found false, vacuous or true through a junk value.

## Verdict per part
| Part | Statements | Remarks |
|---|---|---|
| A `theorem22_loc` | right | Theorem 2.2 as printed; one `u` has all the properties; `C` is chosen before `q` and `f` |
| B `lemma35`, `lemma35_printed_false` | right | the forms are in `L²_α`, so `ip` is not a junk `0`; in B2 this is part of the conclusion |
| C `pqDensity_ofForm`, `remark1_*` | right | exponent `n-p-q+α` is a real subtraction; `ℓ > n-q` with `q` the degree of `u`, as printed |
| D `remark6_*` | right, corrected by N-81, N-82 | see m3 for `q = n` |
| E `lemma53_*`, `opHBdry_lift`, `isSmoothB_opHBdry`, `integrableOn_kernelH` | right | α > 1 as on p. 262; `n ≥ 1` where necessary for the proof |
| G `estimate14_ball` | right | both integrals converge in the conclusion; `C` depends only on `n` |
| Documents | right, except m1, m2 | 102 theorems in the README, the yaml file and the comparator list |

## 1. Fidelity: what was checked
* **Metric.** `Ω⁻¹` is the Gram matrix of the `dz̄_j`, its conjugate that of the `dz_j`; so `pqFormInner` is right. `2ⁿ det` is the density of `Ωⁿ/n!` and of `ωⁿ/n!`. On `D`, `-ρ > 0`: no `rpow` or `log` at 0.
* **`remark1_norm`** has no hypothesis on `α`. It is an equality of the same integral, so it is also true, and harmless, for `α ≤ 0`.
* **`lemma35`** covers `α = 1` and gives test forms, which is stronger than `f_j ∈ 𝓔_*`. **`lemma35_printed_false`**: `dbarStarBall c` on `Form 1` is `-r∂_z + cz̄`, of order one with smooth coefficients;
  `f` is smooth in the disc, so `𝒫f = 0` holds in every sense. It contradicts the printed lemma for every `α ≥ 1`.
* **`mInt`** has the constant of p. 263 (`γ+1`, that is `α-1` for `γ = α-2`) and converges for `γ > -1`. For `|a| < 1` both bases have positive real part: principal powers and logarithms are the right ones.
* **`remark6_phi`**: `Φ`, `Φ'` are determined on `[0,1)` by the clauses with the integrals, so the existential statement loses nothing. The coefficient of `log(1-x)` is 1, so "`Φ` will involve a logarithm" is proved.
* **`remark6_dm`** is the derivative in `ζ`; `ζ ≠ z` is necessary (`|a| = 1` on the diagonal).
* **`remark6_jacobi`**: Euler gives `β = 1-n` in both terms. Checked by hand and numerically (`n = 2, 3, 4`, `1 ≤ q ≤ n-1`, errors below 10⁻¹⁵); also `Φ` and `Φ'` as integrals against the series.
* **`remark6_kernel`** has the constants and the signs of (5.3) (`kernelInt`). For `J = univ` both sides are 0, and the docstring says so.
* **`estimate14_ball`**: `dbarRho` of the ball is `z`; surface measure on the left and Lebesgue measure on the right (N-09). For `n = 0` the statement is trivial.
* **Edge cases.** `n = 0`: excluded by `0 < n`, or trivial. `q = 0`: separate case, with the sign of N-69; `(#J-1)!` is used only for `#J ≥ 1`. `q = n`: `m = α-1 > 0`, included in `kernelH`.

## 2. The operator `H'_α`
* `kernelHBdry` is `h^b_α` of p. 261: `m = α+n-q-1`, `(dz̄·dζ)^q = q! ∑ dz̄_J⊗dζ_J` and `1/q` give `(q-1)!Γ(m)/Γ(n+α)`; `-log x` at `q = 0`. `opHBdry` is 0 for `J = univ`, as the sum on p. 261 stops at `q = n-1`.
* With `(n+1, α-1)` in place of `(n, α)` one gets `m = α+n-q-1`, `Γ(n+α)` and `q ≤ n`: the operator on the sphere of `ℂⁿ⁺¹` of p. 262.
* `opHBdry_lift` is therefore the definition of the paper: `(H'_αf)~ = H̃^b_{α-1}f̃` as tangential forms. It is not vacuous: `bdryMeasure` exists for every defining function (`exists_isLevelMeasure`), and `f ↦ f̃|_b` is injective.
  The kernel `kernelH` is thus proved, not only computed, and `remark6_kernel` is a second, independent check of its constants.
* `kernelH` is the display on pp. 264–265 with `c_{n,q,α} = Γ(m)/(qΓ(n+α))`, that is `(q-1)!Γ(m)/Γ(n+α)` after `(dz̄·dζ)^q = q! ∑ dz̄_J⊗dζ_J`; second constant `m/α`, and `c_{n,0,α} = -((α-1)/π)Γ(m)/Γ(n+α)`.

## 3. Code
* Axioms of the 18 theorems: `propext`, `Classical.choice`, `Quot.sound`. All constants that they use were collected, with the values of the theorems (90,017 constants): none has "windingNumber" or "Contour" in its name.
  So no result goes through `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber`.
* No `sorry`, no `set_option`, no `have _ := h`. The linter for unused arguments finds nothing in the 216 theorems tested, private ones included. No proof has more than 50 lines. The uses of `show` are harmless.
* `CHChallenge.lean` contains the 18 statements and the 14 definitions word for word. `comparator/last_run.log` is a run with all 102 names and ends with "Your solution is okay!". No Lean file of the library is newer than this run.

## 4. What is left out
* **(1.4) on general `D`.** Honest: it is a quoted theorem, an `L¹` estimate that the `L²` methods of M14 and M15 do not give, and a search by the usual names of these formulas in Mathlib, Tau Ceti and PaperLib
  gives nothing for `∂̄` in several variables (only one-variable kernels and support functions of convex sets). Only the wording is too strong (m2).
* **Remark 5.** Right. The paper prints two sections `S`, but the kernels and the verification are in [9], [11], [16] and the preprint [6]. The remark that it is false for `n = 1` (N-67) is right.

## Findings
**m1 (minor). A sentence that is no longer true.** README, table of the folders: "`Defs.lean` contains every definition used in the main statements"; the module docstring of `Defs.lean` says the same; `blueprint/README.md`, end of section 1: "Definitions: `Defs.lean`".
The new statements use `Omitted/Defs.lean`, and `kahlerMatrix` from `Adjoint/Divergence.lean`. *Repair*: "`Defs.lean` contains the definitions used in the main statements; those of the results of M16 are in `Omitted/Defs.lean`
(and `kahlerMatrix` in `Adjoint/Divergence.lean`)"; the same in the other two places.

**m2 (minor). (1.4) on general `D`: a claim stronger than what is known.** README: "it needs integral formulas that no Lean library has"; `blueprint/README.md`: "it needs the integral formulas of […], more than 6,000 lines".
That every proof needs them is not shown, and 6,000 is an estimate. *Repair*: "the known proofs use integral formulas, which we did not find in any Lean library" and "the known proofs use …; estimate: more than 6,000 lines".

**m3 (minor). Remark 6, first sentence, is not true for `q = n`, and this is not recorded.** The paper says "for `q > 0`, `h^q_α` can be expressed in terms of Jacobi polynomials"; by N-132 the degree `q = n` occurs. For `n = q = 1`, `α = 2` the first integral is
`F(1,1;2;x) = -log(1-x)/x`, not a rational function. The Lean statement has the right range `1 ≤ q ≤ n-1`. *Repair*: add to N-132 "The first sentence of Remark 6 holds for 1 ≤ q ≤ n−1 (`remark6_jacobi`); for q = n = 1, α = 2, F(1,1;2;x) = −log(1−x)/x",
and in `blueprint/README.md`, row of Remark 6, "Jacobi polynomials for 1 ≤ q ≤ n−1".

**m4 (minor). Docstrings in `KernelHSmooth.lean`.** `opHBdry_lift`: `TangEq` is equality almost everywhere on the sphere; write "as tangential forms, almost everywhere on the sphere of `ℂⁿ⁺¹`". `isSmoothB_opHBdry`: a reader cannot see that the integrals converge
for `|z| = 1`; add "The integrals converge for `|z| = 1`: `Kernel.integrableOn_ballW_hbScalar_mul`."

**m5 (minor). Duplicated lemmas.** Repairs 1–4 were elaborated in scratch files that import the whole library, not in place with the changed imports.
1. `KernelDerivative.lean`, `integral_log_add` (about 40 lines) repeats `Kernel.integral_fibre_log_add` of `KernelHBound.lean`. *Repair*: import `KernelHBound`; the proof becomes `rw [Kernel.integral_fibre_log_add hα _ _ ha, integral_log_eq_phiSeries n hα ha]`.
2. `KernelDerivative.lean`, `hyp_contiguous` (about 30 lines) is `Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul` of Tau Ceti. *Repair*: rewrite with `← Complex.Gamma_mul_regularizedGaussHGFun hc` (twice), `← … hc1`, `Complex.Gamma_add_one c hc0`,
   then `field_simp` and `linear_combination Complex.Gamma c * h`.
3. `Reflection.lean`, private `contDiff_nsq`, repeats the public `CH.contDiff_nsq` of `Regularity/Approx.lean`. *Repair*: delete it.
4. `Reflection.lean`, `closure_domBall` (8 lines) is the set form of `Kernel.mem_closure_dom_iff` of `BoundaryKernel/Geometry.lean`. *Repair*: the proof becomes `Set.ext fun _ ↦ mem_closure_dom_iff`.
5. `isBidegree_ofForm` is private in `Remark1.lean` and in `HenkinSkoda.lean`; `absASq_mem` is in `KernelDerivative.lean` and in `KernelHBound.lean`. *Repair*: keep one public copy of each.
6. The name `kForm` is used for two different things (`KernelDerivative.lean`, private, and `FibreH.lean`). *Repair*: rename the one in `FibreH.lean`, for example `liftKernel`.

Not a duplicate: `dz_comp_ofReal` (`FibreLog.lean`, complex values) generalizes `dz_ofReal_comp` (`Fibre/Wirtinger.lean`, real values); one line in its docstring would help.

**m6 (minor). Format.** `KernelDerivative.lean`, end of `sum_dz_kernelH_zero`: a line that contains only a comma after `Nat.factorial_zero`. Join the three lines.

**m7 (minor). Blueprint not in step.** `M16_Omitted.md`, table, part E: the files `FibreH.lean` and `Reflection.lean` are missing, and so are `isSmoothB_opHBdry`, `integrableOn_kernelH` (part E) and `pqDensity_ofForm` (part C); the column "Lines (estimate)" (E: 1200) is far from the
result (about 2,500) and can go. `M14_Solvability.md`, section 5: add "see `theorem22_loc`, M16". `blueprint/README.md`, section 2: "M01–M15" → "M01–M16".

**m8 (minor). Records of the review.** `formalization.yaml`, `review`: add rv21 (plan) and rv22 (result) to the list of reviewers, and break the long lines in `scope` and in item 3 of `divergences`. NOTEBOOK, last paragraph ("Independent check"): it names only the first three reports, and N-132 is newer;
add "N-132, and the Lean references in N-14, 26, 69, 81, 82: `rv22_…`".
