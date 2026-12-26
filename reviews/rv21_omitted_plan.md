# rv21: referee report on the plan M16 (omitted results) and its Lean statements

Reviewed: `blueprint/M16_Omitted.md`; all statements of `CanonicalHomotopy/Omitted/*.lean` with `Omitted/Defs.lean` (version in which `kahlerMatrix` comes from `Adjoint/Divergence.lean`), against the printed
paper (pp. 247, 250, 253, 261–265 read in the scan) and NOTEBOOK N-14, 26, 55, 67, 69, 70, 72, 81–83. No Lean file was built for this review; all statements were read, none was elaborated.

## Verdicts
| Part | Mathematics (blueprint) | Lean statements |
|---|---|---|
| A, Theorem 2.2 for `L²_loc` | accept | accept |
| B, Lemma 3.5 | accept | accept |
| C, Remark 1 | accept | accept |
| D, Remark 6 | accept (one claim of Remark 6 is missing, m1) | accept |
| E, Lemma 5.3 | **accept after corrections (M1, M2)** | accept: true also for `J = univ` |
| G, (1.4) in the ball | accept | accept (docstring and name, m3, m4) |

No blocker. Two majors, both in the blueprint, part E, both about degree `q = n`. No Lean statement was found false, vacuous or true through junk values.

## Major
**M1. `H'_α` is not `0` on `(0,n)`-forms** (blueprint, first paragraph of E: "and `0` on `(0,n)`-forms, `k^q`, `h^q` having `q ≤ n-1`").
The paper defines `H'_α` by `(H'_αf)~ = H^b_{α-1}f̃` on the sphere of `ℂⁿ⁺¹`, where `h^b` has the degrees `q ≤ (n+1)-1 = n`. So `h^n_α` exists (`m = α-1 > 0`) and is not `0`. The Lean definition `opH` is right (no case `J = univ`);
the blueprint contradicts it, and with the convention of the blueprint `opHBdry_lift` would be false for `q = n`.
*Checked* (`scratch/rv21/check_top.py`): `h_{J,K}(ζ,z) = conj h_{K,J}(z,ζ)` and the kernel form of `opHBdry_lift` (with `opM`, `kernelHBdry`, `kernelH`, `sgn` as in the Lean files), for `n = 1, 2, 3` and **all** `0 ≤ q ≤ n`, at
one random point for each `n`, `α = 1.7`: errors below `10⁻¹⁴`, values of size `0.1`–`0.9`.
*Repair*: in E replace "`0 ≤ q ≤ n-1`" by "`0 ≤ q ≤ n`" and delete the sentence. Only the *proof* of E3 (Jacobi polynomials) uses `q ≤ n-1`; see m13 for the statement.

**M2. The bound in E1.3 is proved only for `q ≤ n-1`, and the argument fails for `q = n`** (needed by `integrableOn_kernelH` and by Fubini in `lemma53_symm`).
"Euler's transformation gives `(1-x)^{-(n-1)}` times a function bounded on `[0,1)`" uses that `F(α-m, α-q; α; x)` is a polynomial, `α-m = q+1-n ≤ 0`. For `q = n` it is not a polynomial, and for `q = n = 1` the claim is false:
`F(α-1,1;α;x) = ∑_k (α-1)/(α-1+k) x^k ~ -(α-1)log(1-x)`. The machinery of `hyp_eq_jacobiAt` does not apply to `q = n` either. The final bound `≤ C(1-x)^{1/2-n}` is true in all cases.
*Repair*, one argument for all `q` and for `Φ`, without Euler, D4 or Jacobi polynomials: all the series have coefficients of one sign and, for `n ≥ 1`, `k ≥ 1`,
  `(m)_k(q)_k/((α)_k k!)`, `(m+1)_k(q)_k/((α+1)_k k!)` (`1 ≤ q ≤ n`), and `(m)_k/(k(α)_k)` (`q = 0`) are all `O(k^{n-2})`, while `(n-1/2)_k/k! ~ c k^{n-3/2}`.
So each coefficient is `≤ C (n-1/2)_k/k!`, and `∑ (n-1/2)_k/k! x^k = (1-x)^{1/2-n}`. (Ratios checked for `n ≤ 3`, `0 ≤ q ≤ n`, `k ≤ 10⁴`: at most `2`, `scratch/rv21/check_D.py`.) The rest of E1.3 is right for `q = n`: the powers of `|A|` are
`m+q = α+n-1` and `m+1+q = α+n`.

## Minor
**m1. Remark 6, first sentence, is neither stated nor in the list "Left out".** "For `q > 0`, `h^q_α` can be expressed in terms of Jacobi polynomials in the same way as `k^q_α`." It is true for `1 ≤ q ≤ n-1` (for `q = n` not, see M2). Either list it, or add
(from Euler and `jacobiAt_eq_hyp`; `β = 1-n` instead of `-n`), with `x = ‖a‖²`, `M = n-q-1`:
```lean
theorem remark6_jacobi {q : ℕ} (hα : 1 < α) (hq : 1 ≤ q) (hqn : q + 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) :
    mInt (α - 2) (α + n - q - 1) q a = (((1 - ‖a‖ ^ 2) ^ (n - 1))⁻¹ * ((n - q - 1).factorial /
      (ascPochhammer ℝ (n - q - 1)).eval α) * jacobiAt (n - q - 1) (α - 1) (1 - n) (‖a‖ ^ 2) : ℝ) ∧
    mInt (α - 1) (α + n - q) q a = (((1 - ‖a‖ ^ 2) ^ (n - 1))⁻¹ * ((n - q - 1).factorial /
      (ascPochhammer ℝ (n - q - 1)).eval (α + 1)) * jacobiAt (n - q - 1) α (1 - n) (‖a‖ ^ 2) : ℝ)
```
(checked numerically for `n ≤ 5`, `scratch/rv21/check_jacobi.py`; not elaborated). It would also give the bound of E1.3 for `1 ≤ q ≤ n-1`.

**m2. `n = 0` in part E.** The statements are true, but the proofs do not cover it: the ball is one point, the diagonal `ζ = z` has positive measure, `|a| = 1`, `(1-x)^{1/2-n} = 0` in Lean, and D2 (`|a| < 1`) does not apply. `lemma53_smooth` is trivial, `lemma53_symm`
needs only that the constant `∫(1-|τ|²)^{α-2}log(1-τ)(1-τ̄)^{1-α}` is real (`τ ↦ τ̄`), but `opHBdry_lift` needs a separate computation on the circle. *Repair*: treat `n = 0` separately, or add `(hn : 0 < n)` to `opHBdry_lift` (and, if wanted, to
`integrableOn_kernelH`, `lemma53_symm`); the paper has `n ≥ 1`, nothing is lost.

**m3. Part G: names and claims do not agree.** The blueprint has `estimate14_smooth` and `estimate14`; the Lean file has only `estimate14_ball`. The end of G2 says "so this is (1.4) for forms without pointwise boundary values": G2 bounds `ℓ∫r^{ℓ-1}|u|`
uniformly in `ℓ`, it does not give boundary values of `u`. Write "a substitute for (1.4)", do not name it `estimate14`, and mark it optional in the table.

**m4. `estimate14_ball`, docstring.** Add that the left integrand is continuous on the sphere, a finite measure space, so that the left integral is not `0` by convention (or add `Integrable (…) (sphereMeasure n)` to the conclusion, next to the `IntegrableOn` of
the right side). Say also that `C` depends only on `n` and that the general case (`f` not smooth up to the boundary) is not claimed.

**m5. `lemma53_symm`, docstring.** The existence of the integrals is justified by `lemma53_smooth`, which is in a later file and may be left out by the plan. The bound of E1 with Fubini gives it directly. *Repair*: add to the conclusion
`IntegrableOn (density (rhoBall n) α (opH α f) φ) (dom (rhoBall n)) ∧ IntegrableOn (density (rhoBall n) α f (opH α φ)) (dom (rhoBall n)) ∧ …`, or change the sentence. Say also that forms of degree `n` are included.

**m6. `LocalSolvability.lean`, module docstring**: "on every domain" → "on every smoothly bounded strictly pseudoconvex domain `{ρ < 0}`".

**m7. A.1.** `exists_isPshExhaustion_sublevel` is stated for `{ρ < -t}`, `t > 0`, not for `D` itself. The inequality for `Ψ = -A log(-ρ)` on `D` (`t = 0`) is the same computation (`levi_logWeight`, `exists_le_levi`), but it is a new lemma; say so.

**m8. E2.3.** The formula "`A' = A(1-āθτ'‾…)`" is unfinished. With `ζ' = (ζ,√r_ζ τ)`, `w = (z,√r_z θ)`: `Ā' = Ā(1 - aθτ̄)`, `A' = A(1 - āθ̄τ)`. The rest agrees with the numerical check.

**m9. E2.2.** `ContDiffOn.parametric_integral` needs a compact set and joint smoothness on `u × 𝔹̄`: true, as `(w,ζ) ↦ ψ(U_wζ)` maps `u × 𝔹̄` to `𝔹̄`. The remark on "the phase of `g`" can go. The lemma `Convex.contDiffOn_integral_smul_of_contDiffOn` of Tau Ceti
allows a real integrable factor, so real and imaginary part of `g(·,z₀)r^{α-2}` are enough (two parts, not four).

**m10. `remark1_estimate`.** `C` may depend on `q` (`q` is fixed before `C`); the docstring writes `C_ℓ`. Say "`C` depends on `ρ, ℓ, q`". One `C` for all `q` with `n - q < ℓ` is also true: only `q ≤ n-1` matters.

**m11. `lemma35_printed_false`.** The proof works for every `α > 0`; `1 ≤ α` is there because the paper assumes it. No change necessary.

**m12. "Left out" list.** M16 names only (1.4) for general `D` and Remark 5. The table of `blueprint/README.md` has more items that stay open: (5.6), (5.7), (5.9), the kernels `p_b`, `s_b`, items of pp. 251, 254, 258, 267, 268, 270. One line that refers to them is enough.

**m13. `remark6_kernel`: the hypothesis `hJ : J ≠ univ` is unnecessary.** For `J = univ` both sides are `0` by degree: every term of `kernelInt` has degree `n+1`, and on the right `K.erase j ≠ univ` for `j ∈ K`, where `kernelH α univ w z` is `0` for every `w`.
*Repair*: drop `hJ` and treat `J = univ` first, or keep it and say in the docstring that it is the range `q ≤ n-1` of (5.3).

## What was checked, part by part
* **A.** The weight is right: `D^{k₀+k+2}` is relatively compact, so `M_k < ∞`; every value of `Ψ` is `≥ k₀+1`, so the slices `[k₀+k+1, k₀+k+2)`, `k ≥ 0`, cover `D` and `χ' ≥ 1` everywhere; `e^{-M_k}I_k ≤ 2^{-k}`. Curvature: the `χ''` term is `≥ 0`, and
  `∑_K∑_j|v_{jK}|² = ∑_J #J|v_J|²`, `#J ≥ 1` on the support of `f`. The hypotheses of `exists_isWeakDbar_of_levi` hold on `D_k` (`φ` bounded and smooth there), and the bound `2∫_D|f|²e^{-φ}` does not depend on `k`. If `‖f‖_{α+1} < ∞` one uses `theorem22`, so one `u` has all
  properties, as the Lean statement demands. `n = 0`: `f = 0`. `C` is chosen before `q` and `f`.
* **B1.** `(φ,a)+(∂̄φ,b) = 0` for test forms is the hypothesis of `prop34` with `f := b`, `g := -a`; the pairing in `IsAdjointDbar` with `u = f`, `v = g` gives `(f,-a) = (g,b)`. `prop34` does not use Lemma 3.5. The four forms in the statement are in `L²_α`, so no junk value.
* **B2.** For `n = 1`: `dbarStarBall c` is `-r∂_z + cz̄`, `𝒫f = 0`; weights `2r^α` and `2r^{α-1}`; `α-2c = -1/2`, `2c-1-α = -1/2`, `2c-α = 1/2`, all `> -1`; `∫r^{c-1}(𝒫g)z = ∫r^c g₁` checked by parts (boundary term `0`, `c > 0`). `ε > 0` excludes trivial cases; the two `MemL2` in the
  conclusion exclude junk values.
* **C.** `ω⁻¹ = rΩ⁻¹`, `⟨,⟩_ω = r^{p+q}⟨,⟩_Ω`, `det ω = r^{-n}det Ω`: exponent `n-p-q`, a real subtraction in Lean. `remark1_density` needs no hypothesis on `ρ` (`Ω = (-ρ)ω` by definition). `ℓ = n-q+α = n-(q+1)+(α+1)`. `q ≥ n`: `f = 0`.
* **D.** D1–D3, D5 checked by hand. D4: `α+1-(N+1)-1 = -n`, `α-N = 1-n`, `p_{n-1} = α/(α+n-1)`, so the coefficient of `log(1-x)` is exactly `1`; `Q` has degree `≤ n-1` for `n = 1, …, 4` (numerical). `0 < n` is necessary in `remark6_phi`; `ζ ≠ z` is necessary in `remark6_dm`.
  `Φ`, `Φ'` are determined on `[0,1)` by the second and third clause, so the existential statement is not weaker than the paper. N-81, N-82 are applied correctly.
  At `a = 0`: `mInt = 1`, `Φ(0) = 0`, and both sides of the clause for `Φ'` are `-(α+n-1)/α`.
* **E, definitions.** `m = α+n-#J-1` is real; `1 - ζ̄·z` has positive real part, principal powers and logarithms are the right ones; the sign for `q = 0` is N-69; `(#J-1)!` is used only for `#J ≥ 1`; `mInt (α-2)` converges for `α > 1`.
* **E1.** Exponents in `exists_mul_lintegral_ball_le` (`L = α`, `ℓ = c = α/2`) and `∫r_ζ^{α/2-1} < ∞`: right. Fubini is justified after M2. The Gram matrices are bounded and `det Ω = 1/r`.
* **E2.** Integrability on the sphere: `|g_q| ≤ C|A|^{-(α+n-1)-ε}` against the critical exponent `(n+1)+(α-1) = α+n`: right, also for the logarithm and for `q = n`. Reflection: `2Re⟨z₀,v⟩ = |v|²` for `v = z₀-w`, unitary, `U_wz₀ = w`, smooth for `w ≠ z₀`: right.
  `dw̄ ≡ -w_{n+1}^{-1}∂̄|z|²` modulo `∂̄ρ̃`: right. `prop42_smooth` gives equality a.e., and the continuity argument gives it everywhere. In `isSmoothB_opHBdry` the value `0` for `J = univ` plays no role (`J = K∖j`).
* **E3.** Both contiguous relations are `F(a,b+1;c) - F(a,b;c) = (a/c)xF(a+1,b+1;c+1)`; `∂_ζx = (xz̄ - r_zζ̄/Ā)/A`; the case `q = 0` follows from D3. The components with `#K ≠ q+1` are `0` on both sides.
* **G1.** For `p = 0`, `|v|_Ω² = r|v|²+|z∧v|²` because `r+|z|² = 1`; so `|v|_Ω ≤ hsNorm` and equality with `|z∧v|` on the sphere. `estimate67` applies with `α = 2`, `C` independent of `q`. `n = 0`: both sides are fine, `0 ≤ C`.
* **G2.** `r^{-1/2}|f|_Ω ≥ |f|_E`, so `f ∈ L¹`; `ℓ+1/2+1/2 ≤ 2`; the approximation by dilation and mollification and the limit of the equation are right. There is no Lean statement of G2 to review.
