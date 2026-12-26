# M16: results of the paper that no proof needs

Statements of the paper that were left out of M01–M15 because nothing depends on them. Files `CanonicalHomotopy/Omitted/*.lean`, definitions in
`Omitted/Defs.lean`. Notation: `r_z = 1-|z|²` (ball), `A = 1-ζ·z̄`, `Ā = 1-ζ̄·z`, `x = |a|² = r_ζ r_z/|A|²`, `(m)_k` the Pochhammer symbol,
`F = ₂F₁`, `e_J = dζ_J`.

| Part | Paper | Result | File |
|---|---|---|---|
| A | Theorem 2.2, `f` only in `L²_loc` | `theorem22_loc` | `LocalSolvability.lean` |
| B | Lemma 3.5, corrected; the printed one is false | `lemma35`, `lemma35_printed_false` | `GraphDensity.lean` |
| C | Remark 1, (2.4), the other form of (2.3) | `pqDensity_ofForm`, `remark1_density`, `remark1_norm`, `remark1_estimate` | `Remark1.lean` |
| D | Remark 6 (constants corrected, N-81, N-82) | `remark6_*` | `FibreLog.lean` |
| E | Lemma 5.3 | `integrableOn_kernelH`, `isSmoothB_opHBdry`, `opHBdry_lift`, `lemma53_symm`, `lemma53_smooth`, `remark6_kernel` | `KernelH*.lean`, `KernelDerivative.lean`, `Reflection.lean`, `FibreH.lean` |
| G | (1.4) in the ball | `estimate14_ball` | `HenkinSkoda.lean` |

**Left out, with the reason.**
* *(1.4) on a general `D`.* It is a quoted theorem of Henkin and Skoda. The estimate is in `L¹`, so the `L²` methods of M14, M15 do not give it. The known proofs use integral
  formulas with a global holomorphic support function (Henkin, Ramirez) or an embedding in a strictly convex domain (Fornæss); neither exists in Mathlib, Tau Ceti or PaperLib.
  Estimate: more than 6,000 lines. In the ball the kernels of the paper give it (part G).
* *Remark 5.* Not a precise statement of this paper: the kernels compared with `k_α` are not written there, only quoted ("Example 1 in [9], by making various choices of the
  section `S`", Harvey–Polking): the sections `S` are printed, but neither the kernels nor the construction with weights, and the verification is quoted from the preprint [6]. For `n = 1` it is false (N-67).
* The other items that stay open are in the table of `README.md` (section 1).

## A. Theorem 2.2 for `f ∈ L²_loc`
**Statement.** For `α > 0` there is `C = C(ρ, α)` such that every closed `f ∈ L²_loc(D)` of degree `q+1` is `∂̄u` with `u ∈ L²_loc(D)` of degree `q`, and moreover
`‖u‖²_α ≤ C‖f‖²_{α+1}` if `‖f‖_{α+1} < ∞`. (If `‖f‖_{α+1} = ∞`, (2.3) says nothing.)

**Proof.** If `f ∈ L²_{α+1}` this is `theorem22`; `L²_α ⊆ L²_loc` because the density is `≥ c_K|f|²` on a compact `K ⊆ D`. Otherwise:
1. Let `Ψ = -A log(-ρ)`, with `A` so large that `i∂∂̄Ψ ≥ i∂∂̄|z|²` on `D`. Put `D_k = {ρ < -1/(k+1)}`, which has the exhaustion of `exists_isPshExhaustion_sublevel`
   (stated for `{ρ < -t}`, `t > 0`; the inequality for `Ψ` on `D` is a new lemma, by `levi_logWeight` and `exists_le_levi`).
2. *Weight.* Let `D^s = {Ψ < s}`, relatively compact in `D`, and `k₀` a real number below `min Ψ - 1`. Let `M_k = 1 + log(1 + 2^k ∫_{D^{k₀+k+2}} |f|²)`, `k ≥ 0`. `Complex.exists_smooth_convex_ramp_ge` gives a smooth
   `χ` with `χ, χ', χ'' ≥ 0` and `χ ≥ M_k`, `χ' ≥ M_k ≥ 1` on `[k₀+k+1, ∞)`. All values of `Ψ` are in `[k₀+1, ∞)`, so `χ'(Ψ) ≥ 1` on `D`. On `{k₀+k+1 ≤ Ψ < k₀+k+2}`,
   `e^{-χ(Ψ)}|f|²` has integral `≤ 2^{-k}`. So `∫_D |f|² e^{-φ} < ∞` for `φ = χ∘Ψ`.
3. *Curvature.* `∂_j∂̄_kφ = χ'(Ψ)∂_j∂̄_kΨ + χ''(Ψ)∂_jΨ ∂̄_kΨ`; the second term is a nonnegative form, so `levi φ z v ≥ ∑_J #J |v_J|²` and, for `f` of degree `q+1`, `|⟨f,v⟩|² ≤ |f|²·levi φ v`.
4. On `D_k` the weight `φ` is bounded, smooth, and `f ∈ L²(D_k)`. `exists_isWeakDbar_of_levi` with `H = |f|²`, `δ = 1` gives `u_k` with `∂̄u_k = f` on `D_k` and `∫_{D_k}|u_k|²e^{-φ} ≤ 2∫_D|f|²e^{-φ}`.
5. `exists_isWeakDbar_of_forall_nat` gives `u` on `D`; `φ` is bounded on compact sets, so `u ∈ L²_loc`. ∎

## B. Lemma 3.5
**B1, corrected (`lemma35`).** Let `α ≥ 1`, `f, g ∈ L²_α`, `∂̄f = g` weakly. For `ε > 0` there is a test form `φ` (coefficients in `C_c^∞(D)`) with `‖f-φ‖²_α < ε`, `‖g-∂̄φ‖²_α < ε`.
So the lemma holds for `𝒫 = ∂̄`, which is the case that Prop. 3.4 needs, and with compact supports.
*Proof.* In `L²_α ⊕ L²_α` let `V = {(φ, ∂̄φ)}`, `φ` a test form. If `(f,g)` is not in the closure of `V` there is `(a,b) ⊥ V` with `(f,a)+(g,b) ≠ 0`. Orthogonality says `(φ, -a) = (∂̄φ, b)` for all test `φ`, so by
Prop. 3.4 `b ∈ Dom ∂̄*_α` and `∂̄*_αb = -a`; hence `(f,-a) = (g,b)`, a contradiction. ∎ (Prop. 3.4 is proved in M02 without Lemma 3.5, so this is not circular.)

**B2, the printed lemma is false (`lemma35_printed_false`).** For every `α ≥ 1`, in the disc, with `c = α/2+1/4` and `𝒫 = ∂̄*_c = dbarStarBall c` (smooth coefficients, order 1): `f = r^{-c}dz̄` is in `L²_α`, `𝒫f = 0`, and there is
`ε > 0` with `‖f-g‖²_α + ‖𝒫g‖²_α ≥ ε` for all `g ∈ 𝓔_*`.
*Proof* (N-26). `𝒫(f₁dz̄) = -r∂_zf₁ + c z̄f₁`, and `∂_z r^{-c} = c z̄ r^{-c-1}`, so `𝒫f = 0`. On `(0,1)`-forms the density of `L²_α` is `2r^α|f₁|²`, on functions `2r^{α-1}|u|²`. `‖f‖² ~ ∫r^{α-2c} = ∫r^{-1/2} < ∞`. For `g ∈ 𝓔_*`,
Prop. 3.6 with the exponent `c > 0` and the function `z̄`: `(∂̄*_c g, z̄)_c = (g, dz̄)_c`, that is `∫r^{c-1}(𝒫g)z = ∫r^c g₁`. Left: `≤ (∫r^{α-1}|𝒫g|²)^{1/2}(∫r^{2c-1-α})^{1/2}`, `2c-1-α = -1/2`. Right: `∫r^c g₁ = π + ∫r^c(g₁-r^{-c})`, and
the last integral is `≤ (∫r^α|g₁-r^{-c}|²)^{1/2}(∫r^{2c-α})^{1/2}`, `2c-α = 1/2`. So `π ≤ C(‖𝒫g‖_α+‖g-f‖_α)`. ∎

## C. Remark 1
`ω = i∂∂̄log(1/-ρ)`, so `Ω = (-ρ)ω`. The Gram matrix of `dz̄_j` is `Ω⁻¹` for `Ω` and `ω⁻¹ = (-ρ)Ω⁻¹` for `ω`; that of `dz_j` is the conjugate. For `(p,q)`-forms `⟨dz_I∧dz̄_J, dz_{I'}∧dz̄_{J'}⟩ = conj(det G_{II'}) det G_{JJ'}`, so
`⟨f,g⟩_ω = (-ρ)^{p+q}⟨f,g⟩_Ω`; `det ω = (-ρ)^{-n}det Ω`. Hence `⟨f,g⟩_Ω dV_Ω = (-ρ)^{n-p-q}⟨f,g⟩_ω dV_ω` at every point of `D` (`remark1_density`) and (2.4) (`remark1_norm`).
*Other form of (2.3)* (`remark1_estimate`): let `ℓ > n-q`, `α = ℓ-n+q > 0`. For `u` of degree `q`, `‖u‖²_α = c_α‖u‖²_{ℓ,ω}`; for `f` of degree `q+1`, `‖f‖²_{α+1} = c_{α+1}‖f‖²_{n-q-1+α+1,ω} = c_{α+1}‖f‖²_{ℓ,ω}`. So (2.3) is
`‖u‖_{ℓ,ω} ≤ C_ℓ‖f‖_{ℓ,ω}`. ∎

## D. Remark 6
`m_{γ,j,k}(a) = (γ+1)/π ∫_{|τ|<1}(1-|τ|²)^γ(1-aτ̄)^{-j}(1-āτ)^{-k} = F(j,k;γ+2;|a|²)` (`integral_fibre`). Let `α > 1`, `N = α+n-1`, `|a| < 1`, `n ≥ 1`.
* D1. `m_{α-2,N,0} = 1`: the first term of `h⁰` does not depend on `a`.
* D2. `(α-1)/π ∫(1-|τ|²)^{α-2} log(1-āτ)(1-aτ̄)^{-N} = Φ(|a|²)`, `Φ(x) = -∑_{k≥1} (N)_k/(k(α)_k) x^k`, `Φ(0) = 0`. *Proof.* `log(1-āτ) = -∑(āτ)^k/k`, `(1-aτ̄)^{-N} = ∑(N)_k/k!(aτ̄)^k`, moments `k!/(α)_k` (`integral_disk_moment_mul`).
* D3. `Φ'(x) = -(N/α)F(N+1,1;α+1;x)`, so `Φ'(|a|²) = -((α+n-1)/π)∫(1-|τ|²)^{α-1}(1-τ̄a)^{-(α+n)}(1-τā)^{-1}`. The paper prints the factor `(α+n)/π` (N-81). *Proof.* `(N)_{k+1}/(α)_{k+1} = (N/α)(N+1)_k/(α+1)_k`, `(1)_k = k!`.
* D4. "`Φ` will involve a logarithm": `Φ(x) = c log(1-x) + Q(x)/(1-x)^{n-1}` on `[0,1)` with a polynomial `Q` and `c ≠ 0`. *Proof.* Euler: `F(N+1,1;α+1;x) = (1-x)^{-n}P(x)`, `P(x) = F(1-n,α;α+1;x) = ∑_{k<n}(1-n)_k/k! · α/(α+k) x^k`. The coefficient
  of `x^{n-1}` is `(-1)^{n-1}α/(α+n-1) ≠ 0`. Write `P(x) = ∑_{k<n}p_k(1-x)^k`, `p_{n-1} = α/(α+n-1)`. Then `Φ' = -(N/α)∑p_k(1-x)^{k-n}`; the term `k = n-1` integrates to `(N/α)p_{n-1}log(1-x) = log(1-x)`, so `c = 1`; the others are multiples of `(1-x)^{k-n+1}-1`. ∎
  The Lean proof is by induction on `n`: `Φ_{n+1} - Φ_n = -(F(N,1;α;x) - 1)/N` with `N = α+n-1`, and Euler's transformation.
* D5. `∂_{ζ_j}m_{γ,j,k}(|a|²) = (jk/(γ+2)) m_{γ+1,j+1,k+1} ∂_{ζ_j}|a|²`. The paper prints `jk/α` for `γ = α` (N-82).
* D6 (`remark6_jacobi`). For `1 ≤ q ≤ n-1`, `m_{α-2,m,q}` and `m_{α-1,m+1,q}` are `(1-x)^{-(n-1)}` times Jacobi polynomials `P^{α-1,1-n}_{n-q-1}`, `P^{α,1-n}_{n-q-1}` in `1-2x`: Euler and `jacobiAt_eq_hyp`.
* D7. `k^q_α = ∂_ζh^q_α` for `ζ ≠ z`: part E.

## E. Lemma 5.3
`α > 1`, `n ≥ 1`, `0 ≤ q ≤ n`, `m = α+n-q-1 > 0`; the paper defines `H'_α` by the operator in `ℂⁿ⁺¹`, whose kernel has the degrees `q ≤ n`. The kernel of `H'_α` (p. 264, constants computed here), `(dz̄·dζ)^q` read as in the kernels (5.2), (5.3) (N-55); coefficient of `dz̄_J`, `#J = q ≥ 1`:
  `h_J(ζ,z) = (q-1)!Γ(m)/Γ(n+α) · [ m_{α-2,m,q}(a)/(Ā^m A^q) e_J + (m/α) m_{α-1,m+1,q}(a)/(Ā^{m+1}A^q) ζ̄·dζ∧(z⌟e_J) ]`,
and for `q = 0`: `h_∅ = -Γ(m)/Γ(n+α) Ā^{-m} (log A + Φ(|a|²))`; the sign by N-69. `H'_αf(z)_J = (f, \overline{h_J(·,z)})_α`.

**E1, symmetry (`lemma53_symm`).** `(H'f,φ)_α = (f,H'φ)_α` for `f, φ ∈ 𝓔_*`.
1. `h_{J,K}(ζ,z) = conj h_{K,J}(z,ζ)`: exchanging `ζ, z` and conjugating leaves `Ā, A, a·`(up to phase)`, x` as they were (`conj A(z,ζ) = A(ζ,z)`), and `[ζ̄∧(z⌟e_J)]_K = ∑ ± ζ̄_k z_j` over `K∪{j} = J∪{k}`, whose exchange-conjugate is `[z̄∧(ζ⌟e_K)]_J` conjugated.
2. With `G_ζ` the hermitian matrix of `⟨,⟩_Ω`, `(H'f,φ) = ∬∑ f(ζ)G_ζ h(ζ,z)G_z φ̄(z)`; the integrand is symmetric by 1, and Fubini applies if `∬ r_ζ^{α-1}r_z^{α-1}|h| < ∞`.
3. *Bound.* The coefficients `(m)_k(q)_k/((α)_k k!)`, `(m+1)_k(q)_k/((α+1)_k k!)` (`1 ≤ q ≤ n`) and `(m)_k/(k(α)_k)` (`q = 0`) of `F(m,q;α;x)`, `F(m+1,q;α+1;x)`, `-Φ` are positive and `O(k^{n-2})`, and `(n-1/2)_k/k! ~ ck^{n-3/2}`; so all three functions are
   `≤ C∑(n-1/2)_k/k! x^k = C(1-x)^{1/2-n}` on `[0,1)`. (For `q = n` Euler's transformation does not give a polynomial, so it is not used here.) Hence `|h| ≤ C|A|^{-(n+α)}(1-x)^{1/2-n}` (`|A| ≤ 2`, `|log A| ≤ C|A|^{-1}`).
   `exists_mul_lintegral_ball_le` with `L = α`, `ℓ = c = α/2` gives `∫r_z^{α-1}|h|dm(z) ≤ ∫r_z^{α/2-1}|h| ≤ C r_ζ^{-α/2}`, and `∫r_ζ^{α-1-α/2} < ∞`. ∎

**E2, regularity (`lemma53_smooth`).** For `f ∈ 𝓔_*` there is `F ∈ 𝓔_*` with `F = H'_αf` in `𝔹`.
1. *Boundary operator in `𝔹̃ ⊂ ℂ^{n+1}`.* For `F` smooth on the closed ball and `w ∈ ∂𝔹̃`, `H^bF(w)_I = c_q ∫ g_q(ζ,w)(G_ζF(ζ))_I r_ζ^{α-2}dm`, `#I = q`, with the *scalar* kernel `g_q = Ā^{-m}A^{-q}`, `g_0 = -Ā^{-m}log A` (the matrix part of `(dz̄·dζ)^q` is the identity); `G_ζF` is smooth
   on the closed ball. `g_q(·,w) r^{α-2}` is integrable for `|w| = 1`: `|g_q| ≤ C_ε|A|^{-(α+n-1)-ε}`, and the Forelli–Rudin exponent in dimension `n+1` with weight `r^{α-2}` is `(n+1)+(α-1) = n+α`.
2. *Smoothness.* `g_q(Uζ,Uw) = g_q(ζ,w)` for `U` unitary. Near `w₀` take `z₀ = -w₀` and the complex reflection `U_w x = x - ⟨x,v⟩/⟨z₀,v⟩ v`, `v = z₀-w`, which is unitary (`2Re⟨z₀,v⟩ = |v|²`), maps `z₀` to `w`, and depends smoothly on `w` for `w ≠ z₀`. Then for `ψ` smooth
   on the closed ball `∫g(ζ,w)ψ(ζ)r^{α-2}dm = ∫g(ζ,z₀)ψ(U_wζ)r^{α-2}dm`; for `w` off the sphere use `w/|w|`. This is `C^∞` near `w₀` by `ContDiffOn.parametric_integral` for the finite measure `|g(·,z₀)|r^{α-2}dm` (real and imaginary part of `g(·,z₀)r^{α-2}` separately; `Convex.contDiffOn_integral_smul_of_contDiffOn` of Tau Ceti allows a real integrable factor). Cut off near `0`: `H^bF` is the restriction of a smooth function on `ℂ^{n+1}`.
3. *Descent.* Let `F = f̃`. For `|z| < 1`, `|θ| = 1`, `w = (z,√r_z θ)`: the form `a+dw̄∧b = H^bf̃(w)` has the same tangential part as the lift of `a - w_{n+1}^{-1}∂̄|z|²∧b`, and this is `H'_αf(z)`. *Proof.* `ip_lift_eq_ip_opM_of_integrable` (Prop. 5.4 for these kernels) and the fibre integrals of
   D: with `ζ' = (ζ,√r_ζ τ)`: `Ā' = Ā(1-aθτ̄)`, `A' = A(1-āθ̄τ)`; the integral over the fibre of `g e_J` is `m_{α-2,m,q}/(Ā^mA^q)e_J`; for `I = J'∪{n+1}` the integral with `τ'` is `(aθ m/α)m_{α-1,m+1,q}` times `-(±)r_ζ^{-1/2}ζ̄∧e_{J'}`, and the sum over `J' = J∖j` with `-(±)z_j/(√r_zθ)` gives `(m/α)m_{α-1,m+1,q}/(Ā^{m+1}A^q)ζ̄∧(z⌟e_J)`; `θ` cancels.
   For `q = 0`, `log A' = log A + log(1-āθ̄τ)` because the three numbers have positive real part.
4. So `H^bf̃` is a smooth tangential form and equals `(H'_αf)~` on `∂𝔹̃`. `prop42_smooth` gives `F ∈ 𝓔_*` with `F = H'_αf` a.e. in `𝔹`. With `θ = 1` the identity in 3 holds at every `z` and shows that `H'_αf` is continuous in `𝔹`, so `F = H'_αf` everywhere in `𝔹`. ∎

**E3 (`remark6_kernel`).** For `ζ ≠ z` in `𝔹`: `k_α(ζ,z) = ∂_ζh_α(ζ,z)`, `k_α` the kernel (5.3). *Proof.* `∂_ζĀ = 0`, `∂_ζA^{-q} = qA^{-q-1}z̄·dζ`, `∂_ζx = (x z̄ - r_z ζ̄/Ā)·dζ/A`. With D5, the coefficient of `z̄·dζ∧e_J` is `q[F(m,q;α)+(m/α)xF(m+1,q+1;α+1)] = qF(m,q+1;α)` (contiguous relation), that of
`ζ̄·dζ∧e_J` is `-q(m/α)r_zF(m+1,q+1;α+1)/Ā`, and the second term of `h` gives `q(m/α)F(m+1,q+1;α+1)z̄∧ζ̄∧(z⌟e_J)` (the part along `ζ̄` dies, `ζ̄∧ζ̄ = 0`; same contiguous relation). This is (5.3) in the form of p. 263, and `hyp_eq_jacobiAt` gives the Jacobi polynomials. For `q = 0` the same with `-log A - Φ` in place of `A^{-q}F/q`. ∎

## G. (1.4) in the ball
`|v|_Ω² = r|v|²+|z∧v|²` (`nrmSq`) is comparable with `(√r|v|_E+|∂̄ρ∧v|_E)²`, constants `1/2` and `1`.
* **G1 (`estimate14_ball`).** `f ∈ 𝓔_*` closed of degree `q+1`: `u = K_2f ∈ 𝓔_*` solves `∂̄u = f` and (1.4) is (6.7) (`estimate67`, `p = 0`, `α = 2`), as `r = 0` on `∂𝔹`.
* **G2 (optional, not stated in Lean; a substitute for (1.4), not (1.4) itself).** `f` measurable, closed in the sense of distributions, with finite right side `R(f) = ∫r^{-1/2}|f|_Ω`. Then `f ∈ L¹(𝔹)`; `u = opKInt 2 f` is in `L¹(𝔹)`, `∂̄u = f` weakly, and `ℓ∫_𝔹r^{ℓ-1}|u|_Ω dm ≤ C R(f)` for `0 < ℓ ≤ 1`, `C` independent of `ℓ`. The measures `2ℓr^{ℓ-1}dm` tend to `dσ` as `ℓ → 0`
  (`tendsto_integral_sphereMeasure`), so this replaces (1.4) for forms without pointwise boundary values; it does not give boundary values of `u`.
  *Proof.* The estimate is `estimate66_kernel_uniform` (`κ = 0`, `α = 2`, `δ = 1/2`), which holds for measurable forms. *The equation.* `f_s(z) = s f(sz)`, `s < 1`, is closed on `s^{-1}𝔹`; mollified at a small scale it is smooth and closed near the closed ball; so there are closed `f_j ∈ 𝓔_*` with `f_j → f` in `L¹(𝔹)`. For them
  `opKInt 2 f_j` is the canonical solution (`theorem51_interior`). By `estimate66_kernel` with `ℓ = 1/2`, `∫r^{-1/2}|opKInt 2(f_j-f)|_Ω ≤ C∫|f_j-f|_Ω ≤ C'‖f_j-f‖_{L¹} → 0`; `opKInt` is linear at every `z` where the integrals converge absolutely, which is almost every `z` because the same estimate holds for the integral of the majorant.
  So `u_j → u` in `L¹_loc` and `∂̄u = lim ∂̄u_j = lim f_j = f`. ∎
