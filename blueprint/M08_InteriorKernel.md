# M08 InteriorKernel: the kernel (5.3) of the ball

**Depends on**: M07 (`wedge_boundary_eq`, `integrableOn_kInt`, `ballInner`, `ip_eq_integral`, `Series.lean`), M02, M03, M09 (`theorem43_canonical`, `ip_rhoUp_lift`,
`density_rhoUp_lift`, `opM_eq_integral`, `integrableOn_domUp`, `formInner_integral_right`, `Block`), M06 (`theorem52_box`).
**Provides**: the pinned `theorem51_interior`; `canonical_eq_opKInt` (α > 1, f only bounded), `opM_kUp`, `integral_fibre`, `integral_fibre_mul`, `integrableOn_iInt`
(absolute convergence of (5.3)), `analyticOnNhd_opKInt`, `exists_affine_family`, `coclosed_top`.
**Files**: `InteriorKernel/{Disc, Jacobi, Fibre, Lift, Parameter, Singularity, Expansion, Box, Main}.lean`, `InteriorKernel.lean`.
**Status**: every proof is complete in Lean; no `sorry` outside `Stub/E.lean`. The proofs below are the formalized ones. Namespace `CH.Kernel`, except `Disc.lean`
and the pinned theorem (`CH`).

## 0. Overview, and differences from the paper and the README

Notation of M07, and: t = |a|² = `absASq ζ z` = (1−|ζ|²)(1−|z|²)/|A|²; q = #J, M = n−q−1; P_M^{(a,b)} means the value at 1−2t (`jacobiAt M a b t`); e_J = `basisForm J`;
w = √(1−|z|²); V = `topV z J` = (1−|z|²)e_J + z∧(z̄⌟e_J); c_I = `cInt n α q` = q!Γ(α)Γ(n−q)/Γ(n+α).

**α > 1.** Let u be canonical for f in 𝔹ⁿ, weight α. Then ũ is canonical for f̃ in 𝔹ⁿ⁺¹, weight α−1 (Theorem 4.3). At the boundary point Z = (z,w), (5.2) gives
(Z∧ũ(Z))_{J∪{n+1}} = (−1)^q w u_J(z) as (f̃,κ_Z)_{α−1}. By Fubini on the fibres this is (f,Mκ_Z)_α, and Mκ_Z is computed by two disc integrals, which are
hypergeometric functions, and by Euler's transformation: Mκ_Z = (−1)^q w·conj(kernel (5.3)).

**0 < α ≤ 1.** Let v solve □_αv = f (Theorem 5.2, the projection vanishes since f_∅ = 0). ∂̄*_β is affine in β: ∂̄*_βg = ∂̄*_0g + βz̄⌟g. So
W_β = ∂̄*_βv = W₀+βW₁ and F_β = ∂̄∂̄*_βv + ∂̄*_β∂̄v = F₀+βF₁ are smooth on the closed ball, W_β is canonical for F_β in weight β for **every** β > 0, and F_α = f. For
z fixed, β ↦ (W_β)_J(z) − K_β(F_β)_J(z), K_β the integral operator (5.3), is real analytic on (0,∞) and vanishes for β > 1. Hence it vanishes at α.

* The paper continues the operator identity (5.8) and the self-adjointness of ∂̄K'_α, and concludes by a Hilbert space argument. The README continues on polynomials, where
  K_α is rational in α, and then extends from polynomials to smooth f by density. The affine family avoids both: no polynomials, no uniform approximation of smooth
  forms, no boundedness of (5.3) between spaces of continuous functions. (`exists_poly_approx_smooth` of D and `analyticOnNhd_polyK` of C are not needed.)
* Lemma 5.3, (5.6)–(5.8), H'_α are not used.
* Proposition 5.4 cannot be applied to κ_Z, |Z| = 1, as printed: κ_Z ∉ L²_{α−1}(𝔹ⁿ⁺¹). It is replaced by Fubini under integrability of the density
  (`ip_lift_eq_ip_opM_of_integrable`).

## 1. `Disc.lean`: the fibre integrals (spike 2)
* `integrableOn_diskWeight`, `integral_disk_moment` (γ > −1): ((γ+1)/π)∫_{|τ|<1}(1−|τ|²)^γτ^kτ̄^l = δ_{kl}k!/(γ+2)_k (`TauCeti.integral_diskPolynomial_mul_conj` with second
  indices 0). `norm_conj_mul_le`, `integral_disk_moment_mul`: the moments of X = āτ are δ_{kl}k!/(γ+2)_k|a|^{2k}.
* **`integral_fibre`** (|a| < 1; j,k complex): m_{γ,j,k} = ((γ+1)/π)∫(1−|τ|²)^γ(1−aτ̄)^{−j}(1−āτ)^{−k} = ₂F₁(j,k;γ+2;|a|²). `integral_cpow_mul_cpow` with X = āτ.
* **`integral_fibre_mul`**: with the factor τ the value is (aj/(γ+2))₂F₁(j+1,k;γ+3;|a|²) = (aj/(γ+2))m_{γ+1,j+1,k}. For a ≠ 0, `integral_mul_cpow_mul_cpow` gives the
  integral with āτ; divide by ā. For a = 0 the integral is the moment (1,0), which is 0.

## 2. `Jacobi.lean`
* **`jacobiAt_sub`**: P_{m+1}^{(a,b)} − P_{m+1}^{(a−1,b)} = (1−t)P_m^{(a,b+1)}. Compare coefficients of t^k: with s = a+b+m+2 and d_k the coefficient of P_m^{(a,b+1)}, the left
  coefficient is d_0 for k = 0 and d_k−d_{k−1} for 1 ≤ k ≤ m+1 (d_{m+1} = 0). Uses (x)_{k+1} = x(x+1)_k = (x)_k(x+k), Pascal's rule and C(m,k+1)(k+1) = C(m,k)(m−k).
* `jacobiAt_zero`, `continuous_jacobiAt`.
* `jacobiAt_eq_hyp` (a > −1, |t| < 1): P_M^{(a,b)} = (a+1)_M/M!·₂F₁(−M,a+b+M+1;a+1;t); (−M)_k = (−1)^kk!C(M,k), so the series stops at M.
* **`hyp_eq_jacobiAt`** (n = M+q+1, a > −1, m = a+1+M, 0 ≤ t < 1): ₂F₁(m,q+1;a+1;t) = (1−t)^{−n}·M!/(a+1)_M·P_M^{(a,−n)}. Euler with
  c−m−(q+1) = −n, c−m = −M, c−(q+1) = a−n+M+1 for c = a+1.

## 3. `Fibre.lean`
* **`ip_lift_eq_ip_opM_of_integrable`** (α > 1, any defining ρ): if the density of (f̃,g)_{α−1} is integrable on D̃ and, for a.e. z, τ ↦ `fibreForm ρ g z τ J` is integrable for
  `diskMeasure α`, then (f̃,g)_{α−1} = (f,Mg)_α. `integrableOn_domUp` transfers the integrability to `upProd`; `ip_rhoUp_lift`; Fubini (`integral_prod`); the inner integral
  passes through the Gram matrix (`formInner_integral_right`); `opM_eq_integral`.
* `lowPart_contract`, `topPart_contract`: contraction for ℂⁿ⁺¹ = ℂⁿ×ℂ. `nsq_snoc`, `bdot_snoc`.
* Z = `upPt z` = (z,w), |Z| = 1 for |z| ≤ 1 (`nsq_upPt`). T = `upT z J` = Z̄⌟e_{J∪{n+1}}, of degree q.
  `lowPart_wedge_upT`: (Z∧T) without dξ̄ = (−1)^q w z∧e_J. `topPart_wedge_upT`: ((−1)^{#I}(Z∧T)_{I∪{n+1}})_I = (−1)^qV. Direct computation, w² = 1−|z|².
* `norm_sq_sub`: |A|² − (1−|ζ|²)(1−|z|²) = (1−|z|²)|ζ−z|² + |(ζ−z)‾·z|². Put ζ = z+d and expand. Hence `one_sub_absASq`: 1−t = ((1−|z|²)|ζ−z|²+|(ζ−z)‾·z|²)/|A|², and
  `absASq_lt_one` for |z| < 1, |ζ| ≤ 1, ζ ≠ z. a = `aPar z ζ` = √(1−|ζ|²)w/A, |a|² = t.
* `scalarG_upPt`: at the point (ζ,√(1−|ζ|²)τ), 1−(ζ,ξ)‾·Z = A(1−aτ̄); so S_{m,p}(Z;·) = S_{m,p}(z,ζ)·conj((1−aτ̄)^{−m}(1−āτ)^{−p}). Powers of products by `mul_cpow_of_re_pos` (both factors have
  positive real part, so the arguments add up to less than π).
* H = `fibH a m p`: continuous on the closed disc as |a| < 1; `integrable_diskMeasure`. `integral_fibH`: ∫H dμ_α = ₂F₁(m,p;α;t). `integral_mul_fibH`: ∫τH dμ_α = (am/α)₂F₁(m+1,p;α+1;t).
* `kUp α z J` = κ_Z[T] in ℂⁿ⁺¹ with weight α−1. `expM_up`, `cst_up`: m and c for (n+1,α−1) are those for (n,α).
* `fibreForm_kUp`: for ζ ≠ z, fibreForm(κ_Z)(ζ,τ) = c S_{m,q+1}(z,ζ)(−1)^q[ w z∧e_J H̄ − (1−|ζ|²)^{−1/2}ζ∧V conj(τH) ] with p = q+1. `integrable_fibreForm_kUp`.
* `conj_kernelInt`: for |z| < 1, |ζ| ≤ 1, conj(kernel (5.3)) = c_I(1−t)^{−n}S_{m,q+1}[P_M^{(α−1,−n)}z∧e_J − P_M^{(α,−n)}Ā^{−1}ζ∧V]. Conjugate the definition; the terms
  −(1−|z|²)ζ∧e_J and z∧ζ∧(z̄⌟e_J) = −ζ∧z∧(z̄⌟e_J) combine to −ζ∧V; n+α−q = m+1.
* `const_eq₁`: c·M!/(α)_M = c_I. `const_eq₂`: c·(m/α)·M!/(α+1)_M = c_I. From m = α+M, Γ(α+M) = (α)_MΓ(α), Γ(n−q) = M!.
* **`opM_kUp`** (α > 1, |z|,|ζ| < 1, ζ ≠ z, q < n): M(κ_Z)_I(ζ) = (−1)^q w conj(kernelInt α J ζ z I). Integrate `fibreForm_kUp`. First term: ₂F₁(m,q+1;α;t) = (1−t)^{−n}M!/(α)_MP_M^{(α−1,−n)}. Second
  term: conj(a)(m/α)₂F₁(m+1,q+1;α+1;t) with conj(a)(1−|ζ|²)^{−1/2} = w/Ā, and `hyp_eq_jacobiAt` for a = α.

## 4. `Lift.lean`
* `continuousOn_lift`, `norm_lift_le`: f̃ inherits continuity and bounds. `integrableOn_density_kappa`: the density of (f,κ_z), |z| = 1, f bounded, is integrable (`integrableOn_kInt`).
* `coclosed_top`: a coclosed u, continuous on the closed ball, has u_{univ} = 0 in D: its part of degree n is closed (∂̄ of a (0,n)-form is 0), so (u_n,u_n) = (u,u_n) = 0; a
  continuous function on the open set D that is 0 a.e. is 0.
* **`canonical_eq_opKInt`** (α > 1; u canonical for f; f bounded on D; u continuous on the closed ball; |z| < 1): u_J(z) = (K_αf)_J(z), the integral operator. J = univ: `coclosed_top`, and
  `opKInt` is 0 by definition. J ≠ univ: §0; u_{J}(z)(−1)^q w = (Z∧ũ(Z))_{J∪{n+1}} (`topPart_wedge`), divide by (−1)^q w ≠ 0. The exceptional point ζ = z has measure 0 (n ≥ 1).

## 5. `Parameter.lean`: analyticity of a weighted integral
μ any measure; 0 < r ≤ 1 and |A| ≥ δ > 0 a.e.; ∫r^{ε−1}|h| < ∞ for all ε > 0.
* `norm_cpow_neg_le`: |A| ≥ δ, δ ≤ 1, Re s ≥ 0, |s| ≤ R ⇒ |A^{−s}| ≤ δ^{−R}e^{πR}.
* **`analyticOnNhd_weight`**: β ↦ ∫r^{β−1}A^{−β}h dμ is real analytic on (0,∞). Holomorphic in s on Re s > 0 (`TauCeti.analyticOnNhd_integral_of_dominated`): on the disc |s−s₀| < Re s₀/2 the
  integrand is ≤ C r^{Re s₀/2−1}|h|. Restrict to real s.
* `integrable_weight`: the integrand is integrable for β > 0.

## 6. `Singularity.lean`: the diagonal ζ = z
`dlt z` = δ = 1−|z| ≤ |A| for |ζ| ≤ 1. `ballInner_add/add_left/smul_left`, `norm_ballInner_le`: |B_ζ(v,w)| ≤ 2ⁿMN + 2ⁿ(nM)(nN). ‖·‖ is the sup norm: ‖d‖² ≤ |d|² ≤ n‖d‖².
* `one_sub_absASq_ge`: 1−t ≥ ((1−|z|²)/4)‖ζ−z‖² (|A| ≤ 2). `one_sub_absASq_le`: 1−t ≤ (4n/δ²)‖ζ−z‖.
* `numV` = N(ζ) = z∧e_J − Ā^{−1}ζ∧V. **`numV_eq`**: N = Ā^{−1}[ −(z̄·(ζ−z))z∧e_J − (ζ−z)∧V ]. Indeed z∧V = (1−|z|²)z∧e_J and Ā = (1−|z|²) − z̄·(ζ−z).
  `norm_numV_le`: |N_I| ≤ δ^{−1}(n²+n(1+n²))‖ζ−z‖ (`norm_topV_le`: |V_I| ≤ 1+n²).
* `mul_inv_pow_le`: κd² ≤ t', |H| ≤ Cd ⇒ |t'^{−n}H| ≤ Cκ^{−n}d^{1−2n}.
* **`integrable_sing`** (|z| < 1, n ≥ 1, ε > 0): |h| ≤ C‖ζ−z‖^{1−2n} ⇒ r^{ε−1}|h| ∈ L¹(D). ‖ζ−z‖^{1−2n} is integrable on bounded sets, 1−2n > −2n (`TauCeti.integrableOn_norm_sub_rpow_of_isBounded`),
  and r^{ε−1} is integrable (`integrableOn_rpow`). Near z, r ≥ (1−|z|²)/2, so r^{ε−1} is bounded; away from z, ‖ζ−z‖^{1−2n} is bounded.

## 7. `Expansion.lean`: (5.3) is analytic in the weight
* `jc M b k β` = (−1)^kC(M,k)(β+b+M+1)_k(β+k+1)_{M−k}/M!, a polynomial in β (`analyticAt_jc`). `jacobiAt_eq_sum`: P_M^{(β,b)} = Σ_{k≤M}jc M b k β t^k. `jacobiAt_prev`:
  P_M^{(β−1,b)} = P_M^{(β,b)} − (1−t)Σ_{k<M}jc (M−1)(b+1)k β t^k (`jacobiAt_sub`; the sum is empty for M = 0).
* `iInt β g z J ζ`: integrand of `opKInt` (`opKInt_eq`, J ≠ univ). `wgt` = r^{β−1}A^{−β}; `preF` = (q!Γ(n−q)/πⁿ)A^{−M}Ā^{−(q+1)}t^k;
  `gY` = preF·(1−t)^{−n}B_ζ(g,N); `gX` = preF·(1−t)^{−n}(1−t)B_ζ(g,z∧e_J). None of them depends on β except `wgt`.
* **`iInt_expand`** (β > 0, |z|,|ζ| < 1, q < n): iInt = Σ_{k≤M}jc M (−n) k β·wgt·gY_k − Σ_{k<M}jc (M−1)(−n+1) k β·wgt·gX_k.
  *Proof.* By `jacobiAt_prev` the bracket of `conj_kernelInt` is P_M^{(β,−n)}N − (1−t)E z∧e_J. Conjugate linearity of B_ζ in the second argument; conj S_{m,q+1} = A^{−m}Ā^{−(q+1)} and
  A^{−m} = A^{−β}A^{−M} (m = β+M); C_βc_I = q!Γ(n−q)/πⁿ, **independent of β**: the factors Γ(β), Γ(n+β) cancel. ∎
* `norm_preF_le`, `exists_norm_gYX_le`: |gY|, |gX| ≤ C‖ζ−z‖^{1−2n} on D∖{z}, if |g| ≤ M on D: |N| ≤ C‖ζ−z‖ for gY, 1−t ≤ C‖ζ−z‖ for gX, and 1−t ≥ κ‖ζ−z‖² (κ = (1−|z|²)/4).
* Measurability: `measurable_absASq`, `measurable_preF`, `measurable_numV`, `aestronglyMeasurable_ballInner`.
* `family_props`: §5 with r = 1−|ζ|², A = 1−ζ̄·z, h = gY_k, gX_k, by `integrable_sing`.
* **`integrableOn_iInt`**: (5.3) converges absolutely for |z| < 1, β > 0, g bounded and measurable. **`analyticOnNhd_opKInt`**: β ↦ K_βg_J(z) is analytic on (0,∞), q < n.

## 8. `Box.lean`: the affine family
* `ae_of_eqOn`, `dzbar_congr`, `dz_congr`, `dbar_congr`, `dbarStarBall_congr`: equality on the open set D passes to derivatives. `differentiableAt_smooth`.
* `ctr g` = z̄⌟g, `dbarStarBall_affine`: ∂̄*_βg = ∂̄*_0g + βz̄⌟g. `smoothUpTo_ctr`, `smoothUpTo_affine`.
* `isCoclosedL2_dbarStar`: V smooth on the closed ball, β > 0 ⇒ ∂̄*_βV ⟂ 𝒦_β (`prop36`; `ip_conj_symm`).
* **`isCanonical_of_box`**: let V,E,W,G,F be smooth on the closed ball with, on D, W = ∂̄*_βV, G = ∂̄W, F_J = G_J+(∂̄*_βE)_J for J ≠ ∅, and E_{j} = 0, F_∅ = 0. Then W is canonical for F.
  *Proof.* W is coclosed. ∂̄W = G weakly, so G is closed (`IsWeakDbar.isWeakDbar_zero`). F−G = ∂̄*_βE on D, also at ∅ where both sides are 0; it is coclosed. So G is the projection of F. ∎
* `box_proj_eq_zero`: the projection of 0 is 0 a.e. `exists_box`: `theorem52_box` for f with f_∅ = 0 gives V = v and E with E_J = 0 for #J ≤ 1, E = an extension of ∂̄v (`SmoothUpTo.exists_dbar`) for #J ≥ 2, and
  f_J = (∂̄∂̄*_αV+∂̄*_αE)_J a.e. for J ≠ ∅. (∂̄*_αE at J ≠ ∅ only sees E_{J∪j}, of size ≥ 2.)
* **`exists_affine_family`** (α > 0, f smooth on the closed ball, f_∅ = 0): ∃F₀,F₁,W₀,W₁ smooth on the closed ball, W₀+βW₁ canonical for F₀+βF₁ in weight β for all β > 0, and F₀+αF₁ = f a.e. on D.
  W₀ = extension of ∂̄*_0V (`SmoothUpTo.exists_dbarStar` with weight 0, `dbarStar_rhoBall`), W₁ = z̄⌟V; G₀,G₁ = extensions of ∂̄W₀,∂̄W₁; H₀ = extension of ∂̄*_0E, H₁ = z̄⌟E; F_i = G_i+H_i, with the
  component ∅ replaced by 0. The extensions are needed because `dbar f`, `dbarStarBall β f` have junk values on ∂D.

## 9. `Main.lean`
* `exists_bound`, `aesm_smooth`, `continuousOn_ball`; `opKInt_affine`: K_β(g+βh) = K_βg+βK_βh (the integrals converge); `opKInt_congr_ae`.
* **`affine_eq_opKInt`**: for the family of §8, |z| < 1, α > 0: (W₀+αW₁)_J(z) = (K_α(F₀+αF₁))_J(z). J = univ: `coclosed_top`. J ≠ univ: both sides are analytic on (0,∞) and agree on (1,∞) by
  `canonical_eq_opKInt`; `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` at β = 2.
* **`theorem51_interior`**: `IsCanonical.congr_ae`.

## 10. Edge cases
n = 0: every J is univ, `opKInt` = 0, f = 0. q = n−1: M = 0, P_0 = 1, the second sum of `iInt_expand` is empty. q = 0: e_∅, z̄⌟e_∅ = 0, V = (1−|z|²)e_∅. The point ζ = z is excluded everywhere; it has
measure 0 for n ≥ 1. f is not assumed closed.

## 11. NOTEBOOK candidates
1. p. 263 (gap). Proposition 5.4, for g ∈ L²_{α−1}(D̃), is applied to k^b_{α−1}(·,Z), |Z| = 1, which is not in L²_{α−1}: its density is at least
   c r·|A|^{−2(n+α)}r^{α−2}, and ∫r^{α−1}|A|^{−s} over 𝔹ⁿ⁺¹ is finite only for s < n+1+α. The formula for M holds when the density of (f̃,g) is integrable (`ip_lift_eq_ip_opM_of_integrable`), which is true for bounded f. Harmless.
2. p. 263 (typo). "m′_{α−2,j,k} = (aj/α)m_{α,j+1,k}": the index must be α−1, as in the next display: = (aj/α)m_{α−1,j+1,k} (`integral_fibre_mul` with γ = α−2).
3. p. 263 (typo). In k̃^{b,q}_{α−1} the factor A must multiply both lines (a brace is missing), "z̄_{n+1}∧" is a scalar factor, and in the second
   line the term q(dz̄·dζ)^{q−1}∧dz̄_{n+1} lacks the factor z̄·dζ∧. Correct: A{ z̄·dζ∧(dz̄·dζ)^q + ( z̄_{n+1}(dz̄·dζ)^q + z̄·dζ∧q(dz̄·dζ)^{q−1}∧dz̄_{n+1} )∧dw }: expand
   (z̄·dζ+z̄_{n+1}dw)∧(dz̄·dζ+dz̄_{n+1}∧dw)^q; the next display has the factor. There, "z̄∧(dz̄·dζ)^q" should be z̄·dζ∧(dz̄·dζ)^q.
4. p. 262 (typo). "∂K_α is the orthogonal projection onto 𝒦′_α" should read "∂̄K′_α … onto 𝒦_α".
5. p. 261 (clarification). k^q_α = O(|ζ−z|^{1−2n}) also needs 1−|a|² ≥ c_z|ζ−z|²; the printed statement is the upper bound 1−|a|² = O(|ζ−z|²). Both follow from
   |A|²−(1−|ζ|²)(1−|z|²) = (1−|z|²)|ζ−z|²+|(ζ−z)‾·z|² (`norm_sq_sub`). For the difference of the two Jacobi polynomials: P_m^{(a,b)}−P_m^{(a−1,b)} = (1−t)P_{m−1}^{(a,b+1)}.
6. p. 264 (clarification). The integral representation of F(m,b,c,z) is written with factorials, but c = α or α+1 is not an integer; replace (c−1)! by Γ(c), etc. The series is enough.
7. p. 262 (simplification). The continuation to 0 < α ≤ 1 can be done on the affine family W_β = ∂̄*_βv, F_β = □_βv, without the continuation of (5.8) and of the self-adjointness.
8. p. 259, Theorem 5.1 (erratum). "let α ≥ 0": at α = 0 the constant c_{n,α,q} of (5.3) contains Γ(α), and so does the coefficient of (5.2) for q = n−1; also (,)_α is defined for
   α > 0 only. State the theorem for α > 0. In the operator the product Γ(n+α)/Γ(α)·Γ(α)/Γ(n+α) has no pole (`iInt_expand`), but r^{α−1} is not integrable at α = 0.

## 12. Requests
See M07, §12, for the list of stubbed declarations and their owners. `theorem52_box` is the only one from D.
Dependencies that are not in the README table: M08 → M06 (`theorem52_box`), M07 → M09 (`integral_domUp`, `diskMeasure`), and `BoundaryKernel/Moments.lean` imports
`InteriorKernel/Disc.lean` (which imports only `BoundaryKernel/Series.lean`). There is no cycle: no file of the branches A–D uses Theorem 5.1 or these kernels.

## Appendix: Lean statements
Pinned theorems, interface and main steps, verbatim; variables as in the files.
In `family_props`, `integrableOn_iInt`, `analyticOnNhd_opKInt` the section hypotheses are nsq z < 1, g a.e. strongly measurable on D, ‖g J ζ‖ ≤ M on D.

### `InteriorKernel/Disc.lean`
```lean
theorem integral_disk_moment {γ : ℝ} (hγ : -1 < γ) (k l : ℕ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ ^ k * conj τ ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) else 0
theorem integral_fibre (hγ : -1 < γ) (ha : ‖a‖ < 1) (j k : ℂ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        ((1 - a * conj τ) ^ (-j) * (1 - conj a * τ) ^ (-k)) =
      ordinaryHypergeometric j k ((γ : ℂ) + 2) ((‖a‖ ^ 2 : ℝ) : ℂ)
theorem integral_fibre_mul (hγ : -1 < γ) (ha : ‖a‖ < 1) (j k : ℂ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ * ((1 - a * conj τ) ^ (-j) * (1 - conj a * τ) ^ (-k))) =
      a * j / (γ + 2) *
        ordinaryHypergeometric (j + 1) k ((γ : ℂ) + 3) ((‖a‖ ^ 2 : ℝ) : ℂ)
```

### `InteriorKernel/Jacobi.lean`
```lean
theorem jacobiAt_sub (m : ℕ) (a b t : ℝ) :
    jacobiAt (m + 1) a b t - jacobiAt (m + 1) (a - 1) b t = (1 - t) * jacobiAt m a (b + 1) t
theorem jacobiAt_eq_hyp (M : ℕ) {a : ℝ} (ha : 0 < a + 1) (b : ℝ) {t : ℝ} (ht : |t| < 1) :
    ((jacobiAt M a b t : ℝ) : ℂ) = ((ascPochhammer ℝ M).eval (a + 1) / M ! : ℝ) *
      ordinaryHypergeometric (-M : ℂ) ((a + b + M + 1 : ℝ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ)
theorem hyp_eq_jacobiAt {n M q : ℕ} (hn : n = M + q + 1) {a : ℝ} (ha : 0 < a + 1) {m : ℝ}
    (hm : m = a + 1 + M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ordinaryHypergeometric (m : ℂ) ((q + 1 : ℕ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ) =
      ((((1 - t) ^ n)⁻¹ * (M ! / (ascPochhammer ℝ M).eval (a + 1)) *
        jacobiAt M a (-n) t : ℝ) : ℂ)
```
Routine helpers not discussed above (complete in Lean): `ascPochhammer_succ_left'`.

### `InteriorKernel/Fibre.lean`
```lean
theorem ip_lift_eq_ip_opM_of_integrable {ρ : (Fin n → ℂ) → ℝ} (hρ : IsDefining ρ) (hα : 1 < α)
    {g : Form (n + 1)}
    (hi : IntegrableOn (density (rhoUp ρ) (α - 1) (lift f) g) (dom (rhoUp ρ)))
    (hg : ∀ᵐ z ∂volume.restrict (dom ρ), ∀ J,
      Integrable (fun τ ↦ fibreForm ρ g z τ J) (diskMeasure α)) :
    ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g)
noncomputable def upPt (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc z (√(1 - nsq z) : ℂ)
noncomputable def upT (z : Fin n → ℂ) (J : Finset (Fin n)) : Finset (Fin (n + 1)) → ℂ :=
  contract (fun j ↦ conj (upPt z j)) (basisForm (insert (Fin.last n) (lowSet J)))
theorem norm_sq_sub (ζ z : Fin n → ℂ) :
    ‖1 - bdot ζ z‖ ^ 2 - (1 - nsq ζ) * (1 - nsq z) =
      (1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2
noncomputable def aPar (z ζ : Fin n → ℂ) : ℂ :=
  (√(1 - nsq ζ) : ℂ) * √(1 - nsq z) / (1 - bdot ζ z)
theorem one_sub_absASq (h : 1 - bdot ζ z ≠ 0) : 1 - absASq ζ z =
    ((1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2) / ‖1 - bdot ζ z‖ ^ 2
theorem absASq_lt_one (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (h : ζ ≠ z) : absASq ζ z < 1
theorem scalarG_upPt (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (m : ℝ) (p : ℕ) {τ : ℂ}
    (hτ : ‖τ‖ ≤ 1) :
    scalarG m p (upPt z) (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) = scalarG m p z ζ *
      conj ((1 - aPar z ζ * conj τ) ^ (-m : ℂ) * (1 - conj (aPar z ζ) * τ) ^ (-(p : ℂ)))
noncomputable def fibH (a : ℂ) (m : ℝ) (p : ℕ) (τ : ℂ) : ℂ :=
  (1 - a * conj τ) ^ (-m : ℂ) * (1 - conj a * τ) ^ (-(p : ℂ))
noncomputable def kUp (α : ℝ) (z : Fin n → ℂ) (J : Finset (Fin n)) : Form (n + 1) :=
  kappa (α - 1) #J (upPt z) (upT z J)
noncomputable def topV (z : Fin n → ℂ) (J : Finset (Fin n)) : Finset (Fin n) → ℂ :=
  ((1 - nsq z : ℝ) : ℂ) • basisForm J + wedge z (contract (fun j ↦ conj (z j)) (basisForm J))
theorem fibreForm_kUp (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (J I : Finset (Fin n))
    {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    fibreForm (rhoBall n) (kUp α z J) ζ τ I =
      cst n α #J * scalarG (expM n α #J) (#J + 1) z ζ * (-1) ^ #J *
        ((√(1 - nsq z) : ℂ) * wedge z (basisForm J) I *
            conj (fibH (aPar z ζ) (expM n α #J) (#J + 1) τ) -
          (√(1 - nsq ζ) : ℂ)⁻¹ * wedge ζ (topV z J) I *
            conj (τ * fibH (aPar z ζ) (expM n α #J) (#J + 1) τ))
noncomputable def cInt (n : ℕ) (α : ℝ) (q : ℕ) : ℝ :=
  q ! * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α)
theorem conj_kernelInt (α : ℝ) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    conj (kernelInt α J ζ z I) =
      cInt n α #J * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α #J) (#J + 1) z ζ *
        ((jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ) * wedge z (basisForm J) I -
          (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) * (1 - bdot z ζ)⁻¹ *
            wedge ζ (topV z J) I)
theorem opM_kUp (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    {J : Finset (Fin n)} (hJ : #J < n) (I : Finset (Fin n)) :
    opM (rhoBall n) α (kUp α z J) I ζ =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * conj (kernelInt α J ζ z I)
```
Routine helpers not discussed above (complete in Lean): `lowPart_basis`, `topPart_basis`, `init_upPt`, `init_conj_upPt`, `pow_card_basisForm`, `nsq_add`, `norm_aPar_sq`, `nsq_pos`, `norm_aPar_lt_one`, `ae_diskMeasure`, `continuousOn_fibH`, `conj_wedge`, `conj_contract`, `conj_basisForm`.

### `InteriorKernel/Lift.lean`
```lean
theorem coclosed_top (hα : 0 < α) (hu : IsCoclosedL2 (rhoBall n) α u)
    (hc : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) :
    u Finset.univ z = 0
theorem canonical_eq_opKInt (hα : 1 < α) (h : IsCanonical (rhoBall n) α f u) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) (J : Finset (Fin n)) :
    u J z = opKInt α f J z
```
Routine helpers not discussed above (complete in Lean): `nsq_init_le`.

### `InteriorKernel/Parameter.lean`
```lean
theorem norm_cpow_neg_le {w s : ℂ} {R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : δ ≤ ‖w‖)
    (h0 : 0 ≤ s.re) (hs : ‖s‖ ≤ R) :
    ‖w ^ (-s)‖ ≤ δ ^ (-R) * Real.exp (Real.pi * R)
theorem analyticOnNhd_weight (hrm : AEMeasurable r μ) (hAm : AEMeasurable A μ)
    (hhm : AEStronglyMeasurable h μ) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μ, 0 < r x ∧ r x ≤ 1)
    (hA : ∀ᵐ x ∂μ, δ ≤ ‖A x‖)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ r x ^ (ε - 1) * ‖h x‖) μ) :
    AnalyticOnNhd ℝ (fun β : ℝ ↦ ∫ x, ((r x ^ (β - 1) : ℝ) : ℂ) * A x ^ (-(β : ℂ)) * h x ∂μ)
      (Ioi 0)
theorem integrable_weight (hrm : AEMeasurable r μ) (hAm : AEMeasurable A μ)
    (hhm : AEStronglyMeasurable h μ) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μ, 0 < r x ∧ r x ≤ 1)
    (hA : ∀ᵐ x ∂μ, δ ≤ ‖A x‖)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ r x ^ (ε - 1) * ‖h x‖) μ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ ((r x ^ (β - 1) : ℝ) : ℂ) * A x ^ (-(β : ℂ)) * h x) μ
```

### `InteriorKernel/Singularity.lean`
```lean
noncomputable def dlt (z : Fin n → ℂ) : ℝ := 1 - √(nsq z)
theorem one_sub_absASq_ge (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    (1 - nsq z) / 4 * ‖ζ - z‖ ^ 2 ≤ 1 - absASq ζ z
noncomputable def numV (z : Fin n → ℂ) (J : Finset (Fin n)) (ζ : Fin n → ℂ) :
    Finset (Fin n) → ℂ :=
  wedge z (basisForm J) + (-(1 - bdot z ζ)⁻¹) • wedge ζ (topV z J)
theorem numV_eq (h : 1 - bdot z ζ ≠ 0) (J : Finset (Fin n)) : numV z J ζ =
    (1 - bdot z ζ)⁻¹ • ((-bdot z (ζ - z)) • wedge z (basisForm J) +
      (-1 : ℂ) • wedge (ζ - z) (topV z J))
theorem norm_numV_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    ‖numV z J ζ I‖ ≤ (dlt z)⁻¹ * (n * n + n * (1 + n * n)) * ‖ζ - z‖
theorem integrable_sing (hz : nsq z < 1) (hn : 0 < n) {h : (Fin n → ℂ) → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (dom (rhoBall n))))
    (hC : ∀ ζ ∈ dom (rhoBall n), ζ ≠ z → ‖h ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun ζ ↦ (1 - nsq ζ) ^ (ε - 1) * ‖h ζ‖) (dom (rhoBall n))
```
Routine helpers not discussed above (complete in Lean): `ballInner_add_left`, `ballInner_smul_left`, `norm_sq_le_nsq`, `nsq_le_norm_sq`, `dlt_pos`, `dlt_le`, `norm_one_sub_comm`, `norm_contract_le`, `norm_basisForm_le`.

### `InteriorKernel/Expansion.lean`
```lean
noncomputable def jc (M : ℕ) (b : ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  (-1) ^ k * (M.choose k : ℝ) * (ascPochhammer ℝ k).eval (β + b + M + 1) *
    (ascPochhammer ℝ (M - k)).eval (β + k + 1) / M !
noncomputable def preF (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ) (ζ : Fin n → ℂ) : ℂ :=
  ((#J)! * Real.Gamma (n - #J) / π ^ n : ℝ) * ((1 - bdot ζ z) ^ (n - #J - 1))⁻¹ *
    ((1 - bdot z ζ) ^ (#J + 1))⁻¹ * ((absASq ζ z ^ k : ℝ) : ℂ)
noncomputable def gY (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ)
    (ζ : Fin n → ℂ) : ℂ :=
  preF z J k ζ * ((((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * ballInner ζ (g · ζ) (numV z J ζ))
noncomputable def gX (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ)
    (ζ : Fin n → ℂ) : ℂ :=
  preF z J k ζ * ((((1 - absASq ζ z) ^ n)⁻¹ : ℝ) *
    ((1 - absASq ζ z : ℝ) * ballInner ζ (g · ζ) (wedge z (basisForm J))))
noncomputable def wgt (z : Fin n → ℂ) (β : ℝ) (ζ : Fin n → ℂ) : ℂ :=
  (((1 - nsq ζ) ^ (β - 1) : ℝ) : ℂ) * (1 - bdot ζ z) ^ (-(β : ℂ))
noncomputable def iInt (β : ℝ) (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n))
    (ζ : Fin n → ℂ) : ℂ :=
  (ballW n β ζ : ℂ) * ballInner ζ (g · ζ) fun I ↦ conj (kernelInt β J ζ z I)
theorem opKInt_eq (hJ : J ≠ Finset.univ) (β : ℝ) (g : Form n) (z : Fin n → ℂ) :
    opKInt β g J z = ∫ ζ in dom (rhoBall n), iInt β g z J ζ
theorem iInt_expand (hβ : 0 < β) (hz : nsq z < 1) (hζ : nsq ζ < 1) (hJ : #J < n) :
    iInt β g z J ζ = ∑ k ∈ range (n - #J - 1 + 1), (jc (n - #J - 1) (-n) k β : ℂ) *
        (wgt z β ζ * gY g z J k ζ) -
      ∑ k ∈ range (n - #J - 1), (jc (n - #J - 1 - 1) (-n + 1) k β : ℂ) *
        (wgt z β ζ * gX g z J k ζ)
theorem exists_norm_gYX_le (hz : nsq z < 1) {M : ℝ}
    (hg : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M) (J : Finset (Fin n)) (k : ℕ) :
    ∃ C, ∀ ζ ∈ dom (rhoBall n), ζ ≠ z →
      ‖gY g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ) ∧
      ‖gX g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ)
theorem family_props (hJ : #J < n) (k : ℕ) :
    (∀ β : ℝ, 0 < β → IntegrableOn (fun ζ ↦ wgt z β ζ * gY g z J k ζ) (dom (rhoBall n))) ∧
    (∀ β : ℝ, 0 < β → IntegrableOn (fun ζ ↦ wgt z β ζ * gX g z J k ζ) (dom (rhoBall n))) ∧
    AnalyticOnNhd ℝ (fun β ↦ ∫ ζ in dom (rhoBall n), wgt z β ζ * gY g z J k ζ) (Ioi 0) ∧
    AnalyticOnNhd ℝ (fun β ↦ ∫ ζ in dom (rhoBall n), wgt z β ζ * gX g z J k ζ) (Ioi 0)
theorem integrableOn_iInt (hJ : #J < n) (hβ : 0 < β) :
    IntegrableOn (iInt β g z J) (dom (rhoBall n))
theorem analyticOnNhd_opKInt (hJ : #J < n) :
    AnalyticOnNhd ℝ (fun β ↦ opKInt β g J z) (Ioi 0)
```
Routine helpers not discussed above (complete in Lean): `measurable_bdot_left`, `measurable_bdot_right`.

### `InteriorKernel/Box.lean`
```lean
noncomputable def ctr (g : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (conj (z j) * g (insert j J) z)
theorem dbarStarBall_affine (β : ℝ) (g : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    dbarStarBall β g J z = dbarStarBall 0 g J z + β * ctr g J z
theorem isCoclosedL2_dbarStar (hβ : 0 < β) (hV : SmoothUpTo (rhoBall n) V) :
    IsCoclosedL2 (rhoBall n) β (dbarStarBall β V)
theorem isCanonical_of_box (hβ : 0 < β) (hV : SmoothUpTo (rhoBall n) V)
    (hE : SmoothUpTo (rhoBall n) E) (hW : SmoothUpTo (rhoBall n) W)
    (hG : SmoothUpTo (rhoBall n) G) (hF : SmoothUpTo (rhoBall n) F)
    (hWV : ∀ J, EqOn (W J) (dbarStarBall β V J) (dom (rhoBall n)))
    (hGW : ∀ J, EqOn (G J) (dbar W J) (dom (rhoBall n)))
    (hE1 : ∀ j, E {j} = 0) (hF0 : F ∅ = 0)
    (hFG : ∀ J, J ≠ ∅ → EqOn (F J) (G J + dbarStarBall β E J) (dom (rhoBall n))) :
    IsCanonical (rhoBall n) β F W
theorem exists_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ V E, SmoothUpTo (rhoBall n) V ∧ SmoothUpTo (rhoBall n) E ∧ (∀ j, E {j} = 0) ∧
      ∀ J, J ≠ ∅ → f J =ᵐ[volume.restrict (dom (rhoBall n))]
        dbar (dbarStarBall α V) J + dbarStarBall α E J
theorem exists_affine_family (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ F₀ F₁ W₀ W₁ : Form n, SmoothUpTo (rhoBall n) F₀ ∧ SmoothUpTo (rhoBall n) F₁ ∧
      SmoothUpTo (rhoBall n) W₀ ∧ SmoothUpTo (rhoBall n) W₁ ∧
      (∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁)) ∧
      ∀ J, (F₀ + (α : ℂ) • F₁) J =ᵐ[volume.restrict (dom (rhoBall n))] f J
```

### `InteriorKernel/Main.lean`
```lean
theorem opKInt_affine (hβ : 0 < β) (hg : SmoothUpTo (rhoBall n) g)
    (hh : SmoothUpTo (rhoBall n) h) (hz : nsq z < 1) (hJ : #J < n) :
    opKInt β (g + (β : ℂ) • h) J z = opKInt β g J z + β * opKInt β h J z
theorem affine_eq_opKInt {F₀ F₁ W₀ W₁ : Form n} (hF₀ : SmoothUpTo (rhoBall n) F₀)
    (hF₁ : SmoothUpTo (rhoBall n) F₁) (hW₀ : SmoothUpTo (rhoBall n) W₀)
    (hW₁ : SmoothUpTo (rhoBall n) W₁)
    (hc : ∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁))
    (hα : 0 < α) (hz : nsq z < 1) (J : Finset (Fin n)) :
    (W₀ + (α : ℂ) • W₁) J z = opKInt α (F₀ + (α : ℂ) • F₁) J z
theorem theorem51_interior (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (opKInt α f)
```
