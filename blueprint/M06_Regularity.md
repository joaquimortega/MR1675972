# M06 Regularity: Theorem 5.2

**Files.** `CanonicalHomotopy/Regularity/{Calculus,Hardy,Words,Estimate,Transfer,Approx}.lean`, `CanonicalHomotopy/Regularity.lean`,
and until integration `CanonicalHomotopy/Stub/D.lean`. `CanonicalHomotopy/Fibre/Wirtinger.lean` is an unchanged copy of the file of author A.

**Depends on.** M01 (`Fibre/Wirtinger`), M02 (algebra of `ip`), M03 (`prop36`, representatives up to the boundary), M04 (`polyN`, `polyHarm`,
`norm_polyN_le`, …). M05 is not used. **Provides.** `theorem52_canonical`, `theorem52_proj`, `theorem52_adjoint`, `theorem52_box`,
`exists_smooth_decomp`, `exists_poly_approx_smooth`, `dbar_dbar_eqB`, `hardy`, `exists_limit`.

**Status.** Every declaration of the module is proved in Lean. The only `sorry`s behind it are the statements of `Stub/D.lean` (§9).
No proof is left for an implementer; the text below is the mathematical proof, in the order of the files, with the Lean names.

## 1. Overview, and what changed with respect to the README

Notation: 𝔹 the open unit ball of ℂⁿ, `r = 1 − |z|²` on 𝔹 and `0` outside (`rp z = max (−rhoBall n z) 0`),
`E_s(g) = ∫_𝔹 r^s |g|² dm` (`E2 s g`), ∂_j = `dz j`, ∂̄_j = `dzbar j`. A *word* D is a list of letters ∂_j (`.inl j`) and ∂̄_j (`.inr j`), `wd D g` the
derivative, |D| its length, the head being applied last. `L_j = z_j∂_j − z̄_j∂̄_j` (`rot j`).

The paper proves nothing here: p. 260 says that regularity "can be checked" from the kernels. The route (R1)–(R5) of the README was checked step by step.
No step is wrong for the result, but the following was changed, and each change simplifies.

1. **(R2), only the diagonal fields.** The README uses all L_jk = z_j∂_k − z̄_k∂̄_j and divides by |z|² away from 0. Only L_j = L_jj is needed, because of
   the global identity (§3), valid for s > 1 and v smooth:
   `∫ r^s|∂̄_jv|² = ∫ r^s|∂_jv|² − s ∫ r^{s−1} (L_jv) v̄`.
   A letter ∂̄_j costs a letter ∂_j with the same weight, or an L_j and one power of r less, which is exactly the bookkeeping r^{α+|D|}.
2. **(R3) disappears**: nothing is singular at 0, so there is no localisation.
3. **(R4), only s ≥ 2.** The README states Hardy for s > 1. For 1 < s < 2 the proof by one global integration by parts fails, because r_+^{s−1} is not C¹
   across the sphere. The case is not needed: the descent uses the exponents `max(α+|D|−k, 0)`, and Hardy with `s = max(·, 2)`.
4. **No constants.** Instead of `‖·‖_{C^m}` bounds all statements are about families that tend to 0 along a filter (§4). A Cauchy sequence is the family
   `(k,l) ↦ u_k − u_l` over ℕ×ℕ. No norm on C^m is needed.
5. **Passage to smooth f.** For α < 1 the weight r^{α−1} is unbounded, so convergence of N_αf_k in L²(dm) says nothing in L²_α, and one cannot pass to
   the limit in the *definition* of N_α, K_α. The limit is taken instead in pointwise identities on 𝔹 (§7): this gives v, h ∈ 𝓔_*, `f = □_αv + h`, h a holomorphic
   function. The four parts of the theorem follow from this one decomposition and Proposition 3.6 (§8). No uniqueness, no N_α on L², no gap theorem is
   used at that stage.
6. **Junk values at the boundary.** `dz`, `dzbar` use `fderiv ℝ`, which at |z| = 1 is meaningless for a function that is only `ContDiffOn` the closed ball. So
   `SmoothUpTo ρ (dbar f)` is false in general, and every identity is stated on the open ball (`EqB`), with representatives (§8).

The identities of (R2) and (R4) were also checked in exact arithmetic: n = 2, twenty random polynomials, s = 1, 2, 3.

The case n = 0 is included everywhere: 𝔹 is the point, sums over `Fin 0` vanish and no step divides by n.

## 2. `Calculus.lean`: derivatives and the commutation rules (R1), (R2)

**Rules.** `dz_def`, `dzbar_def` unfold the definitions; the algebraic rules come from A's `Fibre/Wirtinger`. `contDiff_infty_dz`, `contDiff_infty_dzbar`,
`ContDiffOn.dz`, `ContDiffOn.dzbar` (U open): a derivative of a C^∞ function is C^∞ (`ContDiffOn.fderiv_of_isOpen`).

**Words.** By induction on D: `contDiff_wd`, `ContDiffOn.wd`; `wd_congr` (locality on an open set); `wd_append`; `wd_dz_comm`: D∂_jg = ∂_jDg, from the symmetry
of second derivatives; `wd_add`, `wd_sub` on open sets; `wd_const_mul`.

**Rotations on functions.** L_j is a derivation (`rot_add`, `rot_mul`, `rot_const_mul`, `rot_neg`, `rot_sum`), `L_jz_k = δ_jk z_k`, `L_jz̄_k = −δ_jk z̄_k`. From the product rule and symmetry
* `rot_dz`: L_j∂_kg = ∂_kL_jg − δ_jk∂_kg; `rot_dzbar`: L_j∂̄_kg = ∂̄_kL_jg + δ_jk∂̄_kg.
* `rot_wd`: L_jDg = DL_jg + χ_j(D)Dg, with χ_j(D) = `wdChar j D` = #{letters ∂̄_j} − #{letters ∂_j}. Induction with the two rules.

**On forms** `lieRot j f J = L_jf_J − 1_{j∈J}f_J`: the Lie derivative, since dz̄_j has weight −1. `lieDz j` acts on coefficients. With `Smooth f` (all coefficients C^∞ on ℂⁿ):
write `starTerm l c g = −∂_lg + z̄_l(Eg + cg)`, E = Σz_k∂_k (`eulerFn`). By definition (`dbarStarBall_eq`)
`(∂̄*_αf)_J = Σ_{l∉J} sgn(l,J) starTerm l (α+n−|J|−1) f_{J∪l}`.
* `dz_starTerm`: ∂_j starTerm_{l,c}g = starTerm_{l,c+1}∂_jg, since ∂_jEg = E∂_jg + ∂_jg and ∂_jz̄_l = 0.
* `rot_starTerm`: L_j starTerm_{l,c}g = starTerm_{l,c}L_jg − δ_jl starTerm_{l,c}g: L_j commutes with E; for j = l both −∂_l and multiplication by z̄_l have weight −1.
* **(R1)** `lieDz_dbar_of_smooth`: ∂_j∂̄ = ∂̄∂_j. `lieDz_dbarStarBall_of_smooth`: ∂_j∂̄*_α = ∂̄*_{α+1}∂_j. Hence `lieDz_boxBall_of_smooth`: ∂_j□_α = □_{α+1}∂_j.
* **(R2)** `lieRot_dbar_of_smooth`: in the term l ∈ J of (∂̄f)_J = Σ sgn(l,J)∂̄_lf_{J∖l} the rule for ∂̄_l adds δ_jl; and 1_{j∈J} = 1_{j∈J∖l} + δ_jl, so both sides agree. In
  `lieRot_dbarStarBall_of_smooth` the term l ∉ J gives −δ_jl and 1_{j∈J∪l} = 1_{j∈J} + δ_jl. Hence `lieRot_boxBall_of_smooth`: L_j□_α = □_αL_j, *with the same α*.

## 3. `Hardy.lean`: integration by parts (spike R4)

**Weights.** `rp` is continuous, 0 ≤ r ≤ 1, positive on 𝔹 and zero off it; `isCompact_cball`: {Σ|z_j|² ≤ 1} is compact. For s ≥ 0 and g continuous on ℂⁿ, r^s g is integrable on 𝔹
(`integrableOn_rp_mul`, `integrableOn_E2`). `E2_nonneg`; `E2_mono`: E_t ≤ E_s if 0 ≤ s ≤ t, as r ≤ 1; `E2_add_le`: E_s(g+h) ≤ 2E_s(g)+2E_s(h);
`E2_const_mul`; `E2_mul_le`: E_s(ag) ≤ E_s(g) if |a| ≤ 1 on 𝔹.

**The basic formula** `integral_fderiv_rp_mul`. s > 1, h ∈ C¹(ℂⁿ), w a vector: `∫_𝔹 r^s D_wh = s ∫_𝔹 r^{s−1}(D_wρ)h`, ρ = |z|²−1. *Proof.* t ↦ max(t,0)^s is C¹ for s > 1
with derivative s·max(t,0)^{s−1} (`hasDerivAt_max_rpow`; at t = 0 the quotient is ≤ |t|^{s−1}). So r^sh ∈ C¹_c(ℂⁿ) and the integral of its derivative is 0
(`TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport`); all terms vanish off 𝔹 because s, s−1 > 0. ∎ Since D_{e_j}ρ = 2Re z_j and D_{ie_j}ρ = 2Im z_j,
* `integral_rp_dz`: ∫r^s∂_jh = s∫r^{s−1}z̄_jh; `integral_rp_dzbar`: ∫r^s∂̄_jh = s∫r^{s−1}z_jh.

**(R2) as an identity** `integral_dzbar_sq`. s > 1, v ∈ C^∞(ℂⁿ): `E_s(∂̄_jv) = E_s(∂_jv) − s∫r^{s−1}(L_jv)v̄`. *Proof.* Apply `integral_rp_dz` to (∂̄_jv)v̄ and `integral_rp_dzbar` to
(∂_jv)v̄. As ∂_jv̄ = conj(∂̄_jv) and ∂̄_jv̄ = conj(∂_jv),
∫r^s(∂_j∂̄_jv)v̄ + E_s(∂̄_jv) = s∫r^{s−1}z̄_j(∂̄_jv)v̄ and ∫r^s(∂̄_j∂_jv)v̄ + E_s(∂_jv) = s∫r^{s−1}z_j(∂_jv)v̄. Subtract. ∎
* `E2_dzbar_le`: E_s(∂̄_jv) ≤ E_s(∂_jv) + (s/2)(E_{s−1}(L_jv) + E_{s−1}(v)), from |ab| ≤ (|a|²+|b|²)/2.

**Hardy.** `radial v` = Rv = Σ_j(z_j∂_jv + z̄_j∂̄_jv).
* `integral_radial`: for t > 1, 2t∫r^{t−1}|z|²h = ∫r^t(2nh + Rh): sum over j the formulas for z_jh and z̄_jh.
* `hardy_identity`: for t > 1, `t E_{t−1}(v) = (n+t)E_t(v) + ∫r^t Re((Rv)v̄)`: take h = |v|², |z|² = 1−r, R|v|² = 2Re((Rv)v̄).
* `hardy_aux`: for s > 2, `E_{s−2}(v) ≤ 2(n+1)²E_s(v) + 2E_s(Rv)`. *Proof.* Put t = s−1 > 1 and multiply the identity by t. Pointwise, with x = r^{s−2},
  t(n+t)x r|v|² ≤ (t²/4)x|v|² + (n+t)²x r²|v|² and t x r|Rv||v| ≤ (t²/4)x|v|² + x r²|Rv|². So t²E_{s−2}(v) ≤ (t²/2)E_{s−2}(v) + (n+t)²E_s(v) + E_s(Rv).
  Divide by t²/2 and use (n+t)/t ≤ n+1, t ≥ 1. ∎ The constant does not depend on s.
* `hardy`: the same for s ≥ 2. At s = 2 apply `hardy_aux` with s = 2+ε, ε = 1/(k+1): the right side is ≤ its value at s = 2 (`E2_mono`), and E_ε(v) → E_0(v) by dominated convergence with
  majorant |v|², r^ε → 1 on 𝔹. ∎

## 4. `Words.lean`: null families

ι an index type with a filter l; a family is a map a : ι → (ℂⁿ → ℂ).
* `UnifNull l a`: for every ε > 0, eventually |a_i| ≤ ε on 𝔹. `L2Null l a`: `eLpNorm (a i) 2 (volume.restrict 𝔹) → 0`.
* `IsNullClass Q`: Q is stable under equality on 𝔹, under sums of families continuous on 𝔹 and under multiplication by a continuous function on ℂⁿ. Both classes are
  (`isNullClass_unif`, `isNullClass_L2`; a continuous function is bounded on 𝔹, `exists_bound_ball`). Continuity is required because `eLpNorm` is ∞ for a function that is not
  a.e. strongly measurable. `UnifNull.l2Null`: 𝔹 has finite volume.
* `AllNull Q g`: every g_i is C^∞ on 𝔹 and `i ↦ wd D (g i)` is in Q for every word D.
* `AllNull.mul`: for c ∈ C^∞(ℂⁿ), cg is `AllNull`. Reverse induction on D (last letter first): D∂_j(cg) = D((∂_jc)g) + D(c∂_jg), and the claim for D holds for all c, g.
* Hence stability under `rot`, `starTerm`, `lieRot`, `dbar`, `dbarStarBall`, `boxBall`.

## 5. `Estimate.lean`: the a priori estimate

**Polynomial functions.** `IsPolyFun g`: g is a polynomial in (z, z̄). `isPoly_iff`: a form is `IsPoly` iff its coefficients are. `IsPolyFun.induction` is the induction principle: constants, sums,
products with z_j, z̄_j. Stable under ∂_j, ∂̄_j, so `IsPoly.lieRot`.

**N_α and the fields.** `polyN α f` (M04) solves □_αN_αf = f on polynomial forms modulo holomorphic functions. By `polyN_comm` an additive operator that
preserves polynomial forms and intertwines □_α and □_β on them intertwines N_α and N_β:
* `lieDz_polyN'`: ∂_jN_α = N_{α+1}∂_j; `lieRot_polyN`: L_jN_α = N_αL_j.
* `rot_wd_polyN`: L_jD(N_αf)_J = D(N_αL_jf)_J + (1_{j∈J} + χ_j(D))D(N_αf)_J.

**Comparison of norms.** With ζ∧· = `wedge z`, by `density_rhoBall`, ⟨f,f⟩ dV = 2ⁿ r^{α−1}(r Σ|f_J|² + Σ|(ζ∧f)_J|²) (`density_self`). Hence, c = `ipConst n α` > 0:
* `E2_le_ip`: c2ⁿE_α(f_J) ≤ ‖f‖²_α (drop the second term);
* `exists_ip_le`: if |f_J| ≤ ε on 𝔹 for all J, then ‖f‖²_α ≤ Cε², because Σ|(ζ∧f)_J|² ≤ n|z|²Σ|f_J|² (`sum_norm_wedge_sq_le`), hence the bracket is ≤ (n+1)2ⁿε², and
  r^{α−1} is integrable (`integrableOn_rpow`, α > 0).

**Step 1** `tendsto_E2_polyN`. *Let α > 0, F_i polynomial forms whose coefficients are uniformly null with all derivatives. Then E_{α+|D|}(D(N_αF_i)_J) → 0 for every word D and every J.*
*Proof.* Induction on the number b of letters ∂̄ in D (`barCount`), strong; inside on |D|, for all α and all F.
 - D empty (`tendsto_E2_polyN_nil`): α²‖N_αF‖²_α ≤ ‖F‖²_α (`norm_polyN_le`) and the two comparisons.
 - D = ∂_jD′: D(N_αF)_J = D′(∂_jN_αF)_J = D′(N_{α+1}∂_jF)_J; apply the inner hypothesis to D′, α+1, ∂_jF: the weight is α+1+|D′| = α+|D|, and b is unchanged.
 - D = ∂̄_jD′: put s = α+|D| > 1, v = D′(N_αF)_J. By `E2_dzbar_le` it is enough that E_s(∂_jv), E_{s−1}(L_jv), E_{s−1}(v) → 0. ∂_jD′ has length |D| and one ∂̄ less: outer
   hypothesis. As s−1 = α+|D′|, v is covered by the outer hypothesis for D′; and L_jv, by `rot_wd_polyN`, by the hypothesis for D′ with the forms L_jF and F. ∎

**Step 2** `tendsto_E2_polyN_sub`. *For all k and D, E_{max(α+|D|−k,0)}(D(N_αF_i)_J) → 0.*
*Proof.* Induction on k; k = 0 is Step 1. For k+1 put s = max(α+|D|+1−k, 2). Then s−2 = max(α+|D|−(k+1), 0). By `hardy` with v = D(N_αF_i)_J it is enough that E_s(v) and E_s(Rv) tend to 0.
s ≥ max(α+|D|−k, 0) gives the first by the case k and `E2_mono`. s ≥ max(α+|D|+1−k, 0) gives E_s(∂_jv), E_s(∂̄_jv) → 0 by the case k for the words ∂_jD, ∂̄_jD, hence E_s(Rv) → 0 as |z_j| ≤ 1
(`tendsto_E2_radial`). ∎

**Step 3** `null_polyN`. Taking k ≥ α+|D|: *D(N_αF_i)_J → 0 in L²(𝔹, dm), for every D and J.* (`eLpNorm_eq_E2`: the norm is √E_0.)

## 6. `Transfer.lean`: from L² bounds of all derivatives to smoothness on the closed ball

`exists_limit`. *Let u_k ∈ C^∞(ℂⁿ) with `(k,l) ↦ u_k − u_l` null in L² with all derivatives along `atTop` on ℕ×ℕ. Then there is v, C^∞ on the closed ball, with u_k − v null in L² with all derivatives.*

The theorem of Tau Ceti, `Convex.exists_contDiffOn_closure_ae_eq_of_forall_wkp`, is for real functions, an inner product space and its `volume`. Steps:
1. `JetNull l μ Ω i g`: the `eLpNorm` of order 2 of `iteratedFDeriv ℝ i (g a)` on Ω tends to 0. Stable under continuous linear maps (`JetNull.clm`), sums, multiples of the measure, and composition
   with a linear isomorphism that preserves the measures (`JetNull.comp`). `aestronglyMeasurable_iteratedFDeriv` for the measurability.
2. `AllNull.jetNull`, `allNull_of_jetNull`: words and jets are equivalent. `fderiv_eq_sum`: Dg = Σ_j(∂_jg dz_j + ∂̄_jg dz̄_j), and ∂_j, ∂̄_j are continuous linear functions of Dg; induction on the order with
   `norm_iteratedFDeriv_fderiv`.
3. `exists_limit_euclid`: Ω convex, open, bounded in a Euclidean space, u_k real. For each m, (u_k) is Cauchy in the Banach space `Wkp` of order m, p = 2, with limit U_m; the values of the U_m agree a.e.,
   since all are the L² limit; the theorem gives g ∈ C^∞(Ω̄) equal to U_0 a.e.; derivatives of u_k − g are bounded by the norm of u_k − U_m (`Wkp.eLpNorm_iteratedFDeriv_le_of_contDiffOn`).
4. `exists_limit`: `Fin n → ℂ` with the sup norm is linearly isomorphic to `EuclideanSpace ℂ (Fin n)`, made real by `InnerProductSpace.complexToReal`. The image of Lebesgue measure is a multiple of `volume`
   (`Measure.isAddLeftInvariant_eq_smul`), in both directions. Apply 3 to Re u_k and Im u_k; v = a + ib. The ball is convex and its closure compact (`convex_domBall`, `isCompact_closure_domBall`).

## 7. `Approx.lean`: polynomial approximation (R5)

`nsq z = Σ|z_j|²`; 𝔹 = {nsq < 1} (`mem_domBall`); ‖z‖² ≤ nsq z for the sup norm; {nsq ≤ R} is compact; `nsq_lt_nine`: nsq z < 1 and nsq(z−u) < 4 imply nsq u < 9.

**Convolution** `conv h q z = ∫h(w)q(z−w)dw`, h continuous with compact support, q continuous.
* `isPolyFun_conv`: q polynomial ⇒ conv h q polynomial, by `IsPolyFun.induction` for all h at once: h∗(z_jq) = z_j(h∗q) − (w_jh)∗q, and the same with z̄_j.
* `fderiv_conv`, `wd_conv`: derivatives fall on h, D(h∗q) = (Dh)∗q. `hasCompactSupport_wd`: supp Dh ⊂ supp h.

**Landau kernel** b(u) = 1 − nsq u/9, `landau k = b^k/m_k`, m_k = ∫_{nsq ≤ 9}b^k > 0 (`landauMass_pos`: b^k ≥ 0 there and > 0 on the open set nsq < 9). It is polynomial (`isPolyFun_landau`).
* `tendsto_landau`: m_k^{−1}∫_{nsq≤9}b^kφ → φ(0), φ continuous: b has a unique maximum 1 at 0 on the compact set
  (`tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`).
* `unifNull_conv_landau`: G continuous, supp G ⊂ {nsq < 4} compact ⇒ G∗landau_k → G uniformly on 𝔹. *Proof.* For z ∈ 𝔹, (G∗landau_k)(z) = ∫G(z−u)landau_k(u)du, and the integrand vanishes unless nsq u < 9. So the
  difference with G(z) is ∫_{nsq≤9}(G(z−u)−G(z))landau_k. Given ε, let δ be given by the uniform continuity of G for ε/2 and M = sup|G|. Then
  |G(z−u)−G(z)| ≤ φ(u) := ε/2 + (2M/δ²)nsq u for all z, u. By `tendsto_landau` the bound tends to φ(0) = ε/2 < ε, uniformly in z. ∎
* `allNull_conv_landau`: the same for all derivatives, applied to G = Dh.

**Dilation** g ∈ C^∞ of the closed ball, t_k = `dil k` = 1 − 1/(k+2) ∈ [1/2, 1).
* `exists_wd_ext`: Dg on 𝔹 extends to a function smooth on the closed ball. Induction, with `fderivWithin` on the closed ball, a convex set with interior, hence of unique differentiability; on 𝔹 it is `fderiv`.
* `wd_dilate`: on 𝔹, D(g(t·)) = t^{|D|}(Dg)(t·). `allNull_dilate`: g(t_k·) → g uniformly on 𝔹 with all derivatives: with G the extension of Dg, |t^{|D|}G(tz) − G(z)| ≤ |t^{|D|}−1| max|G| + |G(tz)−G(z)|, G uniformly
  continuous on the compact closed ball and |tz−z| ≤ 1−t.
* `exists_test_eq`: some h_k ∈ C_c^∞(ℂⁿ) with support in {nsq < 4} equals g(t_k·) on 𝔹. Choose 1 < b < t^{−2} ≤ 4 and χ = smoothTransition((b−nsq z)/(b−1)): χ = 1 for nsq ≤ 1, χ = 0 for nsq ≥ b. h = χg(t·) is smooth where
  t²nsq z < 1, and zero near the points with nsq z > b; the two open sets cover ℂⁿ since t²b < 1.

**Theorem** `exists_polyFun_approx`: polynomials p_k with p_k → g uniformly on 𝔹 with all derivatives. For each k choose m so that |D(h_k∗landau_m − h_k)| ≤ 1/(k+1) on 𝔹 for the finitely many words of length ≤ k
(`List.finite_length_le`, `Filter.eventually_all_finset`); p_k = h_k∗landau_m. Then p_k − g = (p_k − h_k) + (g(t_k·) − g).
**`exists_poly_approx_smooth`**: the same for forms, with p_k,J = 0 whenever f_J = 0.

## 8. `Regularity.lean`: the decomposition and Theorem 5.2

`EqB f g`: the forms agree on 𝔹. `SmoothB f`: smooth on 𝔹. ∂̄, ∂̄*_α, □_α are local and additive on `SmoothB` forms (`dbar_congr`, `dbar_sub`, …). Representatives: for f ∈ 𝓔_* there are forms in 𝓔_* equal on 𝔹 to ∂̄f and
∂̄*_αf (`exists_rep_dbar`, `exists_rep_dbarStar`, from M03).
* `eqOn_zero_of_null`: a constant family that is `AllNull (L2Null atTop)` is zero on 𝔹: norm zero, so zero a.e., and continuous on an open set (`Measure.eqOn_open_of_ae_eq`).
* `dbar_dbar_eqB`: ∂̄²f = 0 on 𝔹 for f ∈ 𝓔_*. With p_k → f polynomial, ∂̄²(p_k−f) is null and equals −∂̄²f.

**`exists_limit_polyN`.** f ∈ 𝓔_*, p_k → f as in §7. By `null_polyN` for the family p_k − p_l over ℕ×ℕ, linearity (`polyN_add`) and `exists_limit`, there is v ∈ 𝓔_* with N_αp_k − v null in L² with all derivatives.

**`exists_box`.** *For f ∈ 𝓔_*, α > 0, there is v ∈ 𝓔_* such that h := f − □_αv satisfies on 𝔹: h_J = 0 for J ≠ ∅; ∂̄h = 0; and h = 0 if f_∅ = 0.*
*Proof.* `polyHarm α p = p − □_αN_αp`. On 𝔹, polyHarm p_k − h = (p_k − f) − □_α(N_αp_k − v), which is null in L² with all derivatives (`AllNull.boxBall`). By M04, (polyHarm p_k)_J = 0 for J ≠ ∅, ∂̄polyHarm p_k = 0, and
polyHarm p_k = 0 if p_k,∅ = 0 — which holds if f_∅ = 0 by the last clause of §7. So h_J, (∂̄h)_J and, if f_∅ = 0, h are constant null families: apply `eqOn_zero_of_null`. ∎

**`exists_smooth_decomp`.** Representatives in 𝓔_*: u of ∂̄*_αv, w of ∂̄v with w_∅ = 0 exactly, q of ∂̄u, r of ∂̄*_αw, and h, zero outside degree 0. Then on 𝔹 `f = q + r + h` and □_αv = q + r.

**Closed and coclosed.** α > 0.
* `isWeakDbar_of_eqB`, `isClosedL2_of_dbar_eq`: for f ∈ 𝓔_* the classical ∂̄ is the weak one, and 𝓔_* ⊂ L²_α.
* `ip_eq_of_eqB`: for v ∈ 𝓔_*, u = ∂̄*_αv on 𝔹 and ∂̄a = b weakly, a, b ∈ L²_α: (a,u)_α = (b,v)_α. This is `prop36`.
* `isCoclosedL2_of_eqB`: hence u ⟂ closed forms (b = 0).
* `isProj_of_decomp`: q + h is the projection P_αf on ker ∂̄: ∂̄q = ∂̄²u = 0 and ∂̄h = 0; f − (q+h) = r = ∂̄*_αw is coclosed.

**The four statements** (pinned, moved verbatim from `Statements.lean`).
* `theorem52_canonical` (K_αf, f_∅ = 0): h = 0 on 𝔹. The form is u = ∂̄*_αv: coclosed, with ∂̄u = q, and q is the projection of f: closed, and f − q = r coclosed.
* `theorem52_proj`: P_αf = q + h ∈ 𝓔_*.
* `theorem52_adjoint` (K*_αf): the form is w = ∂̄v, w_∅ = 0. Let `IsCanonical g u′`: u′ coclosed, ∂̄u′ = π, π = P_αg. Then
  (u′,f) = (u′, q+h) + (u′, r) = 0 + (π, w) = (g, w) − (g−π, w) = (g, w): u′ ⟂ the closed form q+h; `ip_eq_of_eqB` for r = ∂̄*_αw; g−π ⟂ the closed form w (∂̄w = ∂̄²v = 0).
* `theorem52_box`: v, and h as the projection of the function f_∅. It must be shown that f_0 − h is coclosed, f_0 the degree 0 part of f. In degree 0, q_∅ = (∂̄u)_∅ = 0, so f_∅ − h_∅ = r_∅ = (∂̄*_αw¹)_∅, with
  w¹ the part of w of degree 1, and (∂̄*_αw¹)_J = 0 for J ≠ ∅ since |J∪l| ≠ 1. So f_0 − h = ∂̄*_αw¹ on 𝔹, coclosed.

## 9. Requests

*To the coordinator, at integration:*
1. Delete `Stub/D.lean`; in `Regularity/Calculus.lean` replace its import by the modules of M03 and M04. The statements of the stub agree with those of bp-A and bp-C by a textual comparison (`D` in `IsWeakDbar.of_contDiffOn` is
   a `variable` there; `toForm` is written through `pev` in C). The module was also compiled, as a trial, against the real files `PolyForms/*` and `Stub/C` of bp-C: no error and no clash of names.
2. `isDefining_rhoBall` and `dbarStar_rhoBall` are defined **both** in bp-A (`Adjoint/Formal`) and in bp-C (`PolyForms/BallMetric`): one must go.
3. `Fibre/Wirtinger.lean` is here only as a copy of bp-A; keep A's.

*Used from A:* `ipConst`, `ipConst_pos`, `ip_conj_symm`, `ip_congr_ae`, `ip_sub_left`, `ip_add_right`, `MemL2.sub`, `integrableOn_rpow`, `MemL2.of_smoothUpTo`, `SmoothUpTo.exists_dbar`,
`SmoothUpTo.exists_dbarStar`, `prop36`, `IsWeakDbar.of_contDiffOn`, `isDefining_rhoBall`, `dbarStar_rhoBall`.
*Used from C:* `density_rhoBall`, `sum_norm_wedge_sq_le`, `IsPoly.{contDiff,memL2,add,sub,lieDz,polyN}`, `dbar_dbar_of_isPoly`, `polyN_comm`, `polyN_add`, `polyHarm_apply`, `dbar_polyHarm`, `polyHarm_eq_zero`,
`norm_polyN_le`, and the definitions `PForm`, `toForm`, `IsPoly`, `boxBall`, `polyN`, `polyHarm`.

## 10. NOTEBOOK candidates

* **p. 260, Theorem 5.2, gap** (completes N-63). Printed: "by looking directly at the formula for the interior values one can check that this is true for all α", "it is then easy to check". There is no proof for 0 < α < 1 nor for K*_α.
  Correction: §§2–8, a proof without kernels for every α > 0, formalised.
* **p. 260, Theorem 5.2, "for any α ≥ 0"**: must be α > 0 (N-62).
* **Simplification** (sharpens N-92). Of the fields z_j∂_k − z̄_k∂̄_j only the diagonal ones are needed, by
  ∫r^s|∂̄_jv|² = ∫r^s|∂_jv|² − s∫r^{s−1}(L_jv)v̄; Hardy's inequality is needed only for s ≥ 2, where one integration by parts proves it.
* **Simplification.** All parts of Theorem 5.2 follow from one statement: every f ∈ 𝓔_* is □_αv + h with v ∈ 𝓔_* and h a holomorphic function in 𝓔; then K_αf = ∂̄*_αv, K*_αf = ∂̄v, P_αf = ∂̄∂̄*_αv + h.

## 11. The Lean statements

All the statements are in the Lean files; these are the ones that other modules may use. Conventions: `variable {n : ℕ} {α : ℝ} {f : Form n}`, namespace `CH`.
`exists_poly_approx_smooth` is uniform convergence of all derivatives on the *open* ball; `UnifNull.eventually_closure` gives the bound of order 0 on the closed ball. There is no `C^m` norm in the module.

```lean
def wd : List (Fin n ⊕ Fin n) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | [], g => g
  | .inl j :: D, g => dz j (wd D g)
  | .inr j :: D, g => dzbar j (wd D g)

def UnifNull (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ dom (rhoBall n), ‖a i z‖ ≤ ε

def L2Null (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  Tendsto (fun i ↦ eLpNorm (a i) 2 (volume.restrict (dom (rhoBall n)))) l (𝓝 0)

structure AllNull (Q : (ι → (Fin n → ℂ) → ℂ) → Prop) (g : ι → (Fin n → ℂ) → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (g i) (dom (rhoBall n))
  null : ∀ D, Q fun i ↦ wd D (g i)

def rp (z : Fin n → ℂ) : ℝ := max (-rhoBall n z) 0

def E2 (s : ℝ) (g : (Fin n → ℂ) → ℂ) : ℝ := ∫ z in dom (rhoBall n), rp z ^ s * ‖g z‖ ^ 2

theorem hardy (hs : 2 ≤ s) (hv : ContDiff ℝ ∞ v) :
    E2 (s - 2) v ≤ 2 * (n + 1) ^ 2 * E2 s v + 2 * E2 s (radial v)

theorem exists_limit {u : ℕ → (Fin n → ℂ) → ℂ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : AllNull (L2Null atTop) fun p : ℕ × ℕ ↦ fun z ↦ u p.1 z - u p.2 z) :
    ∃ v, ContDiffOn ℝ ∞ v (closure (dom (rhoBall n))) ∧
      AllNull (L2Null atTop) fun k z ↦ u k z - v z

theorem exists_poly_approx_smooth {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p : ℕ → Form n, (∀ k, IsPoly (p k)) ∧ (∀ J, f J = 0 → ∀ k, p k J = 0) ∧
      ∀ J, AllNull (UnifNull atTop) fun k z ↦ p k J z - f J z

theorem UnifNull.eventually_closure {ι : Type*} {l : Filter ι} {a : ι → (Fin n → ℂ) → ℂ}
    (ha : UnifNull l a) (ca : ∀ i, ContinuousOn (a i) (closure (dom (rhoBall n)))) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ z ∈ closure (dom (rhoBall n)), ‖a i z‖ ≤ ε

def EqB (f g : Form n) : Prop := ∀ J, EqOn (f J) (g J) (dom (rhoBall n))

theorem dbar_dbar_eqB (hf : SmoothUpTo (rhoBall n) f) : EqB (dbar (dbar f)) 0

theorem exists_smooth_decomp (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v u w q r h : Form n, SmoothUpTo (rhoBall n) v ∧ SmoothUpTo (rhoBall n) u ∧
      SmoothUpTo (rhoBall n) w ∧ SmoothUpTo (rhoBall n) q ∧ SmoothUpTo (rhoBall n) r ∧
      SmoothUpTo (rhoBall n) h ∧ EqB u (dbarStarBall α v) ∧ EqB w (dbar v) ∧ w ∅ = 0 ∧
      EqB q (dbar u) ∧ EqB r (dbarStarBall α w) ∧ EqB f (q + r + h) ∧ EqB (dbar h) 0 ∧
      (∀ J ≠ ∅, h J = 0) ∧ (f ∅ = 0 → EqB h 0) ∧ EqB (boxBall α v) (q + r)

theorem theorem52_canonical (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ u, SmoothUpTo (rhoBall n) u ∧ IsCanonical (rhoBall n) α f u

theorem theorem52_proj (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p, SmoothUpTo (rhoBall n) p ∧ IsProj (rhoBall n) α f p

theorem theorem52_adjoint (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ v ∅ = 0 ∧
      ∀ g u, IsCanonical (rhoBall n) α g u → ip (rhoBall n) α u f = ip (rhoBall n) α g v

theorem theorem52_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) : ∃ v p,
    SmoothUpTo (rhoBall n) v ∧ IsProj (rhoBall n) α (fun J ↦ if J = ∅ then f ∅ else 0) p ∧
      ∀ J, EqOn (dbar (dbarStarBall α v) J + dbarStarBall α (dbar v) J) (f J - p J)
        (dom (rhoBall n))
```
