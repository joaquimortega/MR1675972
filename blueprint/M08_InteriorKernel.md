# M08. The kernel (5.3) of the ball

Paper: §5, Theorem 5.1, the values in the interior (5.3).

## Contents

0. Overview
1. The fibre integrals (`InteriorKernel/Disc.lean`)
2. Jacobi polynomials (`InteriorKernel/Jacobi.lean`)
3. The kernel on the fibres (`InteriorKernel/Fibre.lean`)
4. The case α > 1 (`InteriorKernel/Lift.lean`)
5. Analyticity of a weighted integral (`InteriorKernel/Parameter.lean`)
6. The diagonal (`InteriorKernel/Singularity.lean`)
7. Analyticity of (5.3) in the weight (`InteriorKernel/Expansion.lean`)
8. The affine family (`InteriorKernel/Box.lean`)
9. Theorem 5.1 in the interior (`InteriorKernel/Main.lean`)
10. Edge cases
11. NOTEBOOK candidates
12. Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`.
`InteriorKernel.lean` imports `InteriorKernel/Main.lean`. The main theorem and
`InteriorKernel/Disc.lean` are in the namespace CH; the other declarations are in the namespace
CH.Kernel.

## Dependencies

| File | Imports |
|---|---|
| `InteriorKernel/Disc.lean` | `BoundaryKernel/Series.lean` (M07); `TauCeti.Analysis.SpecialFunctions.Zonal.Disk.Orthogonality` |
| `InteriorKernel/Jacobi.lean` | `Defs.lean`, `BoundaryKernel/Series.lean`; `TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation` |
| `InteriorKernel/Fibre.lean` | `BoundaryKernel/Core.lean` (M07), `InteriorKernel/Jacobi.lean` |
| `InteriorKernel/Lift.lean` | `InteriorKernel/Fibre.lean` |
| `InteriorKernel/Parameter.lean` | Mathlib; `TauCeti.Analysis.Complex.ParametricIntegralHolomorphy` |
| `InteriorKernel/Singularity.lean` | `InteriorKernel/Fibre.lean`, `InteriorKernel/Parameter.lean`; `TauCeti.MeasureTheory.Integral.NormRpow` |
| `InteriorKernel/Expansion.lean` | `InteriorKernel/Singularity.lean` |
| `InteriorKernel/Box.lean` | `Regularity.lean` (M06), `BoundaryKernel/Core.lean` |
| `InteriorKernel/Main.lean` | `InteriorKernel/Box.lean`, `InteriorKernel/Expansion.lean`, `InteriorKernel/Lift.lean`, `DDbar/Theorem61.lean` (M10) |

Used from M07: `wedge_boundary_eq`, `integrableOn_kInt`, `ballInner`, `ip_eq_integral` and the
integrals of `BoundaryKernel/Series.lean`. Used from M06: `theorem52_box`. Used from M10:
`AEForm.ballEq`. Used from M03: `IsCanonical.ae_eq`. Used from M09 (through
M07): `theorem43_canonical`, `ip_rhoUp_lift`, `density_rhoUp_lift`, `opM_eq_integral`,
`integrableOn_domUp`, `formInner_integral_right`. M07 uses `InteriorKernel/Disc.lean`, which
depends only on the series of M07; there is no cycle.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `theorem51_interior`, `theorem51_interior_eqOn` | `InteriorKernel/Main.lean` | Theorem 5.1, (5.3) |

The kernel and the integral operator of the statement are defined in `Defs.lean`:

```lean
def kernelInt (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let q := #J
  let zb := fun j ↦ conj (z j)
  let ζb := fun j ↦ conj (ζ j)
  let P₁ : ℂ := jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z)
  let P₂ : ℂ := jacobiAt (n - q - 1) α (-n) (absASq ζ z)
  ((q.factorial * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ ((n + α - q : ℝ) : ℂ) * (1 - bdot z ζ) ^ (q + 1) *
      ((1 - absASq ζ z) ^ n : ℝ))) •
    (((1 - bdot ζ z) * P₁) • wedge zb (basisForm J) +
      (rhoBall n z * P₂) • wedge ζb (basisForm J) +
      P₂ • wedge zb (wedge ζb (contract z (basisForm J))))
```

```lean
def opKInt (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = Finset.univ then 0 else pairing α f fun ζ ↦ kernelInt α J ζ z
```

## 0. Overview

Notation of M07, and: t = |a|² = `absASq ζ z` = (1−|ζ|²)(1−|z|²)/|A|²; q = #J, M = n−q−1; P_M^{(a,b)} means the value at 1−2t (`jacobiAt M a b t`); e_J = `basisForm J`;
w = √(1−|z|²); V = `topV z J` = (1−|z|²)e_J + z∧(z̄⌟e_J); c_I = `cInt n α q` = q!Γ(α)Γ(n−q)/Γ(n+α).

**α > 1.** Let u be canonical for f in 𝔹ⁿ, weight α. Then ũ is canonical for f̃ in 𝔹ⁿ⁺¹, weight α−1 (Theorem 4.3). At the boundary point Z = (z,w), (5.2) gives
(Z∧ũ(Z))_{J∪{n+1}} = (−1)^q w u_J(z) as (f̃,κ_Z)_{α−1}. By Fubini on the fibres this is (f,Mκ_Z)_α, and Mκ_Z is computed by two disc integrals, which are
hypergeometric functions, and by Euler's transformation: Mκ_Z = (−1)^q w·conj(kernel (5.3)).

**0 < α ≤ 1.** Let v solve □_αv = f (Theorem 5.2, the projection vanishes since f_∅ = 0). ∂̄*_β is affine in β: ∂̄*_βg = ∂̄*_0g + βz̄⌟g. So
W_β = ∂̄*_βv = W₀+βW₁ and F_β = ∂̄∂̄*_βv + ∂̄*_β∂̄v = F₀+βF₁ are smooth on the closed ball, W_β is canonical for F_β in weight β for **every** β > 0, and F_α = f. For
z fixed, β ↦ (W_β)_J(z) − K_β(F_β)_J(z), K_β the integral operator (5.3), is real analytic on (0,∞) and vanishes for β > 1. Hence it vanishes at α.

* The paper continues the operator identity (5.8) and the self-adjointness of ∂̄K'_α, and concludes by a Hilbert space argument. The affine family needs no polynomials, no uniform approximation of smooth
  forms and no boundedness of (5.3) between spaces of continuous functions. (`exists_poly_approx_smooth` of M06 and `analyticOnNhd_polyK` of M04 are not used.)
* Lemma 5.3, (5.6)–(5.8), H'_α are not used.
* Proposition 5.4 cannot be applied to κ_Z, |Z| = 1, as printed: κ_Z ∉ L²_{α−1}(𝔹ⁿ⁺¹). It is replaced by Fubini under integrability of the density
  (`ip_lift_eq_ip_opM_of_integrable`).

## 1. `Disc.lean`: the fibre integrals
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
```lean
theorem canonical_eq_opKInt (hα : 1 < α) (h : IsCanonical (rhoBall n) α f u) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) (J : Finset (Fin n)) :
    u J z = opKInt α f J z
```

* **`canonical_eq_opKInt`** (α > 1; u canonical for f; f bounded on D; u continuous on the closed ball; |z| < 1): u_J(z) = (K_αf)_J(z), the integral operator. J = univ: `coclosed_top`, and
  `opKInt` is 0 by definition. J ≠ univ: §0; u_{J}(z)(−1)^q w = (Z∧ũ(Z))_{J∪{n+1}} (`topPart_wedge`), divide by (−1)^q w ≠ 0. The exceptional point ζ = z has measure 0 (n ≥ 1).

## 5. `Parameter.lean`: analyticity of a weighted integral
μ any measure; 0 < r ≤ 1 and |A| ≥ δ > 0 a.e.; ∫r^{ε−1}|h| < ∞ for all ε > 0.
* `norm_cpow_neg_le`: |A| ≥ δ, δ ≤ 1, Re s ≥ 0, |s| ≤ R ⇒ |A^{−s}| ≤ δ^{−R}e^{πR}.
* **`analyticOnNhd_weight`**: β ↦ ∫r^{β−1}A^{−β}h dμ is real analytic on (0,∞). Holomorphic in s on Re s > 0 (`TauCeti.analyticOnNhd_integral_of_dominated`): on the disc |s−s₀| < Re s₀/2 the
  integrand is ≤ C r^{Re s₀/2−1}|h|. Restrict to real s.
* `integrable_weight`: the integrand is integrable for β > 0.

## 6. `Singularity.lean`: the diagonal ζ = z
`dlt z` = δ = 1−|z| ≤ |A| for |ζ| ≤ 1. `ballInner_add`, `ballInner_add_left`, `ballInner_smul_left`, `norm_ballInner_le`: |B_ζ(v,w)| ≤ 2ⁿMN + 2ⁿ(nM)(nN). ‖·‖ is the sup norm: ‖d‖² ≤ |d|² ≤ n‖d‖².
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
```lean
theorem exists_affine_family (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ F₀ F₁ W₀ W₁ : Form n, SmoothUpTo (rhoBall n) F₀ ∧ SmoothUpTo (rhoBall n) F₁ ∧
      SmoothUpTo (rhoBall n) W₀ ∧ SmoothUpTo (rhoBall n) W₁ ∧
      (∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁)) ∧
      ∀ J, (F₀ + (α : ℂ) • F₁) J =ᵐ[volume.restrict (dom (rhoBall n))] f J
```

* **`exists_affine_family`** (α > 0, f smooth on the closed ball, f_∅ = 0): ∃F₀,F₁,W₀,W₁ smooth on the closed ball, W₀+βW₁ canonical for F₀+βF₁ in weight β for all β > 0, and F₀+αF₁ = f a.e. on D.
  W₀ = extension of ∂̄*_0V (`SmoothUpTo.exists_dbarStar` with weight 0, `dbarStar_rhoBall`), W₁ = z̄⌟V; G₀,G₁ = extensions of ∂̄W₀,∂̄W₁; H₀ = extension of ∂̄*_0E, H₁ = z̄⌟E; F_i = G_i+H_i, with the
  component ∅ replaced by 0. The extensions are needed because `dbar f`, `dbarStarBall β f` have junk values on ∂D.

## 9. `Main.lean`
* `exists_bound`, `aesm_smooth`, `continuousOn_ball`; `opKInt_affine`: K_β(g+βh) = K_βg+βK_βh (the integrals converge); `opKInt_congr_ae`.
* **`affine_eq_opKInt`**: for the family of §8, |z| < 1, α > 0: (W₀+αW₁)_J(z) = (K_α(F₀+αF₁))_J(z). J = univ: `coclosed_top`. J ≠ univ: both sides are analytic on (0,∞) and agree on (1,∞) by
  `canonical_eq_opKInt`; `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` at β = 2.
```lean
theorem theorem51_interior (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (opKInt α f)
```

* **`theorem51_interior`**: take the family of §8 (`exists_affine_family`). By `affine_eq_opKInt` and `opKInt_congr_ae`, `W₀+αW₁` equals `K_α f` on D. It is
  canonical for `F₀+αF₁`, which equals f a.e.; conclude with `IsCanonical.congr_ae`.

```lean
theorem theorem51_interior_eqOn {u : Form n} (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) (J : Finset (Fin n)) :
    EqOn (u J) (opKInt α f J) (dom (rhoBall n))
```

*Proof.* Take the same family (`exists_affine_family`). `W₀+αW₁` is canonical for f (`IsCanonical.congr_ae`), and so is u. Hence they agree a.e. (`IsCanonical.ae_eq`),
and everywhere in D because both are smooth (`AEForm.ballEq`, `smoothUpTo_affine`). Conclude with `affine_eq_opKInt` and `opKInt_congr_ae`. □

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

## 12. Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `InteriorKernel/Disc.lean`

```lean
theorem integrableOn_diskWeight {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun τ : ℂ ↦ (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ))
      (Metric.ball 0 1)

theorem integral_disk_moment {γ : ℝ} (hγ : -1 < γ) (k l : ℕ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ ^ k * conj τ ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) else 0

theorem norm_conj_mul_le (a : ℂ) :
    ∀ᵐ τ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), ‖conj a * τ‖ ≤ ‖a‖

theorem integral_disk_moment_mul (hγ : -1 < γ) (a : ℂ) (k l : ℕ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        ((conj a * τ) ^ k * conj (conj a * τ) ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) *
        ((‖a‖ ^ 2 : ℝ) : ℂ) ^ k else 0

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
theorem ascPochhammer_succ_left' (k : ℕ) (x : ℝ) : (ascPochhammer ℝ (k + 1)).eval x =
    x * (ascPochhammer ℝ k).eval (x + 1)

theorem jacobiAt_sub (m : ℕ) (a b t : ℝ) :
    jacobiAt (m + 1) a b t - jacobiAt (m + 1) (a - 1) b t = (1 - t) * jacobiAt m a (b + 1) t

theorem jacobiAt_zero (a b t : ℝ) : jacobiAt 0 a b t = 1

theorem continuous_jacobiAt (m : ℕ) (a b : ℝ) : Continuous (jacobiAt m a b)

theorem jacobiAt_eq_hyp (M : ℕ) {a : ℝ} (ha : 0 < a + 1) (b : ℝ) {t : ℝ} (ht : |t| < 1) :
    ((jacobiAt M a b t : ℝ) : ℂ) = ((ascPochhammer ℝ M).eval (a + 1) / M ! : ℝ) *
      ordinaryHypergeometric (-M : ℂ) ((a + b + M + 1 : ℝ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ)

theorem hyp_eq_jacobiAt {n M q : ℕ} (hn : n = M + q + 1) {a : ℝ} (ha : 0 < a + 1) {m : ℝ}
    (hm : m = a + 1 + M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ordinaryHypergeometric (m : ℂ) ((q + 1 : ℕ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ) =
      ((((1 - t) ^ n)⁻¹ * (M ! / (ascPochhammer ℝ M).eval (a + 1)) *
        jacobiAt M a (-n) t : ℝ) : ℂ)
```

### `InteriorKernel/Fibre.lean`

```lean
theorem ip_lift_eq_ip_opM_of_integrable {ρ : (Fin n → ℂ) → ℝ} (hρ : IsDefining ρ) (hα : 1 < α)
    {g : Form (n + 1)}
    (hi : IntegrableOn (density (rhoUp ρ) (α - 1) (lift f) g) (dom (rhoUp ρ)))
    (hg : ∀ᵐ z ∂volume.restrict (dom ρ), ∀ J,
      Integrable (fun τ ↦ fibreForm ρ g z τ J) (diskMeasure α)) :
    ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g)

theorem lowPart_contract (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ)
    (I : Finset (Fin n)) : lowPart (contract a g) I =
      (-1) ^ #I * a (Fin.last n) * topPart g I + contract (Fin.init a) (lowPart g) I

theorem topPart_contract (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ) :
    topPart (contract a g) = contract (Fin.init a) (topPart g)

noncomputable def upPt (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc z (√(1 - nsq z) : ℂ)

theorem nsq_snoc (z : Fin n → ℂ) (w : ℂ) :
    nsq (Fin.snoc z w : Fin (n + 1) → ℂ) = nsq z + ‖w‖ ^ 2

theorem bdot_snoc (z ζ : Fin n → ℂ) (w v : ℂ) :
    bdot (Fin.snoc z w : Fin (n + 1) → ℂ) (Fin.snoc ζ v) = bdot z ζ + conj w * v

theorem nsq_upPt {z : Fin n → ℂ} (hz : nsq z ≤ 1) : nsq (upPt z) = 1

noncomputable def upT (z : Fin n → ℂ) (J : Finset (Fin n)) : Finset (Fin (n + 1)) → ℂ :=
  contract (fun j ↦ conj (upPt z j)) (basisForm (insert (Fin.last n) (lowSet J)))

theorem lowPart_basis (J : Finset (Fin n)) :
    lowPart (basisForm (insert (Fin.last n) (lowSet J))) = 0

theorem topPart_basis (J : Finset (Fin n)) :
    topPart (basisForm (insert (Fin.last n) (lowSet J))) = basisForm J

theorem init_upPt (z : Fin n → ℂ) : Fin.init (upPt z) = z

theorem init_conj_upPt (z : Fin n → ℂ) :
    Fin.init (fun j ↦ conj (upPt z j)) = fun j ↦ conj (z j)

theorem pow_card_basisForm (J I : Finset (Fin n)) :
    (-1 : ℂ) ^ #I * basisForm J I = (-1) ^ #J * basisForm J I

theorem lowPart_wedge_upT (z : Fin n → ℂ) (J : Finset (Fin n)) :
    lowPart (wedge (upPt z) (upT z J)) =
      ((-1) ^ #J * (√(1 - nsq z) : ℂ)) • wedge z (basisForm J)

theorem topPart_wedge_upT {z : Fin n → ℂ} (hz : nsq z ≤ 1) (J : Finset (Fin n)) :
    (fun I ↦ (-1) ^ #I * topPart (wedge (upPt z) (upT z J)) I) =
      (-1 : ℂ) ^ #J • (((1 - nsq z : ℝ) : ℂ) • basisForm J +
        wedge z (contract (fun j ↦ conj (z j)) (basisForm J)))

theorem nsq_add (z d : Fin n → ℂ) : nsq (z + d) = nsq z + 2 * (bdot d z).re + nsq d

theorem norm_sq_sub (ζ z : Fin n → ℂ) :
    ‖1 - bdot ζ z‖ ^ 2 - (1 - nsq ζ) * (1 - nsq z) =
      (1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2

noncomputable def aPar (z ζ : Fin n → ℂ) : ℂ :=
  (√(1 - nsq ζ) : ℂ) * √(1 - nsq z) / (1 - bdot ζ z)

theorem norm_aPar_sq (hz : nsq z ≤ 1) (hζ : nsq ζ ≤ 1) :
    ‖aPar z ζ‖ ^ 2 = absASq ζ z

theorem one_sub_absASq (h : 1 - bdot ζ z ≠ 0) : 1 - absASq ζ z =
    ((1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2) / ‖1 - bdot ζ z‖ ^ 2

theorem nsq_pos (h : z ≠ 0) : 0 < nsq z

theorem absASq_lt_one (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (h : ζ ≠ z) : absASq ζ z < 1

theorem norm_aPar_lt_one (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (h : ζ ≠ z) : ‖aPar z ζ‖ < 1

theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s

theorem scalarG_upPt (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (m : ℝ) (p : ℕ) {τ : ℂ}
    (hτ : ‖τ‖ ≤ 1) :
    scalarG m p (upPt z) (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) = scalarG m p z ζ *
      conj ((1 - aPar z ζ * conj τ) ^ (-m : ℂ) * (1 - conj (aPar z ζ) * τ) ^ (-(p : ℂ)))

noncomputable def fibH (a : ℂ) (m : ℝ) (p : ℕ) (τ : ℂ) : ℂ :=
  (1 - a * conj τ) ^ (-m : ℂ) * (1 - conj a * τ) ^ (-(p : ℂ))

theorem ae_diskMeasure (α : ℝ) : ∀ᵐ τ ∂diskMeasure α, τ ∈ Metric.ball (0 : ℂ) 1

theorem continuousOn_fibH {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ContinuousOn (fibH a m p) (Metric.closedBall 0 1)

theorem integrable_diskMeasure (hα : 1 < α) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 1)) : Integrable F (diskMeasure α)

theorem integral_fibH (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ∫ τ, fibH a m p τ ∂diskMeasure α =
      ordinaryHypergeometric (m : ℂ) (p : ℂ) (α : ℂ) ((‖a‖ ^ 2 : ℝ) : ℂ)

theorem integral_mul_fibH (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ∫ τ, τ * fibH a m p τ ∂diskMeasure α =
      a * m / α * ordinaryHypergeometric (m + 1 : ℂ) (p : ℂ) (α + 1 : ℂ)
        ((‖a‖ ^ 2 : ℝ) : ℂ)

noncomputable def kUp (α : ℝ) (z : Fin n → ℂ) (J : Finset (Fin n)) : Form (n + 1) :=
  kappa (α - 1) #J (upPt z) (upT z J)

theorem expM_up (n : ℕ) (α : ℝ) (q : ℕ) : expM (n + 1) (α - 1) q = expM n α q

theorem cst_up (n : ℕ) (α : ℝ) (q : ℕ) : cst (n + 1) (α - 1) q = cst n α q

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

theorem integrable_fibreForm_kUp (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (J I : Finset (Fin n)) :
    Integrable (fun τ ↦ fibreForm (rhoBall n) (kUp α z J) ζ τ I) (diskMeasure α)

theorem conj_wedge (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (wedge a v I) = wedge (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I

theorem conj_contract (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (contract a v I) = contract (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I

theorem conj_basisForm (J I : Finset (Fin n)) : conj (basisForm J I) = basisForm J I

noncomputable def cInt (n : ℕ) (α : ℝ) (q : ℕ) : ℝ :=
  q ! * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α)

theorem conj_kernelInt (α : ℝ) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    conj (kernelInt α J ζ z I) =
      cInt n α #J * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α #J) (#J + 1) z ζ *
        ((jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ) * wedge z (basisForm J) I -
          (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) * (1 - bdot z ζ)⁻¹ *
            wedge ζ (topV z J) I)

theorem const_eq₁ {M q : ℕ} (hn : n = M + q + 1) (hα : 0 < α) :
    cst n α q * (M ! / (ascPochhammer ℝ M).eval α) = cInt n α q

theorem const_eq₂ {M q : ℕ} (hn : n = M + q + 1) (hα : 0 < α) :
    cst n α q * (expM n α q / α) * (M ! / (ascPochhammer ℝ M).eval (α + 1)) = cInt n α q

theorem opM_kUp (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    {J : Finset (Fin n)} (hJ : #J < n) (I : Finset (Fin n)) :
    opM (rhoBall n) α (kUp α z J) I ζ =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * conj (kernelInt α J ζ z I)
```

### `InteriorKernel/Lift.lean`

```lean
theorem nsq_init_le (x : Fin (n + 1) → ℂ) : nsq (Fin.init x : Fin n → ℂ) ≤ nsq x

theorem continuousOn_lift (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1})
    (K : Finset (Fin (n + 1))) : ContinuousOn (lift u K) {ζ | nsq ζ ≤ 1}

theorem norm_lift_le {M : ℝ} (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (K : Finset (Fin (n + 1))) : ∀ ζ ∈ dom (rhoBall (n + 1)), ‖lift f K ζ‖ ≤ |M|

theorem integrableOn_density_kappa (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hz : nsq z = 1)
    (T : Finset (Fin n) → ℂ) :
    IntegrableOn (density (rhoBall n) α f (kappa α q z T)) (dom (rhoBall n))

theorem coclosed_top (hα : 0 < α) (hu : IsCoclosedL2 (rhoBall n) α u)
    (hc : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) :
    u Finset.univ z = 0
```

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
theorem ballInner_add (ζ : Fin n → ℂ) (v w w' : Finset (Fin n) → ℂ) :
    ballInner ζ v (w + w') = ballInner ζ v w + ballInner ζ v w'

theorem ballInner_add_left (ζ : Fin n → ℂ) (v v' w : Finset (Fin n) → ℂ) :
    ballInner ζ (v + v') w = ballInner ζ v w + ballInner ζ v' w

theorem ballInner_smul_left (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) (c : ℂ) :
    ballInner ζ (c • v) w = c * ballInner ζ v w

theorem norm_ballInner_le {v w : Finset (Fin n) → ℂ} {M N : ℝ} (hζ : nsq ζ ≤ 1)
    (hv : ∀ J, ‖v J‖ ≤ M) (hw : ∀ J, ‖w J‖ ≤ N) :
    ‖ballInner ζ v w‖ ≤ 2 ^ n * (M * N) + 2 ^ n * (n * M * (n * N))

theorem norm_sq_le_nsq (d : Fin n → ℂ) : ‖d‖ ^ 2 ≤ nsq d

theorem nsq_le_norm_sq (d : Fin n → ℂ) : nsq d ≤ n * ‖d‖ ^ 2

noncomputable def dlt (z : Fin n → ℂ) : ℝ := 1 - √(nsq z)

theorem dlt_pos (hz : nsq z < 1) : 0 < dlt z

theorem dlt_le (hζ : nsq ζ ≤ 1) : dlt z ≤ ‖1 - bdot ζ z‖

theorem norm_one_sub_comm (ζ z : Fin n → ℂ) : ‖1 - bdot z ζ‖ = ‖1 - bdot ζ z‖

theorem one_sub_absASq_ge (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    (1 - nsq z) / 4 * ‖ζ - z‖ ^ 2 ≤ 1 - absASq ζ z

theorem one_sub_absASq_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    1 - absASq ζ z ≤ 4 * n / dlt z ^ 2 * ‖ζ - z‖

theorem norm_contract_le {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ δ) (hv : ∀ J, ‖v J‖ ≤ M) (J : Finset (Fin n)) :
    ‖contract a v J‖ ≤ n * (δ * M)

noncomputable def numV (z : Fin n → ℂ) (J : Finset (Fin n)) (ζ : Fin n → ℂ) :
    Finset (Fin n) → ℂ :=
  wedge z (basisForm J) + (-(1 - bdot z ζ)⁻¹) • wedge ζ (topV z J)

theorem numV_eq (h : 1 - bdot z ζ ≠ 0) (J : Finset (Fin n)) : numV z J ζ =
    (1 - bdot z ζ)⁻¹ • ((-bdot z (ζ - z)) • wedge z (basisForm J) +
      (-1 : ℂ) • wedge (ζ - z) (topV z J))

theorem norm_basisForm_le (J I : Finset (Fin n)) : ‖basisForm J I‖ ≤ 1

theorem norm_topV_le (hz : nsq z ≤ 1) (J I : Finset (Fin n)) : ‖topV z J I‖ ≤ 1 + n * n

theorem norm_numV_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    ‖numV z J ζ I‖ ≤ (dlt z)⁻¹ * (n * n + n * (1 + n * n)) * ‖ζ - z‖

theorem mul_inv_pow_le {κ d t C : ℝ} {H : ℂ} (hκ : 0 < κ) (hd : 0 < d) (ht : κ * d ^ 2 ≤ t)
    (hH : ‖H‖ ≤ C * d) (n : ℕ) :
    ‖(((t ^ n)⁻¹ : ℝ) : ℂ) * H‖ ≤ C * (κ ^ n)⁻¹ * d ^ (1 - 2 * n : ℝ)

theorem integrable_sing (hz : nsq z < 1) (hn : 0 < n) {h : (Fin n → ℂ) → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (dom (rhoBall n))))
    (hC : ∀ ζ ∈ dom (rhoBall n), ζ ≠ z → ‖h ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun ζ ↦ (1 - nsq ζ) ^ (ε - 1) * ‖h ζ‖) (dom (rhoBall n))
```

### `InteriorKernel/Expansion.lean`

```lean
noncomputable def jc (M : ℕ) (b : ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  (-1) ^ k * (M.choose k : ℝ) * (ascPochhammer ℝ k).eval (β + b + M + 1) *
    (ascPochhammer ℝ (M - k)).eval (β + k + 1) / M !

theorem jacobiAt_eq_sum (M : ℕ) (β b t : ℝ) :
    jacobiAt M β b t = ∑ k ∈ range (M + 1), jc M b k β * t ^ k

theorem jacobiAt_prev (M : ℕ) (β b t : ℝ) : jacobiAt M (β - 1) b t =
    jacobiAt M β b t - (1 - t) * ∑ k ∈ range M, jc (M - 1) (b + 1) k β * t ^ k

theorem analyticAt_jc (M : ℕ) (b : ℝ) (k : ℕ) (β : ℝ) :
    AnalyticAt ℝ (fun β ↦ ((jc M b k β : ℝ) : ℂ)) β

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

theorem norm_preF_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (hne : ζ ≠ z) (k : ℕ) :
    ‖preF z J k ζ‖ ≤ |(#J)! * Real.Gamma (n - #J) / π ^ n| * (dlt z ^ (n - #J - 1))⁻¹ *
      (dlt z ^ (#J + 1))⁻¹

theorem exists_norm_gYX_le (hz : nsq z < 1) {M : ℝ}
    (hg : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M) (J : Finset (Fin n)) (k : ℕ) :
    ∃ C, ∀ ζ ∈ dom (rhoBall n), ζ ≠ z →
      ‖gY g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ) ∧
      ‖gX g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ)

theorem measurable_bdot_left (z : Fin n → ℂ) : Measurable fun ζ ↦ bdot ζ z

theorem measurable_bdot_right (z : Fin n → ℂ) : Measurable (bdot z)

theorem measurable_absASq (z : Fin n → ℂ) : Measurable fun ζ ↦ absASq ζ z

theorem measurable_preF (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ) :
    Measurable (preF z J k)

theorem aestronglyMeasurable_ballInner
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom (rhoBall n))))
    {w : (Fin n → ℂ) → Finset (Fin n) → ℂ} (hw : ∀ J, Measurable fun ζ ↦ w ζ J) :
    AEStronglyMeasurable (fun ζ ↦ ballInner ζ (g · ζ) (w ζ))
      (volume.restrict (dom (rhoBall n)))

theorem measurable_numV (z : Fin n → ℂ) (J I : Finset (Fin n)) :
    Measurable fun ζ ↦ numV z J ζ I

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

### `InteriorKernel/Box.lean`

```lean
theorem ae_of_eqOn {a b : (Fin n → ℂ) → ℂ} (hab : EqOn a b (dom (rhoBall n))) :
    a =ᵐ[volume.restrict (dom (rhoBall n))] b

theorem dzbar_congr {a b : (Fin n → ℂ) → ℂ} (j : Fin n) (hab : EqOn a b (dom (rhoBall n)))
    (hz : z ∈ dom (rhoBall n)) : dzbar j a z = dzbar j b z

theorem dz_congr {a b : (Fin n → ℂ) → ℂ} (j : Fin n) (hab : EqOn a b (dom (rhoBall n)))
    (hz : z ∈ dom (rhoBall n)) : dz j a z = dz j b z

theorem dbar_congr {J : Finset (Fin n)}
    (hab : ∀ j ∈ J, EqOn (g (J.erase j)) (h (J.erase j)) (dom (rhoBall n))) :
    EqOn (dbar g J) (dbar h J) (dom (rhoBall n))

theorem dbarStarBall_congr {J : Finset (Fin n)}
    (hab : ∀ j ∈ Jᶜ, EqOn (g (insert j J)) (h (insert j J)) (dom (rhoBall n))) :
    EqOn (dbarStarBall β g J) (dbarStarBall β h J) (dom (rhoBall n))

theorem differentiableAt_smooth (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n))
    (hz : z ∈ dom (rhoBall n)) : DifferentiableAt ℝ (g J) z

noncomputable def ctr (g : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (conj (z j) * g (insert j J) z)

theorem dbarStarBall_affine (β : ℝ) (g : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    dbarStarBall β g J z = dbarStarBall 0 g J z + β * ctr g J z

theorem smoothUpTo_ctr (hg : SmoothUpTo (rhoBall n) g) : SmoothUpTo (rhoBall n) (ctr g)

theorem smoothUpTo_affine (β : ℝ) (hg : SmoothUpTo (rhoBall n) g)
    (hh : SmoothUpTo (rhoBall n) h) : SmoothUpTo (rhoBall n) (g + (β : ℂ) • h)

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

theorem box_proj_eq_zero (hα : 0 < α)
    (hp : IsProj (rhoBall n) α (0 : Form n) p) (J : Finset (Fin n)) :
    p J =ᵐ[volume.restrict (dom (rhoBall n))] 0

theorem exists_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ V E, SmoothUpTo (rhoBall n) V ∧ SmoothUpTo (rhoBall n) E ∧ (∀ j, E {j} = 0) ∧
      ∀ J, J ≠ ∅ → f J =ᵐ[volume.restrict (dom (rhoBall n))]
        dbar (dbarStarBall α V) J + dbarStarBall α E J
```

### `InteriorKernel/Main.lean`

```lean
theorem exists_bound (hg : SmoothUpTo (rhoBall n) g) :
    ∃ M, ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M

theorem aesm_smooth (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    AEStronglyMeasurable (g J) (volume.restrict (dom (rhoBall n)))

theorem continuousOn_ball (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    ContinuousOn (g J) {ζ | nsq ζ ≤ 1}

theorem opKInt_affine (hβ : 0 < β) (hg : SmoothUpTo (rhoBall n) g)
    (hh : SmoothUpTo (rhoBall n) h) (hz : nsq z < 1) (hJ : #J < n) :
    opKInt β (g + (β : ℂ) • h) J z = opKInt β g J z + β * opKInt β h J z

theorem opKInt_congr_ae
    (hgh : ∀ J, g J =ᵐ[volume.restrict (dom (rhoBall n))] h J) : opKInt β g = opKInt β h

theorem affine_eq_opKInt {F₀ F₁ W₀ W₁ : Form n} (hF₀ : SmoothUpTo (rhoBall n) F₀)
    (hF₁ : SmoothUpTo (rhoBall n) F₁) (hW₀ : SmoothUpTo (rhoBall n) W₀)
    (hW₁ : SmoothUpTo (rhoBall n) W₁)
    (hc : ∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁))
    (hα : 0 < α) (hz : nsq z < 1) (J : Finset (Fin n)) :
    (W₀ + (α : ℂ) • W₁) J z = opKInt α (F₀ + (α : ℂ) • F₁) J z
```
