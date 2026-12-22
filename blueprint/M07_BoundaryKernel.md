# M07. The kernels (5.1) and (5.2) of the ball

Paper: §5, the Bergman kernel (5.1) and Theorem 5.1 for the boundary values (5.2).

## Contents

0. Overview
1. Algebra of covectors (`BoundaryKernel/Exterior.lean`)
2. Integrals of products of binomial series (`BoundaryKernel/Series.lean`)
3. The forms κ, e, R (`BoundaryKernel/Forms.lean`)
4. Geometry of the ball (`BoundaryKernel/Geometry.lean`)
5. Moments (`BoundaryKernel/Moments.lean`)
6. Integrals over the ball (`BoundaryKernel/BallIntegrals.lean`)
7. Approximate identity (`BoundaryKernel/ApproxIdentity.lean`)
8. The boundary formula (`BoundaryKernel/Core.lean`)
9. Theorem 5.1 on the boundary (`BoundaryKernel/Tangential.lean`)
10. The Bergman projection (`BoundaryKernel/Bergman.lean`)
11. NOTEBOOK candidates
12. Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`.
`BoundaryKernel.lean` imports `BoundaryKernel/Bergman.lean` and `BoundaryKernel/Tangential.lean`.
The two main theorems and `BoundaryKernel/Series.lean` are in the namespace CH; the other
declarations are in the namespace CH.Kernel.

## Dependencies

| File | Imports |
|---|---|
| `BoundaryKernel/Exterior.lean` | `Defs.lean` |
| `BoundaryKernel/Series.lean` | Mathlib; `TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric`, `TauCeti.Analysis.SpecialFunctions.Hypergeometric.Elementary`, `TauCeti.Analysis.SpecialFunctions.Hypergeometric.CoefficientAsymptotics` |
| `BoundaryKernel/Forms.lean` | `BoundaryKernel/Exterior.lean` |
| `BoundaryKernel/Geometry.lean` | `BoundaryKernel/Forms.lean` |
| `BoundaryKernel/Moments.lean` | `BoundaryKernel/Geometry.lean`, `InteriorKernel/Disc.lean` (M08), `BallL2.lean` (M05), `UpDown.lean` (M09) |
| `BoundaryKernel/BallIntegrals.lean` | `BoundaryKernel/Moments.lean`; `TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation`, `TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation` |
| `BoundaryKernel/ApproxIdentity.lean` | `BoundaryKernel/BallIntegrals.lean` |
| `BoundaryKernel/Core.lean` | `BoundaryKernel/ApproxIdentity.lean` |
| `BoundaryKernel/Tangential.lean` | `BoundaryKernel/Core.lean` |
| `BoundaryKernel/Bergman.lean` | `BoundaryKernel/Core.lean` |

`InteriorKernel/Disc.lean` is a file of M08 that imports only `BoundaryKernel/Series.lean` and Tau
Ceti, so there is no cycle. Used from M02: the rules for `ip`, `MemL2`, `degPart`, the weak `∂̄`,
`integrableOn_rpow`, `prop36`, `isDefining_rhoBall`, `dbarStar_rhoBall`. Used from M03:
`IsProj.congr_ae`. Used from M04 and M05: `density_rhoBall`, `IsPoly`, `polyProj`,
`exists_poly_approx`, `IsProj.norm_sub_polyProj_le`, `exists_isProj_ball`. Used from M09:
`diskMeasure`, `upProd`, `integral_domUp`.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `bergman_ball` | `BoundaryKernel/Bergman.lean` | (5.1), the Bergman projection of functions |
| `theorem51_boundary` | `BoundaryKernel/Tangential.lean` | Theorem 5.1, (5.2) |

M08 also uses `wedge_boundary_eq`, `integrableOn_kInt`, `ballInner`, `ip_eq_integral` and the
integrals of `BoundaryKernel/Series.lean`.

The kernels and operators of the statements are defined in `Defs.lean`:

```lean
def kernelBdry (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let q := #J
  ((q.factorial * Real.Gamma (α + n - q - 1) / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ ((α + n - q - 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ (q + 1))) •
      wedge (fun j ↦ conj (z j)) (basisForm J)
```

```lean
def opKBdry (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = Finset.univ then 0 else pairing α f fun ζ ↦ kernelBdry α J ζ z
```

```lean
def opP (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = ∅ then pairing α f fun ζ ↦ Pi.single ∅ ((1 - bdot ζ z) ^ (-(n + α : ℝ) : ℂ)) else 0
```

## 0. Overview

Notation: A = 1−ζ̄·z = `1 - bdot ζ z`, Ā = 1−z̄·ζ, |z|² = `nsq z`, r = 1−|ζ|²; w_α = `ballW n α` = C_α r^{α−1}, C_α = `ballC n α` = Γ(n+α)/(πⁿΓ(α));
m = `expM n α q` = α+n−q−1; c = `cst n α q` = q!Γ(m)/Γ(n+α); D the open ball.

The paper starts from a homotopy formula (5.5) for K^b, quoted as known, and then identifies operators through Lemma 5.3. Here (5.2) is proved directly,
for **every α > 0**, for bounded f whose canonical solution u is continuous on the closed ball. Fix ω with |ω| = 1 and a covector T with
ω̄⌟T = 0. For z = sω, 0 < s < 1, the form κ_z is smooth on the closed ball and
 ∂̄κ_z = 0, ∂̄*_ακ_z = e_z + R_z, ∂̄R_z = 0.
With ∂̄u = p = projection of f: (f,κ_z) = (p,κ_z) = (u,∂̄*κ_z) = (u,e_z), since f−p and u are orthogonal to closed forms. As s → 1, e_z is an
approximate identity at ω and (f,κ_z) → (f,κ_ω) by dominated convergence. T = ω̄⌟dζ̄_{J'} gives the coefficient J' of ω∧u(ω).

* No (5.5), no Stokes formula on ∂B, no h^b, no logarithm at q = 0.
* The argument works for smooth f at once; no approximation of f by polynomials is used.
* (R_z is closed, not only orthogonal to u through "alternated derivatives of κ^{q−1}": `dbar_remForm`, direct computation.)
* **Norm of Ω.** (f,g)_α = ∫ w_α·B_ζ(f,g), B_ζ(v,w) = `ballInner ζ v w` = r⟨v,w⟩ + ⟨ζ∧v, ζ∧w⟩. At |ω| = 1 and ω̄⌟T = 0, B_ω(v,T) = ⟨v,T⟩, so a scalar
  approximate identity applied to the *continuous function* ζ ↦ B_ζ(u(ζ),T) suffices.

## 1. `Exterior.lean`: algebra of covectors
Families v : Finset (Fin n) → ℂ. `sgn_mul_self`, `conj_sgn`, `sgn_insert`, `sgn_insert_self`, `sgn_erase`, `sgn_erase_self`: parity of
#{i ∈ J | i < k} when j is added or removed: it changes iff j < k.
* `contract_wedge`: a⌟(b∧v) = (Σa_jb_j)v − b∧(a⌟v). At J: terms j ∉ J, k ∈ J∪{j}. Those with k = j give Σ_{j∉J}a_jb_jv_J; in the others the two signs
  differ by −1 from those of b∧(a⌟v), where the terms with equal indices give −Σ_{j∈J}a_jb_jv_J.
* `sum_sum_antisymm`: Σ_{i,j∈s}t_{ij} = 0 if t is antisymmetric. Hence `wedge_wedge_self` (a∧a∧v = 0) and `contract_contract_self`.
* Linearity: `wedge_add_left`, `wedge_add_right`, `wedge_smul_left`, `wedge_smul_right`, `contract_smul_left`, `contract_smul_right`, `contract_sub_left`. `wedge_wedge_comm`: polarization of a∧a∧v = 0.
* `sum_wedge_contract_single`: Σ_{k∈J}sgn(k,J)(e_k⌟v)_{J∖k} = #J·v_J. `contract_eq_sum_single`: a⌟v = Σa_k(e_k⌟v).
* `sum_wedge_mul_conj`: Σ_J(a∧v)_J w̄_J = Σ_J v_J conj((ā⌟w)_J); reindex (J,j∈J) ↔ (J∖j, j).
* `sum_mul_conj_single`: Σ_I v_I conj((e_J)_I) = v_J, e_J = `basisForm J`. `contract_basisForm_eq_zero`, `wedge_eq_zero_of_card`: degrees.

## 2. `Series.lean`: integrals of products of binomial series
* `binCoeff a k` = (a)_k/k!. `hasSum_binCoeff`: (1−x)^{−a} = Σ(a)_k/k! x^k for |x| < 1 (principal branch). `summable_norm_binCoeff`: absolute convergence on |x| ≤ R < 1.
* `hasSum_integral_mul_pow`: w integrable, |X| ≤ R a.e., Σ|A_k|R^k < ∞ ⇒ ∫wΣA_kX^k = ΣA_k∫wX^k (`hasSum_integral_of_dominated_convergence`
  with bounds |w||A_k|R^k). `norm_tsum_mul_pow_le`, `aestronglyMeasurable_tsum_mul_pow`: the sum is bounded and measurable.
* `hasSum_integral_pairing`: if ∫wX^kX̄^l = δ_{kl}M_k then ∫w(ΣA_kX̄^k)(ΣB_kX^k) = ΣA_kB_kM_k. Apply the previous lemma twice.
* **`integral_cpow_mul_cpow`**: if ∫wX^kX̄^l = δ_{kl} k!/(c)_k t^k then ∫w(1−X̄)^{−a}(1−X)^{−b} = Σ(a)_k(b)_k/(k!(c)_k)t^k = ₂F₁(a,b;c;t)
  (`TauCeti.hasSum_ordinaryHypergeometric`, `HasSum.unique`).
* **`integral_mul_cpow_mul_cpow`**: with an additional factor X the value is (a/c)t ₂F₁(a+1,b;c+1;t). Now A_{k+1}B_kM_{k+1} appears, and
  (a)_{k+1}/(k+1)!·(k+1)!/(c)_{k+1} = (a/c)(a+1)_k/(c+1)_k; the term A_0 is orthogonal to X·X^k.

## 3. `Forms.lean`: the forms κ, e, R
S_{m,p}(ζ) = `scalarG m p z ζ` = Ā^{−m}A^{−p} (m real, p ∈ ℕ). For T of degree q:
 κ = c S_{m,q+1} z∧T (`kappa`), e = c m(1−|z|²) S_{m+1,q+1} T (`eForm`), R = −c m(S_{m+1,q}T + S_{m+1,q+1} z∧(ζ̄⌟T)) (`remForm`).

* `conj_bdot`, `bdot_self`; `dz_mul`, `dzbar_mul`, `dzbar_add`, `dz_const`, `dzbar_const`; `bdotL`, `bdotR`, `bdot_single`: ζ ↦ z̄·ζ and ζ ↦ ζ̄·z are real linear.
* `hasFDerivAt_scalarG` for Re A > 0 (so Ā is in the slit plane): chain rule. `dz_scalarG`: ∂_jS_{m,p} = m z̄_jS_{m+1,p}. `dzbar_scalarG`: ∂̄_jS_{m,p} = p z_jS_{m,p+1}.
  `scalarG_succ`: A S_{m,p+1} = S_{m,p}. `scalarG_add_one`: Ā S_{m+1,p} = S_{m,p}.
* `dbar_kappa`: ∂̄κ = c(q+1)S_{m,q+2} z∧(z∧T) = 0.
* **`dbarStarBall_kappa`**: if T has degree q, z̄⌟T = 0 and Re A > 0, then ∂̄*_ακ = e + R.
  *Proof.* At J with #J ≠ q both sides vanish. Let #J = q; then α+n−(#J+1) = m. For a coefficient I of κ,
  ∂_jκ_I = c m z̄_jS_{m+1,q+1}(z∧T)_I and Σ_kζ_k∂_kκ_I + mκ_I = c m S_{m+1,q+1}(z̄·ζ + Ā)(z∧T)_I = c m S_{m+1,q+1}(z∧T)_I.
  The formula of `dbarStarBall` gives ∂̄*κ = c m S_{m+1,q+1}(ζ̄−z̄)⌟(z∧T). By `contract_wedge` and z̄⌟T = 0,
  (ζ̄−z̄)⌟(z∧T) = (ζ̄·z)T − z∧(ζ̄⌟T) − |z|²T = (1−|z|²)T − A T − z∧(ζ̄⌟T). Use `scalarG_succ`. ∎
* **`dbar_remForm`**: ∂̄R = 0 for Re A > 0. *Proof.* ζ ↦ z∧(ζ̄⌟T) is conjugate linear with ∂̄_j-derivative z∧(e_j⌟T). So
  ∂̄R = −c m[ q S_{m+1,q+1} z∧T + (q+1)S_{m+1,q+2} z∧z∧(ζ̄⌟T) + S_{m+1,q+1}Σ_jdζ̄_j∧z∧(e_j⌟T) ]. The second term is 0, and
  Σ_je_j∧z∧(e_j⌟T) = −z∧Σ_je_j∧(e_j⌟T) = −q z∧T (`sum_wedge_contract_single`). ∎

## 4. `Geometry.lean`
`rhoBall_eq`, `mem_dom_iff`, `closure_dom_subset`, `smul_mem_dom`, `mem_closure_dom_iff` (closure of D is |z| ≤ 1: sz → z), `norm_bdot_sq_le` (Cauchy–Schwarz),
`re_pos` (|ζ| ≤ 1, |z| < 1 ⇒ Re A > 0), `re_pos'` (|ζ| < 1, |z| ≤ 1).
* `nsq_sub`: |ζ−z|² + (1−|ζ|²) + (1−|z|²) = 2Re A. Hence `nsq_sub_le`: |ζ−z|² ≤ 2|A|, and `one_sub_nsq_le`: r ≤ 2|A|.
* `norm_one_sub_le_two_mul`: |1−w| ≤ 2|1−sw| for |w| ≤ 1, 0 ≤ s ≤ 1: |1−w| ≤ |1−sw| + (1−s)|w| and 1−s ≤ 1−s|w| ≤ |1−sw|.
* `norm_scalarG`: |S_{m,p}| = |A|^{−(m+p)} (m real). `conj_scalarG`: conj S_{m,p} = A^{−m}Ā^{−p} for Re A > 0.

## 5. `Moments.lean`
`integrableOn_ballW` (α > 0, from `integrableOn_rpow`), `ballW_nonneg`, `integrableOn_ballW_mul` (times a continuous function on the closed ball).
* `integral_diskMeasure_moment`: ∫τ^kτ̄^l dμ_{α+1} = δ_{kl}k!/(α+1)_k, dμ_{α+1} = (α/π)(1−|τ|²)^{α−1}dτ. From
  `CH.integral_disk_moment` (`InteriorKernel/Disc.lean`), i.e. orthogonality of the disc polynomials (`TauCeti.integral_diskPolynomial_mul_conj`).
* **`integral_ball_monomial`**: ∫_Dw_αζ^aζ̄^b = δ_{ab}Πa_j!/(n+α)_{|a|}. Induction on n for all α. n = 0: D is a point, w = 1. Step: write ζ = (z, √(1−|z|²)τ).
  `integral_domUp` with weight α+1 gives (π/α)C_{n+1,α}∫_{D_n}(1−|z|²)^{α+(k+l)/2}z^{a'}z̄^{b'} · ∫τ^kτ̄^l dμ_{α+1}, k = a_{n+1}, l = b_{n+1}. It is 0 for k ≠ l; for k = l
  the first integral is C_{n,α+1+k}^{−1} times the inductive one for α+1+k. The constants are `moment_const`, from
  Γ(x+k) = (x)_kΓ(x) (`Gamma_add_nat`) and (x)_{k+l} = (x)_k(x+k)_l (`ascPochhammer_add`).
* `bdot_pow`: multinomial theorem (`sum_pow_eq_sum_piAntidiag`). `integral_ball_moment`: ∫w_α(z̄·ζ)^k conj((z̄·ζ)^l) = δ_{kl}k!/(n+α)_k|z|^{2k}.

## 6. `BallIntegrals.lean`
* **`integral_ball_cpow`** (|z| < 1): ∫w_αA^{−a}Ā^{−b} = ₂F₁(a,b;n+α;|z|²). Master integral with X = z̄·ζ, |X| ≤ |z| < 1.
* `integral_ball_reproducing`: ∫w_αζ^aA^{−(n+α)} = z^a. Expand in powers of ζ̄·z; only the power |a| contributes, and Πa_j!·multinomial(a) = |a|!.
* `tendsto_hyp`: a+b < c, c > 0 ⇒ F(a,b;c;x) → Γ(c)Γ(c−a−b)/(Γ(c−a)Γ(c−b)) as x → 1⁻ (`Complex.tendsto_ordinaryHypergeometric_nhdsWithin_ball_one`).
* `tendsto_one_sub_mul_hyp`: a+b = c+1 ⇒ (1−x)F(a,b;c;x) → Γ(c)/(Γ(a)Γ(b)). Euler (`Complex.ordinaryHypergeometric_euler`): (1−x)F(a,b;c;x) = F(c−a,c−b;c;x), and
  (c−a)+(c−b) = c−1 < c.

## 7. `ApproxIdentity.lean`
* `tendsto_integral_mul_of_peak`: K_i integrable, ∫|K_i| ≤ C, ∫K_i → 1, |F| ≤ M, and for each ε a set N with |F−a| ≤ ε on N and ∫_{N^c}|K_i| ≤ ε eventually. Then
  ∫K_iF → a. |∫K_iF − a∫K_i| ≤ εC + (M+|a|)ε.
* `integral_ball_norm_rpow`: ∫w_α|A|^{−2a} = F(a,a;n+α;|z|²), since |A|^{−2a} = A^{−a}Ā^{−a}.
* **`integrableOn_boundary`** (α > 0, |ω| = 1): w_α|1−ζ̄·ω|^{−(n+α−1/2)} ∈ L¹(D). With 2a = n+α−1/2 < n+α, F(a,a;n+α;s²) has a finite limit as s → 1 (Gauss). Take
  s_k = 1−1/(k+2); the integrands for s_kω converge pointwise; Fatou (`lintegral_liminf_le'`).
* `eScalar` = c m(1−|z|²)S_{m+1,q+1}, so e = eScalar·T. For q < n: m > 0, c m = q!Γ(m+1)/Γ(n+α) > 0.
* `tendsto_integral_eScalar`: ∫w_α conj(eScalar_{sω}) = c m(1−s²)F(m+1,q+1;n+α;s²) → c mΓ(n+α)/(Γ(m+1)q!) = 1; here (m+1)+(q+1) = n+α+1.
* `exists_integral_norm_eScalar_le`: ∫w_α|eScalar_{sω}| = c m(1−s²)F(a,a;n+α;s²), 2a = n+α+1; convergent as s → 1, so bounded near 1.
* `norm_eScalar_le_of_far`: if |ζ−ω|² ≥ δ then |1−ζ̄·sω| ≥ |1−ζ̄·ω|/2 ≥ δ/4, so |eScalar_{sω}(ζ)| ≤ c m(1−s²)(δ/4)^{−(n+α+1)}.
* **`tendsto_integral_eScalar_mul`**: F continuous on the closed ball ⇒ ∫w_α conj(eScalar_{sω})F → F(ω). Peak lemma with N a neighbourhood of ω.

## 8. `Core.lean`
* `smoothUpTo_kappa`, `smoothUpTo_eForm`, `smoothUpTo_remForm` for |z| < 1. `isClosedL2_of_smooth`: smooth on the closed ball and ∂̄g = 0 in D ⇒ g ∈ 𝒦_α.
* **`ip_kappa`**: u canonical for f, |z| < 1, T of degree q, z̄⌟T = 0 ⇒ (f,κ_z) = (u,e_z). (f−p,κ) = 0 as κ is closed; (p,κ) = (u,∂̄*κ) by `prop36`; on D, ∂̄*κ = e+R
  (a.e. equality is enough, `ip_congr_ae`); (u,R) = 0 as R is closed.
* `ballInner`, `const_mul_density`, `ip_eq_integral`: from `density_rhoBall`; the factors 2ⁿ cancel. `ballInner_smul`, `ballInner_sum`.
* `ballInner_boundary`: |ω| = 1, ω̄⌟T = 0 ⇒ B_ω(v,T) = ⟨ω∧v,ω∧T⟩ = ⟨v,ω̄⌟(ω∧T)⟩ = ⟨v,T⟩.
* `tendsto_ip_eForm`: (u,e_{sω}) → Σ_Ju_J(ω)T̄_J for u continuous on the closed ball. e_{sω} = eScalar_{sω}·T with T *fixed*, orthogonal to ω and to sω.
* `norm_wedge_le`; `norm_ballInner_wedge_le`: |v_J| ≤ M, |T_J| ≤ N, |ζ|,|z| ≤ 1 ⇒ |B_ζ(v,z∧T)| ≤ K|A|^{1/2}, K = 2ⁿ(4nMN + 2n³MN). Indeed r ≤ 2|A| ≤ 4|A|^{1/2}
  (|A| ≤ 2), and ζ∧(z∧T) = (ζ−z)∧(z∧T) with |ζ−z| ≤ 2|A|^{1/2}.
* `kInt`: the integrand of (f,κ_z), `ip_kappa_eq`. `exists_norm_kInt_le`: |kInt| ≤ K'w_α|A|^{−(n+α−1/2)}, uniformly in |z| ≤ 1, since m+q+1 = n+α.
  `aestronglyMeasurable_kInt`. `integrableOn_kInt`: absolute convergence of (5.2) at |ω| = 1.
* `tendsto_ip_kappa`: dominated convergence, with |1−ζ̄·sω| ≥ |1−ζ̄·ω|/2.
* **`wedge_boundary_eq`**: α > 0, f bounded on D, u canonical for f with coefficients continuous on the closed ball, |ω| = 1, #J' = q+1 ⇒
  (ω∧u(ω))_{J'} = (f, κ_ω[T]), T = ω̄⌟e_{J'}. Left side = Σ_Ju_J(ω)T̄_J (`sum_wedge_mul_conj`); T has degree q, ω̄⌟T = 0; q < n. Uniqueness of limits.

## 9. `Tangential.lean`
* `conj_kernelBdry`: the conjugate of the kernel (5.2) for J is κ[e_J], #J = q. `opKBdry_eq`: K^bf(z)_J = (f,κ_z[e_J]) for J ≠ univ.
* `contract_basisForm`: a⌟e_{J'} = Σ_{j∈J'}sgn(j,J')a_je_{J'∖j}. `kInt_sum`: conjugate linearity in T.
* `wedge_opKBdry`: (ω∧K^bf(ω))_{J'} = (f,κ_ω[ω̄⌟e_{J'}]): the integrals converge (`integrableOn_kInt`), and J'∖j ≠ univ.
```lean
theorem theorem51_boundary (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) {z : Fin n → ℂ}
    (hz : rhoBall n z = 0) : wedge z (u · z) = wedge z (opKBdry α f · z)
```

* **`theorem51_boundary`**: at J' = ∅ both sides are 0; otherwise `wedge_boundary_eq` and `wedge_opKBdry`; f is bounded by compactness. n = 0: no z with |z| = 1.

## 10. `Bergman.lean`
* `bergK z` = Ā^{−(n+α)}e_∅, the conjugate of (5.1), smooth and closed for |z| < 1. `ballInner_basis_empty`: B_ζ(v,e_∅) = r v_∅ + |ζ|²v_∅ = v_∅. `opP_empty`: P f(z)_∅ = (f,bergK z).
* `exists_holomorphic_of_isPoly`: h = toForm F polynomial with ∂̄h = 0 ⇒ h_∅ is a holomorphic polynomial. The coefficient {j} of ∂̄h is ∂̄_jh_∅ = pev(∂F_∅/∂X_{inr j})
  (`dzbar_pev`), so ∂F_∅/∂X_{inr j} = 0 (`eq_zero_of_pev`); by `PForm.coeff_X_mul_pderiv` every monomial of F_∅ has exponent 0 at inr j. Then `MvPolynomial.eval_eq'`.
* `exists_closed_poly_approx`: P f is a limit of closed polynomials: g polynomial, ‖f−g‖² < ε (`exists_poly_approx`), h = polyProj α g, `IsProj.norm_sub_polyProj_le`.
* `ip_poly_bergK`: (h,bergK z) = h_∅(z) for closed polynomial h (`integral_ball_reproducing`).
* `norm_sq_empty_le`: |v_∅|² ≤ B_ζ(v,v), since Σ_j|(ζ∧v)_{j}|² = |ζ|²|v_∅|². `lintegral_empty_le`: ∫w_α|g_∅|² ≤ ‖g‖²_α.
* `opP_ae_eq`: p_∅ = (P f)_∅ a.e. Take closed polynomials h_k → p. For z ∈ D, h_k(z)_∅ = (h_k,bergK z) → (p,bergK z) = (f,bergK z) = P f(z). By Fatou and
  `lintegral_empty_le`, ∫w_α|p_∅−Pf|² ≤ liminf‖p−h_k‖² = 0; w_α > 0.
* `isProj_degree_zero`: f a function ⇒ p_J = 0 a.e. for J ≠ ∅. e = p − (degree 0 part of p) is closed (`IsWeakDbar.degPart`: components of a closed form are closed) and (e,e) = (p,e) = (f,e) = 0.
```lean
theorem bergman_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : IsDegree 0 f) :
    IsProj (rhoBall n) α f (opP α f)
```

* **`bergman_ball`**: a projection p exists (`exists_isProj_ball`), and equals `opP α f` a.e. (`IsProj.congr_ae`).

## 11. NOTEBOOK candidates
1. p. 261 (type: simplification). "Our starting point is the knowledge that … (5.5) holds". (5.5), h^b and (5.6) are not needed for (5.2): §0 proves (5.2) for all α > 0
   from ∂̄κ_z = 0, ∂̄*κ_z = e_z+R_z, ∂̄R_z = 0. The hypothesis on f can be weakened to: f bounded, K_αf continuous up to the boundary (`wedge_boundary_eq`).
2. p. 259, (5.2) (type: clarification). The integral converges absolutely at |z| = 1 only because ζ∧z = (ζ−z)∧z: the coefficients are O(|A|^{−(n+α)}), which is not
   integrable against r^{α−1}, but the pairing in the metric Ω gains |A|^{1/2}.

## 12. Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `BoundaryKernel/Exterior.lean`

```lean
theorem sgn_mul_self (j : Fin n) (J : Finset (Fin n)) : sgn j J * sgn j J = 1

theorem conj_sgn (j : Fin n) (J : Finset (Fin n)) : conj (sgn j J) = sgn j J

theorem sgn_insert {j : Fin n} {J : Finset (Fin n)} (hj : j ∉ J) (k : Fin n) :
    sgn k (insert j J) = if j < k then -sgn k J else sgn k J

theorem sgn_insert_self (j : Fin n) (J : Finset (Fin n)) : sgn j (insert j J) = sgn j J

theorem sgn_erase {j : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) (k : Fin n) :
    sgn k (J.erase j) = if j < k then -sgn k J else sgn k J

theorem sgn_erase_self (j : Fin n) (J : Finset (Fin n)) : sgn j (J.erase j) = sgn j J

theorem contract_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (wedge b v) = (∑ j, a j * b j) • v - wedge b (contract a v)

theorem sum_sum_antisymm {ι : Type*} (s : Finset ι) (t : ι → ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, t i j = -t j i) : ∑ i ∈ s, ∑ j ∈ s, t i j = 0

theorem wedge_wedge_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge a v) = 0

theorem contract_contract_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract a v) = 0

theorem wedge_add_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge (a + b) v = wedge a v + wedge b v

theorem wedge_smul_left (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge (c • a) v = c • wedge a v

theorem wedge_add_right (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    wedge a (v + w) = wedge a v + wedge a w

theorem wedge_smul_right (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (c • v) = c • wedge a v

theorem wedge_wedge_comm (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge b v) = -wedge b (wedge a v)

theorem contract_smul_right (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (c • v) = c • contract a v

theorem contract_sub_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract (a - b) v = contract a v - contract b v

theorem contract_smul_left (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract (c • a) v = c • contract a v

theorem sum_wedge_contract_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ k ∈ J, sgn k J * contract (Pi.single k 1) v (J.erase k) = #J * v J

theorem contract_eq_sum_single (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    contract a v J = ∑ k, a k * contract (Pi.single k 1) v J

theorem sum_wedge_mul_conj (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    ∑ J, wedge a v J * conj (w J) =
      ∑ J, v J * conj (contract (fun j ↦ conj (a j)) w J)

theorem sum_mul_conj_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ I, v I * conj (basisForm J I) = v J

theorem contract_basisForm_eq_zero {a : Fin n → ℂ} {I J : Finset (Fin n)} (h : #I + 1 ≠ #J) :
    contract a (basisForm J) I = 0

theorem wedge_eq_zero_of_card {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {q : ℕ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J ≠ q + 1) : wedge a v J = 0
```

### `BoundaryKernel/Series.lean`

```lean
theorem ofReal_ascPochhammer (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ)

@[expose] noncomputable def binCoeff (a : ℂ) (k : ℕ) : ℂ := (ascPochhammer ℂ k).eval a / k !

theorem hasSum_binCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ binCoeff a k * x ^ k) ((1 - x) ^ (-a))

theorem summable_norm_binCoeff (a : ℂ) {R : ℝ} (h0 : 0 ≤ R) (hR : R < 1) :
    Summable fun k ↦ ‖binCoeff a k‖ * R ^ k

theorem hasSum_integral_mul_pow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k) :
    HasSum (fun k ↦ A k * ∫ x, w x * X x ^ k ∂μ) (∫ x, w x * ∑' k, A k * X x ^ k ∂μ)

theorem norm_tsum_mul_pow_le (hA : Summable fun k ↦ ‖A k‖ * R ^ k) {x : ℂ}
    (hx : ‖x‖ ≤ R) : ‖∑' k, A k * x ^ k‖ ≤ ∑' k, ‖A k‖ * R ^ k

theorem aestronglyMeasurable_tsum_mul_pow (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k) :
    AEStronglyMeasurable (fun x ↦ ∑' k, A k * X x ^ k) μ

theorem hasSum_integral_pairing (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k)
    (hB : Summable fun k ↦ ‖B k‖ * R ^ k) {M : ℕ → ℂ}
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ = if k = l then M k else 0) :
    HasSum (fun k ↦ A k * B k * M k)
      (∫ x, w x * ((∑' k, A k * conj (X x) ^ k) * ∑' k, B k * X x ^ k) ∂μ)

theorem integral_cpow_mul_cpow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (h0 : 0 ≤ R) (hR : R < 1) (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1)
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ =
      if k = l then k ! / (ascPochhammer ℂ k).eval c * t ^ k else 0) :
    ∫ x, w x * ((1 - conj (X x)) ^ (-a) * (1 - X x) ^ (-b)) ∂μ =
      ordinaryHypergeometric a b c t

theorem integral_mul_cpow_mul_cpow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (h0 : 0 ≤ R) (hR : R < 1) (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1)
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ =
      if k = l then k ! / (ascPochhammer ℂ k).eval c * t ^ k else 0) :
    ∫ x, w x * (X x * ((1 - conj (X x)) ^ (-a) * (1 - X x) ^ (-b))) ∂μ =
      a / c * t * ordinaryHypergeometric (a + 1) b (c + 1) t
```

### `BoundaryKernel/Forms.lean`

```lean
noncomputable def scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  (1 - bdot z ζ) ^ (-m : ℂ) * ((1 - bdot ζ z) ^ p)⁻¹

noncomputable def nsq (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

def expM (n : ℕ) (α : ℝ) (q : ℕ) : ℝ := α + n - q - 1

noncomputable def cst (n : ℕ) (α : ℝ) (q : ℕ) : ℝ :=
  q.factorial * Real.Gamma (α + n - q - 1) / Real.Gamma (n + α)

noncomputable def kappa (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ cst n α q * scalarG (expM n α q) (q + 1) z ζ * wedge z T J

noncomputable def eForm (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ cst n α q * expM n α q * (1 - nsq z : ℝ) *
    scalarG (expM n α q + 1) (q + 1) z ζ * T J

noncomputable def remForm (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ -(cst n α q * expM n α q) * (scalarG (expM n α q + 1) q z ζ * T J +
    scalarG (expM n α q + 1) (q + 1) z ζ * wedge z (contract (fun j ↦ conj (ζ j)) T) J)

theorem conj_bdot (ζ z : Fin n → ℂ) : conj (bdot ζ z) = bdot z ζ

theorem bdot_self (z : Fin n → ℂ) : bdot z z = (nsq z : ℝ)

theorem dz_mul (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dz j (fun x ↦ g x * h x) ζ = dz j g ζ * h ζ + g ζ * dz j h ζ

theorem dzbar_mul (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dzbar j (fun x ↦ g x * h x) ζ = dzbar j g ζ * h ζ + g ζ * dzbar j h ζ

theorem dzbar_add (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dzbar j (fun x ↦ g x + h x) ζ = dzbar j g ζ + dzbar j h ζ

theorem dz_const (j : Fin n) (c : ℂ) : dz j (fun _ ↦ c) ζ = 0

theorem dzbar_const (j : Fin n) (c : ℂ) : dzbar j (fun _ ↦ c) ζ = 0

noncomputable def bdotL (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j, conj (z j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j

theorem bdotL_apply (z ζ : Fin n → ℂ) : bdotL z ζ = bdot z ζ

noncomputable def bdotR (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((bdotL z).restrictScalars ℝ)

theorem bdotR_apply (z ζ : Fin n → ℂ) : bdotR z ζ = bdot ζ z

theorem bdot_single (z : Fin n → ℂ) (j : Fin n) (c : ℂ) :
    bdot z (Pi.single j c) = conj (z j) * c

theorem hasFDerivAt_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ)
    (hζ : 0 < (1 - bdot ζ z).re) :
    HasFDerivAt (scalarG m p z)
      ((m * scalarG (m + 1) p z ζ) • ((bdotL z).restrictScalars ℝ) +
        (p * scalarG m (p + 1) z ζ) • bdotR z) ζ

theorem dz_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) (j : Fin n) :
    dz j (scalarG m p z) ζ = m * conj (z j) * scalarG (m + 1) p z ζ

theorem dzbar_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re)
    (j : Fin n) : dzbar j (scalarG m p z) ζ = p * z j * scalarG m (p + 1) z ζ

theorem scalarG_succ (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) :
    (1 - bdot ζ z) * scalarG m (p + 1) z ζ = scalarG m p z ζ

theorem scalarG_add_one (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) :
    (1 - bdot z ζ) * scalarG (m + 1) p z ζ = scalarG m p z ζ

theorem contract_eq_zero_of_card {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J + 1 ≠ q) : contract a v J = 0

theorem wedge_contract_eq_zero_of_card {a b : Fin n → ℂ} {v : Finset (Fin n) → ℂ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J ≠ q) :
    wedge b (contract a v) J = 0

theorem dbar_kappa (α : ℝ) (q : ℕ) (T : Finset (Fin n) → ℂ) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) : dbar (kappa α q z T) J ζ = 0

theorem dbarStarBall_kappa (α : ℝ) (hT : ∀ J, #J ≠ q → T J = 0)
    (hz : contract (fun j ↦ conj (z j)) T = 0) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) :
    dbarStarBall α (kappa α q z T) J ζ = eForm α q z T J ζ + remForm α q z T J ζ

theorem dbar_remForm (α : ℝ) (hT : ∀ J, #J ≠ q → T J = 0) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) : dbar (remForm α q z T) J ζ = 0
```

### `BoundaryKernel/Geometry.lean`

```lean
theorem rhoBall_eq (z : Fin n → ℂ) : rhoBall n z = nsq z - 1

theorem mem_dom_iff : z ∈ dom (rhoBall n) ↔ nsq z < 1

theorem nsq_nonneg (z : Fin n → ℂ) : 0 ≤ nsq z

theorem continuous_nsq : Continuous (nsq (n := n))

theorem nsq_smul (c : ℂ) (z : Fin n → ℂ) : nsq (c • z) = ‖c‖ ^ 2 * nsq z

theorem closure_dom_subset : closure (dom (rhoBall n)) ⊆ {z | nsq z ≤ 1}

theorem smul_mem_dom {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hz : nsq z ≤ 1) :
    (s : ℂ) • z ∈ dom (rhoBall n)

theorem mem_closure_dom_iff : z ∈ closure (dom (rhoBall n)) ↔ nsq z ≤ 1

theorem norm_bdot_sq_le (ζ z : Fin n → ℂ) : ‖bdot ζ z‖ ^ 2 ≤ nsq ζ * nsq z

theorem norm_bdot_le_one (hζ : nsq ζ ≤ 1) (hz : nsq z ≤ 1) : ‖bdot ζ z‖ ≤ 1

theorem norm_bdot_lt_one (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) : ‖bdot ζ z‖ < 1

theorem re_pos_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re

theorem re_pos (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) : 0 < (1 - bdot ζ z).re

theorem re_pos' (hζ : nsq ζ < 1) (hz : nsq z ≤ 1) : 0 < (1 - bdot ζ z).re

theorem nsq_sub (ζ z : Fin n → ℂ) :
    nsq (ζ - z) + (1 - nsq ζ) + (1 - nsq z) = 2 * (1 - bdot ζ z).re

theorem nsq_sub_le (hζ : nsq ζ ≤ 1) (hz : nsq z ≤ 1) : nsq (ζ - z) ≤ 2 * ‖1 - bdot ζ z‖

theorem one_sub_nsq_le (hz : nsq z ≤ 1) : 1 - nsq ζ ≤ 2 * ‖1 - bdot ζ z‖

theorem norm_one_sub_le_two_mul {w : ℂ} (hw : ‖w‖ ≤ 1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - s * w‖

theorem bdot_smul (s : ℝ) (ζ z : Fin n → ℂ) : bdot ζ ((s : ℂ) • z) = s * bdot ζ z

theorem smul_bdot (s : ℝ) (ζ z : Fin n → ℂ) : bdot ((s : ℂ) • z) ζ = s * bdot z ζ

theorem norm_scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) (h : 1 - bdot ζ z ≠ 0) :
    ‖scalarG m p z ζ‖ = ‖1 - bdot ζ z‖ ^ (-(m + p))

theorem conj_scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) (h : 0 < (1 - bdot ζ z).re) :
    conj (scalarG m p z ζ) = (1 - bdot ζ z) ^ (-m : ℂ) * ((1 - bdot z ζ) ^ p)⁻¹
```

### `BoundaryKernel/Moments.lean`

```lean
noncomputable def ballC (n : ℕ) (α : ℝ) : ℝ := Real.Gamma (n + α) / (π ^ n * Real.Gamma α)

noncomputable def ballW (n : ℕ) (α : ℝ) (ζ : Fin n → ℂ) : ℝ :=
  Real.Gamma (n + α) / (π ^ n * Real.Gamma α) * (1 - nsq ζ) ^ (α - 1)

theorem ballC_pos (n : ℕ) (hα : 0 < α) : 0 < ballC n α

theorem measurableSet_dom : MeasurableSet (dom (rhoBall n))

theorem ballW_nonneg (hα : 0 < α) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    0 ≤ ballW n α ζ

theorem integrableOn_ballW (hα : 0 < α) : IntegrableOn (ballW n α) (dom (rhoBall n))

theorem isCompact_closedBall : IsCompact {ζ : Fin n → ℂ | nsq ζ ≤ 1}

theorem dom_subset : dom (rhoBall n) ⊆ {ζ | nsq ζ ≤ 1}

theorem integrableOn_ballW_mul (hα : 0 < α) {F : (Fin n → ℂ) → ℂ}
    (hF : ContinuousOn F {ζ | nsq ζ ≤ 1}) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * F ζ) (dom (rhoBall n))

theorem rhoUp_rhoBall (n : ℕ) : rhoUp (rhoBall n) = rhoBall (n + 1)

theorem Gamma_add_nat {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x

theorem ascPochhammer_pos' {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < (ascPochhammer ℝ k).eval x

theorem ascPochhammer_add (x : ℝ) (k l : ℕ) : (ascPochhammer ℝ (k + l)).eval x =
    (ascPochhammer ℝ k).eval x * (ascPochhammer ℝ l).eval (x + k)

theorem moment_const (hα : 0 < α) (n k m : ℕ) (P : ℝ) :
    π / α * ballC (n + 1) α * (P / (ascPochhammer ℝ m).eval (n + (α + 1 + k)) /
      ballC n (α + 1 + k)) * (k ! / (ascPochhammer ℝ k).eval (α + 1)) =
      P * k ! / (ascPochhammer ℝ (k + m)).eval (((n + 1 : ℕ) : ℝ) + α)

theorem integral_diskMeasure_moment (hα : 0 < α) (k l : ℕ) :
    ∫ τ, τ ^ k * conj τ ^ l ∂diskMeasure (α + 1) =
      if k = l then ((k ! / (ascPochhammer ℝ k).eval (α + 1) : ℝ) : ℂ) else 0

theorem integral_ball_monomial (hα : 0 < α) (a b : Fin n → ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j)) =
      if a = b then (((∏ j, ((a j)! : ℝ)) / (ascPochhammer ℝ (∑ j, a j)).eval (n + α) : ℝ) : ℂ)
        else 0

theorem bdot_pow (z ζ : Fin n → ℂ) (m : ℕ) : bdot z ζ ^ m =
    ∑ a ∈ piAntidiag Finset.univ m,
      ((Nat.multinomial Finset.univ a : ℂ) * ∏ j, conj (z j) ^ a j) * ∏ j, ζ j ^ a j

theorem integral_ball_moment (hα : 0 < α) (z : Fin n → ℂ) (k l : ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (bdot z ζ ^ k * conj (bdot z ζ) ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((n : ℂ) + α) * (nsq z : ℂ) ^ k
        else 0
```

### `BoundaryKernel/BallIntegrals.lean`

```lean
theorem ae_norm_bdot_le (z : Fin n → ℂ) :
    ∀ᵐ ζ ∂(volume.restrict (dom (rhoBall n))), ‖bdot z ζ‖ ≤ √(nsq z)

theorem continuous_bdot (z : Fin n → ℂ) : Continuous (bdot z)

theorem integral_ball_cpow (hα : 0 < α) (hz : nsq z < 1) (a b : ℂ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) *
        ((1 - bdot ζ z) ^ (-a) * (1 - bdot z ζ) ^ (-b)) =
      ordinaryHypergeometric a b ((n : ℂ) + α) (nsq z : ℂ)

theorem integral_ball_reproducing (hα : 0 < α) (hz : nsq z < 1) (a : Fin n → ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (∏ j, ζ j ^ a j) *
        (1 - bdot ζ z) ^ (-((n + α : ℝ) : ℂ)) = ∏ j, z j ^ a j

theorem tendsto_ofReal_nhdsWithin_ball :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball 0 1] 1)

theorem ne_neg_natCast {c : ℝ} (hc : 0 < c) (k : ℕ) : (c : ℂ) ≠ -k

theorem tendsto_hyp {a b c : ℝ} (hc : 0 < c) (h : a + b < c) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (a : ℂ) b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b))))

theorem tendsto_one_sub_mul_hyp {a b c : ℝ} (hc : 0 < c) (h : a + b = c + 1) :
    Tendsto (fun x : ℝ ↦ (1 - x : ℂ) * ordinaryHypergeometric (a : ℂ) b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma b)))
```

### `BoundaryKernel/ApproxIdentity.lean`

```lean
theorem tendsto_integral_mul_of_peak {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {K : ι → X → ℂ} {F : X → ℂ} {a : ℂ} {C M : ℝ}
    (hK : ∀ᶠ i in l, Integrable (K i) μ) (hC : ∀ᶠ i in l, ∫ x, ‖K i x‖ ∂μ ≤ C)
    (h1 : Tendsto (fun i ↦ ∫ x, K i x ∂μ) l (𝓝 1)) (hF : AEStronglyMeasurable F μ)
    (hM : ∀ᵐ x ∂μ, ‖F x‖ ≤ M)
    (hN : ∀ ε > 0, ∃ N, MeasurableSet N ∧ (∀ᵐ x ∂μ, x ∈ N → ‖F x - a‖ ≤ ε) ∧
      ∀ᶠ i in l, ∫ x in Nᶜ, ‖K i x‖ ∂μ ≤ ε) :
    Tendsto (fun i ↦ ∫ x, K i x * F x ∂μ) l (𝓝 a)

theorem integral_ball_norm_rpow (hα : 0 < α) (hz : nsq z < 1) (a : ℝ) :
    ((∫ ζ in dom (rhoBall n), ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a)) : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) a ((n + α : ℝ) : ℂ) (nsq z : ℂ)

theorem continuousOn_norm_rpow (hz : nsq z < 1) (p : ℝ) :
    ContinuousOn (fun ζ ↦ ‖1 - bdot ζ z‖ ^ p) {ζ | nsq ζ ≤ 1}

theorem tendsto_sq_nhdsWithin : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[<] 1) (𝓝[<] 1)

theorem nsq_smul_unit (s : ℝ) (hω : nsq ω = 1) : nsq ((s : ℂ) • ω) = s ^ 2

theorem eventually_unit : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s ∧ s < 1

theorem integrableOn_boundary (hα : 0 < α) (hω : nsq ω = 1) :
    IntegrableOn (fun ζ ↦ ballW n α ζ * ‖1 - bdot ζ ω‖ ^ (-(n + α - 1 / 2)))
      (dom (rhoBall n))

noncomputable def eScalar (n : ℕ) (α : ℝ) (q : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  cst n α q * expM n α q * (1 - nsq z : ℝ) * scalarG (expM n α q + 1) (q + 1) z ζ

theorem eForm_eq (T : Finset (Fin n) → ℂ) (J : Finset (Fin n)) (ζ : Fin n → ℂ) :
    eForm α q z T J ζ = eScalar n α q z ζ * T J

theorem expM_pos (hα : 0 < α) (hq : q < n) : 0 < expM n α q

theorem cst_mul_expM (hα : 0 < α) (hq : q < n) :
    cst n α q * expM n α q = q ! * Real.Gamma (expM n α q + 1) / Real.Gamma (n + α)

theorem continuousOn_scalarG (m : ℝ) (p : ℕ) (hz : nsq z < 1) :
    ContinuousOn (scalarG m p z) {ζ | nsq ζ ≤ 1}

theorem continuousOn_eScalar (hz : nsq z < 1) :
    ContinuousOn (eScalar n α q z) {ζ | nsq ζ ≤ 1}

theorem tendsto_integral_eScalar (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) :
    Tendsto (fun s : ℝ ↦ ∫ ζ in dom (rhoBall n),
      (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)) (𝓝[<] 1) (𝓝 1)

theorem cst_mul_expM_pos (hα : 0 < α) (hq : q < n) : 0 < cst n α q * expM n α q

theorem norm_eScalar (hα : 0 < α) (hq : q < n) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    ‖eScalar n α q z ζ‖ = cst n α q * expM n α q * ((1 - nsq z) *
      ‖1 - bdot ζ z‖ ^ (-(n + α + 1)))

theorem exists_integral_norm_eScalar_le (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) :
    ∃ C, ∀ᶠ s : ℝ in 𝓝[<] 1, ∫ ζ in dom (rhoBall n),
      ‖(ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)‖ ≤ C

theorem norm_eScalar_le_of_far (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : 0 < s ∧ s < 1) (hζ : nsq ζ ≤ 1) (hf : δ ≤ nsq (ζ - ω)) :
    ‖eScalar n α q ((s : ℂ) • ω) ζ‖ ≤
      cst n α q * expM n α q * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1)))

theorem tendsto_integral_eScalar_mul (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1)
    {F : (Fin n → ℂ) → ℂ} (hF : ContinuousOn F {ζ | nsq ζ ≤ 1}) :
    Tendsto (fun s : ℝ ↦ ∫ ζ in dom (rhoBall n),
      (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ) * F ζ) (𝓝[<] 1)
      (𝓝 (F ω))
```

### `BoundaryKernel/Core.lean`

```lean
theorem isOpen_dom : IsOpen (dom (rhoBall n))

theorem contDiffAt_bdot_left (z ζ : Fin n → ℂ) : ContDiffAt ℝ ∞ (fun x ↦ bdot x z) ζ

theorem contDiffAt_bdot_right (z ζ : Fin n → ℂ) : ContDiffAt ℝ ∞ (fun x ↦ bdot z x) ζ

theorem contDiffAt_scalarG (m : ℝ) (p : ℕ) (h : 0 < (1 - bdot ζ z).re) :
    ContDiffAt ℝ ∞ (scalarG m p z) ζ

theorem contDiffAt_wedge_contract (z ζ : Fin n → ℂ) (T : Finset (Fin n) → ℂ)
    (J : Finset (Fin n)) :
    ContDiffAt ℝ ∞ (fun x : Fin n → ℂ ↦ wedge z (contract (fun j ↦ conj (x j)) T) J) ζ

theorem smoothUpTo_kappa (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (kappa α q z T)

theorem smoothUpTo_eForm (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (eForm α q z T)

theorem smoothUpTo_remForm (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (remForm α q z T)

theorem isClosedL2_of_smooth (hα : 0 < α) (hg : SmoothUpTo (rhoBall n) g)
    (h : ∀ J, ∀ ζ ∈ dom (rhoBall n), dbar g J ζ = 0) : IsClosedL2 (rhoBall n) α g

theorem ip_kappa (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) (hz : nsq z < 1)
    (hT : ∀ J, #J ≠ q → T J = 0) (hc : contract (fun j ↦ conj (z j)) T = 0) :
    ip (rhoBall n) α f (kappa α q z T) = ip (rhoBall n) α u (eForm α q z T)

noncomputable def ballInner (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) : ℂ :=
  (1 - nsq ζ : ℝ) * ∑ J, v J * conj (w J) + ∑ J, wedge ζ v J * conj (wedge ζ w J)

theorem const_mul_density (f g : Form n) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    ((Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) : ℂ) *
      density (rhoBall n) α f g ζ = (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (g · ζ)

theorem ip_eq_integral (f g : Form n) : ip (rhoBall n) α f g =
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (g · ζ)

theorem ballInner_smul (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) (c : ℂ) :
    ballInner ζ v (c • w) = conj c * ballInner ζ v w

theorem ballInner_sum {ι : Type*} (s : Finset ι) (ζ : Fin n → ℂ) (v : Finset (Fin n) → ℂ)
    (w : ι → Finset (Fin n) → ℂ) :
    ballInner ζ v (∑ i ∈ s, w i) = ∑ i ∈ s, ballInner ζ v (w i)

theorem ballInner_boundary (hω : nsq ω = 1) (hc : contract (fun j ↦ conj (ω j)) T = 0)
    (v : Finset (Fin n) → ℂ) : ballInner ω v T = ∑ J, v J * conj (T J)

theorem continuousOn_ballInner (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1})
    (T : Finset (Fin n) → ℂ) :
    ContinuousOn (fun ζ ↦ ballInner ζ (u · ζ) T) {ζ | nsq ζ ≤ 1}

theorem tendsto_ip_eForm (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1)
    (hc : contract (fun j ↦ conj (ω j)) T = 0)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) :
    Tendsto (fun s : ℝ ↦ ip (rhoBall n) α u (eForm α q ((s : ℂ) • ω) T)) (𝓝[<] 1)
      (𝓝 (∑ J, u J ω * conj (T J)))

theorem norm_wedge_le {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ δ) (hv : ∀ J, ‖v J‖ ≤ M) (J : Finset (Fin n)) :
    ‖wedge a v J‖ ≤ n * (δ * M)

theorem norm_apply_le_sqrt (z : Fin n → ℂ) (j : Fin n) : ‖z j‖ ≤ √(nsq z)

theorem norm_ballInner_wedge_le {v : Finset (Fin n) → ℂ} {M N : ℝ} (hζ : nsq ζ ≤ 1)
    (hz : nsq z ≤ 1) (hv : ∀ J, ‖v J‖ ≤ M) (hT : ∀ J, ‖T J‖ ≤ N) :
    ‖ballInner ζ v (wedge z T)‖ ≤
      (2 ^ n * (4 * n * M * N + 2 * n ^ 3 * M * N)) * √‖1 - bdot ζ z‖

noncomputable def kInt (α : ℝ) (q : ℕ) (f : Form n) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ)
    (ζ : Fin n → ℂ) : ℂ :=
  (ballW n α ζ : ℂ) * (conj (cst n α q * scalarG (expM n α q) (q + 1) z ζ) *
    ballInner ζ (f · ζ) (wedge z T))

theorem ip_kappa_eq (f : Form n) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) :
    ip (rhoBall n) α f (kappa α q z T) = ∫ ζ in dom (rhoBall n), kInt α q f z T ζ

theorem exists_norm_kInt_le (hα : 0 < α) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (T : Finset (Fin n) → ℂ) :
    ∃ K, 0 ≤ K ∧ ∀ z, nsq z ≤ 1 → ∀ ζ ∈ dom (rhoBall n), ‖kInt α q f z T ζ‖ ≤
      K * (ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(n + α - 1 / 2)))

theorem aestronglyMeasurable_kInt
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hz : nsq z ≤ 1) (T : Finset (Fin n) → ℂ) :
    AEStronglyMeasurable (kInt α q f z T) (volume.restrict (dom (rhoBall n)))

theorem integrableOn_kInt (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    (T : Finset (Fin n) → ℂ) : IntegrableOn (kInt α q f ω T) (dom (rhoBall n))

theorem wedge_smul_smul (s : ℂ) (T : Finset (Fin n) → ℂ) :
    wedge (s • ω) T = s • wedge ω T

theorem tendsto_ip_kappa (hα : 0 < α) (hn : 0 < n) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    (T : Finset (Fin n) → ℂ) :
    Tendsto (fun s : ℝ ↦ ip (rhoBall n) α f (kappa α q ((s : ℂ) • ω) T)) (𝓝[<] 1)
      (𝓝 (ip (rhoBall n) α f (kappa α q ω T)))

theorem contract_basisForm_card (a : Fin n → ℂ) {J' : Finset (Fin n)} (hJ' : #J' = q + 1)
    {I : Finset (Fin n)} (hI : #I ≠ q) : contract a (basisForm J') I = 0

theorem wedge_boundary_eq (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hω : nsq ω = 1)
    {J' : Finset (Fin n)} (hJ' : #J' = q + 1) :
    wedge ω (u · ω) J' = ip (rhoBall n) α f
      (kappa α q ω (contract (fun j ↦ conj (ω j)) (basisForm J')))
```

### `BoundaryKernel/Tangential.lean`

```lean
theorem conj_wedge_basisForm (z : Fin n → ℂ) (J I : Finset (Fin n)) :
    conj (wedge (fun j ↦ conj (z j)) (basisForm J) I) = wedge z (basisForm J) I

theorem conj_kernelBdry (J I : Finset (Fin n)) (h : 0 < (1 - bdot ζ z).re) :
    conj (kernelBdry α J ζ z I) = kappa α #J z (basisForm J) I ζ

theorem opKBdry_eq (hz : nsq z ≤ 1) {J : Finset (Fin n)} (hJ : J ≠ Finset.univ) :
    opKBdry α f J z = ip (rhoBall n) α f (kappa α #J z (basisForm J))

theorem contract_basisForm (a : Fin n → ℂ) (J : Finset (Fin n)) :
    contract a (basisForm J) = ∑ j ∈ J, (sgn j J * a j) • basisForm (J.erase j)

theorem kInt_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (T : ι → Finset (Fin n) → ℂ)
    (ζ : Fin n → ℂ) : kInt α q f z (∑ i ∈ s, c i • T i) ζ =
      ∑ i ∈ s, conj (c i) * kInt α q f z (T i) ζ

theorem wedge_opKBdry (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    {J' : Finset (Fin n)} (hJ' : #J' = q + 1) :
    wedge ω (opKBdry α f · ω) J' = ip (rhoBall n) α f
      (kappa α q ω (contract (fun j ↦ conj (ω j)) (basisForm J')))
```

### `BoundaryKernel/Bergman.lean`

```lean
noncomputable def bergK (α : ℝ) (z : Fin n → ℂ) : Form n := fun J ζ ↦
  scalarG (n + α) 0 z ζ * basisForm ∅ J

theorem smoothUpTo_bergK (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (bergK α z)

theorem isClosedL2_bergK (hα : 0 < α) (hz : nsq z < 1) :
    IsClosedL2 (rhoBall n) α (bergK α z)

theorem ballInner_basis_empty (ζ : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ballInner ζ v (basisForm ∅) = v ∅

theorem ip_bergK (f : Form n) (z : Fin n → ℂ) : ip (rhoBall n) α f (bergK α z) =
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (conj (scalarG (n + α) 0 z ζ) * f ∅ ζ)

theorem opP_empty (f : Form n) (hz : nsq z < 1) :
    opP α f ∅ z = ip (rhoBall n) α f (bergK α z)

theorem exists_holomorphic_of_isPoly (hh : IsPoly h) (h0 : dbar h = 0) :
    ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
      ∀ z, h ∅ z = ∑ a ∈ s, c a * ∏ j, z j ^ a j

theorem exists_closed_poly_approx (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) {ε : ℝ}
    (hε : 0 < ε) : ∃ h, IsPoly h ∧ dbar h = 0 ∧
      (ip (rhoBall n) α (p - h) (p - h)).re < ε

theorem ip_poly_bergK (hα : 0 < α) (hh : IsPoly h) (h0 : dbar h = 0) (hz : nsq z < 1) :
    ip (rhoBall n) α h (bergK α z) = h ∅ z

theorem norm_sq_empty_le (hζ : nsq ζ ≤ 1) (v : Finset (Fin n) → ℂ) :
    ‖v ∅‖ ^ 2 ≤ (ballInner ζ v v).re

theorem integrableOn_ballInner {g : Form n} (hg : MemL2 (rhoBall n) α g) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * ballInner ζ (g · ζ) (g · ζ))
      (dom (rhoBall n))

theorem lintegral_empty_le (hα : 0 < α) {g : Form n} (hg : MemL2 (rhoBall n) α g) :
    ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal (ballW n α ζ * ‖g ∅ ζ‖ ^ 2) ≤
      ENNReal.ofReal (ip (rhoBall n) α g g).re

theorem ballW_pos (hα : 0 < α) (hζ : ζ ∈ dom (rhoBall n)) : 0 < ballW n α ζ

theorem opP_ae_eq (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) :
    p ∅ =ᵐ[volume.restrict (dom (rhoBall n))] opP α f ∅

theorem isProj_degree_zero (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) (h0 : IsDegree 0 f)
    {J : Finset (Fin n)} (hJ : J ≠ ∅) : p J =ᵐ[volume.restrict (dom (rhoBall n))] 0
```
