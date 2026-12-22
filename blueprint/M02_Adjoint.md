# M02 Adjoint: the spaces L²_α, the formal adjoint, Section 3 up to Proposition 3.6

* Files (`CanonicalHomotopy/Adjoint/`), each importing the one before: `Basic`, `Divergence`, `Formal`, `Boundary`, `Approx`, `Compare`,
  `Mollify`, `WeakAdjoint`; `Adjoint.lean` imports the last.
* Depends on: `Defs.lean`, M01, Mathlib. Not on M03 or M09.
* Provides: pinned `prop31`, `prop32`, `prop34`, `prop36` (which is Propositions 3.3 and 3.6); the interface of §8.
* **Status: every declaration is proved.** This document records the proofs for the reader and the reviewer.

Notation: t = -ρ, β = `betaMatrix`, Ω = `omegaMatrix`, a = `dbarRho`, c = `gradVec` = β⁻¹ā, B = `bigB` = t + a·c, W = `weight` = t^α 2ⁿ det Ω, so that
`density ρ α f g` = W⟨f,g⟩_Ω. "Test" is `IsTest (dom ρ)`: smooth with compact support in D.

## 1. Overview; differences from the paper
| Paper | Here |
|---|---|
| Prop. 3.1 with frames and the Kähler identities | pointwise divergence identity, by induction on the degree of a constant form |
| Prop. 3.3 for large α, 3.6 by analytic continuation in α | one cutoff argument for all α > 0 |
| ∫ t^{α-1} < ∞ by straightening the boundary | divergence theorem for h(t)∂ρ, no coordinates |
| Prop. 3.4 through Friedrichs' lemma (Lemma 3.5) | regularization of the closed pair (u, ∂̄u), weak convergence, plain cutoff |

Lemma 3.5 is not used. The operator ∂̄ has constant coefficients, so convolution commutes with it and no commutator appears.

## 2. `Basic`: the Hilbert space
G_z = `weightedGram` = W·gramMatrix Ω⁻¹ is positive definite and continuous on D; T_z = `trivMatrix` = √G_z (`CFC.sqrt`) is continuous with
continuous inverse. f ↦ f·T is an isometry of L²_α onto `L2 ρ α` = `Lp (EuclideanSpace ℂ (Finset (Fin n))) 2 (volume.restrict (dom ρ))`:
`inner_matMul_trivMatrix`, `memL2_iff_memLp`, `inner_toL2`; surjective by `exists_rep`. Every Hilbert space fact on L²_α comes from there:
`norm_ip_le` (Cauchy–Schwarz), `ae_eq_zero_of_ip_self`. `ip_eq_zero_of_isDegree`: the minors with #I ≠ #J vanish.

## 3. `Divergence`: the pointwise form of Proposition 3.1
**`sum_dzbar_weight_mul_formInner`**: on D, Σ_j ∂̄_j(W⟨dz̄_j∧dz̄_I, g⟩_Ω) = -W⟨dz̄_I, ∂̄*_α g⟩_Ω.

*Abstract statement* (`sum_dzbar_formInner`). Let H be a Hermitian matrix function, w a real function, c a vector with
(K1) Σ_i H_{pi}∂_iH_{qk} is symmetric in p, q; (K2) Σ_j ∂_j(w H_{qj}) = -w c_q. Then for every constant v
Σ_j ∂̄_j(w⟨dz̄_j∧v, g⟩_H) = -w⟨v, Tg⟩_H, Tg = c⌟g - Σ_k(He_k)⌟∂_kg (`adjOp`).
Proof by `form_induction` on v. For v = 1 the left side is the conjugate of Σ_{j,q}∂_j(wH_{qj}g_q): (K2) and the product rule. For v → dz̄_p∧v write
dz̄_j∧dz̄_p∧v = -dz̄_p∧dz̄_j∧v and move dz̄_p to the right by adjointness: it becomes the contraction with the column H_{·p} acting on g. Use the
hypothesis for the form (H_{·p})⌟g (`contractCol`); `adjOp_contractCol` commutes T with this contraction. The terms with a derivative of H are
Σ_{i,q} (Σ_k H_{·k}∂_kH_{·p}) and cancel by (K1), because contractions anticommute (`sum_contract_contract_eq_zero`); the term from
dz̄_p∧(Σ…) is the remaining derivative ∂̄_p.

*The instance.* κ_{jk} = ∂_j∂̄_k log(1/t) (`kahlerMatrix`), Ω = tκ, H = κ⁻¹ = tΩ⁻¹, w = 2ⁿt^ℓ det κ with ℓ = α+n-(#I+1), c = (ℓ/t)Hā.
* `dzMat_inv`: ∂(κ⁻¹) = -κ⁻¹∂κκ⁻¹. Hence Σ_iH_{pi}∂_iH_{qk} = -ΣH_{pi}H_{ql}∂_iκ_{lm}H_{mk}, symmetric since ∂_iκ_{lm} = ∂_lκ_{im}
  (`dzMat_kahlerMatrix_symm`: third derivatives commute). This is (K1), `sum_kahlerMatrix_inv_symm`.
* `dz_det` (Jacobi): ∂_j det κ = det κ tr(κ⁻¹∂_jκ), so Σ_j∂_j(det κ·H_{qj}) = det κ Σ(H_{ml}∂_jκ_{lm}H_{qj} - H_{ql}∂_jκ_{lm}H_{mj}) = 0, by the same
  symmetry (`sum_dz_det_mul_inv`). With ∂_jt^ℓ = -ℓt^{ℓ-1}ā_j this is (K2), `sum_dz_weight_mul_inv`.
* *Translation* (`weight_mul_formInner`). On forms of degree q, ⟨,⟩_κ = t^q⟨,⟩_Ω and det Ω = tⁿ det κ, so W⟨v,w⟩_Ω = 2ⁿt^{α+n-q}det κ⟨v,w⟩_κ. For
  dz̄_j∧dz̄_I the exponent is ℓ and for dz̄_I it is ℓ+1. `adjOp_kahlerMatrix`: on the components of degree #I, Tg = t·∂̄*_αg, because
  H = t(β⁻¹ - cc*/B) and Hā = (t²/B)c.

## 4. `Formal`
**Test functions**: stable under sums, products with functions smooth on D, conjugation, ∂_j, ∂̄_j; `isTest_dbarStar` from `dbarStar_eq` (coefficients
`starCoef` = β⁻¹ - cc*/B, B⁻¹c smooth near the closure of D). `MemL2.of_isTest`: density(g,g) is itself a test function.
`MemL2.locallyIntegrableOn`: f = (fT)T⁻¹, L² ⊂ L¹_loc, T⁻¹ continuous.

**Integration by parts** `integral_dzbar_mul_isTest`: ∫_D(∂̄_jw)φ = -∫_Dw∂̄_jφ for w of class C¹ on D: wφ extended by 0 is C¹ with compact support, and the
integral of a derivative vanishes (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` with the constant 1).

**Weak ∂̄**: `of_contDiffOn`, linearity. `isWeakDbar_zero` (∂̄² = 0): test with ∂̄_jφ; the double sum over j ≠ k in J is antisymmetric (signs by
`sgn_eq_erase`, ∂̄_j∂̄_kφ = ∂̄_k∂̄_jφ). `ae_eq`: `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. `degPart`: ∂̄ raises the degree by one.
`empty_ae_eq_zero`: the right side of the weak equation for J = ∅ is an empty sum.

**Proposition 3.1** `ip_eq_ip_dbarStar_of_isTest`: put φ_J = Σ_KG_{JK}conj g_K (`pairCoef`), a test function with density(f,g) = Σ_Jf_Jφ_J. If ∂̄u = v weakly,
∫density(v,g) = Σ_J∫v_Jφ_J = -Σ_JΣ_{j∈J}sgn(j,J)∫u_{J∖j}∂̄_jφ_J = -Σ_I∫u_IΣ_{j∉I}sgn(j,I∪j)∂̄_jφ_{I∪j} = ∫density(u,∂̄*_αg), the last step by §3
(`sum_dzbar_pairCoef`). `prop31` is the case of C¹ coefficients.

**`isWeakDbar_iff_ip`**: conversely, given a test function φ and J, g = conj(G⁻¹e_Jφ) has pairCoef g K = φ if K = J and 0 otherwise (`exists_pairCoef_eq`), and
the identity for this g is the weak equation for (φ,J). The right side is stable under weak limits, so ∂̄ is a closed operator.

**The ball**: β = 1, a = z, c = z̄, B = 1: `isDefining_rhoBall`, `dbarStar_rhoBall`. **Proposition 3.2**: differentiate
-∂_kf + z̄_k(Σz_l∂_lf + (α+n-q)f): ∂_jz_l = δ_{jl} produces one more ∂_jf, so α becomes α+1.

## 5. `Boundary`: Propositions 3.3 and 3.6
**`exists_integral_comp_rho_le`**. Let t ≤ T on D. There is K such that for every continuous g ≥ 0 vanishing for t ≤ δ (some δ > 0) and every M with sg(s) ≤ M on
[0,T] and ∫_0^Tg ≤ M: ∫_Dg(t) ≤ KM.
*Proof.* h(s) = ∫_0^sg, 0 ≤ h ≤ M on [0,T]. h(t)ā_j has compact support, so ∫∂̄_j(h(t)ā_j) = 0, i.e. ∫g(t)|a_j|² = ∫h(t)conj β_{jj} ≤ M sup|β_jj| vol D
(`integral_deriv_mul_norm_dbarRho`). By compactness Σ|a_j|² + t ≥ c > 0 on the closure of D: where t = 0 we are on ∂D and a ≠ 0 (`exists_le_normSq_dbarRho`).
So c∫g(t) ≤ Σ_j∫g(t)|a_j|² + ∫tg(t) ≤ nM sup|β| vol D + M vol D.
* `integrableOn_rpow`: g_k = s^{α-1}min(1,max(0,(k+1)s-1)), M = max(T^α, T^α/α); g_k = s^{α-1} on {t ≥ 2/(k+1)}; `AECover.integrable_of_integral_norm_bounded`.
* `exists_volume_strip_le`: vol{ε ≤ t ≤ 2ε} ≤ Cε; g a trapezoid equal to 1 on [ε,2ε], supported in [ε/2,3ε], M = 3ε.

**Bounds.** density(f,g) is t^{α-1} times a sesquilinear form with coefficients continuous on the closure of D (`density_eq`, where B cancels), so
|density(f,g)| ≤ Kt^{α-1}Σ|f_I|Σ|g_J| (`exists_norm_density_le`) and bounded measurable forms are in L²_α (`MemL2.of_bounded`).
`tendsto_ip_right`: w_k bounded, w_k → w pointwise, u ∈ L²_α ⟹ (u,w_k) → (u,w), by |density(u,w)| ≤ density(u,u)+density(w,w) and dominated convergence.

**Derivatives up to the boundary.** `uniqueDiffOn_closure_dom`: at p ∈ ∂D every v with dρ(p)v < 0 is in the tangent cone, and an open half space spans ℂⁿ. Then
`fderivWithin` on the closure of D gives the smooth extensions of ∂_jf, ∂̄f, ∂̄*_αf (`exists_dbar`, `exists_lieDz`, `exists_dbarStar`).

**`prop36`**, every α > 0. Let χ be a smooth step (0 for s ≤ 1, 1 for s ≥ 2), w_k = χ((k+1)t)f, a test form. `dbarStar_cutoff`: since Ω⁻¹ā = (t/B)c,
∂̄*_αw_k = χ((k+1)t)∂̄*_αf + sχ'(s)|_{s=(k+1)t}·B⁻¹c⌟f. Both coefficients are bounded, uniformly in k, and at each point of D they are eventually 1 and 0. Apply
`tendsto_ip_right` to both sides of (v,w_k) = (u,∂̄*_αw_k), true by §4 for every pair ∂̄u = v in L²_α.

## 6. `Approx`: density of test forms, and Proposition 3.4 for u smooth up to the boundary
`exists_isTest_approx`: a form orthogonal to all test forms is 0 (by `exists_pairCoef_eq` its coefficients are orthogonal to all test functions), so the
subspace of test forms is dense. `tendsto_ip_of_bounded`: a bounded sequence converging on test forms converges weakly.

**`ip_eq_ip_dbar_of_smoothUpTo`** (α ≥ 1). For f, g as in Prop. 3.4 and u smooth up to the boundary, w_k = χ((k+1)t)u is a test form, so
(w_k,g) = (∂̄w_k,f) = (χ∂̄u,f) + (E_k,f), E_k = -(k+1)χ'((k+1)t)a∧u. Since a∧a∧u = 0, `density_eq` gives |a∧u|² = O(t^α), one power better than in general
(`exists_norm_density_wedge_le`). E_k lives in {1/(k+1) ≤ t ≤ 2/(k+1)}, of volume O(1/(k+1)), so
‖E_k‖² ≤ C(k+1)²(k+1)^{-α}(k+1)^{-1} ≤ C: **this is where α ≥ 1 is used**. E_k → 0 on test forms, hence weakly, and (E_k,f) → 0.

## 7. `Compare`, `Mollify`, `WeakAdjoint`: Proposition 3.4 in general
* `exists_density_bounds`: |f|² in L²_α at z is comparable to t^{α-1}(t|f|²+|a∧f|²) (compactness of (closure of D)×sphere).
* `exists_density_translate_le` (α ≥ 1): if |z-w| ≤ Lε, ε ≤ 1, t(z) ≤ Ct(w), ε ≤ Ct(w), then |x|²_z ≤ K|x|²_w for constant x. Indeed a(z)∧x = a(w)∧x + O(ε|x|),
  ε² ≤ Ct(w), and t(z)^{α-1} ≤ C^{α-1}t(w)^{α-1} because α-1 ≥ 0.
* `exists_inward`: for p in the closure of D there are ν, r, C with: z in the closure, |z-p| < r, |s-ν| < r, 0 < ε < r ⟹ z-εs ∈ D, t(z) ≤ Ct(z-εs), ε ≤ Ct(z-εs).
  In D: ν = 0. On ∂D: dρ(p)ν = 2, so dρ(z')s > 1 near (p,ν) and t(z-εs) ≥ t(z)+ε by the mean value theorem; C = 1.
* `moll b U` = U*Φ, Φ the normalized `ContDiffBump`; smooth, derivatives by `HasCompactSupport.hasFDerivAt_convolution_right`. Jensen
  (`norm_integral_smul_sq_le`, `norm_density_moll_le`): |U*Φ|²_z ≤ ∫Φ(z-w)|U(w)|²_z dw. Weak convergence (`tendsto_integral_moll`): Fubini, and
  ∫Φ_k(y)p(y+w)dy → p(w) with supports in a fixed compact subset of D.
* **`ip_eq_of_local`**: let ∂̄u = v in L²_α with u = v = 0 at distance ≥ r/2 from p. Put u_k = (u·1_{t≥ε_k/C})*Φ_k, supp Φ_k ⊂ B(ε_kν,ε_kr/2), ε_k → 0. It is smooth
  on ℂⁿ. For z ∈ D: if |z-p| < r the kernel w ↦ Φ_k(z-w) is a test function supported in {t ≥ ε_k/C}, so ∂̄u_k(z) = v_k(z) (`dbar_moll_eq`); if |z-p| ≥ r, u and v
  vanish on the kernel, and both sides are 0. (The kernel may leave D there, and the localization is what makes this harmless.) u_k and v_k are bounded in L²_α
  (`ip_moll_le`: comparison, Jensen, Fubini) and converge on test forms, so weakly. Pass to the limit in (u_k,g) = (∂̄u_k,f) = (v_k,f), which is §6.
* **`prop34`**: a finite smooth partition of unity ζ_i on the closure of D, supp ζ_i ⊂ B(p_i,r_i/2) (`exists_partition`). u_i = ζ_iu, v_i = ζ_iv + ∂̄ζ_i∧u are in
  L²_α (`MemL2.leibniz`; a∧∂̄ζ∧u = -∂̄ζ∧a∧u) and ∂̄u_i = v_i (`IsWeakDbar.smooth_mul`). Σu_i = u, Σv_i = v since Σζ_i = 1. Add the local identities.

## 8. Interface for the other modules
`isOpen_dom`, `measurableSet_dom`, `L2`, `MemL2.toL2 hρ`, `inner_toL2`, `exists_rep`, `norm_ip_le`, `ip_add_left` …, `degPart`, the `IsTest` lemmas, `isTest_dbarStar`,
`MemL2.of_isTest`, `MemL2.locallyIntegrableOn`, `IsWeakDbar.{of_contDiffOn, add, sub, const_smul, congr_ae, isWeakDbar_zero, ae_eq, degPart, empty_ae_eq_zero, smooth_mul}`,
`isWeakDbar_iff_ip`, `integrableOn_rpow`, `exists_volume_strip_le`, `MemL2.of_bounded`, `MemL2.of_smoothUpTo`, `SmoothUpTo.exists_{dbar, lieDz, dbarStar}`,
`MemL2.dbar_of_smoothUpTo`, `MemL2.dbarStar_of_smoothUpTo`, `exists_isTest_approx`, `tendsto_ip_of_bounded`.

## NOTEBOOK candidates
* p. 251, Prop. 3.1, simplification: pointwise divergence identity by induction on the degree; no frames, no Kähler identities.
* p. 252, Props. 3.3 and 3.6, simplification: one cutoff argument proves both for all α > 0, without analytic continuation (agrees with N-25).
* p. 253, Prop. 3.4 and Lemma 3.5, simplification: Lemma 3.5 is not needed (it is false as stated for general operators, N-26); weak convergence and a plain cutoff suffice.
* ∫_D t^{α-1} < ∞ and vol{ε<t<2ε} = O(ε): from the divergence theorem, without straightening the boundary (used on p. 252).

These are simplifications of proofs; they correct no printed formula. Pages as in entries N-20, N-24, N-25, N-26.

## Requests
`CanonicalHomotopy.lean` must import `CanonicalHomotopy.Adjoint`: the seven pinned statements proved here are no longer in `Statements.lean`.
No pinned statement or definition was changed.
