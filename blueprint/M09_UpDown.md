# M09 UpDown: up and down in dimension

* Files: `CanonicalHomotopy/UpDown/{ChangeOfVariables,Block,Domain,Isometry,AdjointM,FibreIntegral,Theorem43}.lean`; `UpDown.lean` imports them.
* Depends on: M01 (`Fibre`), M02 (`Adjoint`), M03 (only `exists_isProj`, `IsProj.ae_eq`, in `theorem43_canonical`).
* Provides (pinned): `IsDefining.rhoUp`, `prop41_i`, `prop41_i_mem`, `prop41_ii`, `prop41_iii`, `prop41_iv`, `theorem43_canonical`, `theorem43_proj`, `prop54`.
  Useful elsewhere: `integral_domUp`, `integrableOn_domUp`, `aestronglyMeasurable_domUp`, `ip_rhoUp_lift`, `formInner_omega_rhoUp`, `opM_eq_integral`, `ip_lift_lift`,
  `lift_dbarStar`, `isClosedL2_lift_iff`, `isClosedL2_opM`.
* **Status: no `sorry` in these files.** `IsDefining.rhoUp`, `prop41_i`, `prop41_i_mem`, `prop41_iii`, `prop54` depend on nothing open; the others only on M02 (section 8).

## Overview; differences from the paper
Notation: x = (z,w) ∈ ℂⁿ⁺¹, w the last coordinate (`Fin.snoc z w`, `Fin.init x = z`), ρ̃ = ρ+|w|², D̃ = {ρ̃<0}, t = -ρ(z), 𝔻 the unit disc. A form on ℂⁿ⁺¹ is g = a + dw̄∧b;
α > 1.
1. The integration over the fibres is one measure-theoretic statement, the change of variables w = √t·τ from D×𝔻 to D̃, after which the weight becomes a *probability*
   measure on 𝔻. Boundedness of ~ and of M is Jensen's inequality.
2. The paper uses (4.1) for two lifted forms. Prop 5.4 needs it with an arbitrary g in the second place: ⟨f̃,g⟩~ = ⟨f, a - (w̄/t)∂̄ρ∧b⟩ (`formInner_omega_rhoUp`).
3. Prop 5.4 has no proof in the paper. Here it is proved first, with a.e. convergence of the integral, and then used in (iv).
4. (ii) "is obvious" in the paper; for weak derivatives it needs that fibre integrals of test functions are test functions and that all test functions arise so.
5. (v) and the statement on P_α are one statement, `theorem43_proj`. Only α > 1 (α = 1 is the boundary complex, M12).

## 1. `ChangeOfVariables.lean`
**`fibreScale`** s(z) = √(-ρ(z)) where ρ(z)<0, and 1 elsewhere: positive and measurable everywhere, so that **`upEquiv`** (z,τ) ↦ (z,s(z)τ) is a measurable equivalence
(ℂⁿ×ℂ) ≃ ℂⁿ⁺¹, with inverse x ↦ (init x, x_last/s(init x)). On D it is (z,√t τ) (`upEquiv_of_neg`).

**`rhoUp_snoc_sqrt`**: ρ̃(z,√t τ) = ρ(z)(1-|τ|²), for ρ(z) < 0.

**`volume_preserving_snoc`**: (z,w) ↦ snoc z w preserves Lebesgue measure: `volume_preserving_piFinSuccAbove` at `Fin.last n`, composed with the swap.

**`upMeasure ρ`** = (t·dz on D) ⊗ (dτ on 𝔻). **`volume_fibre`**: for ρ(z)<0 and s ⊆ ℂⁿ⁺¹, |{w:(z,w) ∈ s∩D̃}| = t·|{τ ∈ 𝔻 : upEquiv(z,τ) ∈ s}|. *Proof.* The first set is √t times the
second one, because (z,√tτ) ∈ D̃ ⇔ |τ|<1; `Measure.addHaar_smul`, `Complex.finrank_real_complex`: the factor is (√t)² = t.

**`measurePreserving_upEquiv`**: upEquiv maps upMeasure ρ to Lebesgue measure on D̃. *Proof.* Evaluate on a measurable set by Tonelli (`Measure.prod_apply`) on both sides, and
use `volume_fibre` for z ∈ D; for z ∉ D the section of D̃ is empty.

**`integral_disk`**: for β>0, (1-|τ|²)^{β-1} is integrable on 𝔻 with integral π/β. *Proof.* Polar coordinates (`integral_fun_norm_addHaar`, `integrableOn_fun_norm_addHaar`):
2π∫₀¹y(1-y²)^{β-1}dy, and -(1-y²)^β/(2β) is a primitive, continuous on [0,1]; integrability of the nonnegative derivative by `intervalIntegral.integrableOn_deriv_of_nonneg`.

**`diskMeasure α`** = ((α-1)/π)(1-|τ|²)^{α-2}dτ on 𝔻 is a probability measure for α>1 (β = α-1). `integral_diskMeasure` writes its integrals out.

**`upProd ρ α`** = (dz on D) ⊗ diskMeasure α. It and upMeasure ρ have densities on the same base measure dz⊗dτ on D×𝔻 (`upMeasure_eq`, `upProd_eq`), positive there.

**Transfer.** Let F on D̃ and H on D×𝔻 satisfy t·F(z,√tτ) = 2(1-|τ|²)^{α-2}H(z,τ) for z ∈ D, |τ|<1. Then the density of F w.r.t. the base measure is 2π/(α-1) times that of H
(`upDensity_ae`: 2 = (2π/(α-1))·((α-1)/π)), so
* `aestronglyMeasurable_domUp`: F is a.e. measurable on D̃ iff F(z,√tτ) is for upProd (mutual absolute continuity);
* `integrableOn_domUp`: F ∈ L¹(D̃) ⇔ H ∈ L¹(upProd);
* `integral_domUp`: ∫_{D̃}F = (2π/(α-1))∫H d upProd, with no integrability hypothesis (`integral_withDensity_eq_integral_toReal_smul`).

## 2. `Block.lean`
Index sets: `lowSet I` is I ⊆ {0,…,n-1} in {0,…,n}. `finset_up_cases`: every J is lowSet I or {last}∪lowSet I; `sum_finset_up` sums accordingly. Erasing and inserting a `castSucc j` commute with
lowSet (`lowSet_erase`, `lowSet_insert`, `insert_last_erase`, `insert_last_insert`). Signs: sgn(j,lowSet I) = sgn(j,{last}∪lowSet I) = sgn(j,I) as last is the greatest index, and
sgn(last,·) = (-1)^{#I}.

`lowPart g` and `topPart g` are the coefficients g_{lowSet I}, g_{last∪lowSet I}. For a covector a = (a',a_last): `lowPart_wedge` low(a∧g) = a'∧low g; `topPart_wedge`
top(a∧g)_I = (-1)^{#I}a_last low(g)_I + (a'∧top g)_I. For lifts: low f̃ = f, top f̃ = 0.

`blockUp G` = diag(G,1). det = det G (`det_corner`, expansion along the last row), inverse diag(G⁻¹,1), positive definite if G is. Its minors: det G[I,J] for (low,low) and (top,top), and
0 for the mixed ones, which have a zero column or row (`gramMatrix_low_low`, …; the increasing enumeration of lowSet I and {last}∪lowSet I by `Finset.orderEmbOfFin_unique`). Hence
**`formInner_blockUp`**: ⟨v,w⟩_{diag(G,1)} = ⟨low v,low w⟩_G + ⟨top v,top w⟩_G.

## 3. `Domain.lean`
**Derivatives.** `fderiv_comp_init`: d(g∘init)_x(v) = dg_{init x}(init v) for *every* g: if g is not differentiable at init x, neither is g∘init at x (compose with the affine section
z ↦ (z,x_last)), and both sides are 0. So `dz_comp_init`, `dzbar_comp_init` for j<n, and `dz_last_comp_init`, `dzbar_last_comp_init`: the last derivatives vanish.

**`fderiv_rhoUp`**: dρ̃_x(v) = dρ_z(v') + 2Re(w̄ v_last). So ∂̄ρ̃ = ∂̄ρ + w dw̄ (`dbarRho_rhoUp_castSucc`, `dbarRho_rhoUp_last`) and, differentiating again, **`betaMatrix_rhoUp`**: β̃ = diag(β,1).

**`IsDefining.rhoUp`**. Smooth; nonempty: (z,0). Bounded: |w|² < -ρ(z) ≤ M := max of |ρ| on the closure of D, so |w| ≤ M+1. β̃ > 0 on the closure of D̃, whose points have z in the closure of D
(`init_mem_closure_dom`). dρ̃ ≠ 0 on ∂D̃: if dρ̃_x = 0, evaluate at v = (0,w): 2|w|² = 0, so w = 0, so ρ(z) = ρ̃(x) = 0 and z ∈ ∂D; evaluate at (v,0): dρ_z = 0, a contradiction.

**`bigB_rhoUp`**: B̃ = -ρ-|w|²+|∂̄ρ|²_β+|w|² = B. **`omegaMatrix_rhoUp_det`**: (-ρ̃)det Ω̃ = (-ρ)det Ω, from `lemma21_volume` ((-ρ)det Ω = B det β) and det β̃ = det β.

**`formInner_omega_rhoUp`** (extended (4.1)): for F without dw̄, F = v, and g = a+dw̄∧b with `topForm g` = b (b_I = (-1)^{#I}g_{last∪I}),
⟨F,g⟩_{Ω̃} = ⟨v, a - (w̄/t)∂̄ρ∧b⟩_Ω. *Proof.* Lemma 2.1 (`lemma21_inner`): B⟨v,w⟩_Ω = t⟨v,w⟩_β + ⟨∂̄ρ∧v,∂̄ρ∧w⟩_β; the same for ρ̃ with B̃ = B, t̃ = t-|w|². Put d = ∂̄ρ. The β̃-products split by
`formInner_blockUp`: ⟨F,g⟩_{β̃} = ⟨v,a⟩_β; low(∂̄ρ̃∧g) = d∧a; top(∂̄ρ̃∧g) = ±(w a - d∧b), top(∂̄ρ̃∧F) = ±w v with the same sign (-1)^{#I}, which cancels (`formInner_sign`: only #I = #J contributes). So
B⟨F,g⟩_{Ω̃} = (t-|w|²)⟨v,a⟩ + ⟨d∧v,d∧a⟩ + ⟨w v,w a - d∧b⟩ = t⟨v,a⟩ + ⟨d∧v,d∧a⟩ - w⟨v,d∧b⟩ (all in β).
On the other side, with a' = a-(w̄/t)d∧b, d∧a' = d∧a since d∧d = 0, and B⟨v,a'⟩_Ω = t⟨v,a⟩ - w⟨v,d∧b⟩ + ⟨d∧v,d∧a⟩. Equal; divide by B.

## 4. `Isometry.lean`: Proposition 4.1 (i)
**`fibreForm ρ g z τ`** = a - (τ̄/√t)∂̄ρ∧b at (z,√tτ). It is f(z) if g = f̃ (`fibreForm_lift`), and Mg(z) = ∫fibreForm g z τ d diskMeasure(τ) (`opM_eq_integral`).

**`formInner_lift_eq`**: ⟨f̃,g⟩_{Ω̃}(z,√tτ) = ⟨f(z),fibreForm g z τ⟩_Ω: the previous formula with w = √tτ, w̄/t = τ̄/√t.

**`density_rhoUp_lift`**: with s = 1-|τ|², t·density~_{α-1}(f̃,g)(z,√tτ) = 2s^{α-2}·density_α(f,fibreForm g·τ)(z). *Proof* (`weight_rhoUp`): -ρ̃ = ts, s det Ω̃ = det Ω, so
t(ts)^{α-1}2^{n+1}det Ω̃ = 2·t^α s^{α-1}2ⁿ det Ω̃ = 2s^{α-2}·t^α2ⁿdet Ω.

**`ip_rhoUp_lift`**: (f̃,g)_{α-1} = c_{n,α}∫density_α(f,fibreForm g) d upProd, with c_{n,α} = Γ(n+α)/(2ⁿπⁿΓ(α)). *Proof.* `integral_domUp` and the constants:
Γ(n+1+α-1)/(2^{n+1}π^{n+1}Γ(α-1))·2π/(α-1) = c_{n,α}, since Γ(α) = (α-1)Γ(α-1).

**`ip_lift_lift`**, **`prop41_i`**: for g = g̃₁ the integrand does not depend on τ and diskMeasure has mass 1. No hypothesis on f, g is needed (both sides are 0 together if not integrable), so the pinned
`prop41_i` has none (coordinator's decision before the freeze).

**`prop41_i_mem`**: measurability by `aestronglyMeasurable_domUp` and `AEStronglyMeasurable.comp_fst_iff`; integrability of the density by `integrableOn_domUp` and `Integrable.comp_fst_iff` (the
probability measure is not 0).

## 5. `AdjointM.lean`: Proposition 5.4
Let G > 0 and |v|² = ⟨v,v⟩_G.
* `exists_formInner_eq_apply`: v_J = ⟨v,e⟩_G for some e, as the matrix of minors is invertible (`posDef_gramMatrix`). `two_re_formInner_le`: 2Re⟨v,w⟩ ≤ |v|²+|w|², from |v-w|² ≥ 0.
  `exists_norm_apply_le`: |v_J| ≤ |v|²+|e|² (multiply v by a unimodular number).
* `formInner_mean_le` (Jensen): ν a probability, m measurable, ∫|m|²dν<∞. Then the m_J are integrable and V = ∫m dν has |V|² ≤ ∫|m|². *Proof.* Integrate 2Re⟨V,m(τ)⟩ ≤ |V|²+|m(τ)|²;
  the left side gives 2|V|² (`formInner_integral_right`).
* `formInner_fibreForm_le`: |m|²_Ω ≤ |g|²_{Ω̃} for m = fibreForm g z τ. *Proof.* By `formInner_lift_eq`, ⟨m̃,g⟩_{Ω̃} = |m|²_Ω = |m̃|²_{Ω̃}; so 2|m|² ≤ |m|²+|g|².
* Measurability: `aestronglyMeasurable_fibreForm`, `aestronglyMeasurable_density_prod` (the coefficients of the metric are continuous in D). `exists_weight_eq`: in D the density is a positive number times
  the form product.
* `integrable_density_fibreForm`: g ∈ L²_{α-1}(D̃) ⇒ ∫∫density_α(m,m) < ∞. *Proof.* Domination by the density of (g,g), transferred by `integrableOn_domUp` and `weight_rhoUp`.
* `opM_ae`: for a.e. z the fibre integral converges and density(Mg,Mg)(z) ≤ ∫density(m,m)(z)dν(τ): Fubini (`Integrable.prod_right_ae`) and Jensen.
* `memL2_opM`: measurability by `AEStronglyMeasurable.integral_prod_right'`; integrability by the last bound and `Integrable.integral_prod_left`.
* `ip_lift_eq_ip_opM`: (f̃,g)_{α-1} = c∫∫density(f,m) (`ip_rhoUp_lift`), integrable since f̃, g ∈ L²_{α-1}; Fubini, and for a.e. z ∫⟨f,m⟩dν = ⟨f,Mg⟩.

**`prop54`** is the last two items.

## 6. `FibreIntegral.lean`
**`push φ`**(z) = ∫φ(z,w)dw for a test function φ on ℂⁿ⁺¹. `snocL`: (z,w) ↦ snoc z w as a real linear map. `exists_snoc_notMem`: ∃R, |w|>R ⇒ (z,w) ∉ supp φ, for all z.
* `contDiff_push`: push φ is smooth. *Proof.* It is the convolution in w of the constant 1 with φ(z,·), at 0, with z as a parameter: `contDiffOn_convolution_right_with_param` with s = ℂⁿ and the fixed
  compact set |w| ≤ R; and ∫φ(z,-w)dw = ∫φ(z,w)dw.
* `fderiv_push`: d(push φ)_z(v) = ∫dφ_{(z,w)}(v,0)dw (`hasFDerivAt_integral_of_contDiffOn` on the ball |w| ≤ R).
* `push_dzbar`, `push_dzbar_castSucc`: push(∂φ/∂z̄_j) = ∂(push φ)/∂z̄_j for j<n (`single_castSucc_eq_snoc`).
* `push_dzbar_last`: push(∂φ/∂w̄) = 0: integration by parts against the constant 1 (`integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`).
* `isTest_push`: if supp φ ⊆ D̃, push φ vanishes off the compact set init(supp φ) ⊆ D (`init_dom_of_mem`).
* `exists_push_eq`: every test function ψ on D is push φ for a test function φ on D̃. *Proof.* If supp ψ ≠ ∅ let ε>0 be the minimum of -ρ on it, else ε = 1. Take a bump χ on ℂ with ∫χ = 1 and support in
  |w| ≤ √ε/2 (`ContDiffBump.normed`), φ(z,w) = ψ(z)χ(w). On supp ψ × {|w| ≤ √ε/2}: ρ̃ ≤ -ε+ε/4 < 0.
* `integral_snoc`: ∫_{ℂⁿ⁺¹}F = ∫_{ℂⁿ×ℂ}F(z,w).
* `setIntegral_rhoUp_mul`: for a locally integrable in D, ∫_{D̃}a(z)φ(z,w) = ∫_D a·push φ. *Proof.* With K = init(supp φ), compact in D, replace a by 1_K a ∈ L¹(ℂⁿ); 1_K a(z)φ(z,w) is dominated by
  |1_K a(z)|·C·1_{|w|≤R}; Fubini.

## 7. `Theorem43.lean`
`lift_lowSet`, `lift_insert_last`: f̃_{lowSet I} = f_I∘init, f̃_{last∪lowSet I} = 0. `lift_zero`, `lift_sub`.

**`prop41_ii`** (any α, only local integrability is used). For φ test on D̃ and J = lowSet I, `setIntegral_rhoUp_mul` and `push_dzbar_castSucc` turn the identity defining ∂̄f̃ = g̃, tested with φ, into the identity
defining ∂̄f = g tested with push φ (`key` in the proof; signs by `sgn_castSucc_lowSet`). ⇒: ψ = push φ by `exists_push_eq`, take J = lowSet I. ⇐: for J = lowSet I use `isTest_push`. For
J = last∪lowSet I the left side is 0; in the sum the terms j<n contain f̃_{last∪…} = 0, and the term j = last is ±∫_{D̃}f_I(z)∂φ/∂w̄ = ±∫f_I·push(∂φ/∂w̄) = 0.

**`lift_dbarStar`**, **`prop41_iii`**: (∂̄*_αf)~ = ∂̄*_{α-1}f̃ in D̃. No regularity of f is needed, so the pinned statement has no such hypothesis. *Proof.* Write both sums over j ∉ J as sums over all j
(`sum_compl_eq`). J = lowSet I: the term j = last vanishes, because f̃_{last∪…} = 0. For j<n: β̃⁻¹ = diag(β⁻¹,1), the vector `gradVec` of ρ̃ has first components those of ρ (`gradVec_rhoUp_castSucc`), B̃ = B,
∂_k(f_{I∪j}∘init) = (∂_kf_{I∪j})∘init for k<n and 0 for k = last. The coefficient: (α-1)+(n+1)-(#I+1) = α+n-(#I+1). J = last∪lowSet I: both sides are 0.

**`isClosedL2_lift_iff`**: f̃ ∈ 𝒦_{α-1} ⇔ f ∈ 𝒦_α: (i) and (ii) with g = 0.

**`isClosedL2_opM`**: g ∈ 𝒦_{α-1}(D̃) ⇒ Mg ∈ 𝒦_α(D). *Proof.* Mg ∈ L²_α by `memL2_opM`. By `isWeakDbar_iff_ip` it is enough that (Mg,∂̄*_αφ)_α = 0 for test forms φ on D. By Prop 5.4 its conjugate is
(∂̄*_αφ,Mg)_α = ((∂̄*_αφ)~,g)_{α-1}, and (∂̄*_αφ)~ = ∂̄*_{α-1}φ̃ on D̃. φ̃ is smooth on ℂⁿ⁺¹ (`smoothUpTo_lift`), but its support is not compact in D̃; so `prop36` for D̃ and α-1 > 0 is needed:
(g,∂̄*_{α-1}φ̃) = (∂̄g,φ̃) = 0.

**`prop41_iv`**. ⇒: for g ∈ 𝒦_α, (f,g)_α = (f̃,g̃)_{α-1} = 0. ⇐: for g ∈ 𝒦_{α-1}(D̃), (f̃,g)_{α-1} = (f,Mg)_α = 0.

**`theorem43_proj`** ((v) and P_α): the three conditions f ∈ L², u ∈ 𝒦, f-u ∈ 𝒦^⊥ correspond by (i), `isClosedL2_lift_iff`, and (iv) with f̃-ũ = (f-u)~.

**`theorem43_canonical`**. f̃_∅ = 0 ⇔ f_∅ = 0 as functions, since init is onto (`lift_empty_eq_zero_iff`); u ∈ 𝒦^⊥ by (iv). ⇐: if ∂̄u = p is the projection of f then ∂̄ũ = p̃ and p̃ is the projection of f̃. ⇒: let p' be
the projection of f̃, ∂̄ũ = p'. Let p be the projection of f (`exists_isProj`); p̃ is the projection of f̃, so p̃ = p' a.e. (`IsProj.ae_eq`), ∂̄ũ = p̃, and ∂̄u = p by (ii). `Solvable` is not needed.

## 8. Statements used from M02 and still `sorry` there
`prop41_ii`: `MemL2.locallyIntegrableOn`, `IsTest.dzbar`. `prop41_iv`, `theorem43_proj`: also `MemL2.of_isTest`, `isTest_dbarStar`, `isWeakDbar_iff_ip`, `prop36`. `theorem43_canonical`: also
`IsWeakDbar.congr_ae`. This list was computed from the proof terms.

## 9. Lean statements
The pinned ones are verbatim those of `Statements.lean`. The main others:
```lean
theorem ip_lift_lift (hρ : IsDefining ρ) (hα : 1 < α) (f g : Form n) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g
theorem formInner_omega_rhoUp (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : rhoUp ρ x < 0) {F : Finset (Fin (n + 1)) → ℂ} (hF : topPart F = 0)
    (g : Finset (Fin (n + 1)) → ℂ) :
    formInner (omegaMatrix (rhoUp ρ) x)⁻¹ F g =
      formInner (omegaMatrix ρ (Fin.init x))⁻¹ (lowPart F)
        (lowPart g - (conj (x (Fin.last n)) / (-ρ (Fin.init x) : ℂ)) •
          wedge (dbarRho ρ (Fin.init x)) (topForm g))
theorem lift_dbarStar (hρ : IsDefining ρ) (f : Form n) (J : Finset (Fin (n + 1)))
    {x : Fin (n + 1) → ℂ} (hx : x ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J x = dbarStar (rhoUp ρ) (α - 1) (lift f) J x
theorem isClosedL2_opM (hρ : IsDefining ρ) (hα : 1 < α) {g : Form (n + 1)}
    (hg : IsClosedL2 (rhoUp ρ) (α - 1) g) : IsClosedL2 ρ α (opM ρ α g)
```

## 10. NOTEBOOK candidates
* p. 256, proof of (iv): "It follows from Theorem 4.1" should be Proposition 4.1 (i); there is no Theorem 4.1.
* p. 255, (iii): "f ∈ 𝓔_*(D̄)" is more than needed; the identity holds at every point of D̃ for any f with derivatives (in Lean, for any f).
* p. 256, "Part (ii) is obvious": for the weak ∂̄ of L² forms it needs section 6 (fibre integrals of test functions).
* p. 256, "Clearly, ∂̄Mg = 0 in the distribution sense means (∂̄*_αφ,Mg)_α = 0": this passes from the pairing ∫f φ to the weighted product (,)_α, whose coefficients depend on z; it is `isWeakDbar_iff_ip` of M02.
* p. 263, Prop 5.4 is stated without proof; it is proved in section 5, including convergence of the integral for a.e. ζ. The printed formula is correct.

## 11. Requests
* At integration: in `UpDown/*.lean` and `HilbertComplex/Dictionary.lean` replace `CanonicalHomotopy.Stub.AuthorB` by `CanonicalHomotopy.Adjoint`, in `UpDown/Block.lean`
  `CanonicalHomotopy.Stub.FibreAlgebra` by `CanonicalHomotopy.Fibre.Algebra`, and delete `CanonicalHomotopy/Stub/`.
* `prop36` must be proved for every defining function (it is used for ρ̃) and every α > 0, without using M03 or M09.
* After that, add `CanonicalHomotopy.HilbertComplex` and `CanonicalHomotopy.UpDown` to `CanonicalHomotopy.lean` (not done here: `Statements.lean` still contains the statements of M01 and M02
  that the stubs also contain).
