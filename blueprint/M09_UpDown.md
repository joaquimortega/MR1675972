# M09. Up and down in dimension

Paper: §4 (Proposition 4.1, Theorem 4.3) and Proposition 5.4.

## Contents

0. Overview
1. The change of variables (`UpDown/ChangeOfVariables.lean`)
2. Block matrices (`UpDown/Block.lean`)
3. The domain `D̃` (`UpDown/Domain.lean`)
4. Proposition 4.1 (i) (`UpDown/Isometry.lean`)
5. Proposition 5.4 (`UpDown/AdjointM.lean`)
6. Fibre integrals of test functions (`UpDown/FibreIntegral.lean`)
7. Proposition 4.1 (ii)–(v) and Theorem 4.3 (`UpDown/Theorem43.lean`)
10. NOTEBOOK candidates
12. Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`. `UpDown.lean`
imports the parts.

| File | Contents |
|---|---|
| `UpDown/ChangeOfVariables.lean` | `w = √t·τ`; integrals over `D̃` |
| `UpDown/Block.lean` | index sets and block matrices in one more dimension |
| `UpDown/Domain.lean` | `ρ̃` is a defining function; the metric of `D̃` |
| `UpDown/Isometry.lean` | `f ↦ f̃` is an isometry |
| `UpDown/AdjointM.lean` | the fibre integral `M` is its adjoint |
| `UpDown/FibreIntegral.lean` | fibre integrals of test functions |
| `UpDown/Theorem43.lean` | the weak `∂̄`, `∂̄*`, the projections and `K_α` |

## Dependencies

| File | Imports |
|---|---|
| `UpDown/ChangeOfVariables.lean` | `Defs.lean` |
| `UpDown/Block.lean` | `Fibre/Algebra.lean` (M01) |
| `UpDown/Domain.lean` | `Adjoint.lean` (M02), `UpDown/Block.lean`, `UpDown/ChangeOfVariables.lean` |
| `UpDown/Isometry.lean` | `UpDown/Domain.lean` |
| `UpDown/AdjointM.lean` | `UpDown/Isometry.lean` |
| `UpDown/FibreIntegral.lean` | `UpDown/Domain.lean` |
| `UpDown/Theorem43.lean` | `HilbertComplex/Canonical.lean` (M03), `UpDown/AdjointM.lean`, `UpDown/FibreIntegral.lean` |

Used from M01: `lemma21_inner`, `lemma21_volume`. Used from M02: `ip`, `MemL2`, the weak `∂̄`,
`IsTest`, `isTest_dbarStar`, `isWeakDbar_iff_ip`, `prop36`. Used from M03: `exists_isProj`,
`IsProj.ae_eq` (in `theorem43_canonical`).

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `IsDefining.rhoUp` | `UpDown/Domain.lean` | `D̃` is strictly pseudoconvex |
| `prop41_i`, `prop41_i_mem` | `UpDown/Isometry.lean` | Proposition 4.1 (i) |
| `prop41_ii`, `prop41_iii`, `prop41_iv` | `UpDown/Theorem43.lean` | Proposition 4.1 (ii)–(iv) |
| `theorem43_proj`, `theorem43_canonical` | `UpDown/Theorem43.lean` | Proposition 4.1 (v), Theorem 4.3 |
| `prop54` | `UpDown/AdjointM.lean` | Proposition 5.4 |

Also used in other modules: `integral_domUp`, `integrableOn_domUp`, `aestronglyMeasurable_domUp`,
`ip_rhoUp_lift`, `formInner_omega_rhoUp`, `opM_eq_integral`, `ip_lift_lift`, `lift_dbarStar`,
`isClosedL2_lift_iff`, `isClosedL2_opM`.

The definitions in `Defs.lean`:

```lean
def rhoUp (ρ : (Fin n → ℂ) → ℝ) (z : Fin (n + 1) → ℂ) : ℝ :=
  ρ (Fin.init z) + ‖z (Fin.last n)‖ ^ 2
```

```lean
def lift (f : Form n) : Form (n + 1) := fun J z ↦
  if Fin.last n ∈ J then 0 else f {j | Fin.castSucc j ∈ J} (Fin.init z)
```

```lean
def opM (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form (n + 1)) : Form n := fun J z ↦
  ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
    (g (J.map Fin.castSuccEmb) (Fin.snoc z (√(-ρ z) * τ)) -
      conj τ / √(-ρ z) * wedge (dbarRho ρ z) (fun I ↦ (-1) ^ #I *
        g (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z (√(-ρ z) * τ))) J)
```

## 0. Overview
Notation: x = (z,w) ∈ ℂⁿ⁺¹, w the last coordinate (`Fin.snoc z w`, `Fin.init x = z`), ρ̃ = ρ+|w|², D̃ = {ρ̃<0}, t = -ρ(z), 𝔻 the unit disc. A form on ℂⁿ⁺¹ is g = a + dw̄∧b;
α > 1.
1. The integration over the fibres is one measure-theoretic statement, the change of variables w = √t·τ from D×𝔻 to D̃, after which the weight becomes a *probability*
   measure on 𝔻. Boundedness of ~ and of M is Jensen's inequality.
2. The paper uses (4.1) for two lifted forms. Prop 5.4 needs it with an arbitrary g in the second place: ⟨f̃,g⟩~ = ⟨f, a - (w̄/t)∂̄ρ∧b⟩ (`formInner_omega_rhoUp`).
3. Prop 5.4 has no proof in the paper. Here it is proved first, with a.e. convergence of the integral, and then used in (iv).
4. (ii) "is obvious" in the paper; for weak derivatives it needs that fibre integrals of test functions are test functions and that all test functions arise so.
5. (v) and the statement on P_α are one statement, `theorem43_proj`. Only α > 1 is treated (α = 1 is the boundary complex).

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

```lean
theorem IsDefining.rhoUp (hρ : IsDefining ρ) : IsDefining (rhoUp ρ)
```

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

```lean
theorem prop41_i (hρ : IsDefining ρ) (hα : 1 < α) (f g : Form n) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g
```

**`ip_lift_lift`**, **`prop41_i`**: for g = g̃₁ the integrand does not depend on τ and diskMeasure has mass 1. No hypothesis on f, g is needed (both sides are 0 together if not integrable), and
`prop41_i` has none.

```lean
theorem prop41_i_mem (hρ : IsDefining ρ) (hα : 1 < α) :
    MemL2 (rhoUp ρ) (α - 1) (lift f) ↔ MemL2 ρ α f
```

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

```lean
theorem prop54 (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f) {g : Form (n + 1)}
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    MemL2 ρ α (opM ρ α g) ∧ ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g)
```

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

```lean
theorem prop41_ii (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IsWeakDbar (dom (rhoUp ρ)) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g
```

**`prop41_ii`** (any α, only local integrability is used). For φ test on D̃ and J = lowSet I, `setIntegral_rhoUp_mul` and `push_dzbar_castSucc` turn the identity defining ∂̄f̃ = g̃, tested with φ, into the identity
defining ∂̄f = g tested with push φ (`key` in the proof; signs by `sgn_castSucc_lowSet`). ⇒: ψ = push φ by `exists_push_eq`, take J = lowSet I. ⇐: for J = lowSet I use `isTest_push`. For
J = last∪lowSet I the left side is 0; in the sum the terms j<n contain f̃_{last∪…} = 0, and the term j = last is ±∫_{D̃}f_I(z)∂φ/∂w̄ = ±∫f_I·push(∂φ/∂w̄) = 0.

```lean
theorem prop41_iii (hρ : IsDefining ρ) (f : Form n) (J : Finset (Fin (n + 1)))
    {z : Fin (n + 1) → ℂ} (hz : z ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J z = dbarStar (rhoUp ρ) (α - 1) (lift f) J z
```

**`lift_dbarStar`**, **`prop41_iii`**: (∂̄*_αf)~ = ∂̄*_{α-1}f̃ in D̃. No regularity of f is needed, and the statement has no such hypothesis. *Proof.* Write both sums over j ∉ J as sums over all j
(`sum_compl_eq`). J = lowSet I: the term j = last vanishes, because f̃_{last∪…} = 0. For j<n: β̃⁻¹ = diag(β⁻¹,1), the vector `gradVec` of ρ̃ has first components those of ρ (`gradVec_rhoUp_castSucc`), B̃ = B,
∂_k(f_{I∪j}∘init) = (∂_kf_{I∪j})∘init for k<n and 0 for k = last. The coefficient: (α-1)+(n+1)-(#I+1) = α+n-(#I+1). J = last∪lowSet I: both sides are 0.

**`isClosedL2_lift_iff`**: f̃ ∈ 𝒦_{α-1} ⇔ f ∈ 𝒦_α: (i) and (ii) with g = 0.

**`isClosedL2_opM`**: g ∈ 𝒦_{α-1}(D̃) ⇒ Mg ∈ 𝒦_α(D). *Proof.* Mg ∈ L²_α by `memL2_opM`. By `isWeakDbar_iff_ip` it is enough that (Mg,∂̄*_αφ)_α = 0 for test forms φ on D. By Prop 5.4 its conjugate is
(∂̄*_αφ,Mg)_α = ((∂̄*_αφ)~,g)_{α-1}, and (∂̄*_αφ)~ = ∂̄*_{α-1}φ̃ on D̃. φ̃ is smooth on ℂⁿ⁺¹ (`smoothUpTo_lift`), but its support is not compact in D̃; so `prop36` for D̃ and α-1 > 0 is needed:
(g,∂̄*_{α-1}φ̃) = (∂̄g,φ̃) = 0.

```lean
theorem prop41_iv (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCoclosedL2 (rhoUp ρ) (α - 1) (lift f) ↔ IsCoclosedL2 ρ α f
```

**`prop41_iv`**. ⇒: for g ∈ 𝒦_α, (f,g)_α = (f̃,g̃)_{α-1} = 0. ⇐: for g ∈ 𝒦_{α-1}(D̃), (f̃,g)_{α-1} = (f,Mg)_α = 0.

```lean
theorem theorem43_proj (hρ : IsDefining ρ) (hα : 1 < α) :
    IsProj (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsProj ρ α f u
```

**`theorem43_proj`** ((v) and P_α): the three conditions f ∈ L², u ∈ 𝒦, f-u ∈ 𝒦^⊥ correspond by (i), `isClosedL2_lift_iff`, and (iv) with f̃-ũ = (f-u)~.

```lean
theorem theorem43_canonical (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCanonical (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsCanonical ρ α f u
```

**`theorem43_canonical`**. f̃_∅ = 0 ⇔ f_∅ = 0 as functions, since init is onto (`lift_empty_eq_zero_iff`); u ∈ 𝒦^⊥ by (iv). ⇐: if ∂̄u = p is the projection of f then ∂̄ũ = p̃ and p̃ is the projection of f̃. ⇒: let p' be
the projection of f̃, ∂̄ũ = p'. Let p be the projection of f (`exists_isProj`); p̃ is the projection of f̃, so p̃ = p' a.e. (`IsProj.ae_eq`), ∂̄ũ = p̃, and ∂̄u = p by (ii). `Solvable` is not needed.

## 10. NOTEBOOK candidates
* p. 256, proof of (iv): "It follows from Theorem 4.1" should be Proposition 4.1 (i); there is no Theorem 4.1.
* p. 255, (iii): "f ∈ 𝓔_*(D̄)" is more than needed; the identity holds at every point of D̃ for any f with derivatives (in Lean, for any f).
* p. 256, "Part (ii) is obvious": for the weak ∂̄ of L² forms it needs section 6 (fibre integrals of test functions).
* p. 256, "Clearly, ∂̄Mg = 0 in the distribution sense means (∂̄*_αφ,Mg)_α = 0": this passes from the pairing ∫f φ to the weighted product (,)_α, whose coefficients depend on z; it is `isWeakDbar_iff_ip` of M02.
* p. 263, Prop 5.4 is stated without proof; it is proved in section 5, including convergence of the integral for a.e. ζ. The printed formula is correct.

## 12. Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `UpDown/ChangeOfVariables.lean`

```lean
def fibreScale (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ := if ρ z < 0 then √(-ρ z) else 1

theorem fibreScale_of_neg {z : Fin n → ℂ} (hz : ρ z < 0) : fibreScale ρ z = √(-ρ z)

theorem fibreScale_pos (z : Fin n → ℂ) : 0 < fibreScale ρ z

theorem measurable_fibreScale (hρ : Measurable ρ) : Measurable (fibreScale ρ)

def upEquiv (hρ : Measurable ρ) : ((Fin n → ℂ) × ℂ) ≃ᵐ (Fin (n + 1) → ℂ) where
  toFun p := Fin.snoc p.1 ((fibreScale ρ p.1 : ℂ) * p.2)
  invFun x := (Fin.init x, x (Fin.last n) / (fibreScale ρ (Fin.init x) : ℂ))
  left_inv p := by
    have h : (fibreScale ρ p.1 : ℂ) ≠ 0 := by exact_mod_cast (fibreScale_pos p.1).ne'
    simp [Fin.init_snoc, h]
  right_inv x := by
    have h : (fibreScale ρ (Fin.init x) : ℂ) ≠ 0 := by
      exact_mod_cast (fibreScale_pos (Fin.init x)).ne'
    simp [mul_div_cancel₀, h, Fin.snoc_init_self]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : Measurable fun p : (Fin n → ℂ) × ℂ ↦ (fibreScale ρ p.1 : ℂ) * p.2 :=
        (Complex.measurable_ofReal.comp
          ((measurable_fibreScale hρ).comp measurable_fst)).mul measurable_snd
      simpa using h
    · have h : Measurable fun p : (Fin n → ℂ) × ℂ ↦ p.1 j :=
        (measurable_pi_apply j).comp measurable_fst
      simpa using h
  measurable_invFun := by
    have h : Measurable fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc
    exact h.prodMk ((measurable_pi_apply _).div
      (Complex.measurable_ofReal.comp ((measurable_fibreScale hρ).comp h)))

theorem upEquiv_apply (hρ : Measurable ρ) (p : (Fin n → ℂ) × ℂ) :
    upEquiv hρ p = Fin.snoc p.1 ((fibreScale ρ p.1 : ℂ) * p.2)

theorem upEquiv_of_neg (hρ : Measurable ρ) {z : Fin n → ℂ} (hz : ρ z < 0) (τ : ℂ) :
    upEquiv hρ (z, τ) = Fin.snoc z ((√(-ρ z) : ℂ) * τ)

theorem rhoUp_snoc_sqrt {z : Fin n → ℂ} (hz : ρ z < 0) (τ : ℂ) :
    rhoUp ρ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = ρ z * (1 - ‖τ‖ ^ 2)

theorem volume_preserving_snoc (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℂ) × ℂ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℂ))

def upMeasure (ρ : (Fin n → ℂ) → ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  ((volume.restrict (dom ρ)).withDensity fun z ↦ ENNReal.ofReal (-ρ z)).prod
    (volume.restrict (ball (0 : ℂ) 1))

theorem volume_fibre (hρ : Measurable ρ) {s : Set (Fin (n + 1) → ℂ)} (z : Fin n → ℂ)
    (hz : ρ z < 0) :
    volume {w : ℂ | (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ s ∩ dom (rhoUp ρ)} =
      ENNReal.ofReal (-ρ z) *
        volume ({τ : ℂ | upEquiv hρ (z, τ) ∈ s} ∩ ball 0 1)

theorem measurePreserving_upEquiv (hρ : Measurable ρ) :
    MeasurePreserving (upEquiv hρ) (upMeasure ρ) (volume.restrict (dom (rhoUp ρ)))

theorem integral_disk_aux {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (β - 1)) (Ioo 0 1) ∧
      ∫ y in Ioo (0 : ℝ) 1, y * (1 - y ^ 2) ^ (β - 1) = 1 / (2 * β)

theorem integral_disk {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun τ : ℂ ↦ (1 - ‖τ‖ ^ 2) ^ (β - 1)) (ball 0 1) ∧
      ∫ τ in ball (0 : ℂ) 1, (1 - ‖τ‖ ^ 2) ^ (β - 1) = Real.pi / β

def diskMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity fun τ ↦
    ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2))

theorem measurable_diskWeight (α : ℝ) :
    Measurable fun τ : ℂ ↦ (α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2)

theorem isProbabilityMeasure_diskMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (diskMeasure α)

theorem integral_diskMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (hα : 1 < α) (F : ℂ → E) : ∫ τ, F τ ∂diskMeasure α =
      ∫ τ in ball (0 : ℂ) 1, ((α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • F τ

def upProd (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  (volume.restrict (dom ρ)).prod (diskMeasure α)

theorem upMeasure_eq (hρ : Measurable ρ) : upMeasure ρ =
    ((volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))).withDensity
      fun p ↦ ENNReal.ofReal (-ρ p.1)

theorem upProd_eq (α : ℝ) : upProd ρ α =
    ((volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))).withDensity
      fun p ↦ ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2))

theorem ae_mem_upBase (hρ : Measurable ρ) :
    ∀ᵐ p ∂(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1)),
      ρ p.1 < 0 ∧ ‖p.2‖ < 1

theorem diskWeight_pos {α : ℝ} (hα : 1 < α) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    0 < (α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2)

theorem comp_upEquiv_ae {E : Type*} (hρ : Measurable ρ) (F : (Fin (n + 1) → ℂ) → E) :
    F ∘ upEquiv hρ =ᵐ[(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))]
      fun p ↦ F (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))

theorem aestronglyMeasurable_domUp {E : Type*} [NormedAddCommGroup E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) (F : (Fin (n + 1) → ℂ) → E) :
    AEStronglyMeasurable F (volume.restrict (dom (rhoUp ρ))) ↔
      AEStronglyMeasurable (fun p ↦ F (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))) (upProd ρ α)

theorem upDensity_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    (fun p ↦ (ENNReal.ofReal (-ρ p.1)).toReal • (F ∘ upEquiv hρ) p)
      =ᵐ[(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))]
    fun p ↦ (2 * Real.pi / (α - 1)) •
      (ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2))).toReal • H p

theorem integrableOn_domUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    IntegrableOn F (dom (rhoUp ρ)) ↔ Integrable H (upProd ρ α)

theorem integral_domUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    ∫ x in dom (rhoUp ρ), F x = (2 * Real.pi / (α - 1)) • ∫ p, H p ∂upProd ρ α
```

### `UpDown/Block.lean`

```lean
def lowSet (I : Finset (Fin n)) : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb

@[simp] theorem castSucc_mem_lowSet {I : Finset (Fin n)} {j : Fin n} :
    Fin.castSucc j ∈ lowSet I ↔ j ∈ I

@[simp] theorem last_notMem_lowSet (I : Finset (Fin n)) : Fin.last n ∉ lowSet I

@[simp] theorem card_lowSet (I : Finset (Fin n)) : #(lowSet I) = #I

theorem card_insert_last (I : Finset (Fin n)) : #(insert (Fin.last n) (lowSet I)) = #I + 1

theorem finset_up_cases (J : Finset (Fin (n + 1))) :
    ∃ I : Finset (Fin n), J = lowSet I ∨ J = insert (Fin.last n) (lowSet I)

theorem sum_finset_up {M : Type*} [AddCommMonoid M] (F : Finset (Fin (n + 1)) → M) :
    ∑ J, F J = ∑ I, F (lowSet I) + ∑ I, F (insert (Fin.last n) (lowSet I))

theorem lowSet_erase (I : Finset (Fin n)) (j : Fin n) :
    (lowSet I).erase (Fin.castSucc j) = lowSet (I.erase j)

theorem lowSet_insert (I : Finset (Fin n)) (j : Fin n) :
    insert (Fin.castSucc j) (lowSet I) = lowSet (insert j I)

theorem insert_last_erase (I : Finset (Fin n)) (j : Fin n) :
    (insert (Fin.last n) (lowSet I)).erase (Fin.castSucc j) =
      insert (Fin.last n) (lowSet (I.erase j))

theorem insert_last_insert (I : Finset (Fin n)) (j : Fin n) :
    insert (Fin.castSucc j) (insert (Fin.last n) (lowSet I)) =
      insert (Fin.last n) (lowSet (insert j I))

theorem sgn_castSucc_lowSet (j : Fin n) (I : Finset (Fin n)) :
    sgn (Fin.castSucc j) (lowSet I) = sgn j I

theorem sgn_castSucc_insert (j : Fin n) (I : Finset (Fin n)) :
    sgn (Fin.castSucc j) (insert (Fin.last n) (lowSet I)) = sgn j I

theorem sgn_last_lowSet (I : Finset (Fin n)) : sgn (Fin.last n) (lowSet I) = (-1) ^ #I

theorem sgn_last_insert (I : Finset (Fin n)) :
    sgn (Fin.last n) (insert (Fin.last n) (lowSet I)) = (-1) ^ #I

def lowPart (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ := g (lowSet I)

def topPart (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ :=
  g (insert (Fin.last n) (lowSet I))

theorem lowPart_wedge (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ) :
    lowPart (wedge a g) = wedge (Fin.init a) (lowPart g)

theorem topPart_wedge (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ)
    (I : Finset (Fin n)) : topPart (wedge a g) I =
      (-1) ^ #I * a (Fin.last n) * lowPart g I + wedge (Fin.init a) (topPart g) I

theorem lowPart_lift (f : Form n) (x : Fin (n + 1) → ℂ) :
    lowPart (lift f · x) = (f · (Fin.init x))

theorem topPart_lift (f : Form n) (x : Fin (n + 1) → ℂ) : topPart (lift f · x) = 0

def blockUp (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k ↦ Fin.lastCases (motive := fun _ ↦ ℂ)
    (Fin.lastCases (motive := fun _ ↦ ℂ) 1 (fun _ ↦ 0) k)
    (fun j' ↦ Fin.lastCases (motive := fun _ ↦ ℂ) 0 (fun k' ↦ G j' k') k) j

@[simp] theorem blockUp_castSucc (j k : Fin n) :
    blockUp G (Fin.castSucc j) (Fin.castSucc k) = G j k

@[simp] theorem blockUp_castSucc_last (j : Fin n) :
    blockUp G (Fin.castSucc j) (Fin.last n) = 0

@[simp] theorem blockUp_last_castSucc (k : Fin n) :
    blockUp G (Fin.last n) (Fin.castSucc k) = 0

@[simp] theorem blockUp_last : blockUp G (Fin.last n) (Fin.last n) = 1

theorem det_corner {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (h : ∀ j : Fin k, A (Fin.last k) (Fin.castSucc j) = 0) :
    A.det = A (Fin.last k) (Fin.last k) *
      (A.submatrix (Fin.castSucc (n := k)) (Fin.castSucc (n := k))).det

theorem blockUp_det : (blockUp G).det = G.det

theorem blockUp_inv (hG : IsUnit G.det) : (blockUp G)⁻¹ = blockUp G⁻¹

theorem blockUp_posDef (hG : G.PosDef) : (blockUp G).PosDef

theorem orderEmbOfFin_lowSet (I : Finset (Fin n)) {k : ℕ} (h : #I = k) (i : Fin k) :
    (lowSet I).orderEmbOfFin ((card_lowSet I).trans h) i =
      Fin.castSucc (I.orderEmbOfFin h i)

theorem orderEmbOfFin_insert_last (I : Finset (Fin n)) {k : ℕ} (h : #I = k) (i : Fin (k + 1)) :
    (insert (Fin.last n) (lowSet I)).orderEmbOfFin
        ((card_insert_last I).trans (congrArg (· + 1) h)) i =
      Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) (Fin.last n)
        (fun i ↦ Fin.castSucc (I.orderEmbOfFin h i)) i

theorem gramMatrix_low_low (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (lowSet I) (lowSet J) = gramMatrix G I J

theorem gramMatrix_top_top (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (insert (Fin.last n) (lowSet I)) (insert (Fin.last n) (lowSet J)) =
      gramMatrix G I J

theorem gramMatrix_low_top (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (lowSet I) (insert (Fin.last n) (lowSet J)) = 0

theorem gramMatrix_top_low (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (insert (Fin.last n) (lowSet I)) (lowSet J) = 0

theorem formInner_blockUp (v w : Finset (Fin (n + 1)) → ℂ) :
    formInner (blockUp G) v w =
      formInner G (lowPart v) (lowPart w) + formInner G (topPart v) (topPart w)
```

### `UpDown/Domain.lean`

```lean
def initL (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.castSucc j)

@[simp] theorem initL_apply (x : Fin (n + 1) → ℂ) : initL n x = Fin.init x

@[simp] theorem init_single_castSucc (j : Fin n) (c : ℂ) :
    (Fin.init (Pi.single (Fin.castSucc j) c : Fin (n + 1) → ℂ) : Fin n → ℂ) = Pi.single j c

@[simp] theorem init_single_last (c : ℂ) :
    (Fin.init (Pi.single (Fin.last n) c : Fin (n + 1) → ℂ) : Fin n → ℂ) = 0

theorem fderiv_comp_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℂ) → E) (x v : Fin (n + 1) → ℂ) :
    fderiv ℝ (fun y : Fin (n + 1) → ℂ ↦ g (Fin.init y)) x v =
      fderiv ℝ g (Fin.init x) (Fin.init v)

theorem dz_comp_init (g : (Fin n → ℂ) → ℂ) (j : Fin n) (x : Fin (n + 1) → ℂ) :
    dz (Fin.castSucc j) (fun y ↦ g (Fin.init y)) x = dz j g (Fin.init x)

theorem dz_last_comp_init (g : (Fin n → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) :
    dz (Fin.last n) (fun y ↦ g (Fin.init y)) x = 0

theorem dzbar_comp_init (g : (Fin n → ℂ) → ℂ) (j : Fin n) (x : Fin (n + 1) → ℂ) :
    dzbar (Fin.castSucc j) (fun y ↦ g (Fin.init y)) x = dzbar j g (Fin.init x)

theorem dzbar_last_comp_init (g : (Fin n → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) :
    dzbar (Fin.last n) (fun y ↦ g (Fin.init y)) x = 0

theorem dz_coord_last (j : Fin (n + 1)) (x : Fin (n + 1) → ℂ) :
    dz j (fun y ↦ y (Fin.last n)) x = if j = Fin.last n then 1 else 0

theorem contDiff_rhoUp (hρ : IsDefining ρ) : ContDiff ℝ ∞ (rhoUp ρ)

theorem fderiv_rhoUp (hρ : IsDefining ρ) (x v : Fin (n + 1) → ℂ) :
    fderiv ℝ (rhoUp ρ) x v = fderiv ℝ ρ (Fin.init x) (Fin.init v) +
      2 * ((x (Fin.last n)).re * (v (Fin.last n)).re +
        (x (Fin.last n)).im * (v (Fin.last n)).im)

theorem dzbar_ofReal {m : ℕ} {r : (Fin m → ℂ) → ℝ} (hr : Differentiable ℝ r) (j : Fin m)
    (x : Fin m → ℂ) : dzbar j (fun w ↦ (r w : ℂ)) x =
      ((fderiv ℝ r x (Pi.single j 1) : ℂ) + Complex.I * (fderiv ℝ r x (Pi.single j Complex.I) : ℂ))
        / 2

theorem dbarRho_rhoUp_castSucc (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) (j : Fin n) :
    dbarRho (rhoUp ρ) x (Fin.castSucc j) = dbarRho ρ (Fin.init x) j

theorem dbarRho_rhoUp_last (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    dbarRho (rhoUp ρ) x (Fin.last n) = x (Fin.last n)

theorem init_dbarRho_rhoUp (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    (Fin.init (dbarRho (rhoUp ρ) x) : Fin n → ℂ) = dbarRho ρ (Fin.init x)

theorem betaMatrix_rhoUp (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    betaMatrix (rhoUp ρ) x = blockUp (betaMatrix ρ (Fin.init x))

theorem init_mem_closure_dom {x : Fin (n + 1) → ℂ} (hx : x ∈ closure (dom (rhoUp ρ))) :
    Fin.init x ∈ closure (dom ρ)

theorem init_dom_of_mem {x : Fin (n + 1) → ℂ} (hx : x ∈ dom (rhoUp ρ)) :
    Fin.init x ∈ dom ρ

theorem betaMatrix_rhoUp_inv (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) :
    (betaMatrix (rhoUp ρ) x)⁻¹ = blockUp (betaMatrix ρ (Fin.init x))⁻¹

theorem bigB_rhoUp (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) : bigB (rhoUp ρ) x = bigB ρ (Fin.init x)

theorem omegaMatrix_rhoUp_det (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : rhoUp ρ x < 0) : -(rhoUp ρ x : ℂ) * (omegaMatrix (rhoUp ρ) x).det =
      -(ρ (Fin.init x) : ℂ) * (omegaMatrix ρ (Fin.init x)).det

def topForm (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ := (-1) ^ #I * topPart g I

theorem formInner_omega_rhoUp (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : rhoUp ρ x < 0) {F : Finset (Fin (n + 1)) → ℂ} (hF : topPart F = 0)
    (g : Finset (Fin (n + 1)) → ℂ) :
    formInner (omegaMatrix (rhoUp ρ) x)⁻¹ F g =
      formInner (omegaMatrix ρ (Fin.init x))⁻¹ (lowPart F)
        (lowPart g - (conj (x (Fin.last n)) / (-ρ (Fin.init x) : ℂ)) •
          wedge (dbarRho ρ (Fin.init x)) (topForm g))
```

### `UpDown/Isometry.lean`

```lean
def fibreForm (ρ : (Fin n → ℂ) → ℝ) (g : Form (n + 1)) (z : Fin n → ℂ) (τ : ℂ) :
    Finset (Fin n) → ℂ := fun J ↦
  g (J.map Fin.castSuccEmb) (Fin.snoc z (√(-ρ z) * τ)) -
    conj τ / √(-ρ z) * wedge (dbarRho ρ z) (fun I ↦ (-1) ^ #I *
      g (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z (√(-ρ z) * τ))) J

theorem fibreForm_lift (z : Fin n → ℂ) (τ : ℂ) : fibreForm ρ (lift g) z τ = (g · z)

theorem opM_eq_integral (hα : 1 < α) (g : Form (n + 1)) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    opM ρ α g J z = ∫ τ, fibreForm ρ g z τ J ∂diskMeasure α

theorem formInner_lift_eq (hρ : IsDefining ρ) (f : Form n) (g : Form (n + 1))
    {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    formInner (omegaMatrix (rhoUp ρ) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))⁻¹
        (lift f · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) =
      formInner (omegaMatrix ρ z)⁻¹ (f · z) (fibreForm ρ g z τ)

theorem weight_rhoUp (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ}
    (hτ : ‖τ‖ < 1) {x : Fin (n + 1) → ℂ} (hx : x = Fin.snoc z ((√(-ρ z) : ℂ) * τ)) (X : ℂ) :
    (-ρ z) • (((-rhoUp ρ x) ^ (α - 1) : ℝ) * X * (2 ^ (n + 1) * (omegaMatrix (rhoUp ρ) x).det)) =
      (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) •
        (((-ρ z) ^ α : ℝ) * X * (2 ^ n * (omegaMatrix ρ z).det))

theorem density_rhoUp_lift (hρ : IsDefining ρ) (f : Form n) (g : Form (n + 1))
    {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    (-ρ z) • density (rhoUp ρ) (α - 1) (lift f) g (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) •
        density ρ α f (fun J _ ↦ fibreForm ρ g z τ J) z

theorem ip_rhoUp_lift (hρ : IsDefining ρ) (hα : 1 < α) (f : Form n) (g : Form (n + 1)) :
    ip (rhoUp ρ) (α - 1) (lift f) g =
      (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
        ∫ p, density ρ α f (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1 ∂upProd ρ α

theorem ip_lift_lift (hρ : IsDefining ρ) (hα : 1 < α) (f g : Form n) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g
```

### `UpDown/AdjointM.lean`

```lean
theorem formInner_integral_right {G : Matrix (Fin n) (Fin n) ℂ} {ν : Measure ℂ}
    {m : ℂ → Finset (Fin n) → ℂ} (hm : ∀ J, Integrable (fun τ ↦ m τ J) ν)
    (v : Finset (Fin n) → ℂ) : Integrable (fun τ ↦ formInner G v (m τ)) ν ∧
      ∫ τ, formInner G v (m τ) ∂ν = formInner G v (fun J ↦ ∫ τ, m τ J ∂ν)

theorem exists_formInner_eq_apply {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (J : Finset (Fin n)) : ∃ e, ∀ v, formInner G v e = v J

theorem two_re_formInner_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (v w : Finset (Fin n) → ℂ) :
    2 * (formInner G v w).re ≤ (formInner G v v).re + (formInner G w w).re

theorem exists_norm_apply_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (J : Finset (Fin n)) : ∃ C, ∀ v, ‖v J‖ ≤ (formInner G v v).re + C

theorem formInner_mean_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {ν : Measure ℂ}
    [IsProbabilityMeasure ν] {m : ℂ → Finset (Fin n) → ℂ}
    (hm : ∀ J, AEStronglyMeasurable (fun τ ↦ m τ J) ν)
    (hi : Integrable (fun τ ↦ formInner G (m τ) (m τ)) ν) :
    (∀ J, Integrable (fun τ ↦ m τ J) ν) ∧
      (formInner G (fun J ↦ ∫ τ, m τ J ∂ν) (fun J ↦ ∫ τ, m τ J ∂ν)).re ≤
        ∫ τ, (formInner G (m τ) (m τ)).re ∂ν

theorem posDef_omegaMatrix_inv (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    ((omegaMatrix ρ z)⁻¹).PosDef

theorem formInner_fibreForm_le (hρ : IsDefining ρ) (g : Form (n + 1)) {z : Fin n → ℂ}
    (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    (formInner (omegaMatrix ρ z)⁻¹ (fibreForm ρ g z τ) (fibreForm ρ g z τ)).re ≤
      (formInner (omegaMatrix (rhoUp ρ) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))⁻¹
        (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))).re

theorem aestronglyMeasurable_fibreForm (hρ : IsDefining ρ) (hα : 1 < α)
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom (rhoUp ρ))))
    (J : Finset (Fin n)) :
    AEStronglyMeasurable (fun p ↦ fibreForm ρ g p.1 p.2 J) (upProd ρ α)

theorem aestronglyMeasurable_density_prod (hρ : IsDefining ρ) {ν : Measure ℂ}
    {v w : (Fin n → ℂ) × ℂ → Finset (Fin n) → ℂ}
    (hv : ∀ J, AEStronglyMeasurable (fun p ↦ v p J) ((volume.restrict (dom ρ)).prod ν))
    (hw : ∀ J, AEStronglyMeasurable (fun p ↦ w p J) ((volume.restrict (dom ρ)).prod ν)) :
    AEStronglyMeasurable (fun p ↦ density ρ α (fun J _ ↦ v p J) (fun J _ ↦ w p J) p.1)
      ((volume.restrict (dom ρ)).prod ν)

theorem exists_weight_eq (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℂ,
      (((-ρ z) ^ α : ℝ) : ℂ) * X * (2 ^ n * (omegaMatrix ρ z).det) = (c : ℂ) * X

theorem norm_formInner_self (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0)
    (v : Finset (Fin n) → ℂ) :
    ‖formInner (omegaMatrix ρ z)⁻¹ v v‖ = (formInner (omegaMatrix ρ z)⁻¹ v v).re

theorem ae_mem_upProd (hρ : IsDefining ρ) (α : ℝ) :
    ∀ᵐ p ∂upProd ρ α, ρ p.1 < 0 ∧ ‖p.2‖ < 1

theorem integrable_density_fibreForm (hρ : IsDefining ρ) (hα : 1 < α)
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    Integrable (fun p ↦ density ρ α (fun J _ ↦ fibreForm ρ g p.1 p.2 J)
      (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1) (upProd ρ α)

theorem opM_ae (hρ : IsDefining ρ) (hα : 1 < α) (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (∀ J, Integrable (fun τ ↦ fibreForm ρ g z τ J)
      (diskMeasure α)) ∧ ‖density ρ α (opM ρ α g) (opM ρ α g) z‖ ≤
        ∫ τ, ‖density ρ α (fun J _ ↦ fibreForm ρ g z τ J)
          (fun J _ ↦ fibreForm ρ g z τ J) z‖ ∂diskMeasure α

theorem memL2_opM (hρ : IsDefining ρ) (hα : 1 < α) (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    MemL2 ρ α (opM ρ α g)

theorem ip_lift_eq_ip_opM (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f)
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g)
```

### `UpDown/FibreIntegral.lean`

```lean
def push (φ : (Fin (n + 1) → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ := ∫ w : ℂ, φ (Fin.snoc z w)

def snocL (n : ℕ) : ((Fin n → ℂ) × ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.lastCases (motive := fun _ ↦ ((Fin n → ℂ) × ℂ) →L[ℝ] ℂ)
    (ContinuousLinearMap.snd ℝ _ _)
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) i

theorem snocL_apply (p : (Fin n → ℂ) × ℂ) : snocL n p = Fin.snoc p.1 p.2

theorem exists_snoc_notMem (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ (z : Fin n → ℂ) (w : ℂ), w ∉ Metric.closedBall (0 : ℂ) R →
      (Fin.snoc z w : Fin (n + 1) → ℂ) ∉ tsupport φ

theorem contDiff_comp_snoc (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun p : (Fin n → ℂ) × ℂ ↦ φ (Fin.snoc p.1 p.2)

theorem integrable_fderiv_snoc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : Fin n → ℂ) (v : Fin (n + 1) → ℂ) :
    Integrable fun w : ℂ ↦ fderiv ℝ φ (Fin.snoc z w) v

theorem contDiff_push (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (push φ)

theorem fderiv_push (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z v : Fin n → ℂ) :
    fderiv ℝ (push φ) z v = ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Fin.snoc v 0)

theorem single_castSucc_eq_snoc (j : Fin n) (c : ℂ) :
    (Pi.single (Fin.castSucc j) c : Fin (n + 1) → ℂ) =
      Fin.snoc (Pi.single j c : Fin n → ℂ) 0

theorem push_dzbar (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin (n + 1))
    (z : Fin n → ℂ) : push (dzbar j φ) z =
      ((∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single j 1)) +
        Complex.I * ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single j Complex.I)) / 2

theorem push_dzbar_castSucc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin n) :
    push (dzbar (Fin.castSucc j) φ) = dzbar j (push φ)

theorem push_dzbar_last (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    push (dzbar (Fin.last n) φ) = 0

theorem isTest_push (hφ : IsTest (dom (rhoUp ρ)) φ) : IsTest (dom ρ) (push φ)

theorem exists_push_eq (hρ : IsDefining ρ) {ψ : (Fin n → ℂ) → ℂ} (hψ : IsTest (dom ρ) ψ) :
    ∃ φ, IsTest (dom (rhoUp ρ)) φ ∧ push φ = ψ

theorem integral_snoc (F : (Fin (n + 1) → ℂ) → ℂ) :
    ∫ x, F x = ∫ p : (Fin n → ℂ) × ℂ, F (Fin.snoc p.1 p.2)

theorem setIntegral_rhoUp_mul (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : LocallyIntegrableOn a (dom ρ)) (hφ : IsTest (dom (rhoUp ρ)) φ) :
    ∫ x in dom (rhoUp ρ), a (Fin.init x) * φ x = ∫ z in dom ρ, a z * push φ z
```

### `UpDown/Theorem43.lean`

```lean
theorem lift_lowSet (f : Form n) (I : Finset (Fin n)) :
    lift f (lowSet I) = fun x ↦ f I (Fin.init x)

theorem lift_insert_last (f : Form n) (I : Finset (Fin n)) :
    lift f (insert (Fin.last n) (lowSet I)) = 0

theorem lift_zero : lift (0 : Form n) = 0

theorem lift_sub (f g : Form n) : lift (f - g) = lift f - lift g

theorem gradVec_rhoUp_castSucc (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) (j : Fin n) :
    gradVec (rhoUp ρ) x (Fin.castSucc j) = gradVec ρ (Fin.init x) j

theorem sum_compl_eq {m : ℕ} (K : Finset (Fin m)) (F : Fin m → ℂ) :
    ∑ j ∈ Kᶜ, F j = ∑ j, if j ∈ K then 0 else F j

theorem dbarStar_apply {m : ℕ} (r : (Fin m → ℂ) → ℝ) (a : ℝ) (h : Form m) (J : Finset (Fin m))
    (z : Fin m → ℂ) : dbarStar r a h J z =
      ∑ j ∈ Jᶜ, sgn j J * (-∑ k, ((betaMatrix r z)⁻¹ j k -
        gradVec r z j * conj (gradVec r z k) / bigB r z) * dz k (h (insert j J)) z +
      (a + m - (#J + 1)) / bigB r z * gradVec r z j * h (insert j J) z)

theorem lift_dbarStar (hρ : IsDefining ρ) (f : Form n) (J : Finset (Fin (n + 1)))
    {x : Fin (n + 1) → ℂ} (hx : x ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J x = dbarStar (rhoUp ρ) (α - 1) (lift f) J x

theorem isClosedL2_lift_iff (hρ : IsDefining ρ) (hα : 1 < α) :
    IsClosedL2 (rhoUp ρ) (α - 1) (lift f) ↔ IsClosedL2 ρ α f

theorem smoothUpTo_lift (hf : ∀ J, ContDiff ℝ ∞ (f J)) : SmoothUpTo (rhoUp ρ) (lift f)

theorem isClosedL2_opM (hρ : IsDefining ρ) (hα : 1 < α) {g : Form (n + 1)}
    (hg : IsClosedL2 (rhoUp ρ) (α - 1) g) : IsClosedL2 ρ α (opM ρ α g)

theorem lift_empty_eq_zero_iff : lift f ∅ = 0 ↔ f ∅ = 0
```
