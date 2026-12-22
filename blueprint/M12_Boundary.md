# M12 Boundary: the boundary part of Section 4 (pp. 250–251, 254–258)

* Files: `CanonicalHomotopy/Boundary/` = `Defs`, `Level`, `Existence`, `Limit`, `Space`, `Hilbert`, `Fibre`, `Weak`, `Theorem43`, `Invariant`, `DiscMean`, `Smooth`;
  umbrella `CanonicalHomotopy/Boundary.lean`.
* Depends on: M01, M02 (`Adjoint`), M03 (`HilbertComplex.Canonical`, only in `Theorem43`), M09 (`UpDown`). No kernels, no regularity theory.
* Provides: `tendsto_ip_ipB`, `homotopyB`, `exists_isProjB`, `exists_isSzegoB`, `exists_isCanonicalB`; for α = 1 `prop41_i_mem_one`, `prop41_i_one`, `prop41_ii_one`,
  `prop41_iii_one`, `prop41_iv_one`, `theorem43_proj_one`, `theorem43_canonical_one`; `prop42`, `prop42_smooth`.
* Status: all statements compile. **Proved: all of `Level`; in `DiscMean` everything except the interior derivative, the continuity and the final induction.** The rest is `sorry`.

Notation: t = -ρ, a = ∂̄ρ = `dbarRho ρ z`, β = `betaMatrix ρ z`, D̃ = {ρ̃ < 0}, ρ̃ = `rhoUp ρ` = ρ+|w|², ã = ∂̄ρ̃ = (a, w), dm = Lebesgue measure, σ₀ = `bdryMeasure`,
ε_I = (-1)^{#I}, |τ| = 1, dτ = `circleMeasure` (total mass 1), ⟨,⟩_β = `formInner β⁻¹`. For a form h on D̃, `low` and `top` are `lowPart`, `topPart` (the coefficients at `lowSet I`
and at `insert last (lowSet I)`).

## 0. Overview; differences from the paper

1. **Forms on ∂D.** A complex tangential form is a class of forms modulo ∂̄ρ. It is represented by `f : Form n`; only `tang ρ f x` = ∂̄ρ∧f at x ∈ ∂D matters. Everything
   (`MemL2B`, `ipB`, `IsWeakDbarB`) is defined through `tang`, so no quotient is needed; equality is `TangEq`.
2. **(f,g)_b** has the factor of NOTEBOOK N-10: (f,g)_b = (n-1)!/(2ⁿπⁿ) ∫⟨∂̄ρ∧f,∂̄ρ∧g⟩_β dσ, *without* the 1/B of p. 250. Section 4 proves (f,g)_α → (f,g)_b, and
   Prop. 4.1 (i) for α = 1 holds with this constant and not with the printed one.
3. **Prop. 4.1 for α = 1 needs no analogue of Prop. 3.6 on ∂D̃** (against N-42): the mean M over the circles commutes with ∂̄ and is adjoint to the lift, and (iii), (iv),
   (v) and Theorem 4.3 follow by algebra.
4. **Prop. 4.2 is proved for all D and n, without collar coordinates** (this closes N-45). "Smooth on ∂D̃" is taken in the sense `IsSmoothB`: the coefficients of ∂̄ρ̃∧f
   on ∂D̃ are restrictions of functions in C^∞(closure of D̃). With this notion the proposition is one equivalence, `prop42_smooth`.
5. `homotopyB` needs n ≥ 2 (N-15), and uses only the second half of `SolvableB`.

**Independence.** Only `Limit` uses `Existence`. The files `Space`, `Hilbert`, `Fibre`, `Weak`, `Theorem43`, `Invariant`, `Smooth` use of σ₀ only: it is finite and carried by ∂D
(`isFiniteMeasure_bdryMeasure`, `ae_mem_frontier`, true for the junk value 0 too), and for D̃ the explicit formula `bdryMeasure_rhoUp`. So Theorem 4.3 for α = 1 does not wait for
the Riesz argument of section 3.

**Numerical checks** (n = 1, ρ = |z|²-1+0.3 Re z+0.2|z|⁴, so D̃ ⊂ ℂ², double precision). Two sides equal to about 14 digits: Prop. 4.1 (i); the weak equation ∂̄_b(U|_b) = (∂̄U)|_b on
∂D̃ for K = {0,1}; (ii) for a lifted form; `ipB_lift_eq_ip_opMB`; the divergence formula of section 3 with σ₀ = dS/|∇ρ|. The derivative formula of section 11 for m = 0, ±2 agrees
with central differences to 9 digits. The limit α → 0, extrapolated from α ∈ [0.22, 1]: 0.789+0.910i, against `ipB` = 0.791+0.913i and 0.851+0.982i for the printed formula.
Signs for n ≥ 2 are checked only by the proofs below.

## 1. `Defs.lean`

**The measure.** `IsLevelMeasure ρ σ`: σ finite, carried by ∂D, and (1/ε)∫_{-ε<ρ<0} φ dm → ∫φ dσ for every continuous φ. That is dm = dσ dt at ∂D. By the coarea formula
∫_{0<t<ε} φ dm = ∫_0^ε ∫_{t=s} φ dS/|∇ρ| ds, so σ₀ = dS/|∇ρ|, with dS the Euclidean surface measure. The quotient dS/|dρ| does not depend on the metric up to the density of the
volume, and βⁿ/n! = 2ⁿ det β dm; hence the paper's dσ (surface measure of β, divided by |dρ|_β) is 2ⁿ det β σ₀. This is why `densityB` contains 2ⁿ det β.
`bdryMeasure ρ` is the level measure if it exists, and 0 otherwise. Why not Hausdorff measure: Mathlib has no surface measure of level sets, no coarea formula for them and no
divergence theorem on domains; `Fin n → ℂ` has the sup norm, so μH would need a transfer to `EuclideanSpace`; the definition by the limit gives the three facts we use directly.

For ∂D̃ consistency with dS can be seen by hand: (z,θ) ↦ (z,√t e^{iθ}) has Jacobian √(t+|∇ρ|²/4) = |∇ρ̃|/2, so dS/|∇ρ̃| = ½ dz dθ, which is `bdryMeasure_rhoUp`.

**`IsWeakDbarB ρ u f`**: ∫(∂̄ρ∧f)_K φ dσ₀ = ∫(∂̄φ∧∂̄ρ∧u)_K dσ₀ for φ ∈ C^∞(ℂⁿ) and all K. For smooth forms: ∫_{∂D}∂̄ρ∧∂̄V dσ₀ = 0 (section 4) with V = φu gives
∫∂̄ρ∧∂̄φ∧u + ∫φ ∂̄ρ∧∂̄u = 0. The constant weight 2ⁿ det β does not enter: the pairing is with (n,n-q-1)-forms, not with ⟨,⟩_β.

**`IsCanonicalB ρ f u`**: u ⊥ 𝒦_b, ∂̄_b u = f-s, s ∈ Ker ∂̄_b*. On p. 251 K_b f is the minimal solution of ∂̄_b u = f for f in the range of ∂̄_b, and 0 on the orthogonal complement of
the range, which is Ker ∂̄_b*. **`IsSzegoB`**: projection on Ker ∂̄_b*. **`SolvableB`**: the theorem quoted from [13].

`circleMeasure`, `opMB`, `rotPull`, `IsRotInvariant` are explained where they are used.

## 2. `Level.lean` (proved)

`isProbabilityMeasure_circleMeasure`, `ae_norm_circleMeasure`, `integral_circleMeasure` (for a.e. strongly measurable F), `measurePreserving_mul_circleMeasure` (periodicity),
`continuous_integral_circleMeasure`, `integral_eq_integral_Ioi_circleMeasure`: ∫F dm = π∫_0^∞∫F(√s τ)dτ ds, from `Complex.integral_comp_polarCoord_symm` and s = r².
`IsLevelMeasure.unique` (`ext_of_forall_integral_eq_of_IsFiniteMeasure`), `.bdryMeasure_eq`, `isFiniteMeasure_bdryMeasure` (instance), `ae_mem_frontier`.

`fibProd ρ` = dm|_D ⊗ dτ. `isLevelMeasure_rhoUp`: σ₀(∂D̃) is the image of π·`fibProd ρ` under `upEquiv`, (z,τ) ↦ (z,√t τ). *Proof.* By Fubini and polar coordinates
(`setIntegral_shell_rhoUp`) the integral over the shell is π∫_D∫_{max(0,t-ε)}^t A(z,s) ds dm, A(z,s) = ∫φ(z,√s τ)dτ. A is continuous, so ε⁻¹∫_{t-ε}^t A(z,s)ds → A(z,t)
(`tendsto_mean_Ioo`); it is bounded by max|φ| on closure D̃; dominated convergence.

**To be used by the other files**: `integral_bdryMeasure_rhoUp`, `integrable_…`, `aestronglyMeasurable_…`, `ae_bdryMeasure_rhoUp`: integrals, integrability, measurability and
a.e. statements on ∂D̃ are those of (z,τ) ↦ F(z,√t τ) for `fibProd ρ` (integrals with the factor π). Also `ae_mem_fibProd`, `snoc_mem_frontier_dom`.

## 3. `Existence.lean`

**`integral_comp_rho_mul`.** h' = k continuous, h = 0 on (-∞,δ]: ∫_D k(t)Σψ_j a_j = ∫_D h(t)Σ∂̄_jψ_j. *Proof.* Copy the proof of `integral_deriv_mul_norm_dbarRho` (Adjoint/Boundary) with
conj(a_j) replaced by ψ_j: h(t) is a C¹ test function (`isTest_comp_rho`), k = 0 on (-∞,δ] because k is the derivative of h, first on (-∞,δ), then by continuity;
∂̄_j(h(t)ψ_j) = h(t)∂̄_jψ_j - k(t)a_jψ_j (`dzbar_mul`, `dzbar_ofReal_comp`); the integral of the left side is 0 (`integral_dzbar_eq_zero`). Sum over j.

**`integral_shell_mul`.** *Proof.* For 0 < η < ε/4 put κ_η(s) = max 0 (min 1 (min (s/η-1) ((ε-s)/η))), k_η = ε⁻¹κ_η, h_η(t) = ∫_0^t k_η. κ_η is continuous, 0 ≤ κ_η ≤ 1, κ_η = 0 for
s ≤ η and for s ≥ ε, and κ_η → 1_{(0,ε)} at every point as η → 0. So 0 ≤ h_η(t) ≤ 1 for t ≥ 0 and h_η(t) → min(t/ε,1) (dominated convergence on [0,t]). Apply the previous formula with
δ = η, and let η → 0: on D, of finite measure (`volume_dom_lt_top`), the integrands are bounded, since ψ_j, a_j, ∂̄_jψ_j are bounded on the compact set closure D. The shell is
contained in D, and there k_η → ε⁻¹ (points with t = ε are not in the shell, and κ_η(ε) = 0). Use a sequence η_k = ε/(k+5) or `𝓝[>] 0`.

**`tendsto_shell_mul`.** min(t/ε,1) → 1 on D and is bounded by 1: `tendsto_integral_filter_of_dominated_convergence`.

**`exists_eq_sum_mul_dbarRho`.** By `exists_le_normSq_dbarRho` there is c > 0 with |a|²+t ≥ c on closure D, |a|² = Σ‖a_j‖². Let g(s) = `Real.smoothTransition` (4s/c-1)/s. It is C^∞ on
ℝ: near s ≤ c/8 it is 0, elsewhere a quotient. g(s) = 1/s for s ≥ c/2. Put ψ_j = φ·conj(a_j)·g(|a|²), δ = c/2. If 0 < t < δ then |a|² ≥ c/2 and Σψ_ja_j = φ.

**`exists_volume_shell_le`.** Take ψ_j = conj a_j in `integral_shell_mul`: ε⁻¹∫_{shell}|a|² ≤ ∫_D|Σ∂̄_jψ_j| =: C₁. For ε ≤ c/2, |a|² ≥ c/2 on the shell, so its volume is ≤ (2C₁/c)ε. For
ε > c/2 it is ≤ vol(D) ≤ (2vol(D)/c)ε. (No use of `exists_volume_strip_le`.)

**`exists_tendsto_shell`.** Let Λ_ε(φ) = ε⁻¹∫_{shell}φ. If φ is smooth, Λ_ε(φ) converges by the last two steps (for ε < δ, φ = Σψ_ja_j on the shell; take real parts). For φ continuous
and η > 0 choose a smooth g with |φ-g| ≤ η (`Continuous.exists_contDiff_approx`, constant η); then |Λ_ε(φ)-Λ_ε(g)| ≤ Cη for all ε > 0. So the image of 𝓝[>] 0 under ε ↦ Λ_ε(φ) is a
Cauchy filter (`Metric.cauchy_iff`), and ℝ is complete.

**`exists_isLevelMeasure`.** Let Λφ be the limit (`choose`). It is linear and positive on `C_c(Fin n → ℂ, ℝ)`: `tendsto_nhds_unique`, integrability of continuous functions on the shell
(bounded set). Bundle it as `C_c(X,ℝ) →ₚ[ℝ] ℝ` (`PositiveLinearMap.mk₀`) and set σ = `RealRMK.rieszMeasure Λ`; `RealRMK.integral_rieszMeasure`: ∫φ dσ = Λφ for φ ∈ C_c.
 (a) *σ(L) = 0 for compact L ⊂ U := (∂D)ᶜ.* `exists_continuous_one_zero_of_isCompact` gives φ ∈ C_c, 0 ≤ φ ≤ 1, φ = 1 on L, φ = 0 on a closed neighbourhood of ∂D: apply it to L and the
 closed set {x : infDist x ∂D ≤ d/2}, d = dist(L,∂D) > 0 (`IsCompact.exists_infDist_eq_dist`; ∂D ≠ ∅ or else trivial). The set closure D ∩ {infDist ≥ d/2} is a compact subset of D, so t ≥ δ' > 0
 there, hence φ = 0 on the shells with ε < δ' and Λφ = 0. By `RealRMK.rieszMeasure_le_of_eq_one`, σ(L) ≤ ofReal(Λφ) = 0.
 (b) *σ(U) = 0*: U open is a countable union of compact sets (`IsOpen.exists_iUnion_isClosed` ∩ closed balls, or `isSigmaCompact`), `measure_iUnion_null`. This is `ae_mem`.
 (c) *Finite*: σ(univ) = σ(∂D), and ∂D is compact; apply `rieszMeasure_le_of_eq_one` to φ ∈ C_c with φ = 1 on ∂D.
 (d) *All continuous φ*: choose χ ∈ C_c with χ = 1 on closure D. Then χφ ∈ C_c, the shell integrals of φ and χφ agree, and ∫χφ dσ = ∫φ dσ by (b).

**`integral_bdryMeasure_mul_dbarRho`.** Σψ_ja_j is continuous; apply the level property to its real and imaginary parts, and compare with `tendsto_shell_mul` (`tendsto_nhds_unique`).
Use `integral_re_add_im` or `Complex.reCLM.integral_comp_comm`.

## 4. `Limit.lean`

**`integral_rpow_mul`.** α∫_D t^{α-1}Σψ_ja_j = ∫_D t^αΣ∂̄_jψ_j, α > 0. *Proof.* `integral_comp_rho_mul` with k_η(s) = αs^{α-1}·max 0 (min 1 (s/η-1)) for s > 0 and 0 for s ≤ 0 (continuous), and
h_η(t) = ∫_0^t k_η. 0 ≤ h_η(t) ≤ t^α and h_η(t) → t^α. η → 0: the left integrands are bounded by C·t^{α-1}, integrable by `integrableOn_rpow`; the right ones by a constant.

**`exists_mul_integral_rpow_le`.** With c as in section 3 and ψ_j = conj a_j, α∫_D t^{α-1}|a|² ≤ T^α∫|Σ∂̄_jψ_j| ≤ C₁max(1,T), T from `exists_neg_rho_le`. Where |a|² ≥ c/2 this bounds
t^{α-1}; elsewhere t ≥ c/2 and αt^{α-1} ≤ t^{α-1} ≤ max(1,2/c) (as -1 < α-1 ≤ 0).

**`tendsto_mul_integral_rpow`.** (i) H = Σψ_ja_j (complex): by `integral_rpow_mul` and dominated convergence (t^α → 1, t^α ≤ max(1,T)) the limit is ∫_DΣ∂̄_jψ_j =
∫H dσ₀ (`integral_bdryMeasure_mul_dbarRho`). (ii) H smooth: H = Σψ_ja_j where t < δ; the difference G is bounded and vanishes for t < δ, and α∫_{t≥δ}t^{α-1}|G| ≤ αC·max(1,δ^{-1})vol D → 0; on
∂D also H = Σψ_ja_j, by continuity (points of ∂D are limits of points of D with t → 0). (iii) H continuous: approximate uniformly within η by a smooth function; the errors are ≤ Cη on
the left (previous lemma, α ≤ 1) and ≤ ησ₀(∂D) on the right.

**`exists_density_eq`.** By `density_eq` density = t^{α-1}·H₀, H₀ = 2ⁿ det β (t⟨f,g⟩_β + ⟨a∧f,a∧g⟩_β). H₀ is continuous on closure D: `contDiffAt_betaMatrix`, `contDiffAt_inv_apply`
(det β ≠ 0 there by `hρ.posDef`), `contDiffAt_gramMatrix`, `formInner_eq_sum`. On ∂D t = 0 and H₀ = `densityB`. Extend H₀ from the closed set closure D to ℂⁿ by Tietze
(`ContinuousMap.exists_restrict_eq`).

**`tendsto_ip_ipB`.** (f,g)_α = Γ(n+α)/(2ⁿπⁿΓ(α))∫t^{α-1}H = [Γ(n+α)/(2ⁿπⁿΓ(1+α))]·α∫t^{α-1}H, because Γ(1+α) = αΓ(α) (`Real.Gamma_add_one`). The bracket tends to Γ(n)/(2ⁿπⁿ) = (n-1)!/(2ⁿπⁿ)
(`Real.continuousAt_Gamma`, n ≥ 1; `Real.Gamma_nat_eq_factorial`), the second factor to ∫H dσ₀ (real and imaginary parts), and H = densityB σ₀-a.e. (`ae_mem_frontier`).

**`integral_tang_dbar`.** (a∧∂̄u)_K = Σ_{j∈K}sgn(j,K)a_j(∂̄u)_{K∖j}. Put ψ_j = sgn(j,K)(∂̄u)_{K∖j} for j ∈ K and 0 otherwise. Then ∫(a∧∂̄u)_K dσ₀ = ∫_DΣ∂̄_jψ_j = ∫_D(∂̄∂̄u)_K = 0, by the
symmetry `dzbar_dzbar_comm` and the sign rule (as in `dbar_dbar`, M10; if that lemma cannot be imported, use `wedge_single_wedge_single`).

**`isWeakDbarB_dbar`.** Apply this to φu: ∂̄(φu) = ∂̄φ∧u+φ∂̄u, so 0 = ∫a∧∂̄φ∧u+∫φ a∧∂̄u, and a∧∂̄φ∧u = -∂̄φ∧a∧u (`wedge_wedge`). All integrands are continuous, σ₀ is finite and carried by
a compact set.

## 5. `Space.lean`

Write G(x) = β(x)⁻¹, w(x) = 2ⁿ det β(x). At x ∈ closure D, G is positive definite and w > 0 (`hρ.posDef`, `PosDef.inv`, `PosDef.det_pos`). All statements hold for the measure σ₀, finite and
carried by ∂D ⊂ closure D; nothing else about σ₀ is used. A continuous function on ℂⁿ is bounded σ₀-a.e. because closure D is compact.

**tang.** `tang_add`, `tang_smul` (proved), `tang_sub` (`wedge_add`, `wedge_neg`). **`tang_degPart`**: (a∧f)_K = Σ_{j∈K}± a_jf_{K∖j}, and #(K∖j) = q ⇔ #K = q+1; for K = ∅ both sides are 0.

**`TangEq.densityB`, `.ipB`, `.memL2B`, `.isWeakDbarB`**: the definitions contain f, g only through `tang`: `integral_congr_ae`, `Integrable.congr`, `AEStronglyMeasurable.congr`.

**`norm_densityB_le`.** For G positive definite, |⟨v,v'⟩|² ≤ ⟨v,v⟩⟨v',v'⟩, so |⟨v,v'⟩| ≤ ⟨v,v⟩+⟨v',v'⟩; multiply by w. In Lean: positive semidefinite Gram matrix = SᴴS (`posSemidef_gramMatrix`,
`exists_isHermitian_mul_self`), or expand 0 ≤ ⟨v-cv',v-cv'⟩ with |c| = 1 chosen so that conj(c)⟨v,v'⟩ = |⟨v,v'⟩| (`formInner_self_nonneg`): this gives 2|⟨v,v'⟩| ≤ ⟨v,v⟩+⟨v',v'⟩.

**`exists_sq_norm_tang_le`.** The function (x,v) ↦ Re⟨v,v⟩_{G(x)}w(x) is continuous and positive on the compact set closure D × {v : ‖v‖ = 1} (`formInner_self_pos`; v ranges in `Finset (Fin n) → ℂ`), so it
is ≥ c > 0 there; by homogeneity ‖v‖² ≤ c⁻¹⟨v,v⟩w. ‖v K‖ ≤ ‖v‖. If the compact set is empty the statement is trivial. For x ∈ closure D, ⟨v,v⟩w is real and ≥ 0, so it equals its norm.

**`MemL2B.integrable_densityB`.** Measurability: densityB(f,g) = w·Σ_{I,J}gram(I,J) tang f I conj(tang g J) (`formInner_eq_sum`), the coefficients are continuous on closure D: use
`ContinuousOn.aestronglyMeasurable` for the restriction to closure D, which is σ₀ itself (`Measure.restrict_eq_self_of_ae_mem`). Bound: `norm_densityB_le`.
**`memLp_tang`**: `memLp_two_iff_integrable_sq_norm` and the previous bound. **`integrable_tang`**: `MemLp.integrable` (finite measure, 1 ≤ 2).
**`MemL2B.zero`, `.const_smul`**: densityB(cf,cf) = |c|²densityB(f,f). **`.add`, `.sub`**: expand and use `integrable_densityB`. **`.degPart`**: measurability by `tang_degPart`;
densityB(degPart q f, degPart q f) = Σ_{#I=#J=q+1} of the terms of densityB(f,f), and 0 ≤ it ≤ densityB(f,f), since Gram matrices are block diagonal for #I (`gramMatrix_eq_zero`): ⟨v,v⟩ = Σ_q⟨v_q,v_q⟩.
**`ipB_*`**: `integral_const_mul`, `integral_add`, `formInner_add_left`, …; `ipB_conj_symm`: `integral_conj`, `formInner_conj_symm` at points of ∂D, w real.
**`ipB_degPart_left`**: pointwise, by `tang_degPart` and `gramMatrix_eq_zero`; no hypothesis.
**`tangEq_zero_of_ipB_self`**: the constant is > 0, the integrand ≥ 0 a.e., so densityB(f,f) = 0 a.e. (`integral_eq_zero_iff_of_nonneg_ae` for the real part), and tang f = 0 by `exists_sq_norm_tang_le`.

**`IsWeakDbarB.sub`**: subtract the integral identities; integrability of tang f K·φ and of each term of (∂̄φ∧tang u)_K = Σ_{j∈K}± ∂̄_jφ (tang u)_{K∖j} from `integrable_tang` and boundedness.
Prove first a private lemma: `∫(∂̄φ∧tang u)_K = Σ_{j∈K} sgn j K · ∫ ∂̄_jφ (tang u)_{K∖j}`.

**`IsWeakDbarB.isWeakDbarB_zero`** (∂̄_b²=0). To show: ∫(∂̄φ∧tang f)_K = 0. By the lemma it is Σ_{j∈K}sgn(j,K)∫∂̄_jφ (tang f)_{K∖j}. Use the hypothesis with the test function ∂̄_jφ and K∖j: it is
Σ_{j≠k∈K}sgn(j,K)sgn(k,K∖j)∫∂̄_k∂̄_jφ (tang u)_{K∖{j,k}}, which is antisymmetric in (j,k) (`sgn_mul_sgn_erase`-type rule of `wedge_single_wedge_single`; `dzbar_dzbar_comm`), hence 0.

**`IsWeakDbarB.degPart`.** By `tang_degPart` both sides are those of the hypothesis if #K = q+2, and 0 otherwise. No integrability needed.

**`tangEq_degPart_zero`.** By `tang_degPart` only K = {k} matters. The hypothesis for K = {k} reads ∫(tang f)_{k}φ = ∫∂̄_kφ (tang u)_∅ = 0, as (tang u)_∅ = 0. So (tang f)_{k} = 0 a.e. by
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` (Mathlib, `Analysis/Distribution/AEEqOfIntegralContDiff`; any locally finite Borel measure; real test functions with compact support).

**`isWeakDbarB_zero_of_isDegree`.** (∂̄φ∧a∧f)_K ≠ 0 only if #K = q+2 > n. Impossible (`card_le_univ`).

**Uniqueness.** *𝒦_b ∩ 𝒦_b^⊥*: (f,f) = 0. *P_b*: p-p' ∈ 𝒦_b and p-p' = (f-p')-(f-p) ∈ 𝒦_b^⊥. *S_b*: k = s-s' satisfies IsAdjointDbarB k 0, and (k,k) = (f-s',k)-(f-s,k) = 0.
*K_b*: ∂̄_bu = f-s, ∂̄_bu' = f-s'. Then ∂̄_b(u-u') = s'-s, and s'-s is in Ker ∂̄_b*, so (s'-s,s'-s) = (u-u',0) = 0: by definition of the adjoint, ipB(u-u',0) = ipB(s'-s,s'-s). Hence
u-u' ∈ 𝒦_b ∩ 𝒦_b^⊥.  Private lemma worth stating: *if ∂̄_bu = r with u ∈ L²_b, and r ∈ Ker ∂̄_b*, then r ≡ 0.* (R)

**`isCanonicalB_zero`**: s = f, `isWeakDbarB` of 0 and 0. **`IsCanonicalB.isWeakDbarB`**: ∂̄_bv = g-s and ∂̄_bf = g give ∂̄_b(f-v) = s, so s ≡ 0 by (R), and `TangEq.isWeakDbarB`.

**`homotopyB`.** (f, g ∈ L²_b is contained in `hw`, `hv`.) Write f_q = degPart q f. (0) *Degrees of p and s*: degPart 0 p is also the projection of f_0 (∂̄_b, (,)_b commute with degPart), so p ≡ p_0; in the same way s ≡ s_{n-1}. So p has only degree 0
and s only degree n-1, tangentially; s is closed (`isWeakDbarB_zero_of_isDegree`), p is closed.
(1) ∂̄_bv = g (`IsCanonicalB.isWeakDbarB`). So X := f-p-s-v is closed.
(2) *p+s+v ∈ Ker ∂̄_b*.* Let ∂̄_bu' = r. (r,p) = (r_0,p) = 0 as r_0 ≡ 0 (`tangEq_degPart_zero`); (r,s) = (u',0) = 0; (r,v) = 0, as r is closed (`isWeakDbarB_zero`) and v ⊥ 𝒦_b.
(3) *X ⊥ Ker ∂̄_b**, that is, each X_q ⊥ Ker ∂̄_b* (Ker ∂̄_b* is stable under degPart). v_q ⊥ 𝒦_b for each q.
 q = 0: X_0 = (f_0-p)-v_0 (here n-1 ≥ 1) is closed and ⊥ 𝒦_b, so ≡ 0. 1 ≤ q ≤ n-2: X_q is closed of degree q, so X_q = ∂̄_bu_q by the second half of `SolvableB`, and (X_q,k) = (u_q,0) = 0.
 q = n-1: v_{n-1} is closed by degree and ⊥ 𝒦_b, so ≡ 0; X_{n-1} ≡ f_{n-1}-s ⊥ Ker ∂̄_b* by `IsSzegoB`. q ≥ n: tang X_q = 0 (`tang_degPart`, #K ≤ n).
(4) ∂̄_bw = f-s' with s' ∈ Ker ∂̄_b*; f-s' ⊥ Ker ∂̄_b*. So k := s'-(p+s+v) = X-(f-s') is in Ker ∂̄_b* and orthogonal to it: k ≡ 0. Hence ∂̄_bw = f-s' ≡ X. ∎
To keep the declaration short prove (0), (2), (3) as private lemmas.

## 6. `Hilbert.lean`

**`exists_tendsto_ipB`.** Let F_k be Cauchy. By `exists_sq_norm_tang_le`, for each K the functions tang F_k K are Cauchy in L²(σ₀) (`MemLp.toLp`, completeness of `Lp`); let v_K be limits. A subsequence converges
a.e. for all K (`TendstoInMeasure.exists_seq_tendsto_ae`, successively over the finite set of K, or for the function with values in `Finset (Fin n) → ℂ`, which is simpler). The relation a∧tang F_k = 0
(`wedge_self`) passes to the limit: a∧v = 0 a.e. On ∂D a ≠ 0 (`dbarRho_ne_zero`). Put f = |a|⁻² contract(ā)v. By `contract_wedge`, a∧(ā⌟v)+ā⌟(a∧v) = |a|²v, so tang f = v a.e. Then MemL2B f and
|densityB(h,h)| ≤ CΣ_K|tang h K|² on ∂D (continuous coefficients) give convergence of (F_k-f,F_k-f).

**`exists_projB`.** Classical. Let ‖h‖² = Re(h,h)_b, d = inf{‖f-g‖² : P g} (P 0, so not empty), P g_k, ‖f-g_k‖² < d+1/(k+1). Parallelogram: ‖g_k-g_l‖² = 2‖f-g_k‖²+2‖f-g_l‖²-4‖f-(g_k+g_l)/2‖² ≤
2/(k+1)+2/(l+1). By `exists_tendsto_ipB` g_k → p, P p by `hcl`, ‖f-p‖² ≤ d (‖f-p‖ ≤ ‖f-g_k‖+‖g_k-p‖). For P g and c ∈ ℂ: ‖f-p-cg‖² ≥ ‖f-p‖², i.e. |c|²‖g‖² ≥ 2Re(conj(c)(f-p,g)). With c = r(f-p,g), r > 0:
r²|(f-p,g)|²‖g‖² ≥ 2r|(f-p,g)|²; divide by r, r → 0.
Triangle inequality for ‖·‖: either from Cauchy–Schwarz, or make {f // MemL2B f} a `PreInnerProductSpace.Core` and use its seminorm. The second way gives all the algebra of ‖·‖ for nothing; recommended.

**`exists_isProjB`**: P = `IsClosedB`. Closed: if tang F_k K → tang f K in L²(σ₀), then in L¹, and both sides of the weak equation converge (φ, ∂̄_jφ bounded). **`exists_isSzegoB`**: P = IsAdjointDbarB · 0:
(v,F_k) = 0 for all v in the range passes to the limit by Cauchy–Schwarz. **`exists_isCanonicalB`**: s = S_b f; f-s ⊥ Ker ∂̄_b*, so by the first half of `SolvableB` f-s = ∂̄_bu₀; u = u₀-Pu₀, P the
projection on 𝒦_b.

## 7. `Fibre.lean`: Prop. 4.1 (i) for α = 1

At x = (z,√t τ), z ∈ D, |τ| = 1, let m = `fibreForm ρ F z τ` = F' - (τ̄/√t)a∧b for F = F'+dw̄∧b (b_I = ε_I F_{last∪I}). Note w̄/t = τ̄/√t.
**`lowPart_tang_rhoUp`**: low(ã∧F) = a∧F' (`lowPart_wedge`, `init_dbarRho_rhoUp`) = a∧m, because a∧a∧b = 0 (`wedge_self`).
**`topPart_tang_rhoUp`**: (ã∧F)_{last∪I} = Σ_{j∈I}± a_jF_{last∪(I∖j)} + ε_I w F'_I (`topPart_wedge`, `dbarRho_rhoUp_last`: the last component is w) = ε_I(wF'_I - (a∧b)_I) = ε_I w m_I, since w·τ̄/√t = |τ|² = 1.
**`densityB_rhoUp`**: by `formInner_blockUp` and `betaMatrix_rhoUp_inv` (β̃ = diag(β,1); the statement of the latter requires x ∈ closure D̃, see `snoc_mem_frontier_dom`),
⟨ã∧F,ã∧G⟩ = ⟨a∧m,a∧m'⟩_β+|w|²⟨m,m'⟩_β = t⟨m,m'⟩_β+⟨a∧m,a∧m'⟩_β, det β̃ = det β; compare with `density_eq` for α = 1. The factor 2 is 2^{n+1}/2ⁿ.

**`tangEq_rhoUp_iff`**: `ae_bdryMeasure_rhoUp`, `ae_mem_fibProd`. The components of tang F at `lowSet I` and `insert last (lowSet I)` are all components (`finset_up_cases`); w ≠ 0. ⇒ from top, ⇐ from both.
**`memL2B_rhoUp_iff`**: measurability by the same formulas (m_I = ε_I w̄ top_I/t; t, w measurable and t ≠ 0); integrability: `integrable_bdryMeasure_rhoUp`, `densityB_rhoUp`.
**`ipB_rhoUp`**: constants: n!/(2^{n+1}π^{n+1})·π·2 = n!/(2ⁿπⁿ) = `ipConst n 1` (Γ(n+1) = n!, Γ(1) = 1).
**`tangEq_lift_iff`**: `fibreForm_lift`: m = f(z). (∀ᵐ(z,τ), P z) ⇔ ∀ᵐz, P z: ⇐ `quasiMeasurePreserving_fst`; ⇒ `Measure.ae_ae_of_ae_prod` and circleMeasure ≠ 0.
**`prop41_i_mem_one`**, **`prop41_i_one`**: m does not depend on τ. Measurability of f_J from that of (z,τ) ↦ f_J(z): `AEStronglyMeasurable.integral_prod_right'` (mean over τ, mass 1); converse `.comp_fst`. The
integrals over τ: `integral_prod` needs integrability; if it fails both sides are 0: use `integral_fun_fst`, or `integral_prod_mul`-type statement `∫F(z)d(μ⊗ν) = ν(1)∫F` (`MeasureTheory.integral_fun_fst`).

**`opMB_lift`**: `opMB_eq`, `fibreForm_lift`, mean of a constant.
**`opMB_ae`, `memL2_opMB`, `ipB_lift_eq_ip_opMB`**: copy `opM_ae`, `memL2_opM`, `ip_lift_eq_ip_opM` (AdjointM) with `diskMeasure α` → `circleMeasure`, `upProd ρ α` → `fibProd ρ`, α = 1. The lemmas `formInner_mean_le`,
`formInner_integral_right`, `aestronglyMeasurable_density_prod`, `exists_weight_eq`, `norm_formInner_self` accept any measure ν. It is shorter than there: `memL2B_rhoUp_iff` gives directly the integrability of
|fibreForm|² which `integrable_density_fibreForm` proves for α > 1.

## 8. `Weak.lean`: Prop. 4.1 (ii) for α = 1

Convention: `IsWeakDbar D u v` is ∫v_Jφ = -∫(∂̄φ∧u)_J for test functions φ.

**`isWeakDbar_wedge_dbarRho`**: ∂̄(a∧u) = -a∧∂̄u. *Proof.* For a test function φ: -∫(a∧v)_Jφ = -Σ_{j∈J}sgn(j,J)∫v_{J∖j}(a_jφ) = Σ_jsgn(j,J)∫(∂̄(a_jφ)∧u)_{J∖j}. Now Σ_jdz̄_j∧∂̄(a_jφ) = a∧∂̄φ+φΣ_jdz̄_j∧∂̄a_j, and the last sum is
0 since ∂̄_ka_j = ∂̄_k∂̄_jρ is symmetric. So we get ∫(a∧∂̄φ∧u)_J = -∫(∂̄φ∧a∧u)_J. ∎ a_jφ is a test function (`IsTest.mul_contDiffOn`). `hu`, `hv` are for splitting the integrals.

**`IsWeakDbar.integral_mul_eq`** (cutting off). Let h ∈ C^∞(ℝ), 0 ≤ h ≤ 1, h = 0 on (-∞,1], h = 1 on [2,∞), |h'| ≤ A (`exists_step` in Adjoint). χ_ε = h(t/ε). χ_εΦ, extended by 0, is a test function
(`isTest_comp_rho`, `IsTest.mul_contDiffOn`), and ∂̄χ_ε = -ε⁻¹h'(t/ε)a. Hence ∫v_JΦχ_ε = -∫χ_ε(∂̄Φ∧u)_J+ε⁻¹∫h'(t/ε)Φ(a∧u)_J. The last term is at most (A/ε)∫_{ε<t<2ε}t k ≤ 2A∫_{ε<t<2ε}k → 0 (dominated convergence,
k ∈ L¹). Let ε → 0 (h1, h2, dominated convergence). `hu` gives the measurability needed to split off the last term.

**circPush.** Φ(z) = π∫φ(z,√t τ)dτ (= ½∫φ dθ). Let H(z,x) = ∫φ(z,xτ)dτ on ℂⁿ×ℝ. H is C^∞ (`integral_circleMeasure` and `ContDiff.parametric_intervalIntegral`), and Φ(z) = πH(z,√t). **`contDiffOn_circPush`**: √t is C^∞ on D
(`Real.contDiffAt_sqrt`). **`exists_norm_circPush_le`**: φ is bounded on closure D̃.
**`exists_norm_circPush_mul_last_le`**: ∫xτφ(z,xτ)dτ = x∫τ(φ(z,xτ)-φ(z,0))dτ (∫τ dτ = 0, `integral_zpow_circleMeasure 1`), and |φ(z,xτ)-φ(z,0)| ≤ Cx for (z,x) in a compact set (mean value, ∂φ bounded on a ball
containing closure D̃). So |·| ≤ Cx² = Ct.
**`exists_dzbar_circPush`**: chain rule: ∂̄_jΦ = π(∂̄_jH)(z,√t)+π∂_xH(z,√t)·∂̄_j√t, ∂̄_j√t = -a_j/(2√t). R = π∂_xH(z,√t)/(2√t). (∂̄_jH)(z,x) = ∫∂̄_jφ(z,xτ)dτ.
**`dzbar_circPush_mul_last`**: here H(z,x) = ∫xτφ(z,xτ)dτ. ∂_xH = ∫(τφ+xτ²φ_w+xφ_w̄)dτ. From 0 = ∫∂_θ(τφ(z,xτ))dθ = ∫(iτφ+iτx(τφ_w-τ̄φ_w̄))dθ we get ∫τφ = -x∫(τ²φ_w-φ_w̄), so ∂_xH = 2x∫φ_w̄dτ, and R = π∫φ_w̄dτ.

**Integrability from f ∈ L²_1.** By `density_eq` (α = 1) and positivity, ∫_D(t|f|²+|a∧f|²) < ∞ (constant as in `exists_sq_norm_tang_le`, on closure D). D has finite measure: √t f, a∧f ∈ L² ⊂ L¹. (I)

**`isWeakDbarB_lift`** (⇐ of (ii)). Let φ ∈ C^∞(ℂⁿ⁺¹). By `integral_bdryMeasure_rhoUp` and Fubini, ∫_{∂D̃}F dσ₀ = ∫_Dπ∫F(z,√t τ)dτ dm. Integrability on `fibProd`: the coefficients of ã∧f̃ are (a∧f)_I and ε_Iwf_I,
|w| = √t, in L² by (I), times bounded functions.
 *K = lowSet I.* Φ := circPush φ =: Ψ. To show ∫_D(a∧g)_IΨ = ∫_D(circPush(∂̄'φ)∧a∧f)_I, where ∂̄' is ∂̄ in z. By `exists_dzbar_circPush` and a∧a = 0 the right side is ∫(∂̄Ψ∧(a∧f))_I. Use `integral_mul_eq` with
 u := a∧f, v := -a∧g (`isWeakDbar_wedge_dbarRho`), Φ := Ψ, k := 0 (a∧a∧f = 0). h1: Ψ bounded, a∧g ∈ L¹. h2: (∂̄Ψ∧a∧f)_I = (circPush(∂̄'φ)∧a∧f)_I, bounded times L¹.
 *K = last∪lowSet I.* LHS = ε_I∫_Dg_IΦ, Φ := circPush(wφ). RHS: (∂̄φ∧ã∧f̃)_{last∪I} = (∂̄'φ∧top)_I+ε_Iφ_w̄(a∧f)_I, top_J = ε_Jwf_J and ε_{I∖j} = -ε_I, so after integration it is
 -ε_I∫([circPush(w∂̄'φ)-circPush(φ_w̄)a]∧f)_I = -ε_I∫(∂̄Φ∧f)_I by `dzbar_circPush_mul_last`. Use `integral_mul_eq` with u := f, v := g, Φ, k := C|(a∧f)_I| (|Φ| ≤ Ct). h1: |g_IΦ| ≤ Ct|g_I| ∈ L¹.
 h2: |circPush(w∂̄_jφ)f| ≤ C√t|f| ∈ L¹, and bounded·(a∧f)_I ∈ L¹.
 Local integrability of f, g and a∧f, a∧g: `MemL2.locallyIntegrableOn`, continuity of a.

**`isWeakDbar_opMB`** (∂̄M = M∂̄_b). Let ψ be a test function on D, J ⊂ {1,…,n}. Put φ(z,w) = ε_Jw̄ψ(z)/(πt(z)), C^∞ on ℂⁿ⁺¹ (ψ/t is a test function). Use the hypothesis for K = last∪lowSet J, with m = fibreForm F,
m^G = fibreForm G. LHS = π∫∫ε_Jwm^G_J·ε_Jw̄ψ/(πt)dτdm = ∫ψ(MG)_J, as |w|² = t. RHS: ε_J(∂̄'φ∧top)_J-part: top_{J∖j} = -ε_Jwm_{J∖j}, so (∂̄'φ∧top)_J = -(t/π)(∂̄(ψ/t)∧m)_J = -(1/π)(∂̄ψ∧m)_J-(ψ/(πt))(a∧m)_J
(∂̄(1/t) = a/t²); and ε_Jφ_w̄ low_J = (ψ/(πt))(a∧m)_J. The sum is -(1/π)(∂̄ψ∧m)_J; integrate: -∫(∂̄ψ∧MF)_J. ∎ Fubini: ψ has compact support in D, and m is integrable on supp ψ × S¹ by `memL2B_rhoUp_iff`.

**`prop41_ii_one`**: proved from the two theorems and `opMB_lift`.

## 9. `Theorem43.lean`

All by `prop41_i_mem_one` (M1), `prop41_i_one` (I1), `prop41_ii_one` (II), `isWeakDbar_opMB` (C), `ipB_lift_eq_ip_opMB` (A), `memL2_opMB`, `lift_sub`, `lift_zero`.
**`isClosedB_lift_iff`**: (M1), (II) with g = 0. **`isClosedL2_opMB`**: (C) with G = 0; opMB 0 = 0 = opMB (lift 0).
**`isAdjointDbarB_lift_iff`**. ⇒: for u,v on D with ∂̄u = v: (u,g)_1 = (ũ,g̃)_b = (ṽ,f̃)_b = (v,f)_1. ⇐: let ∂̄_bU = V on ∂D̃. (U,g̃)_b = conj(g̃,U)_b = conj(g,MU)_1 = (MU,g)_1 = (MV,f)_1 = (V,f̃)_b, by (A), (C), `ipB_conj_symm`,
`ip_conj_symm`.
**`prop41_iii_one`**: ⇐ of this and `prop36` for α = 1.
**`prop41_iv_one`**. ⇒: h ∈ 𝒦_1 ⇒ h̃ ∈ 𝒦_b and (f,h)_1 = (f̃,h̃)_b = 0. ⇐: H ∈ 𝒦_b ⇒ MH ∈ 𝒦_1 and (f̃,H)_b = (f,MH)_1 = 0.
**`theorem43_proj_one`**: (M1), `isClosedB_lift_iff`, and `prop41_iv_one` for f-u.
**`isCanonicalB_lift`**: `IsCanonical` gives u ∈ 𝒦_1^⊥, ∂̄u = p, p = P_1f. Then ũ ∈ 𝒦_b^⊥, and ∂̄_bũ = p̃ = f̃-s, s = (f-p)~. s ∈ Ker ∂̄_b*: f-p ⊥ 𝒦_1, so s ⊥ 𝒦_b by (iv), and 𝒦_b contains the range of ∂̄_b
(`IsWeakDbarB.isWeakDbarB_zero`).
**`theorem43_canonical_one`**. ⇐ is the previous statement. ⇒: f ∈ L²_1 by (M1); `exists_isCanonical` (hs, h0) gives u' with `IsCanonical ρ 1 f u'`; then ũ, ũ' are both K_bf̃, so TangEq (`IsCanonicalB.tangEq`), u = u' a.e.
(`tangEq_lift_iff`), and `IsCanonical.congr_ae`.

## 10. `Invariant.lean`

**`fibreForm_rotPull`**: r_c*F = F'(z,cw)+c̄dw̄∧b(z,cw), so m_{r*F}(z,τ) = F'(z,√t cτ)-(τ̄/√t)c̄a∧b(z,√t cτ) = m_F(z,cτ). (No condition on c.) **`isRotInvariant_lift`**: rotPull c (lift f) = lift f pointwise.
**`IsRotInvariant.tangEq`**. By `tangEq_rhoUp_iff` and `fibreForm_rotPull`, for each |c| = 1: m(z,cτ) = m(z,τ) for a.e. (z,τ). Let m₁ be a strongly measurable version of m on D×S¹ (`memL2B_rhoUp_iff`). The map (z,τ) ↦ (z,cτ)
preserves `fibProd` (`measurePreserving_mul_circleMeasure`, `MeasurePreserving.prod`), so also m₁(z,cτ) = m₁(z,τ) a.e. for each |c| = 1, so for a.e. c. The set {(c,z,τ) : m₁(z,cτ) = m₁(z,τ)} is measurable, so for a.e. (z,τ) the
equation holds for a.e. c (`Measure.ae_ae_comm`; `Measure.ae_prod_iff_ae_ae` for the passage between the product and iterated a.e.). Integrate in c: m₁(z,τ) = ∫m₁(z,cτ)dc = ∫m₁(z,c)dc (for |τ| = 1; `measurePreserving_mul_circleMeasure`) = (MF)(z). This is `fibreForm` of lift(MF).
**`prop42`**. ⇒: f = MF, `memL2_opMB`. ⇐: F ≡ f̃: MemL2B by (M1), `TangEq.memL2B`; invariance: r_c*F ≡ r_c*f̃ (as above, r_c preserves null sets) = f̃ ≡ F.

## 11. `DiscMean.lean`

For κ a finite measure on [0,1], m ∈ ℤ even, c ∈ C^∞(closure D̃): A^κ_m c(z) = `discMean ρ κ m c z` = ∫∫τ^mc(z,√(λt)τ)dτdκ(λ). This is an even function of √t; Whitney's theorem says that it is a smooth function of t up to t = 0. The proof is
the formula, for v ∈ ℂⁿ,
   d(A^κ_mc)(v) = A^κ_m(∂_vc) - dρ(v)·[A^{κ'}_{m+2}c_{ww} + 2A^{κ'}_mc_{ww̄} + A^{κ'}_{m-2}c_{w̄w̄}],  κ' = `nextMeasure κ` = image of (λ/2)dκ⊗ds under (λ,s) ↦ s²λ,   (*)
on closure D: the derivative is a combination of means of the same kind, and one iterates.

**Proved**: `integral_zpow_circleMeasure`, `integrable_prod_circle`, `snoc_mem_closure_dom`, `snoc_sqrt_mem_closure_dom`, `nextMeasure_univ`, `isFiniteMeasure_nextMeasure`, `nextMeasure_real_univ`, `discMean_of_rho_eq_zero`,
`integrable_discMean`, `contDiffOn_dirWithin`, `…dwWithin`, `…dwbarWithin`, `dwbarWithin_dwWithin` (symmetry up to the boundary, `ContDiffWithinAt.isSymmSndFDerivWithinAt`), `hasDerivWithinAt_radius` (∂_xc(z,xτ) = τc_w+τ̄c_w̄),
`hasDerivWithinAt_radius2`, `norm_radius_taylor_le`, `integral_taylor`, `eventually_norm_discMean_sub_le`, and **`hasFDerivWithinAt_discMean_frontier`**: at z ∈ ∂D only Taylor's formula in the disc over z' near z is used, which is convex and
contained in closure D̃: A(z') = C·c(z',0)+t(z')·G+o(t(z')), G the bracket at z. No collar is needed.

**`hasFDerivWithinAt_discMean_interior`** (to do). z ∈ D. closure D is a neighbourhood of z; show `HasFDerivAt`. Let U be a ball around z with closure in D, t₀ ≤ t ≤ T on U. For q = (λ,τ), λ ∈ [0,1], |τ| = 1, the map z' ↦ x(z') =
(z',√(λt(z'))τ) = (z',√λ√t(z') τ) maps U into closure D̃ and is differentiable, with derivative v ↦ (v, -√λ dρ(v)/(2√t)τ). By `HasFDerivWithinAt.comp` (c within closure D̃, U open) F(z',q) = τ^mc(x(z')) is
differentiable on U with F'(z',q)v = τ^m[∂_vc(x)-(√λ dρ(v)/(2√t))(τc_w+τ̄c_w̄)(x)], bounded by a constant on U (derivatives of c are bounded on the compact set closure D̃). `hasFDerivAt_integral_of_dominated_of_fderiv_le`:
F(z',·) is integrable (`integrable_discMean`), F'(z,·) is measurable (continuous on [0,1]×S¹; as in `integrable_prod_circle`, whose proof works for values in a finite dimensional space: generalize it). So
   d(A)(v) = A^κ_m(∂_vc)(z) - dρ(v)∫(√λ/(2√t))g'(√(λt))dκ(λ),  g(x) = ∫τ^mc(z,xτ)dτ, g'(x) = ∫τ^m(τc_w+τ̄c_w̄)(z,xτ)dτ, 0 ≤ x ≤ √t.
g'(0) = 0 by `integral_zpow_circleMeasure`, as m±1 ≠ 0. g' has the derivative g''(x) = ∫τ^m(τ²c_{ww}+2c_{ww̄}+τ̄²c_{w̄w̄})(z,xτ)dτ = ∫τ^m·`radial2` (apply for a.e. τ `hasDerivWithinAt_radius2` and the fundamental theorem
`intervalIntegral.integral_eq_sub_of_hasDeriv_right`, then Fubini; this avoids differentiating under the integral): g'(x) = x∫_0^1g''(sx)ds. With x = √(λt): (√λ/(2√t))g'(x) = (λ/2)∫_0^1g''(√(s²λt))ds. By definition of κ'
(`integral_map`, `integral_prod`, `integral_withDensity_eq_integral_smul`), its κ-integral is the bracket of (*); τ̄² = τ^{-2} on the circle. For L take the integral of F'(z,·); the formula for L v by
`ContinuousLinearMap.integral_apply`.

**`continuousOn_discMean`**. `continuousOn_of_dominated`: |integrand| ≤ max|c| on closure D̃ for a.e. q; for a.e. q, z ↦ τ^mc(z,√(λt)τ) is continuous on closure D (`snoc_sqrt_mem_closure_dom`); measurability by `integrable_discMean`.

**`contDiffOn_discMean`**. By `contDiffOn_infty` it suffices to show by induction on k ∈ ℕ: for all κ (finite, on [0,1]), all even m and all c ∈ C^∞(closure D̃), A^κ_mc ∈ C^k(closure D). k = 0: continuity. k+1:
`contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn` (`uniqueDiffOn_closure_dom`) or the version without unique derivatives; f'(z) = the L of `hasFDerivWithinAt_discMean` (`choose`, 0 outside). f' ∈ C^k by `contDiffOn_clm_apply`: f'(·)v is given by (*), a
combination of means for κ, κ' and exponents m, m±2, of the smooth functions ∂_vc, c_{ww}, c_{ww̄}, c_{w̄w̄} (`contDiffOn_dirWithin`, …), in C^k by induction, and of dρ(v) ∈ C^∞.

## 12. `Smooth.lean`

**`exists_smooth_mean_conj_mul`**. Let g(x) = ∫τ̄c(z,xτ)dτ. g(0) = 0, g'(x) = ∫(c_w+τ̄²c_w̄)(z,xτ)dτ, so g(√t) = √t∫_0^1g'(s√t)ds = √t·F(z), F = A^κ_0c_w+A^κ_{-2}c_w̄, κ = the image of ds on (0,1] under s ↦ s² (s√t = √(s²t)). F is smooth by
`contDiffOn_discMean`. The identity g(√t) = √tF by the fundamental theorem for each τ (`hasDerivWithinAt_radius`) and Fubini.
**`isSmoothB_lift`**. The coefficients of ã∧f̃ are (a∧f)_I and ε_Iwf_I, functions of (z,w) smooth on closure D̃: `f_J ∘ init` is smooth on closure D̃ since init maps closure D̃ into closure D (`init_mem_closure_dom`). (On all of closure D̃.)
**`prop42_smooth`**. ⇒: G = lift F, `isSmoothB_lift`, `tangEq_lift_iff`. ⇐: for I let c_I be a smooth extension of the coefficient of ã∧G at last∪I. By `ae_bdryMeasure_rhoUp`, `topPart_tang_rhoUp` and G ≡ f̃:
c_I(z,√tτ) = ε_I√t τf_I(z) for a.e. (z,τ). Multiply by τ̄ and integrate in τ: √tF_I(z) = ε_I√t f_I(z) for a.e. z, with F_I ∈ C^∞(closure D) from `exists_smooth_mean_conj_mul`. So f_I = ε_IF_I a.e. ∎

*Remark on the notion of smoothness.* `IsSmoothB` is implied by the existence of a C^∞(ℂⁿ⁺¹) extension; it is formally weaker, so ⇐ is proved here under the weakest hypothesis; ⇒ gives an extension to closure D̃. To get a C^∞(ℂⁿ⁺¹) extension
one would need Seeley's or Whitney's extension theorem, which is not in Mathlib or Tau Ceti (estimate: 1500 lines or more). It would add nothing to the use made of Prop. 4.2 in the paper.

## 13. Tasks

| Task | File(s) | Needs | Size (Lean lines) | Difficulty |
|---|---|---|---|---|
| T1 | `Existence` | `Level` | 450 | medium; the Riesz step is the longest |
| T2 | `Limit` | statements of T1 | 350 | medium |
| T3 | `Space` | `Level` | 600 | easy, long; `homotopyB` medium |
| T4 | `Hilbert` | statements of T3 | 300 | medium |
| T5 | `Fibre` | `Level`; `TangEq.*` of T3 | 350 | easy; copies of M09 |
| T6 | `Weak` | statements of T5 | 500 | hardest of the rest; split at "Proposition 4.1 (ii)" if needed |
| T7 | `Theorem43`, `Invariant` | statements of T3, T5, T6 | 250 | easy |
| T8 | `DiscMean` (3 theorems), `Smooth` | `Level`, statements of T5 | 400 | medium |

Statements are fixed, so all tasks can run in parallel; no task edits a file of another. The sizes are estimates by comparison with M09.

## 14. NOTEBOOK candidates; requests

* (new) p. 250, simplification: α∫t^{α-1}H → ∫H dσ₀ follows from the integration by parts with h(t) = t^α, without coarea formula.
* N-42, add: for α = 1 no analogue of Prop. 3.6 on ∂D̃ is needed; ∂̄M = M∂̄_b suffices (section 9).
* N-45, add: a proof for all D and n without collar: formula (*) of section 11.
* (new) p. 251: K_b is defined by its values on the range of ∂̄_b and on Ker ∂̄_b*; this is all of L²_b only if the range is closed, which is part of the theorem quoted from [13] (first half of `SolvableB`).
* Request: `Defs.lean` is frozen, so the definitions stay in `Boundary/Defs.lean`; `CHChallenge.lean` must also take them if boundary statements are to be compared.
