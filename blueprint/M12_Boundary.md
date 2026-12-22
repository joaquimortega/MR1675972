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
∂D̃ for K = {0,1}; (ii) for a lifted form; `ipB_lift_eq_ip_opM`; the divergence formula of section 3 with σ₀ = dS/|∇ρ|. The derivative formula of section 11 for m = 0, ±2 agrees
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
