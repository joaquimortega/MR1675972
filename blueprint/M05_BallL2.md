# M05. Density of polynomials, solvability of `∂̄`, the canonical operator of the ball

Paper: §2 (Theorem 2.2, weak form) and §4 (the operators of the ball).

## Contents

0. Overview
1. Density of polynomials (`BallL2/Density.lean`)
2. Polynomial data (`BallL2.lean`)
3. `L²` data (`BallL2.lean`)
4. NOTEBOOK candidates
5. Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`.

| File | Contents |
|---|---|
| `BallL2/Density.lean` | polynomial forms are dense in `L²_α` of the ball |
| `BallL2.lean` | projections and canonical operator of the ball; `solvable_ball` |

## Dependencies

| File | Imports |
|---|---|
| `BallL2/Density.lean` | `PolyForms.lean` (M04) |
| `BallL2.lean` | `BallL2/Density.lean` |

`PolyForms.lean` imports M03, and through it M02. Used from M02: `MemL2`, `ip`, the Hilbert space
`L2`, `integrableOn_rpow`, `prop36`, the weak `∂̄`. Used from M03: `graphL2`, `kerL2`,
`isClosed_graphL2`, `mem_graphL2_iff`, `isCoclosedL2_iff`, `isProj_iff`, `exists_isProj`,
`IsCanonical.ae_eq`. Used from M04: `IsPoly`, `polyK`, `polyProj`, `polyKstar`, `norm_polyK_le`,
`dbar_polyK`, `dbar_polyProj`.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `solvable_ball` | `BallL2.lean` | Theorem 2.2, solvability in `L²_α` |
| `exists_isCanonical_ball` | `BallL2.lean` | existence of `K_α` in the ball |
| `IsCanonical.norm_le` | `BallL2.lean` | `‖K_α‖² ≤ 1/α` |
| `exists_poly_approx` | `BallL2/Density.lean` | density of polynomial forms |

## 0. Overview

Polynomial forms are dense in L²_α for every α > 0. On them K_α is bounded with ‖K_α‖² ≤ 1/α (M04). So for f ∈ L²_α without component of
degree 0, take polynomials p_k → f: K_αp_k is Cauchy, and its limit u is the canonical K_αf, because "coclosed" and "∂̄u = projection of f"
are closed conditions in L²_α. For closed f this is `solvable_ball`. The paper proves Thm 2.2 by integral formulas. The statement
`solvable_ball` is the weaker solvability that is needed to define K_α, as the paper remarks after Thm 2.2.

Notation: D the ball, r = 1−|z|² = −ρ, μ = r^{α−1}dm on D (`ballMeasure`), c_α = Γ(n+α)/((2π)ⁿΓ(α)) (`ballConst`).

## 1. `BallL2/Density.lean`

### Uniform approximation
* `exists_pev_eq_conj`: the conjugate of p(z,z̄) is a polynomial in (z,z̄). Induction; conjugation exchanges X(inl j), X(inr j) (`Sum.swap`).
* `polySubalgebra s`, `mem_polySubalgebra`: the polynomials as a star-subalgebra of C(s,ℂ).
* `exists_pev_approx`: s compact, g continuous, ε > 0 ⇒ ∃p, |g − p| ≤ ε on s. The coordinates separate points; Stone–Weierstrass
  (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`), `Metric.mem_closure_iff`, `ContinuousMap.dist_apply_le_dist`.

### Approximation in L²(μ)
* `measurable_rpow_rhoBall`. `isFiniteMeasure_ballMeasure`: `integrableOn_rpow`, here α > 0. `ae_mem_ballMeasure`: μ-a.e. point is in D
  (`withDensity_absolutelyContinuous`, `ae_restrict_mem`).
* `exists_pev_eLpNorm_le`: g ∈ L²(μ), ε ≠ 0 ⇒ ∃p, ‖g−p‖_{L²(μ)} ≤ ε. There is h bounded continuous with ‖g−h‖ ≤ ε/2
  (`MemLp.exists_boundedContinuous_eLpNorm_sub_le`; μ is finite). Let m = μ(univ)^{1/2} < ∞ and δ > 0 with mδ ≤ ε/2. Take p with |h−p| ≤ δ
  on the compact closure of D; then ‖h−p‖ ≤ mδ (`eLpNorm_le_of_ae_bound`). Triangle inequality (`eLpNorm_add_le`).
* `memLp_pev`: polynomials are in L²(μ), being bounded on the closure of D.

### The norm of L²_α
* `ballDensity α f = 2ⁿr^{α−1}(rΣ|f_J|² + Σ|(z∧f)_J|²)`, equal to `density` for g = f in D (`density_self_rhoBall`, from `density_rhoBall`);
  `ballDensity_nonneg`.
* `ballDensity_le`: ≤ 2ⁿ(n+1)Σr^{α−1}|f_J|², from r ≤ 1, |z| ≤ 1 and `sum_norm_wedge_sq_le`.
* `le_ballDensity`: r^{α−1}|f_J|²·r ≤ ballDensity (drop the wedge terms and the factor 2ⁿ ≥ 1).
* `memL2_rhoBall_iff`: f ∈ L²_α iff the f_J are a.e. strongly measurable in D and ballDensity is integrable on D (a real function is
  integrable iff its complexification is). `ballConst_pos`. `ip_self_rhoBall`: Re(f,f)_α = c_α∫_D ballDensity.

The norms of L²_α and L²(μ) are not equivalent (the normal component gains a factor r), hence the truncation.

### Truncation
* `cutoff k f = 1_{r>1/(k+1)}f`; `cutoff_of_lt`, `cutoff_of_not_lt`, `measurableSet_cutoff`; `ballDensity_sub_cutoff`, `ballDensity_cutoff`:
  the density of f − cutoff, resp. cutoff, is the density of f times the indicator of {r ≤ 1/(k+1)}, resp. {r > 1/(k+1)}.
* `memL2_cutoff`: `Integrable.indicator`. `tendsto_cutoff`: ‖f − cutoff k f‖_α → 0: dominated convergence
  (`tendsto_integral_of_dominated_convergence`) with bound |ballDensity f|; for z ∈ D, r(z) > 0, so the indicator is 0 for k large.
* `memLp_cutoff`: (cutoff k f)_J ∈ L²(μ). On r > 1/(k+1): r^{α−1}|f_J|² ≤ (k+1)r·r^{α−1}|f_J|² ≤ (k+1)ballDensity (`le_ballDensity`);
  elsewhere it is 0. Use `memLp_two_iff_integrable_sq_norm`, `integrable_withDensity_iff_integrable_smul'`, `Integrable.mono'`.

### `ip_self_le_of_eLpNorm`
If f_J ∈ L²(μ) with ‖f_J‖_{L²(μ)} ≤ δ for all J, then Re(f,f)_α ≤ c_α·2ⁿ(n+1)·2ⁿδ².
`setIntegral_rpow_mul_sq`: ∫_Dr^{α−1}|u|²dm = ∫|u|²dμ (`integral_withDensity_eq_integral_toReal_smul`); `integrableOn_rpow_mul_sq`. By
`lpNorm_eq_integral_norm_rpow_toReal`, (∫|f_J|²dμ)^{1/2} ≤ δ, so ∫|f_J|²dμ ≤ δ². Integrate `ballDensity_le` (`integral_mono_of_nonneg`,
`integral_finsetSum`) and sum over the 2ⁿ sets J.

### `exists_poly_approx`

```lean
theorem exists_poly_approx (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, IsPoly p ∧ (∀ J, f J = 0 → p J = 0) ∧ (ip (rhoBall n) α (f - p) (f - p)).re < ε
```

f ∈ L²_α, ε > 0 ⇒ ∃p polynomial with p_J = 0 whenever f_J = 0, and ‖f−p‖²_α < ε.
Choose k with ‖f − cutoff k f‖² < ε/4. Let C = c_α2ⁿ(n+1)2ⁿ and δ = √(ε/(8C)). For each J take P_J = 0 if f_J = 0 (then cutoff k f J = 0),
otherwise P_J with ‖(cutoff k f)_J − P_J‖_{L²(μ)} ≤ δ. Then ‖cutoff k f − p‖² ≤ Cδ² = ε/8. In `L2` (`toL2_sub`, `norm_toL2_sq`):
‖f−p‖² ≤ 2(‖f−cutoff‖² + ‖cutoff−p‖²) < 2(ε/4 + ε/8) = 3ε/4.

## 2. `BallL2.lean`: polynomial data

* `norm_toL2_sq_re`; `IsPoly.isWeakDbar` (`IsWeakDbar.of_contDiffOn`); `IsPoly.isClosedL2`; `IsPoly.isAdjointDbar` (`prop36` and
  `dbarStar_rhoBall`).
* `isCoclosedL2_dbarStarBall`: for g closed, apply `prop36` to (g, 0): (g,∂̄*u) = (0,u) = 0; conjugate.
* `isProj_polyProj`: Πf is closed (`dbar_polyProj`) and f − Πf = ∂̄*K*f is coclosed.
* `isCanonical_polyK`: K_αf = ∂̄*Nf is coclosed and ∂̄K_αf = Πf (`dbar_polyK`, f_∅ = 0).
* `ip_canonical_left`: u canonical for g, f polynomial ⇒ (u,f) = (g,K*f). f = Πf + ∂̄*K*f. (u,Πf) = 0, as u is coclosed. If p is the
  projection of g, ∂̄u = p weakly and (u,∂̄*K*f) = (p,K*f) by `prop36`. K*f = ∂̄Nf is closed and g−p coclosed, so (p,K*f) = (g,K*f).

## 3. `BallL2.lean`: L² data

* `IsProj.norm_le_ball`: `isProj_iff` and `Submodule.norm_starProjection_apply_le`. `exists_isProj_ball` = `exists_isProj`. `polyK_sub`.

### `exists_isCanonical_bound`

```lean
theorem exists_isCanonical_bound (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : f ∅ = 0) :
    ∃ u, IsCanonical (rhoBall n) α f u ∧
      α * (ip (rhoBall n) α u u).re ≤ (ip (rhoBall n) α f f).re
```

f ∈ L²_α, f_∅ = 0 ⇒ ∃u canonical for f with α‖u‖² ≤ ‖f‖².
1. `exists_poly_approx` with ε = 1/(k+1): polynomials p_k with (p_k)_∅ = 0 and ‖f−p_k‖² < 1/(k+1). F_k = [p_k], U_k = [K_αp_k] in `L2`.
   F_k → [f] (`squeeze_zero`, √(1/(k+1)) → 0).
2. α‖U_k−U_l‖² ≤ ‖F_k−F_l‖² by `polyK_sub`, `norm_polyK_le`. So U_k is Cauchy: for ε take ‖F_k−F_l‖ < √α·ε. `L2` is complete: U_k → V = [u]
   (`cauchySeq_tendsto_of_complete`, `exists_rep`).
3. u is coclosed: U_k ∈ (ker)^⊥ (`isCanonical_polyK`, `isCoclosedL2_iff`), which is closed (`Submodule.isClosed_orthogonal`).
4. Let q be a projection of f (`exists_isProj`), [q] = Π[f] (`isProj_iff`). (U_k,ΠF_k) = ([K_αp_k],[Πp_k]) is in the graph of ∂̄
   (`mem_graphL2_iff`), Π is continuous, the graph is closed (`isClosed_graphL2`). So ([u],[q]) is in the graph: ∂̄u = q.
5. Pass to the limit in α‖U_k‖² ≤ ‖F_k‖² (`le_of_tendsto_of_tendsto'`).

### Consequences

```lean
theorem exists_isCanonical_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : f ∅ = 0) :
    ∃ u, IsCanonical (rhoBall n) α f u
```

```lean
theorem IsCanonical.norm_le (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) :
    α * (ip (rhoBall n) α u u).re ≤ (ip (rhoBall n) α f f).re
```

* `exists_isCanonical_ball`.
* `IsCanonical.norm_le`: α‖u‖² ≤ ‖f‖² for every canonical u: it equals the u of the previous statement a.e. (`IsCanonical.ae_eq`), and
  `ip_congr_ae`. The constant is explicit.
* `IsProj.sub_ball`, `IsCanonical.sub_ball`: linearity, through `isProj_iff`, `isCoclosedL2_iff`, `mem_graphL2_iff` and `Submodule.sub_mem`.
  * `IsCanonical.norm_sub_polyK_le`: α‖u − K_αp‖² ≤ ‖f−p‖². `IsProj.norm_sub_polyProj_le`: ‖v − Πp‖² ≤ ‖f−p‖².

### `solvable_ball`

```lean
theorem solvable_ball (hα : 0 < α) : Solvable (rhoBall n) α
```

Let f ∈ L²_α be closed, of degree q+1. Then f_∅ = 0. Take u from `exists_isCanonical_bound` and its projection p, ∂̄u = p. Since f is closed, f is
a projection of f (f − f = 0 is coclosed), so p = f a.e. (`isProj_iff`, `toL2_eq_iff`) and ∂̄u = f (`IsWeakDbar.congr_ae`). The component
u_q of degree q satisfies ∂̄u_q = f_{q+1} = f (`IsWeakDbar.degPart`, `degPart_eq_self`), has degree q and is in L²_α (`MemL2.degPart`).

## 4. NOTEBOOK candidates

* p. 250, Thm 2.2, simplification: solvability in L²_α of the ball for every α > 0 from the density of polynomials and the spectral gap, with
  ‖K_αf‖²_α ≤ ‖f‖²_α/α. The estimate (2.3) itself (‖f‖_{α+1} on the right-hand side) is not proved here.

## 5. Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `BallL2/Density.lean`

```lean
theorem exists_pev_eq_conj (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ q, ∀ z : Fin n → ℂ, pev q z = conj (pev p z)

def polySubalgebra (s : Set (Fin n → ℂ)) : StarSubalgebra ℂ C(s, ℂ) where
  carrier := {g | ∃ p, ∀ x : s, g x = pev p x.val}
  mul_mem' := by
    rintro a b ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p * q, fun x ↦ by simp [hp, hq, pev]⟩
  add_mem' := by
    rintro a b ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun x ↦ by simp [hp, hq, pev]⟩
  algebraMap_mem' c := ⟨MvPolynomial.C c, fun x ↦ by simp [pev]⟩
  star_mem' := by
    rintro a ⟨p, hp⟩
    obtain ⟨q, hq⟩ := exists_pev_eq_conj p
    exact ⟨q, fun x ↦ by simp [hp, hq]⟩

theorem mem_polySubalgebra {s : Set (Fin n → ℂ)} {g : C(s, ℂ)} :
    g ∈ polySubalgebra s ↔ ∃ p, ∀ x : s, g x = pev p x.val

theorem exists_pev_approx {s : Set (Fin n → ℂ)} (hs : IsCompact s) {g : (Fin n → ℂ) → ℂ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) : ∃ p, ∀ z ∈ s, ‖g z - pev p z‖ ≤ ε

def ballMeasure (n : ℕ) (α : ℝ) : Measure (Fin n → ℂ) :=
  (volume.restrict (dom (rhoBall n))).withDensity
    fun z ↦ ENNReal.ofReal ((-rhoBall n z) ^ (α - 1))

theorem measurable_rpow_rhoBall (β : ℝ) :
    Measurable fun z : Fin n → ℂ ↦ (-rhoBall n z) ^ β

theorem isFiniteMeasure_ballMeasure (hα : 0 < α) : IsFiniteMeasure (ballMeasure n α)

theorem ae_mem_ballMeasure : ∀ᵐ z ∂ballMeasure n α, z ∈ dom (rhoBall n)

theorem exists_pev_eLpNorm_le (hα : 0 < α) {g : (Fin n → ℂ) → ℂ}
    (hg : MemLp g 2 (ballMeasure n α)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ p, eLpNorm (g - pev p) 2 (ballMeasure n α) ≤ ε

theorem memLp_pev (hα : 0 < α) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MemLp (pev p) 2 (ballMeasure n α)

def ballDensity (α : ℝ) (f : Form n) (z : Fin n → ℂ) : ℝ :=
  2 ^ n * (-rhoBall n z) ^ (α - 1) *
    (-rhoBall n z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2)

theorem density_self_rhoBall (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ballDensity α f z

theorem ballDensity_nonneg (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    0 ≤ ballDensity α f z

theorem ballDensity_le (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    ballDensity α f z ≤ 2 ^ n * (n + 1) * ∑ J, (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2

theorem le_ballDensity (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n))
    (J : Finset (Fin n)) :
    (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 * -rhoBall n z ≤ ballDensity α f z

theorem memL2_rhoBall_iff : MemL2 (rhoBall n) α f ↔
    (∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n)))) ∧
      IntegrableOn (ballDensity α f) (dom (rhoBall n))

def ballConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α)

theorem ballConst_pos (n : ℕ) (hα : 0 < α) : 0 < ballConst n α

theorem ip_self_rhoBall (f : Form n) : (ip (rhoBall n) α f f).re =
    ballConst n α * ∫ z in dom (rhoBall n), ballDensity α f z

def cutoff (k : ℕ) (f : Form n) : Form n := fun J ↦
  {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}.indicator (f J)

theorem cutoff_of_lt {k : ℕ} {z : Fin n → ℂ} (h : 1 / ((k : ℝ) + 1) < -rhoBall n z)
    (f : Form n) (J : Finset (Fin n)) : cutoff k f J z = f J z

theorem cutoff_of_not_lt {k : ℕ} {z : Fin n → ℂ} (h : ¬1 / ((k : ℝ) + 1) < -rhoBall n z)
    (f : Form n) (J : Finset (Fin n)) : cutoff k f J z = 0

theorem measurableSet_cutoff (k : ℕ) :
    MeasurableSet {z : Fin n → ℂ | 1 / ((k : ℝ) + 1) < -rhoBall n z}

theorem ballDensity_sub_cutoff (k : ℕ) (f : Form n) (z : Fin n → ℂ) :
    ballDensity α (f - cutoff k f) z =
      {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}ᶜ.indicator (ballDensity α f) z

theorem ballDensity_cutoff (k : ℕ) (f : Form n) (z : Fin n → ℂ) :
    ballDensity α (cutoff k f) z =
      {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}.indicator (ballDensity α f) z

theorem memL2_cutoff (hf : MemL2 (rhoBall n) α f) (k : ℕ) :
    MemL2 (rhoBall n) α (cutoff k f)

theorem tendsto_cutoff (hf : MemL2 (rhoBall n) α f) :
    Tendsto (fun k ↦ (ip (rhoBall n) α (f - cutoff k f) (f - cutoff k f)).re) atTop (𝓝 0)

theorem memLp_cutoff (hf : MemL2 (rhoBall n) α f) (k : ℕ) (J : Finset (Fin n)) :
    MemLp (cutoff k f J) 2 (ballMeasure n α)

theorem setIntegral_rpow_mul_sq (u : (Fin n → ℂ) → ℂ) :
    ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (α - 1) * ‖u z‖ ^ 2 =
      ∫ z, ‖u z‖ ^ 2 ∂ballMeasure n α

theorem integrableOn_rpow_mul_sq {u : (Fin n → ℂ) → ℂ} (hu : MemLp u 2 (ballMeasure n α)) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 1) * ‖u z‖ ^ 2) (dom (rhoBall n))

theorem ip_self_le_of_eLpNorm (hα : 0 < α) (hf : ∀ J, MemLp (f J) 2 (ballMeasure n α)) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ J, eLpNorm (f J) 2 (ballMeasure n α) ≤ ENNReal.ofReal δ) :
    (ip (rhoBall n) α f f).re ≤
      ballConst n α * (2 ^ n * (n + 1) * (2 ^ n * δ ^ 2))
```

### `BallL2.lean`

```lean
theorem norm_toL2_sq_re {ρ : (Fin n → ℂ) → ℝ} (hρ : IsDefining ρ) (hα : 0 < α)
    (hf : MemL2 ρ α f) : ‖hf.toL2 hρ‖ ^ 2 = (ip ρ α f f).re

theorem IsPoly.isWeakDbar (hf : IsPoly f) : IsWeakDbar (dom (rhoBall n)) f (CH.dbar f)

theorem IsPoly.isClosedL2 (hα : 0 < α) (hf : IsPoly f) (h0 : CH.dbar f = 0) :
    IsClosedL2 (rhoBall n) α f

theorem IsPoly.isAdjointDbar (hα : 0 < α) (hf : IsPoly f) :
    IsAdjointDbar (rhoBall n) α f (CH.dbarStarBall α f)

theorem isCoclosedL2_dbarStarBall (hα : 0 < α) (hw : IsPoly u) :
    IsCoclosedL2 (rhoBall n) α (dbarStarBall α u)

theorem isProj_polyProj (hα : 0 < α) (hf : IsPoly f) :
    IsProj (rhoBall n) α f (polyProj α f)

theorem isCanonical_polyK (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (polyK α f)

theorem ip_canonical_left (hα : 0 < α) (hf : IsPoly f) (hu : IsCanonical (rhoBall n) α g u) :
    ip (rhoBall n) α u f = ip (rhoBall n) α g (polyKstar α f)

theorem IsProj.norm_le_ball (hα : 0 < α) (h : IsProj (rhoBall n) α f p) :
    (ip (rhoBall n) α p p).re ≤ (ip (rhoBall n) α f f).re

theorem exists_isProj_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) :
    ∃ p, IsProj (rhoBall n) α f p

theorem polyK_sub (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyK α (f - g) = polyK α f - polyK α g

theorem IsProj.sub_ball (hα : 0 < α) (h : IsProj (rhoBall n) α f p)
    (h' : IsProj (rhoBall n) α g v) : IsProj (rhoBall n) α (f - g) (p - v)

theorem IsCanonical.sub_ball (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u)
    (h' : IsCanonical (rhoBall n) α g v) : IsCanonical (rhoBall n) α (f - g) (u - v)

theorem IsCanonical.norm_sub_polyK_le (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u)
    (hp : IsPoly p) (h0 : p ∅ = 0) :
    α * (ip (rhoBall n) α (u - polyK α p) (u - polyK α p)).re ≤
      (ip (rhoBall n) α (f - p) (f - p)).re

theorem IsProj.norm_sub_polyProj_le (hα : 0 < α) (h : IsProj (rhoBall n) α f u)
    (hp : IsPoly p) :
    (ip (rhoBall n) α (u - polyProj α p) (u - polyProj α p)).re ≤
      (ip (rhoBall n) α (f - p) (f - p)).re
```
