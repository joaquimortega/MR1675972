/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms

/-!
# Density of the polynomials in `L²_α` of the ball
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH

variable {n : ℕ} {α : ℝ} {f g : Form n}

/-! ### Uniform approximation by polynomials (Stone–Weierstrass) -/

/-- The conjugate of a polynomial in `(z, z̄)` is a polynomial. -/
theorem exists_pev_eq_conj (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ q, ∀ z : Fin n → ℂ, pev q z = conj (pev p z) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C (conj a), fun z ↦ by simp [pev]⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', fun z ↦ ?_⟩
    have h1 := hp' z
    have h2 := hq' z
    simp only [pev, map_add] at h1 h2 ⊢
    rw [h1, h2]
  | mul_X p s hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * MvPolynomial.X s.swap, fun z ↦ ?_⟩
    have h1 := hp' z
    simp only [pev, map_mul, MvPolynomial.eval_X] at h1 ⊢
    rw [h1]
    rcases s with j | j <;> simp

/-- The polynomials in `(z, z̄)` as continuous functions on a set. -/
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
    g ∈ polySubalgebra s ↔ ∃ p, ∀ x : s, g x = pev p x.val := Iff.rfl

/-- Polynomials in `(z, z̄)` approximate continuous functions uniformly on compact sets. -/
theorem exists_pev_approx {s : Set (Fin n → ℂ)} (hs : IsCompact s) {g : (Fin n → ℂ) → ℂ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) : ∃ p, ∀ z ∈ s, ‖g z - pev p z‖ ≤ ε := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have h1 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (𝕜 := ℂ) (polySubalgebra s) (by
      intro x y hxy
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (fun h ↦ hxy (Subtype.ext h))
      refine ⟨fun x : s ↦ x.val j,
        ⟨⟨fun x : s ↦ x.val j, (continuous_apply j).comp continuous_subtypeVal⟩,
        mem_polySubalgebra.2 ⟨MvPolynomial.X (.inl j), fun x ↦ by simp [pev]⟩, rfl⟩, hj⟩)
  let g' : C(s, ℂ) := ⟨fun x ↦ g x, by fun_prop⟩
  have h2 : g' ∈ (polySubalgebra s).topologicalClosure := by rw [h1]; trivial
  obtain ⟨h, hh, hd⟩ := Metric.mem_closure_iff.1 h2 ε hε
  obtain ⟨p, hp⟩ := mem_polySubalgebra.1 hh
  refine ⟨p, fun z hz ↦ ?_⟩
  have h3 := (ContinuousMap.dist_apply_le_dist (f := g') (g := h) ⟨z, hz⟩).trans hd.le
  rw [dist_eq_norm, hp] at h3
  exact h3

/-! ### Approximation in `L²` of the measure `r^{α-1} dm` -/

/-- The measure `(1-|z|²)^{α-1} dm` on the ball. -/
def ballMeasure (n : ℕ) (α : ℝ) : Measure (Fin n → ℂ) :=
  (volume.restrict (dom (rhoBall n))).withDensity
    fun z ↦ ENNReal.ofReal ((-rhoBall n z) ^ (α - 1))

theorem measurable_rpow_rhoBall (β : ℝ) :
    Measurable fun z : Fin n → ℂ ↦ (-rhoBall n z) ^ β :=
  ((contDiff_rhoBall _).continuous.measurable.neg).pow_const β

theorem isFiniteMeasure_ballMeasure (hα : 0 < α) : IsFiniteMeasure (ballMeasure n α) := by
  have h := integrableOn_rpow (isDefining_rhoBall n) hα
  refine ⟨?_⟩
  rw [ballMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h.lintegral_lt_top

theorem ae_mem_ballMeasure : ∀ᵐ z ∂ballMeasure n α, z ∈ dom (rhoBall n) :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_dom (isDefining_rhoBall n)))

/-- Polynomials are dense in `L²(r^{α-1} dm)`. -/
theorem exists_pev_eLpNorm_le (hα : 0 < α) {g : (Fin n → ℂ) → ℂ}
    (hg : MemLp g 2 (ballMeasure n α)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ p, eLpNorm (g - pev p) 2 (ballMeasure n α) ≤ ε := by
  have := isFiniteMeasure_ballMeasure (n := n) hα
  obtain ⟨h, hh, -⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le (by simp)
    (ENNReal.half_pos hε).ne'
  -- `δ μ(1)^{1/2} ≤ ε/2`
  set m : ℝ≥0∞ := ballMeasure n α Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hm : m ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ m * ENNReal.ofReal δ ≤ ε / 2 := by
    have h1 : Tendsto (fun δ : ℝ ↦ m * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 (m * ENNReal.ofReal 0)) :=
      (ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (.inr hm)).mono_left
        nhdsWithin_le_nhds
    rw [ENNReal.ofReal_zero, mul_zero] at h1
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_le_const (ENNReal.half_pos hε)).and
      self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨p, hp⟩ := exists_pev_approx (isDefining_rhoBall n).isBounded.isCompact_closure
    h.continuous hδ
  refine ⟨p, ?_⟩
  have h2 : eLpNorm (⇑h - pev p) 2 (ballMeasure n α) ≤ ε / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := δ) (h.continuous.aestronglyMeasurable.sub
      (contDiff_pev p).continuous.aestronglyMeasurable) ?_).trans hδm
    filter_upwards [ae_mem_ballMeasure] with z hz
    exact hp z (subset_closure hz)
  have h3 : g - pev p = (g - ⇑h) + (⇑h - pev p) := by abel
  rw [h3]
  exact (eLpNorm_add_le (by simp)).trans ((add_le_add hh h2).trans (ENNReal.add_halves ε).le)

theorem memLp_pev (hα : 0 < α) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MemLp (pev p) 2 (ballMeasure n α) := by
  have := isFiniteMeasure_ballMeasure (n := n) hα
  obtain ⟨C, hC⟩ := (isDefining_rhoBall n).isBounded.isCompact_closure.exists_bound_of_continuousOn
    (contDiff_pev p).continuous.continuousOn
  refine .of_bound (contDiff_pev p).continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_ballMeasure] with z hz
  exact hC z (subset_closure hz)

/-! ### The norm of `L²_α` of the ball -/

/-- The real integrand of `(f, f)_α` on the ball. -/
def ballDensity (α : ℝ) (f : Form n) (z : Fin n → ℂ) : ℝ :=
  2 ^ n * (-rhoBall n z) ^ (α - 1) *
    (-rhoBall n z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2)

theorem density_self_rhoBall (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ballDensity α f z := by
  rw [density_rhoBall f f hz, ballDensity]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem ballDensity_nonneg (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    0 ≤ ballDensity α f z := by
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  unfold ballDensity
  positivity

/-- `W(f) ≤ C r^{α-1} |f|²`. -/
theorem ballDensity_le (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    ballDensity α f z ≤ 2 ^ n * (n + 1) * ∑ J, (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 := by
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  have h0 : -rhoBall n z = 1 - ∑ j, ‖z j‖ ^ 2 := by simp [rhoBall]
  have h1 : (0 : ℝ) ≤ ∑ j, ‖z j‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 := sum_norm_wedge_sq_le z (f · z)
  have h5 : -rhoBall n z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2 ≤
      (n + 1) * ∑ J, ‖f J z‖ ^ 2 := by
    have h6 : n * (∑ j, ‖z j‖ ^ 2) * ∑ J, ‖f J z‖ ^ 2 ≤ n * 1 * ∑ J, ‖f J z‖ ^ 2 := by
      gcongr; linarith
    have h7 : -rhoBall n z * ∑ J, ‖f J z‖ ^ 2 ≤ 1 * ∑ J, ‖f J z‖ ^ 2 := by
      gcongr; linarith
    linarith
  rw [ballDensity, ← mul_sum]
  calc _ ≤ 2 ^ n * (-rhoBall n z) ^ (α - 1) * ((n + 1) * ∑ J, ‖f J z‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- `r^{α-1} |f_J|² ≤ W(f)/r`. -/
theorem le_ballDensity (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n))
    (J : Finset (Fin n)) :
    (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 * -rhoBall n z ≤ ballDensity α f z := by
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  have h1 : ‖f J z‖ ^ 2 ≤ ∑ J, ‖f J z‖ ^ 2 :=
    single_le_sum (f := fun J ↦ ‖f J z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)
  have h2 : (0 : ℝ) ≤ ∑ J, ‖wedge z (f · z) J‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc _ = 1 * (-rhoBall n z) ^ (α - 1) * (-rhoBall n z * ‖f J z‖ ^ 2) := by ring
    _ ≤ 2 ^ n * (-rhoBall n z) ^ (α - 1) * (-rhoBall n z * ∑ J, ‖f J z‖ ^ 2) := by gcongr
    _ ≤ _ := by unfold ballDensity; gcongr; linarith

theorem memL2_rhoBall_iff : MemL2 (rhoBall n) α f ↔
    (∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n)))) ∧
      IntegrableOn (ballDensity α f) (dom (rhoBall n)) := by
  have h : IntegrableOn (density (rhoBall n) α f f) (dom (rhoBall n)) ↔
      IntegrableOn (ballDensity α f) (dom (rhoBall n)) := by
    rw [integrableOn_congr_fun (fun z hz ↦ density_self_rhoBall f hz)
      (measurableSet_dom (isDefining_rhoBall n))]
    exact ⟨fun h ↦ by simpa using h.re, fun h ↦ h.ofReal⟩
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h.1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h.2 h2⟩⟩

/-- The constant of `(,)_α`. -/
def ballConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α)

theorem ballConst_pos (n : ℕ) (hα : 0 < α) : 0 < ballConst n α := by
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos hα))

theorem ip_self_rhoBall (f : Form n) : (ip (rhoBall n) α f f).re =
    ballConst n α * ∫ z in dom (rhoBall n), ballDensity α f z := by
  rw [ip, setIntegral_congr_fun (measurableSet_dom (isDefining_rhoBall n))
    fun z hz ↦ density_self_rhoBall f hz]
  rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ballConst]

/-! ### Truncation -/

/-- The cutoff of `f` to `{r > 1/(k+1)}`. -/
def cutoff (k : ℕ) (f : Form n) : Form n := fun J ↦
  {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}.indicator (f J)

theorem cutoff_of_lt {k : ℕ} {z : Fin n → ℂ} (h : 1 / ((k : ℝ) + 1) < -rhoBall n z)
    (f : Form n) (J : Finset (Fin n)) : cutoff k f J z = f J z :=
  Set.indicator_of_mem h _

theorem cutoff_of_not_lt {k : ℕ} {z : Fin n → ℂ} (h : ¬1 / ((k : ℝ) + 1) < -rhoBall n z)
    (f : Form n) (J : Finset (Fin n)) : cutoff k f J z = 0 :=
  Set.indicator_of_notMem h _

theorem measurableSet_cutoff (k : ℕ) :
    MeasurableSet {z : Fin n → ℂ | 1 / ((k : ℝ) + 1) < -rhoBall n z} :=
  measurableSet_lt measurable_const (contDiff_rhoBall _).continuous.measurable.neg

theorem ballDensity_sub_cutoff (k : ℕ) (f : Form n) (z : Fin n → ℂ) :
    ballDensity α (f - cutoff k f) z =
      {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}ᶜ.indicator (ballDensity α f) z := by
  by_cases h : 1 / ((k : ℝ) + 1) < -rhoBall n z
  · have h1 (J) : (f - cutoff k f) J z = 0 := by
      rw [Pi.sub_apply, Pi.sub_apply, cutoff_of_lt h, sub_self]
    rw [Set.indicator_of_notMem (by simpa using h)]
    simp [ballDensity, h1, wedge]
  · have h1 (J) : (f - cutoff k f) J z = f J z := by
      rw [Pi.sub_apply, Pi.sub_apply, cutoff_of_not_lt h, sub_zero]
    rw [Set.indicator_of_mem (by simpa using h)]
    simp only [ballDensity, h1]

theorem ballDensity_cutoff (k : ℕ) (f : Form n) (z : Fin n → ℂ) :
    ballDensity α (cutoff k f) z =
      {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}.indicator (ballDensity α f) z := by
  by_cases h : 1 / ((k : ℝ) + 1) < -rhoBall n z
  · have h1 (J) : cutoff k f J z = f J z := cutoff_of_lt h f J
    rw [Set.indicator_of_mem (by simpa using h)]
    simp only [ballDensity, h1]
  · have h1 (J) : cutoff k f J z = 0 := cutoff_of_not_lt h f J
    rw [Set.indicator_of_notMem (by simpa using h)]
    simp [ballDensity, h1, wedge]

theorem memL2_cutoff (hf : MemL2 (rhoBall n) α f) (k : ℕ) :
    MemL2 (rhoBall n) α (cutoff k f) := by
  rw [memL2_rhoBall_iff] at hf ⊢
  refine ⟨fun J ↦ (hf.1 J).indicator (measurableSet_cutoff k), ?_⟩
  have h : ballDensity α (cutoff k f) =
      {z | 1 / ((k : ℝ) + 1) < -rhoBall n z}.indicator (ballDensity α f) :=
    funext (ballDensity_cutoff k f)
  rw [h]
  exact hf.2.indicator (measurableSet_cutoff k)

theorem tendsto_cutoff (hf : MemL2 (rhoBall n) α f) :
    Tendsto (fun k ↦ (ip (rhoBall n) α (f - cutoff k f) (f - cutoff k f)).re) atTop (𝓝 0) := by
  have hf' := (memL2_rhoBall_iff.1 hf).2
  have h1 : Tendsto (fun k : ℕ ↦ ∫ z in dom (rhoBall n), ballDensity α (f - cutoff k f) z) atTop
      (𝓝 (∫ _ in dom (rhoBall n), (0 : ℝ))) := by
    simp only [ballDensity_sub_cutoff]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖ballDensity α f z‖)
      (fun k ↦ (hf'.aestronglyMeasurable.indicator (measurableSet_cutoff k).compl))
      hf'.norm (fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_dom (isDefining_rhoBall n))] with _ hz
    have hr := neg_pos.2 (Set.mem_ofPred_eq ▸ hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr]
      with k hk
    rw [Set.indicator_of_notMem (by simpa using hk)]
  simp only [ip_self_rhoBall]
  simpa using h1.const_mul (ballConst n α)

/-- The coefficients of a truncated form are in `L²(r^{α-1} dm)`. -/
theorem memLp_cutoff (hf : MemL2 (rhoBall n) α f) (k : ℕ) (J : Finset (Fin n)) :
    MemLp (cutoff k f J) 2 (ballMeasure n α) := by
  have hc := memL2_rhoBall_iff.1 (memL2_cutoff hf k)
  have hD := measurableSet_dom (isDefining_rhoBall n)
  refine (memLp_two_iff_integrable_sq_norm
    ((hc.1 J).mono_ac (withDensity_absolutelyContinuous _ _))).2 ?_
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_rpow_rhoBall _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hc.2.const_mul ((k : ℝ) + 1)).mono' ?_ ?_
  · exact (measurable_rpow_rhoBall _).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul
      ((hc.1 J).norm.pow 2)
  · filter_upwards [ae_restrict_mem hD] with z hz
    have hr : 0 < -rhoBall n z := neg_pos.2 hz
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h0 : 0 ≤ (-rhoBall n z) ^ (α - 1) * ‖cutoff k f J z‖ ^ 2 := by positivity
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Real.norm_of_nonneg h0]
    by_cases h : 1 / ((k : ℝ) + 1) < -rhoBall n z
    · have h1 := le_ballDensity (α := α) (cutoff k f) hz J
      have h2 : 1 ≤ ((k : ℝ) + 1) * -rhoBall n z := by
        rw [div_lt_iff₀ hk] at h; linarith
      calc _ ≤ (-rhoBall n z) ^ (α - 1) * ‖cutoff k f J z‖ ^ 2 *
            (((k : ℝ) + 1) * -rhoBall n z) := le_mul_of_one_le_right h0 h2
        _ = ((k : ℝ) + 1) * ((-rhoBall n z) ^ (α - 1) * ‖cutoff k f J z‖ ^ 2 *
            -rhoBall n z) := by ring
        _ ≤ _ := by gcongr
    · have h1 : cutoff k f J z = 0 := cutoff_of_not_lt h f J
      rw [h1, norm_zero]
      have := ballDensity_nonneg (α := α) (cutoff k f) hz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity

/-- `∫_D r^{α-1}|u|² dm` is the square of the norm in `L²(r^{α-1} dm)`. -/
theorem setIntegral_rpow_mul_sq (u : (Fin n → ℂ) → ℂ) :
    ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (α - 1) * ‖u z‖ ^ 2 =
      ∫ z, ‖u z‖ ^ 2 ∂ballMeasure n α := by
  unfold ballMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_rpow_rhoBall _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_dom (isDefining_rhoBall n)) fun z hz ↦ ?_
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]

theorem integrableOn_rpow_mul_sq {u : (Fin n → ℂ) → ℂ} (hu : MemLp u 2 (ballMeasure n α)) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 1) * ‖u z‖ ^ 2) (dom (rhoBall n)) := by
  have h1 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  unfold ballMeasure at h1
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_rpow_rhoBall _).ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  refine IntegrableOn.congr_fun h1 (fun z hz ↦ ?_)
    (measurableSet_dom (isDefining_rhoBall n))
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), smul_eq_mul]

/-- The norm of `L²_α` is dominated by the norm of `L²(r^{α-1} dm)`. -/
theorem ip_self_le_of_eLpNorm (hα : 0 < α) (hf : ∀ J, MemLp (f J) 2 (ballMeasure n α)) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ J, eLpNorm (f J) 2 (ballMeasure n α) ≤ ENNReal.ofReal δ) :
    (ip (rhoBall n) α f f).re ≤
      ballConst n α * (2 ^ n * (n + 1) * (2 ^ n * δ ^ 2)) := by
  have hD := measurableSet_dom (isDefining_rhoBall n)
  have hval (J) : ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 ≤ δ ^ 2 := by
    rw [setIntegral_rpow_mul_sq]
    have h1 : lpNorm (f J) 2 (ballMeasure n α) ≤ δ := by
      rw [← toReal_eLpNorm]
      exact ENNReal.toReal_le_of_le_ofReal hδ (h J)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp)
      (hf J).aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1
    rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h1
    exact (Real.sqrt_le_left hδ).1 h1
  have h1 : ∫ z in dom (rhoBall n), ballDensity α f z ≤ 2 ^ n * (n + 1) * (2 ^ n * δ ^ 2) := by
    calc ∫ z in dom (rhoBall n), ballDensity α f z
        ≤ ∫ z in dom (rhoBall n), 2 ^ n * (n + 1) *
            ∑ J, (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · filter_upwards [ae_restrict_mem hD] with z hz using ballDensity_nonneg f hz
          · exact (integrable_finsetSum _ fun J _ ↦
              integrableOn_rpow_mul_sq (hf J)).const_mul _
          · filter_upwards [ae_restrict_mem hD] with z hz using ballDensity_le f hz
      _ = 2 ^ n * (n + 1) *
            ∑ J, ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (α - 1) * ‖f J z‖ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum _ fun J _ ↦ integrableOn_rpow_mul_sq (hf J)]
      _ ≤ 2 ^ n * (n + 1) * ∑ _J : Finset (Fin n), δ ^ 2 := by
          gcongr with J; exact hval J
      _ = _ := by simp
  rw [ip_self_rhoBall]
  exact mul_le_mul_of_nonneg_left h1 (ballConst_pos n hα).le

/-- Polynomial forms are dense in `L²_α`; the approximation keeps the vanishing components. -/
theorem exists_poly_approx (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, IsPoly p ∧ (∀ J, f J = 0 → p J = 0) ∧ (ip (rhoBall n) α (f - p) (f - p)).re < ε := by
  have hρ := isDefining_rhoBall n
  obtain ⟨k, hk⟩ := ((tendsto_cutoff hf).eventually_lt_const
    (show 0 < ε / 4 by positivity)).exists
  -- choice of `δ`
  set C : ℝ := ballConst n α * (2 ^ n * (n + 1) * 2 ^ n)
  have hC : 0 < C := mul_pos (ballConst_pos n hα) (by positivity)
  set δ : ℝ := √(ε / (8 * C))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : C * δ ^ 2 = ε / 8 := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have h1 (J : Finset (Fin n)) : ∃ P, (f J = 0 → P = 0) ∧
      eLpNorm (cutoff k f J - pev P) 2 (ballMeasure n α) ≤ ENNReal.ofReal δ := by
    by_cases h0 : f J = 0
    · refine ⟨0, fun _ ↦ rfl, ?_⟩
      have h2 : cutoff k f J - pev 0 = 0 := by
        ext z; simp [cutoff, h0, pev]
      rw [h2, eLpNorm_zero]; exact zero_le
    · obtain ⟨P, hP⟩ := exists_pev_eLpNorm_le hα (memLp_cutoff hf k J)
        (ε := ENNReal.ofReal δ) (by simpa using hδ)
      exact ⟨P, fun h ↦ absurd h h0, hP⟩
  choose P hP0 hP using h1
  have hpoly : IsPoly (toForm P) := ⟨P, rfl⟩
  refine ⟨toForm P, hpoly, fun J hJ ↦ by ext z; simp [toForm, hP0 J hJ, pev], ?_⟩
  have hc := memL2_cutoff hf k
  have h2 : (ip (rhoBall n) α (cutoff k f - toForm P) (cutoff k f - toForm P)).re ≤ ε / 8 := by
    have hmem (J) : MemLp ((cutoff k f - toForm P) J) 2 (ballMeasure n α) :=
      (memLp_cutoff hf k J).sub (memLp_pev hα (P J))
    refine (ip_self_le_of_eLpNorm hα hmem hδ.le hP).trans_eq ?_
    rw [← hδ2]; ring
  -- the triangle inequality in the Hilbert space
  have hnorm {g : Form n} (hg : MemL2 (rhoBall n) α g) :
      ‖hg.toL2 hρ‖ ^ 2 = (ip (rhoBall n) α g g).re := by
    rw [← norm_toL2_sq hρ hα hg, Complex.ofReal_re]
  have hp := hpoly.memL2 hα
  rw [← hnorm (hf.sub hρ hp)]
  rw [← hnorm (hf.sub hρ hc)] at hk
  rw [← hnorm (hc.sub hρ hp)] at h2
  have h3 : (hf.sub hρ hp).toL2 hρ = (hf.sub hρ hc).toL2 hρ + (hc.sub hρ hp).toL2 hρ := by
    rw [toL2_sub hρ hf hp, toL2_sub hρ hf hc, toL2_sub hρ hc hp]; abel
  rw [h3]
  have h4 := norm_add_le ((hf.sub hρ hc).toL2 hρ) ((hc.sub hρ hp).toL2 hρ)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖(hf.sub hρ hc).toL2 hρ‖ - ‖(hc.sub hρ hp).toL2 hρ‖)]

end CH
