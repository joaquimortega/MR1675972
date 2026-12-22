/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Level
public import CanonicalHomotopy.Adjoint

/-!
# Existence of the measure `σ₀`

For every defining function the normalized Lebesgue measures of the shells `{0 < -ρ < ε}` converge;
see `blueprint/M12_Boundary.md`, section 3.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology CompactlySupported

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-- `∑ ∂ψ_j/∂z̄_j` is continuous for smooth `ψ_j`. -/
theorem continuous_sum_dzbar {ψ : Fin n → (Fin n → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    Continuous fun z ↦ ∑ j, dzbar j (ψ j) z :=
  continuous_finsetSum _ fun j _ ↦ (contDiff_dzbar (m := ∞) (hψ j) (by simp)).continuous

/-- `∑ ψ_j ∂ρ/∂z̄_j` is continuous for smooth `ψ_j`. -/
theorem continuous_sum_mul_dbarRho (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) : Continuous fun z ↦ ∑ j, ψ j z * dbarRho ρ z j :=
  continuous_finsetSum _ fun j _ ↦ (hψ j).continuous.mul (contDiff_dbarRho hρ.contDiff j).continuous

private theorem sum_conj_dbarRho_mul (z : Fin n → ℂ) :
    ∑ j, conj (dbarRho ρ z j) * dbarRho ρ z j =
      ((∑ j, ‖dbarRho ρ z j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun j _ ↦ Complex.conj_mul' _

/-- Integration by parts in the direction of `∂̄ρ`: for `h' = k`, `h = 0` near `(-∞, 0]`. -/
theorem integral_comp_rho_mul (hρ : IsDefining ρ) {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t)
    (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ≤ δ, h t = 0)
    {ψ : Fin n → (Fin n → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    ∫ z in dom ρ, (k (-ρ z) : ℂ) * ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, (h (-ρ z) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  have hk0 : ∀ t ≤ δ, k t = 0 := by
    intro t ht
    have h1 : HasDerivWithinAt h 0 (Iic t) t :=
      (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr (fun s hs ↦ h0 s (le_trans hs ht)) (h0 t ht)
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ (hh t).hasDerivWithinAt h1
  have hhc : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hh t).differentiableAt, by rwa [show deriv h = k from
      funext fun t ↦ (hh t).deriv]⟩
  obtain ⟨a1, a2, a3⟩ := isTest_comp_rho hρ hhc hδ h0 (by simp)
  obtain ⟨b1, b2, b3⟩ := isTest_comp_rho hρ (contDiff_zero.2 hk) hδ hk0 (by simp)
  have ha (j : Fin n) := (contDiff_dbarRho hρ.contDiff j).continuous
  have hdψ (j : Fin n) : Continuous (dzbar j (ψ j)) :=
    (contDiff_dzbar (m := ∞) (hψ j) (by simp)).continuous
  have i1 (j : Fin n) : Integrable fun z ↦ ((h (-ρ z) : ℝ) : ℂ) * dzbar j (ψ j) z :=
    (a1.continuous.mul (hdψ j)).integrable_of_hasCompactSupport a2.mul_right
  have i2 (j : Fin n) : Integrable fun z ↦ ((k (-ρ z) : ℝ) : ℂ) * (ψ j z * dbarRho ρ z j) :=
    (b1.continuous.mul ((hψ j).continuous.mul (ha j))).integrable_of_hasCompactSupport b2.mul_right
  have key (j : Fin n) : ∫ z, ((k (-ρ z) : ℝ) : ℂ) * (ψ j z * dbarRho ρ z j) =
      ∫ z, ((h (-ρ z) : ℝ) : ℂ) * dzbar j (ψ j) z := by
    have key0 := integral_dzbar_eq_zero (a1.mul ((hψ j).of_le (by simp))) a2.mul_right j
    have e (z : Fin n → ℂ) : dzbar j (fun w ↦ ((h (-ρ w) : ℝ) : ℂ) * ψ j w) z =
        ((h (-ρ z) : ℝ) : ℂ) * dzbar j (ψ j) z -
          ((k (-ρ z) : ℝ) : ℂ) * (ψ j z * dbarRho ρ z j) := by
      rw [dzbar_mul (a1.differentiable one_ne_zero z) ((hψ j).differentiable (by simp) z),
        dzbar_ofReal_comp (φ := fun r ↦ h (-r)) (φ' := -k (-ρ z)) (by
          simpa [Function.comp_def] using (hh (-ρ z)).comp (ρ z) (hasDerivAt_neg (ρ z)))
          (hρ.contDiff.differentiable (by simp) z)]
      simp only [dbarRho]; push_cast; ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_sub (i1 j) (i2 j),
      sub_eq_zero] at key0
    exact key0.symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_]
  · simp only [mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ i2 j, integral_finsetSum _ fun j _ ↦ i1 j]
    exact sum_congr rfl fun j _ ↦ key j
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (a3 h), zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (b3 h), zero_mul]

/-- Dominated convergence for the primitives of the cut-offs. -/
private theorem existence_tendsto_integral_primitive (hρ : IsDefining ρ) {k : ℕ → ℝ → ℝ}
    {K : ℝ → ℝ} (hk : ∀ m, Continuous (k m)) (hk0 : ∀ m t, 0 < t → 0 ≤ k m t)
    (hkK : ∀ m t, 0 < t → k m t ≤ K t)
    (hlim : ∀ t, 0 < t → Tendsto (fun m ↦ k m t) atTop (𝓝 (K t)))
    (hKi : ∀ T, 0 ≤ T → IntervalIntegrable K volume 0 T) {Q : (Fin n → ℂ) → ℂ}
    (hQc : Continuous Q) :
    Tendsto (fun m ↦ ∫ z in dom ρ, ((∫ s in 0..-ρ z, k m s : ℝ) : ℂ) * Q z) atTop
      (𝓝 (∫ z in dom ρ, ((∫ s in 0..-ρ z, K s : ℝ) : ℂ) * Q z)) := by
  obtain ⟨N, hN⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  have hD := measurableSet_dom hρ
  have := isFiniteMeasure_restrict_dom hρ
  have hρc := hρ.contDiff.continuous
  set H : ℕ → ℝ → ℝ := fun m t ↦ ∫ s in 0..t, k m s
  have hHc (m) : Continuous (H m) := continuous_iff_continuousAt.2 fun t ↦
    ((hk m).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  have hK0 (t : ℝ) (ht : 0 < t) : 0 ≤ K t :=
    ge_of_tendsto' (hlim t ht) fun m ↦ hk0 m t ht
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (∫ s in 0..T, K s) * N)
    (fun m ↦ ((Complex.continuous_ofReal.comp ((hHc m).comp hρc.neg)).mul
      hQc).aestronglyMeasurable) (integrable_const _) (fun m ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem hD] with z hz
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    have hzT := hT z (subset_closure hz)
    have h1 : 0 ≤ H m (-ρ z) := by
      have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (f := fun _ ↦ (0 : ℝ))
        (g := k m) hz0.le intervalIntegrable_const ((hk m).intervalIntegrable _ _)
        fun s hs ↦ hk0 m s hs.1
      simpa using this
    have h2 : H m (-ρ z) ≤ ∫ s in 0..-ρ z, K s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hz0.le ((hk m).intervalIntegrable _ _)
        (hKi _ hz0.le) fun s hs ↦ hkK m s hs.1
    have h3 : ∫ s in 0..-ρ z, K s ≤ ∫ s in 0..T, K s := by
      refine intervalIntegral.integral_mono_interval le_rfl hz0.le hzT ?_ (hKi _ hT0.le)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hK0 s hs.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
    exact mul_le_mul (h2.trans h3) (hN z (subset_closure hz)) (norm_nonneg _)
      (h1.trans (h2.trans h3))
  · filter_upwards [ae_restrict_mem hD] with z hz
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    refine ((Complex.continuous_ofReal.tendsto _).comp ?_).mul_const _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence K
      (Eventually.of_forall fun m ↦ (hk m).aestronglyMeasurable)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun s hs ↦ ?_) (hKi _ hz0.le)
      (Eventually.of_forall fun s hs ↦ ?_)
    · rw [uIoc_of_le hz0.le] at hs
      rw [Real.norm_of_nonneg (hk0 m s hs.1)]
      exact hkK m s hs.1
    · rw [uIoc_of_le hz0.le] at hs
      exact hlim s hs.1

/-- The formula of `integral_comp_rho_mul` in the limit: `h(t) = ∫₀ᵗ K`, where `K` is the limit of
continuous functions `k m` that vanish near `(-∞, 0]`. -/
theorem integral_comp_rho_mul_of_tendsto (hρ : IsDefining ρ) {k : ℕ → ℝ → ℝ} {K : ℝ → ℝ}
    (hk : ∀ m, Continuous (k m)) (h0 : ∀ m, ∃ δ, 0 < δ ∧ ∀ t ≤ δ, k m t = 0)
    (hk0 : ∀ m t, 0 < t → 0 ≤ k m t) (hkK : ∀ m t, 0 < t → k m t ≤ K t)
    (hlim : ∀ t, 0 < t → Tendsto (fun m ↦ k m t) atTop (𝓝 (K t)))
    (hKi : ∀ T, 0 ≤ T → IntervalIntegrable K volume 0 T)
    (hKD : IntegrableOn (fun z ↦ K (-ρ z)) (dom ρ))
    {ψ : Fin n → (Fin n → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    ∫ z in dom ρ, (K (-ρ z) : ℂ) * ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, ((∫ s in 0..-ρ z, K s : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  set S : (Fin n → ℂ) → ℂ := fun z ↦ ∑ j, ψ j z * dbarRho ρ z j
  set Q : (Fin n → ℂ) → ℂ := fun z ↦ ∑ j, dzbar j (ψ j) z
  have hSc : Continuous S := continuous_finsetSum _ fun j _ ↦ (hψ j).continuous.mul
    (contDiff_dbarRho hρ.contDiff j).continuous
  have hQc : Continuous Q := continuous_sum_dzbar hψ
  obtain ⟨M, hM⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hSc.continuousOn
  have hD := measurableSet_dom hρ
  have := isFiniteMeasure_restrict_dom hρ
  set H : ℕ → ℝ → ℝ := fun m t ↦ ∫ s in 0..t, k m s
  have hHd (m t) : HasDerivAt (H m) (k m t) t :=
    (hk m).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have key (m) : ∫ z in dom ρ, (k m (-ρ z) : ℂ) * S z = ∫ z in dom ρ, (H m (-ρ z) : ℂ) * Q z := by
    obtain ⟨δ, hδ, hkδ⟩ := h0 m
    refine integral_comp_rho_mul hρ (hHd m) (hk m) hδ (fun t ht ↦ ?_) hψ
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ hkδ s ?_)
    exact hs.2.trans (max_le hδ.le ht)
  have hK0 (t : ℝ) (ht : 0 < t) : 0 ≤ K t :=
    ge_of_tendsto' (hlim t ht) fun m ↦ hk0 m t ht
  have hρc := hρ.contDiff.continuous
  have l1 : Tendsto (fun m ↦ ∫ z in dom ρ, (k m (-ρ z) : ℂ) * S z) atTop
      (𝓝 (∫ z in dom ρ, (K (-ρ z) : ℂ) * S z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ K (-ρ z) * M)
      (fun m ↦ ((Complex.continuous_ofReal.comp ((hk m).comp hρc.neg)).mul
        hSc).aestronglyMeasurable) (hKD.mul_const M) (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hD] with z hz
      have hz0 : 0 < -ρ z := neg_pos.2 hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 m _ hz0)]
      exact mul_le_mul (hkK m _ hz0) (hM z (subset_closure hz)) (norm_nonneg _) (hK0 _ hz0)
    · filter_upwards [ae_restrict_mem hD] with z hz
      exact ((Complex.continuous_ofReal.tendsto _).comp (hlim _ (neg_pos.2 hz))).mul_const _
  have l2 : Tendsto (fun m ↦ ∫ z in dom ρ, (H m (-ρ z) : ℂ) * Q z) atTop
      (𝓝 (∫ z in dom ρ, ((∫ s in 0..-ρ z, K s : ℝ) : ℂ) * Q z)) :=
    existence_tendsto_integral_primitive hρ hk hk0 hkK hlim hKi hQc
  exact tendsto_nhds_unique l1 (l2.congr fun m ↦ (key m).symm)

/-- The trapezoidal cut-offs of the shell tend to `ε⁻¹ 1_{(0, ε)}` on `(0, ∞)`. -/
private theorem existence_tendsto_cutoff {ε t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ ↦ ε⁻¹ * max 0 (min 1 (min ((m + 1) * t - 1) ((m + 1) * (ε - t))))) atTop
      (𝓝 ((Ioo 0 ε).indicator (fun _ ↦ ε⁻¹) t)) := by
  by_cases h : t < ε
  · rw [indicator_of_mem (show t ∈ Ioo 0 ε from ⟨ht, h⟩)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / t) (1 / (ε - t)))
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 2 / t < m + 1 := by linarith [le_max_left (2 / t) (1 / (ε - t))]
    have h2 : 1 / (ε - t) < m + 1 := by linarith [le_max_right (2 / t) (1 / (ε - t))]
    rw [div_lt_iff₀ ht] at h1
    rw [div_lt_iff₀ (sub_pos.2 h)] at h2
    have h3 : 1 ≤ min ((m + 1) * t - 1) ((m + 1) * (ε - t)) :=
      le_min (by linarith) h2.le
    simp only [min_eq_left h3, max_eq_right zero_le_one, mul_one]
  · rw [indicator_of_notMem (show t ∉ Ioo 0 ε from fun h' ↦ h h'.2)]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have h1 : min ((m + 1) * t - 1) ((m + 1) * (ε - t)) ≤ 0 :=
      min_le_iff.2 (Or.inr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [not_lt.1 h])))
    rw [max_eq_left ((min_le_right _ _).trans h1), mul_zero]

private theorem existence_integral_indicator_Ioo {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∫ s in 0..t, (Ioo 0 ε).indicator (fun _ ↦ ε⁻¹) s = min (t / ε) 1 := by
  have h1 : Ioo 0 ε ∩ Ioc 0 t =ᵐ[volume] Ioc 0 (min t ε) := by
    have h2 : Ioo 0 ε ∩ Ioc 0 t =ᵐ[volume] (Ioc 0 ε ∩ Ioc 0 t : Set ℝ) :=
      ae_eq_set_inter Ioo_ae_eq_Ioc (by rfl)
    rwa [Set.Ioc_inter_Ioc, max_self, min_comm] at h2
  rw [intervalIntegral.integral_of_le ht.le, setIntegral_indicator measurableSet_Ioo,
    Set.inter_comm, setIntegral_congr_set h1, setIntegral_const,
    Real.volume_real_Ioc_of_le (le_min ht.le hε.le), sub_zero, smul_eq_mul,
    ← div_eq_mul_inv, ← min_div_div_right hε.le, div_self hε.ne']

/-- The same formula for the shells: `h = min(t/ε, 1)`, `k = ε⁻¹ 1_{(0,ε)}`. -/
theorem integral_shell_mul (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ)⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, ((min (-ρ z / ε) 1 : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  set K : ℝ → ℝ := (Ioo 0 ε).indicator fun _ ↦ ε⁻¹ with hK
  set k : ℕ → ℝ → ℝ := fun m s ↦
    ε⁻¹ * max 0 (min 1 (min ((m + 1) * s - 1) ((m + 1) * (ε - s)))) with hk
  have hεi : 0 ≤ ε⁻¹ := (inv_pos.2 hε).le
  have hk1 (m s) : k m s ≤ ε⁻¹ :=
    mul_le_of_le_one_right hεi (max_le zero_le_one (min_le_left _ _))
  have hkz (m : ℕ) (s : ℝ) (h : (m + 1) * s - 1 ≤ 0 ∨ (m + 1) * (ε - s) ≤ 0) : k m s = 0 := by
    have : min ((m + 1) * s - 1) ((m + 1) * (ε - s)) ≤ 0 := min_le_iff.2 h
    simp only [hk, max_eq_left ((min_le_right _ _).trans this), mul_zero]
  have hKm : Measurable K := measurable_const.indicator measurableSet_Ioo
  have hKle (s) : ‖K s‖ ≤ ε⁻¹ := by
    rw [hK]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg hεi]
  have hρc := hρ.contDiff.continuous
  have := isFiniteMeasure_restrict_dom hρ
  have key := integral_comp_rho_mul_of_tendsto (K := K) (k := k) hρ (fun m ↦ by fun_prop)
    (fun m ↦ ⟨1 / (m + 1), by positivity, fun t ht ↦ hkz m t (Or.inl (by
      rw [le_div_iff₀ (by positivity)] at ht; linarith))⟩)
    (fun m t _ ↦ mul_nonneg hεi (le_max_left _ _)) (fun m t ht ↦ ?_) (fun t ht ↦ ?_)
    (fun T _ ↦ ?_) ?_ hψ
  rotate_left
  · by_cases h : t < ε
    · rw [hK, indicator_of_mem (show t ∈ Ioo 0 ε from ⟨ht, h⟩)]
      exact hk1 m t
    · rw [hK, indicator_of_notMem (show t ∉ Ioo 0 ε from fun h' ↦ h h'.2),
        hkz m t (Or.inr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [not_lt.1 h])))]
  · exact hK ▸ existence_tendsto_cutoff ht
  · exact (intervalIntegrable_const (c := ε⁻¹)).mono_fun' hKm.aestronglyMeasurable
      (Eventually.of_forall hKle)
  · exact Integrable.of_bound (hKm.comp hρc.neg.measurable).aestronglyMeasurable ε⁻¹
      (Eventually.of_forall fun z ↦ hKle _)
  have hsub : {z | -ε < ρ z ∧ ρ z < 0} ⊆ dom ρ := fun z hz ↦ hz.2
  have hSm : MeasurableSet {z | -ε < ρ z ∧ ρ z < 0} :=
    ((isOpen_lt continuous_const hρc).inter (isOpen_lt hρc continuous_const)).measurableSet
  rw [← integral_const_mul, ← inter_eq_self_of_subset_right hsub,
    ← setIntegral_indicator hSm]
  refine (setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ ?_).trans (key.trans
    (setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ ?_))
  · have hz0 : 0 < -ρ z := neg_pos.2 hz
    by_cases h : -ρ z < ε
    · rw [indicator_of_mem (show z ∈ {z | -ε < ρ z ∧ ρ z < 0} from ⟨by linarith, hz⟩), hK,
        indicator_of_mem (show -ρ z ∈ Ioo 0 ε from ⟨hz0, h⟩), Complex.ofReal_inv]
    · rw [indicator_of_notMem (show z ∉ {z | -ε < ρ z ∧ ρ z < 0} from fun h' ↦ h (by
        linarith [h'.1])), hK, indicator_of_notMem (show -ρ z ∉ Ioo 0 ε from fun h' ↦ h h'.2),
        Complex.ofReal_zero, zero_mul]
  · rw [hK, existence_integral_indicator_Ioo hε (neg_pos.2 hz)]

/-- The divergence theorem for shells: the limit exists. -/
theorem tendsto_shell_mul (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ *
      ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, ∑ j, ψ j z * dbarRho ρ z j) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, ∑ j, dzbar j (ψ j) z)) := by
  have hQc : Continuous fun z ↦ ∑ j, dzbar j (ψ j) z := continuous_sum_dzbar hψ
  obtain ⟨N, hN⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hQc.continuousOn
  have := isFiniteMeasure_restrict_dom hρ
  have hρc := hρ.contDiff.continuous
  have h : Tendsto (fun ε : ℝ ↦ ∫ z in dom ρ,
      ((min (-ρ z / ε) 1 : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, ∑ j, dzbar j (ψ j) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ N)
      (Eventually.of_forall fun ε ↦ ?_) ?_ (integrable_const _) ?_
    · exact ((Complex.continuous_ofReal.comp ((hρc.neg.div_const _).min continuous_const)).mul
        hQc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
      have h0 : 0 ≤ min (-ρ z / ε) 1 := le_min (div_pos (neg_pos.2 hz) hε).le zero_le_one
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)).trans
        (hN z (subset_closure hz))
    · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hz)] with ε hε
      rw [min_eq_right ((one_le_div hε.1).2 hε.2.le), Complex.ofReal_one, one_mul]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_shell_mul hρ hψ hε).symm

/-- A smooth function is `∑ ψ_j ∂ρ/∂z̄_j` near `∂D`. -/
theorem exists_eq_sum_mul_dbarRho (hρ : IsDefining ρ) {φ : (Fin n → ℂ) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ∃ ψ : Fin n → (Fin n → ℂ) → ℂ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
      ∃ δ, 0 < δ ∧ ∀ z, -δ < ρ z → ρ z < 0 → φ z = ∑ j, ψ j z * dbarRho ρ z j := by
  obtain ⟨c, hc, hcle⟩ := exists_le_normSq_dbarRho hρ
  set g : ℝ → ℝ := fun s ↦ Real.smoothTransition (4 * s / c - 1) / s with hg
  have hgc : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun s ↦ ?_
    rcases lt_or_ge s (c / 4) with hs | hs
    · have : g =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hs] with r hr
        have h1 : 4 * r / c - 1 ≤ 0 := by
          have : r < c / 4 := hr
          rw [sub_nonpos, div_le_one hc]; linarith
        simp only [hg, Real.smoothTransition.zero_of_nonpos h1, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)).div contDiffAt_id
        (lt_of_lt_of_le (by positivity) hs).ne'
  set A : (Fin n → ℂ) → ℝ := fun z ↦ ∑ j, ‖dbarRho ρ z j‖ ^ 2
  have ha := contDiff_dbarRho hρ.contDiff
  have hAc : ContDiff ℝ ∞ A := ContDiff.sum fun j _ ↦ (ha j).norm_sq ℝ
  refine ⟨fun j z ↦ φ z * conj (dbarRho ρ z j) * (g (A z) : ℂ), fun j ↦
    (hφ.mul (Complex.conjCLE.contDiff.comp (ha j))).mul
      (Complex.ofRealCLM.contDiff.comp (hgc.comp hAc)), c / 2, by positivity, fun z h1 h2 ↦ ?_⟩
  have hAz : c / 2 ≤ A z := by
    have : c ≤ A z + -ρ z := hcle z (subset_closure h2)
    linarith
  have hA0 : A z ≠ 0 := (lt_of_lt_of_le (by positivity) hAz).ne'
  have hgA : g (A z) = (A z)⁻¹ := by
    have h3 : 1 ≤ 4 * A z / c - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith
    simp only [hg, Real.smoothTransition.one_of_one_le h3, one_div]
  have hsum : (A z : ℂ) = ∑ j, conj (dbarRho ρ z j) * dbarRho ρ z j :=
    (sum_conj_dbarRho_mul z).symm
  have e : ∑ j, φ z * conj (dbarRho ρ z j) * (g (A z) : ℂ) * dbarRho ρ z j =
      φ z * (g (A z) : ℂ) * (A z : ℂ) := by
    rw [hsum, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e, hgA, Complex.ofReal_inv, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.2 hA0)]

/-- The volume of the shells is `O(ε)`. -/
theorem exists_volume_shell_le (hρ : IsDefining ρ) :
    ∃ C, ∀ ε, 0 < ε → volume.real {z | -ε < ρ z ∧ ρ z < 0} ≤ C * ε := by
  obtain ⟨c, hc, hcle⟩ := exists_le_normSq_dbarRho hρ
  have ha := contDiff_dbarRho hρ.contDiff
  set ψ : Fin n → (Fin n → ℂ) → ℂ := fun j z ↦ conj (dbarRho ρ z j)
  have hψ (j : Fin n) : ContDiff ℝ ∞ (ψ j) := Complex.conjCLE.contDiff.comp (ha j)
  have hQc : Continuous fun z ↦ ∑ j, dzbar j (ψ j) z := continuous_sum_dzbar hψ
  obtain ⟨N, hN⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hQc.continuousOn
  set V := volume.real (dom ρ)
  refine ⟨(max N 0 * V + V) / c, fun ε hε ↦ ?_⟩
  set S := {z | -ε < ρ z ∧ ρ z < 0} with hS
  have hρc := hρ.contDiff.continuous
  have hSm : MeasurableSet S :=
    ((isOpen_lt continuous_const hρc).inter (isOpen_lt hρc continuous_const)).measurableSet
  have hsub : S ⊆ dom ρ := fun z hz ↦ hz.2
  have hSfin : volume S < ⊤ := (measure_mono hsub).trans_lt (volume_dom_lt_top hρ)
  have hSV : volume.real S ≤ V := measureReal_mono hsub (volume_dom_lt_top hρ).ne
  set A : (Fin n → ℂ) → ℝ := fun z ↦ ∑ j, ‖dbarRho ρ z j‖ ^ 2
  have hAc : Continuous A := continuous_finsetSum _ fun j _ ↦ (ha j).continuous.norm.pow 2
  have hAi : IntegrableOn A S :=
    (hAc.continuousOn.integrableOn_compact (isCompact_closure_dom hρ)).mono_set
      (hsub.trans subset_closure)
  have hsum (z : Fin n → ℂ) : ∑ j, ψ j z * dbarRho ρ z j = (A z : ℂ) :=
    sum_conj_dbarRho_mul z
  have h1 : ε⁻¹ * ∫ z in S, A z ≤ max N 0 * V := by
    have h2 := integral_shell_mul hρ hψ hε
    rw [← hS] at h2
    simp_rw [hsum] at h2
    rw [integral_complex_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
    refine norm_setIntegral_le_of_norm_le_const (volume_dom_lt_top hρ) fun z hz ↦ ?_
    have h0 : 0 ≤ min (-ρ z / ε) 1 := le_min (div_pos (neg_pos.2 hz) hε).le zero_le_one
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)).trans
      ((hN z (subset_closure hz)).trans (le_max_left _ _))
  rw [inv_mul_le_iff₀ hε] at h1
  have h3 : ∫ _ in S, c ≤ ∫ z in S, (A z + ε) := by
    refine setIntegral_mono_on (integrableOn_const hSfin.ne)
      (hAi.add (integrableOn_const hSfin.ne)) hSm fun z hz ↦ ?_
    have : c ≤ A z + -ρ z := hcle z (subset_closure hz.2)
    linarith [hz.1]
  rw [integral_add hAi (integrableOn_const hSfin.ne), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right hSV hε.le]

private theorem level_integrableOn_shell {E : Type*} [NormedAddCommGroup E] (hρ : IsDefining ρ)
    {φ : (Fin n → ℂ) → E} (hφ : Continuous φ) (ε : ℝ) :
    IntegrableOn φ {z | -ε < ρ z ∧ ρ z < 0} :=
  (hφ.continuousOn.integrableOn_compact (isCompact_closure_dom hρ)).mono_set
    fun _ hz ↦ subset_closure hz.2

private theorem level_measurableSet_shell (hρ : IsDefining ρ) (ε : ℝ) :
    MeasurableSet {z | -ε < ρ z ∧ ρ z < 0} :=
  have hρc := hρ.contDiff.continuous
  ((isOpen_lt continuous_const hρc).inter (isOpen_lt hρc continuous_const)).measurableSet

private theorem level_volume_shell_lt_top (hρ : IsDefining ρ) (ε : ℝ) :
    volume {z | -ε < ρ z ∧ ρ z < 0} < ⊤ :=
  (measure_mono (show {z | -ε < ρ z ∧ ρ z < 0} ⊆ dom ρ from fun _ hz ↦ hz.2)).trans_lt
    (volume_dom_lt_top hρ)

private theorem level_exists_tendsto_smooth (hρ : IsDefining ρ) {g : (Fin n → ℂ) → ℝ}
    (hg : ContDiff ℝ ∞ g) : ∃ l, Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, g z) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨ψ, hψ, δ, hδ, heq⟩ := exists_eq_sum_mul_dbarRho hρ (φ := fun z ↦ (g z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hg)
  refine ⟨_, (Complex.continuous_re.tendsto _).comp (tendsto_shell_mul hρ hψ) |>.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have h1 : ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, ∑ j, ψ j z * dbarRho ρ z j =
      ((∫ z in {z | -ε < ρ z ∧ ρ z < 0}, g z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun (level_measurableSet_shell hρ ε) fun z hz ↦ ?_
    exact (heq z (by linarith [hz.1, hε.2]) hz.2).symm
  simp only [Function.comp_apply]
  rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem exists_tendsto_shell (hρ : IsDefining ρ) {φ : (Fin n → ℂ) → ℝ} (hφ : Continuous φ) :
    ∃ l, Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, φ z) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨C, hC⟩ := exists_volume_shell_le hρ
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun η hη ↦ ?_⟩)
  set Λ : ((Fin n → ℂ) → ℝ) → ℝ → ℝ := fun f ε ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, f z
  set θ := η / (4 * (max C 0 + 1)) with hθ
  have : 0 < max C 0 + 1 := by positivity
  have hθ0 : 0 < θ := by positivity
  obtain ⟨g, hg, hgφ, -⟩ := hφ.exists_contDiff_approx ⊤ (ε := fun _ ↦ θ) continuous_const
    fun _ ↦ hθ0
  have hclose (ε : ℝ) (hε : 0 < ε) : dist (Λ φ ε) (Λ g ε) ≤ η / 4 := by
    have h1 : ‖∫ z in {z | -ε < ρ z ∧ ρ z < 0}, (φ z - g z)‖ ≤
        θ * volume.real {z | -ε < ρ z ∧ ρ z < 0} :=
      norm_setIntegral_le_of_norm_le_const (level_volume_shell_lt_top hρ ε) fun z _ ↦ by
        rw [← dist_eq_norm, dist_comm]; exact (hgφ z).le
    rw [integral_sub (level_integrableOn_shell hρ hφ ε)
      (level_integrableOn_shell hρ hg.continuous ε)] at h1
    have h2 : volume.real {z | -ε < ρ z ∧ ρ z < 0} ≤ (max C 0 + 1) * ε :=
      (hC ε hε).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) hε.le)
    simp only [Λ, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε]
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hθ0.le)).trans (le_of_eq ?_)
    rw [hθ]
    field_simp
  obtain ⟨l, hl⟩ := level_exists_tendsto_smooth hρ (g := g) hg
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (Λ g ε) l < η / 8 ∧ 0 < ε :=
    (Metric.tendsto_nhds.1 hl _ (by positivity)).and self_mem_nhdsWithin
  refine ⟨Λ φ '' {ε | dist (Λ g ε) l < η / 8 ∧ 0 < ε}, image_mem_map hev, ?_⟩
  rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩ _ ⟨b, ⟨hb, hb0⟩, rfl⟩
  have h1 := hclose a ha0
  have h2 := hclose b hb0
  rw [dist_comm] at h2
  have h3 := dist_triangle4 (Λ φ a) (Λ g a) (Λ g b) (Λ φ b)
  have h4 := dist_triangle_right (Λ g a) (Λ g b) l
  linarith

/-- The Riesz measure of the limits of the shell integrals vanishes on compact sets that do not
meet `∂D`. -/
private theorem rieszMeasure_eq_zero_of_disjoint_frontier (hρ : IsDefining ρ)
    (P : C_c(Fin n → ℂ, ℝ) →ₚ[ℝ] ℝ)
    (hP : ∀ f : C_c(Fin n → ℂ, ℝ), Tendsto
      (fun ε : ℝ ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, f z) (𝓝[>] 0) (𝓝 (P f)))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKU : K ⊆ (frontier (dom ρ))ᶜ) :
    RealRMK.rieszMeasure P K = 0 := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK
    isClosed_frontier.isOpen_compl hKU
  obtain ⟨f, f1, f0, fc, f01⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKK')
  set φ : C_c(Fin n → ℂ, ℝ) := ⟨f, fc⟩
  have hC : IsCompact (closure (dom ρ) ∩ K') := hK'.inter_left isClosed_closure
  have hCD : closure (dom ρ) ∩ K' ⊆ dom ρ := fun x hx ↦ by
    by_contra h
    exact hK'U hx.2 (by rw [(isOpen_dom hρ).frontier_eq]; exact ⟨hx.1, h⟩)
  have hδ : ∃ δ, 0 < δ ∧ ∀ x ∈ closure (dom ρ) ∩ K', δ ≤ -ρ x := by
    rcases (closure (dom ρ) ∩ K').eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn h hρ.contDiff.continuous.neg.continuousOn
    exact ⟨-ρ x₀, neg_pos.2 (hCD hx₀), fun x hx ↦ hmin hx⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  have hΛ0 : P φ = 0 := by
    refine tendsto_nhds_unique (hP φ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
    rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_, mul_zero]
    by_contra h
    have hzK' : z ∈ K' := interior_subset (by_contra fun h' ↦ h (f0 h'))
    have := hδ z ⟨subset_closure hz.2, hzK'⟩
    linarith [hz.1, hε.2]
  have h := RealRMK.rieszMeasure_le_of_eq_one P (f := φ) (fun x ↦ (f01 x).1) hK f1
  rw [hΛ0, ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-- The measure `σ₀` exists for every defining function. -/
theorem exists_isLevelMeasure (hρ : IsDefining ρ) : ∃ σ, IsLevelMeasure ρ σ := by
  choose Λ hΛ using fun f : C_c(Fin n → ℂ, ℝ) ↦ exists_tendsto_shell hρ f.continuous
  have hi (f : C_c(Fin n → ℂ, ℝ)) (ε : ℝ) := level_integrableOn_shell hρ f.continuous ε
  let L : C_c(Fin n → ℂ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ
      map_add' := fun f g ↦ by
        refine tendsto_nhds_unique (hΛ (f + g)) (((hΛ f).add (hΛ g)).congr fun ε ↦ ?_)
        rw [← mul_add, ← integral_add (hi f ε) (hi g ε)]
        rfl
      map_smul' := fun a f ↦ by
        refine tendsto_nhds_unique (hΛ (a • f)) (((hΛ f).const_mul a).congr fun ε ↦ ?_)
        rw [mul_left_comm, ← integral_const_mul]
        rfl }
  have hpos (f : C_c(Fin n → ℂ, ℝ)) (hf : 0 ≤ f) : 0 ≤ L f := by
    refine ge_of_tendsto (hΛ f) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg (inv_pos.2 hε).le (integral_nonneg fun z ↦ hf z)
  set P := PositiveLinearMap.mk₀ L hpos
  set σ := RealRMK.rieszMeasure P
  have hint (f : C_c(Fin n → ℂ, ℝ)) : ∫ x, f x ∂σ = Λ f := RealRMK.integral_rieszMeasure P f
  have hreg : σ.Regular := RealRMK.regular_rieszMeasure P
  have hfr : IsCompact (frontier (dom ρ)) :=
    (isCompact_closure_dom hρ).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hU : IsOpen (frontier (dom ρ))ᶜ := isClosed_frontier.isOpen_compl
  have hcpt (K : Set (Fin n → ℂ)) (hKU : K ⊆ (frontier (dom ρ))ᶜ) (hK : IsCompact K) :
      σ K = 0 :=
    rieszMeasure_eq_zero_of_disjoint_frontier hρ P hΛ hK hKU
  have hσU : σ (frontier (dom ρ))ᶜ = 0 := by
    rw [hU.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    exact hcpt
  have hfin : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    rw [← measure_add_measure_compl isClosed_frontier.measurableSet (μ := σ), hσU, add_zero]
    exact hfr.measure_lt_top
  have hae : ∀ᵐ x ∂σ, x ∈ frontier (dom ρ) := mem_ae_iff.2 hσU
  refine ⟨σ, hfin, hae, fun φ hφ ↦ ?_⟩
  obtain ⟨χ, χ1, -, χc, -⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closure_dom hρ) isClosed_empty (disjoint_empty _)
  set f : C_c(Fin n → ℂ, ℝ) := ⟨⟨fun x ↦ χ x * φ x, χ.continuous.mul hφ⟩, χc.mul_right⟩
  have hfφ : ∀ x ∈ closure (dom ρ), f x = φ x := fun x hx ↦ by
    change χ x * φ x = φ x
    rw [χ1 hx, Pi.one_apply, one_mul]
  have e : ∫ x, φ x ∂σ = Λ f := by
    rw [← hint]
    exact integral_congr_ae (hae.mono fun x hx ↦ (hfφ x (frontier_subset_closure hx)).symm)
  rw [e]
  refine (hΛ f).congr fun ε ↦ ?_
  congr 1
  exact setIntegral_congr_fun (level_measurableSet_shell hρ ε) fun z hz ↦
    hfφ z (subset_closure hz.2)

theorem isLevelMeasure_bdryMeasure (hρ : IsDefining ρ) : IsLevelMeasure ρ (bdryMeasure ρ) := by
  obtain ⟨σ, h⟩ := exists_isLevelMeasure hρ
  rwa [h.bdryMeasure_eq]

/-- Continuous functions are integrable for `σ₀`. -/
theorem integrable_bdryMeasure_of_continuous {E : Type*} [NormedAddCommGroup E] (hρ : IsDefining ρ)
    {F : (Fin n → ℂ) → E} (hF : Continuous F) : Integrable F (bdryMeasure ρ) := by
  have h : IntegrableOn F (closure (dom ρ)) (bdryMeasure ρ) :=
    hF.continuousOn.integrableOn_compact (isCompact_closure_dom hρ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
  exact (ae_mem_frontier ρ).mono fun x hx ↦ frontier_subset_closure hx

/-- The shell integrals of a continuous complex function converge to its integral for `σ₀`. -/
theorem tendsto_shell_bdryMeasure (hρ : IsDefining ρ) {F : (Fin n → ℂ) → ℂ} (hF : Continuous F) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, F z) (𝓝[>] 0)
      (𝓝 (∫ x, F x ∂bdryMeasure ρ)) := by
  have h := isLevelMeasure_bdryMeasure hρ
  have h1 := h.tendsto _ (Complex.continuous_re.comp hF)
  have h2 := h.tendsto _ (Complex.continuous_im.comp hF)
  have hFi := integrable_bdryMeasure_of_continuous hρ hF
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  have e : ((∫ x, (F x).re ∂bdryMeasure ρ : ℝ) : ℂ) +
      ((∫ x, (F x).im ∂bdryMeasure ρ : ℝ) : ℂ) * Complex.I = ∫ x, F x ∂bdryMeasure ρ := by
    have hre : ∫ x, (F x).re ∂bdryMeasure ρ = (∫ x, F x ∂bdryMeasure ρ).re := integral_re hFi
    have him : ∫ x, (F x).im ∂bdryMeasure ρ = (∫ x, F x ∂bdryMeasure ρ).im := integral_im hFi
    rw [hre, him, Complex.re_add_im]
  simp only [Function.comp_def] at h3
  rw [e] at h3
  refine h3.congr fun ε ↦ ?_
  have hFs := level_integrableOn_shell hρ hF ε
  have hre : ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, (F z).re =
      (∫ z in {z | -ε < ρ z ∧ ρ z < 0}, F z).re := integral_re hFs
  have him : ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, (F z).im =
      (∫ z in {z | -ε < ρ z ∧ ρ z < 0}, F z).im := integral_im hFs
  rw [hre, him, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im,
    Complex.ofReal_inv]

/-- The divergence theorem on `D`: `∫_{∂D} ∑ ψ_j ∂ρ/∂z̄_j dσ₀ = ∫_D ∑ ∂ψ_j/∂z̄_j dm`. -/
theorem integral_bdryMeasure_mul_dbarRho (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    ∫ x, ∑ j, ψ j x * dbarRho ρ x j ∂bdryMeasure ρ = ∫ z in dom ρ, ∑ j, dzbar j (ψ j) z := by
  exact tendsto_nhds_unique
    (tendsto_shell_bdryMeasure hρ (continuous_sum_mul_dbarRho hρ hψ)) (tendsto_shell_mul hρ hψ)

end CH
