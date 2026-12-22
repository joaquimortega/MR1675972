/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Existence

/-!
# `(f, g)_b` as a limit, and `∂̄_b` on smooth forms

`(f, g)_α → (f, g)_b` as `α → 0`, and `∂̄_b(u|_b) = (∂̄u)|_b` for smooth `u`; see
`blueprint/M12_Boundary.md`, section 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-- Integration by parts with `h(t) = t^α`. -/
theorem integral_rpow_mul (hρ : IsDefining ρ) {α : ℝ} (hα : 0 < α)
    {ψ : Fin n → (Fin n → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    (α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, (((-ρ z) ^ α : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  set K : ℝ → ℝ := fun t ↦ α * t ^ (α - 1) with hK
  have hα1 : -1 < α - 1 := by linarith
  have key := level_integral_mul (K := K) (k := fun m t ↦ α * powCut α m t) hρ
    (fun m ↦ continuous_const.mul (continuous_powCut α m))
    (fun m ↦ ⟨1 / (m + 1), by positivity, fun t ht ↦ by
      rw [powCut_eq_zero α m ht, mul_zero]⟩)
    (fun m t _ ↦ mul_nonneg hα.le (powCut_nonneg α m t))
    (fun m t ht ↦ mul_le_mul_of_nonneg_left (powCut_le α m ht.le) hα.le)
    (fun t ht ↦ ?_)
    (fun T _ ↦ (intervalIntegral.intervalIntegrable_rpow' hα1).const_mul α)
    ((integrableOn_rpow hρ hα).const_mul α) hψ
  swap
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / t)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 2 / t < m + 1 := by linarith
    rw [div_lt_iff₀ ht] at h1
    simp only [hK]
    rw [powCut, max_eq_right (by linarith), min_eq_left (by linarith), mul_one]
  have hint (t : ℝ) : ∫ s in 0..t, K s = t ^ α := by
    simp only [hK]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα1), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero, mul_div_cancel₀ _ hα.ne']
  rw [← integral_const_mul]
  refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans
    (key.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)))
  · simp only [hK, Complex.ofReal_mul, mul_assoc]
  · simp only [hint]

theorem exists_mul_integral_rpow_le (hρ : IsDefining ρ) :
    ∃ C, ∀ α, 0 < α → α ≤ 1 → α * ∫ z in dom ρ, (-ρ z) ^ (α - 1) ≤ C := by
  obtain ⟨c, hc, hcle⟩ := exists_le_normSq_dbarRho hρ
  obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
  have ha (j : Fin n) : ContDiff ℝ ∞ fun z ↦ dbarRho ρ z j := contDiff_iff_contDiffAt.2 fun z ↦
    contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j
  set ψ : Fin n → (Fin n → ℂ) → ℂ := fun j z ↦ conj (dbarRho ρ z j) with hψdef
  have hψ (j : Fin n) : ContDiff ℝ ∞ (ψ j) := Complex.conjCLE.contDiff.comp (ha j)
  have hQc : Continuous fun z ↦ ∑ j, dzbar j (ψ j) z := continuous_finsetSum _ fun j _ ↦
    (contDiff_iff_contDiffAt.2 fun z ↦
      contDiffAt_dzbar (m := ∞) (hψ j).contDiffAt le_rfl).continuous
  obtain ⟨N, hN⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hQc.continuousOn
  set A : (Fin n → ℂ) → ℝ := fun z ↦ ∑ j, ‖dbarRho ρ z j‖ ^ 2 with hA
  have hAc : Continuous A := continuous_finsetSum _ fun j _ ↦ (ha j).continuous.norm.pow 2
  have hsum (z : Fin n → ℂ) : ∑ j, ψ j z * dbarRho ρ z j = (A z : ℂ) := by
    simp only [hA, hψdef, Complex.ofReal_sum, Complex.ofReal_pow]
    exact sum_congr rfl fun j _ ↦ Complex.conj_mul' _
  set V := volume.real (dom ρ)
  set M := max 1 T
  refine ⟨(M * max N 0 * V + M * V) / c, fun α hα hα1 ↦ ?_⟩
  have hD := measurableSet_dom hρ
  have hpow (z : Fin n → ℂ) (hz : z ∈ dom ρ) : (-ρ z) ^ α ≤ M :=
    calc (-ρ z) ^ α ≤ M ^ α := Real.rpow_le_rpow (neg_pos.2 hz).le
          ((hT z (subset_closure hz)).trans (le_max_right _ _)) hα.le
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hα1
      _ = M := Real.rpow_one M
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hi := integrableOn_rpow hρ hα
  obtain ⟨B, hB⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hAc.continuousOn
  have hiA : IntegrableOn (fun z ↦ (-ρ z) ^ (α - 1) * A z) (dom ρ) := by
    refine Integrable.mul_bdd hi hAc.aestronglyMeasurable (c := B) ?_
    filter_upwards [ae_restrict_mem hD] with z hz using hB z (subset_closure hz)
  have h1 : α * ∫ z in dom ρ, (-ρ z) ^ (α - 1) * A z ≤ M * max N 0 * V := by
    have h2 := integral_rpow_mul hρ hα hψ
    simp_rw [hsum, ← Complex.ofReal_mul] at h2
    rw [integral_complex_ofReal, ← Complex.ofReal_mul] at h2
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
    refine norm_setIntegral_le_of_norm_le_const (volume_dom_lt_top hρ) fun z hz ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.2 hz).le _)]
    exact mul_le_mul (hpow z hz) ((hN z (subset_closure hz)).trans (le_max_left _ _))
      (norm_nonneg _) hM0
  have h3 : ∫ z in dom ρ, c * (-ρ z) ^ (α - 1) ≤
      (∫ z in dom ρ, (-ρ z) ^ (α - 1) * A z) + M * V := by
    have hfin : volume (dom ρ) ≠ ⊤ := (volume_dom_lt_top hρ).ne
    have e : (∫ z in dom ρ, (-ρ z) ^ (α - 1) * A z) + M * V =
        ∫ z in dom ρ, ((-ρ z) ^ (α - 1) * A z + M) := by
      rw [integral_add hiA (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
        mul_comm M]
    rw [e]
    refine setIntegral_mono_on (hi.const_mul c) (hiA.add (integrableOn_const hfin)) hD
      fun z hz ↦ ?_
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    have h4 : c ≤ A z + -ρ z := hcle z (subset_closure hz)
    have h5 : (-ρ z) ^ (α - 1) * -ρ z = (-ρ z) ^ α := by
      rw [Real.rpow_sub_one hz0.ne', div_mul_cancel₀ _ hz0.ne']
    have h6 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hz0.le (α - 1))
    rw [mul_add, h5, mul_comm] at h6
    exact h6.trans (add_le_add le_rfl (hpow z hz))
  rw [integral_const_mul] at h3
  have h7 : α * (M * V) ≤ M * V :=
    mul_le_of_le_one_left (mul_nonneg hM0 measureReal_nonneg) hα1
  have h8 := mul_le_mul_of_nonneg_left h3 hα.le
  rw [le_div_iff₀ hc]
  linarith

private theorem limit_integrableOn (hρ : IsDefining ρ) {α : ℝ} (hα : 0 < α)
    {F : (Fin n → ℂ) → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z ↦ (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * F z) (dom ρ) := by
  obtain ⟨B, hB⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.mul_bdd (integrableOn_rpow hρ hα).ofReal hF.aestronglyMeasurable (c := B) ?_
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz using hB z (subset_closure hz)

private theorem limit_tendsto_sum (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    Tendsto (fun α : ℝ ↦ (α : ℂ) * ∫ z in dom ρ,
        (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * ∑ j, ψ j z * dbarRho ρ z j) (𝓝[>] 0)
      (𝓝 (∫ x, ∑ j, ψ j x * dbarRho ρ x j ∂bdryMeasure ρ)) := by
  rw [integral_bdryMeasure_mul_dbarRho hρ hψ]
  have hQc : Continuous fun z ↦ ∑ j, dzbar j (ψ j) z := continuous_finsetSum _ fun j _ ↦
    (contDiff_iff_contDiffAt.2 fun z ↦
      contDiffAt_dzbar (m := ∞) (hψ j).contDiffAt le_rfl).continuous
  obtain ⟨N, hN⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
  have hfin : IsFiniteMeasure (volume.restrict (dom ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩
  have hD := measurableSet_dom hρ
  have h : Tendsto (fun α : ℝ ↦ ∫ z in dom ρ, (((-ρ z) ^ α : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z)
      (𝓝[>] 0) (𝓝 (∫ z in dom ρ, ∑ j, dzbar j (ψ j) z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max 1 T * N)
      (Eventually.of_forall fun α ↦ ?_) ?_ (integrable_const _) ?_
    · exact (Complex.measurable_ofReal.comp
        (hρ.contDiff.continuous.neg.measurable.pow_const α)).aestronglyMeasurable.mul
        hQc.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      filter_upwards [ae_restrict_mem hD] with z hz
      have hz0 : 0 < -ρ z := neg_pos.2 hz
      have h1 : (-ρ z) ^ α ≤ max 1 T :=
        calc (-ρ z) ^ α ≤ (max 1 T) ^ α :=
              Real.rpow_le_rpow hz0.le ((hT z (subset_closure hz)).trans (le_max_right _ _))
                hα.1.le
          _ ≤ (max 1 T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hα.2.le
          _ = max 1 T := Real.rpow_one _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)]
      exact mul_le_mul h1 (hN z (subset_closure hz)) (norm_nonneg _)
        (zero_le_one.trans (le_max_left _ _))
    · filter_upwards [ae_restrict_mem hD] with z hz
      have hc : ContinuousAt (fun α : ℝ ↦ (-ρ z) ^ α) 0 :=
        Real.continuousAt_const_rpow (neg_pos.2 hz).ne'
      have h1 := (Complex.continuous_ofReal.tendsto _).comp
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      simpa using h1.mul_const (∑ j, dzbar j (ψ j) z)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact (integral_rpow_mul hρ hα hψ).symm

private theorem limit_tendsto_smooth (hρ : IsDefining ρ) {H : (Fin n → ℂ) → ℂ}
    (hH : ContDiff ℝ ∞ H) :
    Tendsto (fun α : ℝ ↦ (α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * H z) (𝓝[>] 0)
      (𝓝 (∫ x, H x ∂bdryMeasure ρ)) := by
  obtain ⟨ψ, hψ, δ, hδ, heq⟩ := exists_eq_sum_mul_dbarRho hρ hH
  set S : (Fin n → ℂ) → ℂ := fun z ↦ ∑ j, ψ j z * dbarRho ρ z j
  have hSc : Continuous S := continuous_finsetSum _ fun j _ ↦ (hψ j).continuous.mul
    (contDiff_iff_contDiffAt.2 fun z ↦
      contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j).continuous
  set G : (Fin n → ℂ) → ℂ := fun z ↦ H z - S z with hG
  have hGc : Continuous G := hH.continuous.sub hSc
  have hG0 (z : Fin n → ℂ) (h1 : -δ < ρ z) (h2 : ρ z < 0) : G z = 0 :=
    sub_eq_zero.2 (heq z h1 h2)
  have hσ : ∫ x, G x ∂bdryMeasure ρ = 0 := by
    refine tendsto_nhds_unique (level_tendsto_shell hρ hGc) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have : ∀ z ∈ {z | -ε < ρ z ∧ ρ z < 0}, G z = 0 := fun z hz ↦
      hG0 z (by linarith [hz.1, hε.2]) hz.2
    rw [setIntegral_eq_zero_of_forall_eq_zero this, mul_zero]
  obtain ⟨B, hB⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hGc.continuousOn
  have h0 : Tendsto (fun α : ℝ ↦ (α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * G z)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun α : ℝ ↦ α * (max 1 δ⁻¹ * max B 0 * volume.real (dom ρ))) (𝓝[>] 0)
        (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (max 1 δ⁻¹ * max B 0 * volume.real (dom ρ))
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.1.le]
    refine mul_le_mul_of_nonneg_left ?_ hα.1.le
    refine norm_setIntegral_le_of_norm_le_const (volume_dom_lt_top hρ) fun z hz ↦ ?_
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    by_cases h : -δ < ρ z
    · rw [hG0 z h hz, mul_zero, norm_zero]
      exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (le_max_right _ _)
    have hδz : δ ≤ -ρ z := by linarith [not_lt.1 h]
    have h1 : (-ρ z) ^ (α - 1) ≤ max 1 δ⁻¹ :=
      calc (-ρ z) ^ (α - 1) ≤ δ ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos hδ hδz (by linarith [hα.2])
        _ = δ⁻¹ ^ (1 - α) := by rw [Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le, neg_sub]
        _ ≤ (max 1 δ⁻¹) ^ (1 - α) :=
            Real.rpow_le_rpow (inv_pos.2 hδ).le (le_max_right _ _) (by linarith [hα.2])
        _ ≤ (max 1 δ⁻¹) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hα.1])
        _ = max 1 δ⁻¹ := Real.rpow_one _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _)]
    exact mul_le_mul h1 ((hB z (subset_closure hz)).trans (le_max_left _ _)) (norm_nonneg _)
      (zero_le_one.trans (le_max_left _ _))
  have h := (limit_tendsto_sum hρ hψ).add h0
  have e : ∫ x, H x ∂bdryMeasure ρ = (∫ x, S x ∂bdryMeasure ρ) + 0 := by
    rw [← hσ, ← integral_add (level_integrable_bdryMeasure hρ hSc)
      (level_integrable_bdryMeasure hρ hGc)]
    simp only [hG, add_sub_cancel]
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [← mul_add, ← integral_add (limit_integrableOn hρ hα hSc) (limit_integrableOn hρ hα hGc)]
  simp only [hG, ← mul_add, add_sub_cancel]

private theorem limit_tendsto (hρ : IsDefining ρ) {H : (Fin n → ℂ) → ℂ} (hH : Continuous H) :
    Tendsto (fun α : ℝ ↦ (α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * H z) (𝓝[>] 0)
      (𝓝 (∫ x, H x ∂bdryMeasure ρ)) := by
  obtain ⟨C, hC⟩ := exists_mul_integral_rpow_le hρ
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  set W := (bdryMeasure ρ).real univ
  have hW0 : 0 ≤ W := measureReal_nonneg
  set θ := η / (4 * (max C 0 + W + 1)) with hθ
  have : 0 < max C 0 + W + 1 := by positivity
  have hθ0 : 0 < θ := by positivity
  obtain ⟨g, hg, hgH, -⟩ := hH.exists_contDiff_approx ⊤ (ε := fun _ ↦ θ) continuous_const
    fun _ ↦ hθ0
  have hθC : θ * (max C 0 + W + 1) = η / 4 := by rw [hθ]; field_simp
  have hsmall {a : ℝ} (ha : a ≤ max C 0 + W) : θ * a ≤ η / 4 :=
    (mul_le_mul_of_nonneg_left (ha.trans (le_add_of_nonneg_right zero_le_one)) hθ0.le).trans hθC.le
  have hσ : dist (∫ x, g x ∂bdryMeasure ρ) (∫ x, H x ∂bdryMeasure ρ) ≤ η / 4 := by
    rw [dist_eq_norm, ← integral_sub (level_integrable_bdryMeasure hρ hg.continuous)
      (level_integrable_bdryMeasure hρ hH)]
    refine (norm_integral_le_of_norm_le_const (C := θ) (Eventually.of_forall fun x ↦ ?_)).trans
      (hsmall (le_add_of_nonneg_left (le_max_right _ _)))
    rw [← dist_eq_norm]; exact (hgH x).le
  filter_upwards [Metric.tendsto_nhds.1 (limit_tendsto_smooth hρ hg) (η / 4) (by positivity),
    Ioo_mem_nhdsGT zero_lt_one] with α h1 hα
  have h2 : dist ((α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * H z)
      ((α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * g z) ≤ η / 4 := by
    rw [dist_eq_norm, ← mul_sub, ← integral_sub (limit_integrableOn hρ hα.1 hH)
      (limit_integrableOn hρ hα.1 hg.continuous), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hα.1.le]
    have h3 : ‖∫ z in dom ρ, ((((-ρ z) ^ (α - 1) : ℝ) : ℂ) * H z -
        (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * g z)‖ ≤ ∫ z in dom ρ, θ * (-ρ z) ^ (α - 1) := by
      refine norm_integral_le_of_norm_le ((integrableOn_rpow hρ hα.1).const_mul θ) ?_
      filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
      have h4 : 0 ≤ (-ρ z) ^ (α - 1) := Real.rpow_nonneg (neg_pos.2 hz).le _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h4, mul_comm θ,
        ← dist_eq_norm, dist_comm]
      exact mul_le_mul_of_nonneg_left (hgH z).le h4
    refine (mul_le_mul_of_nonneg_left h3 hα.1.le).trans ?_
    rw [integral_const_mul, mul_left_comm]
    exact hsmall (((hC α hα.1 hα.2.le).trans (le_max_left _ _)).trans (le_add_of_nonneg_right hW0))
  have h5 := dist_triangle4 ((α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * H z)
    ((α : ℂ) * ∫ z in dom ρ, (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * g z)
    (∫ x, g x ∂bdryMeasure ρ) (∫ x, H x ∂bdryMeasure ρ)
  linarith

/-- `α ∫_D t^{α-1} H dm → ∫_{∂D} H dσ₀`, `t = -ρ`. -/
theorem tendsto_mul_integral_rpow (hρ : IsDefining ρ) {H : (Fin n → ℂ) → ℝ} (hH : Continuous H) :
    Tendsto (fun α : ℝ ↦ α * ∫ z in dom ρ, (-ρ z) ^ (α - 1) * H z) (𝓝[>] 0)
      (𝓝 (∫ x, H x ∂bdryMeasure ρ)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (limit_tendsto hρ (Complex.continuous_ofReal.comp hH))
  simp only [Function.comp_def, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.ofReal_re] at h
  exact h

/-- The density of `(f, g)_α` is `t^{α-1}` times a function which is continuous on the closure of
`D` and equal to `densityB` on `∂D`. -/
theorem exists_density_eq (hρ : IsDefining ρ) (hf : ∀ J, ContinuousOn (f J) (closure (dom ρ)))
    (hg : ∀ J, ContinuousOn (g J) (closure (dom ρ))) :
    ∃ H : (Fin n → ℂ) → ℂ, Continuous H ∧ (∀ x ∈ frontier (dom ρ), H x = densityB ρ f g x) ∧
      ∀ α : ℝ, ∀ z ∈ dom ρ, density ρ α f g z = ((-ρ z) ^ (α - 1) : ℝ) * H z := by
  set H₀ : (Fin n → ℂ) → ℂ := fun z ↦ 2 ^ n * (betaMatrix ρ z).det *
    (-ρ z * formInner (betaMatrix ρ z)⁻¹ (f · z) (g · z) +
      formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) (f · z)) (wedge (dbarRho ρ z) (g · z)))
    with hH₀
  have hH₀c : ContinuousOn H₀ (closure (dom ρ)) := by
    intro z hz
    have hβ (j k) := contDiffAt_betaMatrix (m := ∞) (hρ.contDiff.contDiffAt (x := z)) le_rfl j k
    have hG (A B : Finset (Fin n)) := ((contDiffAt_gramMatrix (fun j k ↦ contDiffAt_inv_apply
      hβ (hρ.posDef z hz).det_pos.ne' j k) A B).continuousAt).continuousWithinAt
      (s := closure (dom ρ))
    have hw (w : Form n) (hw : ∀ J, ContinuousOn (w J) (closure (dom ρ))) (K) :
        ContinuousWithinAt (fun y ↦ wedge (dbarRho ρ y) (w · y) K) (closure (dom ρ)) z := by
      simp only [wedge]
      exact tendsto_finsetSum _ fun j _ ↦ (continuousWithinAt_const.mul (contDiffAt_dbarRho
        (m := ∞) hρ.contDiff.contDiffAt le_rfl j).continuousAt.continuousWithinAt).mul
        (hw _ z hz)
    refine (continuousWithinAt_const.mul
      (contDiffAt_det hβ).continuousAt.continuousWithinAt).mul
      ((ContinuousWithinAt.mul (contDiffAt_ofReal (m := ∞)
        hρ.contDiff.contDiffAt).continuousAt.neg.continuousWithinAt ?_).add ?_)
    · simp only [formInner_eq_sum]
      exact tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun B _ ↦
        ((hG A B).mul (hf A z hz)).mul
          (Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hg B z hz))
    · simp only [formInner_eq_sum]
      exact tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun B _ ↦
        ((hG A B).mul (hw f hf A)).mul
          (Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hw g hg B))
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) isClosed_closure
    ⟨(closure (dom ρ)).domRestrict H₀, hH₀c.domRestrict⟩
  have he (z : Fin n → ℂ) (hz : z ∈ closure (dom ρ)) : H z = H₀ z :=
    DFunLike.congr_fun hH ⟨z, hz⟩
  refine ⟨H, H.continuous, fun x hx ↦ ?_, fun α z hz ↦ ?_⟩
  · have hx0 : ρ x = 0 := by
      rw [(isOpen_dom hρ).frontier_eq] at hx
      exact le_antisymm (rho_nonpos hρ hx.1) (not_lt.1 hx.2)
    rw [he x (frontier_subset_closure hx)]
    simp only [hH₀, densityB, tang, hx0, Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
    ring
  · rw [he z (subset_closure hz), density_eq hρ α f g hz]
    simp only [hH₀]
    ring

/-- The corrected formula of p. 250: `(f, g)_α → (f, g)_b` as `α → 0`. -/
theorem tendsto_ip_ipB (hρ : IsDefining ρ) (hn : n ≠ 0)
    (hf : ∀ J, ContinuousOn (f J) (closure (dom ρ)))
    (hg : ∀ J, ContinuousOn (g J) (closure (dom ρ))) :
    Tendsto (fun α : ℝ ↦ ip ρ α f g) (𝓝[>] 0) (𝓝 (ipB ρ f g)) := by
  obtain ⟨H, hH, hHb, hHd⟩ := exists_density_eq hρ hf hg
  set c : ℝ → ℝ := fun α ↦ Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma (α + 1))
    with hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hGamma (s : ℝ) (hs : 0 < s) : ContinuousAt Real.Gamma s :=
    (Real.differentiableAt_Gamma fun m h ↦ by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith).continuousAt
  have hcc : ContinuousAt c 0 := by
    refine ContinuousAt.div ?_ (continuousAt_const.mul ?_) ?_
    · exact ContinuousAt.comp (g := Real.Gamma) (hGamma _ (by simpa using hn0))
        (continuousAt_const.add continuousAt_id)
    · exact ContinuousAt.comp (g := Real.Gamma) (hGamma _ (by simp))
        (continuousAt_id.add continuousAt_const)
    · rw [zero_add, Real.Gamma_one, mul_one]
      positivity
  have hc0 : c 0 = ((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [hc, add_zero, zero_add, Real.Gamma_one, mul_one, Nat.succ_eq_add_one,
      Nat.add_sub_cancel]
    rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have h1 : Tendsto (fun α ↦ (c α : ℂ)) (𝓝[>] 0) (𝓝 (c 0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hcc.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 := h1.mul (limit_tendsto hρ hH)
  have e : ipB ρ f g = (c 0 : ℂ) * ∫ x, H x ∂bdryMeasure ρ := by
    rw [ipB, hc0, integral_congr_ae ((ae_mem_frontier ρ).mono fun x hx ↦ (hHb x hx).symm)]
  rw [e]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have h3 : Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) = c α * α := by
    have := (Real.Gamma_pos_of_pos hα).ne'
    simp only [hc]
    rw [Real.Gamma_add_one hα.ne']
    field_simp
  rw [ip, h3, Complex.ofReal_mul, mul_assoc]
  congr 2
  exact setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ (hHd α z hz).symm

private theorem limit_contDiff_dzbar {a : (Fin n → ℂ) → ℂ} (ha : ContDiff ℝ ∞ a) (j : Fin n) :
    ContDiff ℝ ∞ (dzbar j a) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_dzbar (m := ∞) ha.contDiffAt le_rfl

private theorem limit_contDiff_dbar (hu : ∀ J, ContDiff ℝ ∞ (u J)) (J : Finset (Fin n)) :
    ContDiff ℝ ∞ (dbar u J) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.mul (limit_contDiff_dzbar (hu _) _)

/-- `∂̄² = 0` for smooth forms. -/
private theorem limit_dbar_dbar (hu : ∀ J, ContDiff ℝ ∞ (u J)) (K : Finset (Fin n))
    (z : Fin n → ℂ) : dbar (dbar u) K z = 0 := by
  set V : Fin n → Fin n → Finset (Fin n) → ℂ := fun j k I ↦ dzbar j (dzbar k (u I)) z
  have hVs (j k) : V j k = V k j := funext fun I ↦
    dzbar_dzbar_comm ((hu I).contDiffAt.of_le (by simp))
  have h1 (j : Fin n) (J : Finset (Fin n)) :
      dzbar j (dbar u J) z = ∑ k, wedge (Pi.single k 1) (V j k) J := by
    have e : dbar u J = fun w ↦ ∑ k ∈ J, sgn k J * dzbar k (u (J.erase k)) w := rfl
    have hd (k : Fin n) (I : Finset (Fin n)) : DifferentiableAt ℝ (dzbar k (u I)) z :=
      (limit_contDiff_dzbar (hu I) k).differentiable (by simp) z
    rw [e, dzbar_sum _ fun k _ ↦ (hd _ _).const_mul _]
    simp only [wedge_single, sum_ite_mem, Finset.univ_inter]
    exact sum_congr rfl fun k _ ↦ dzbar_const_mul _ (hd _ _)
  have h2 : dbar (dbar u) K z =
      (∑ j, ∑ k, wedge (Pi.single j 1) (wedge (Pi.single k 1) (V j k))) K := by
    simp only [Finset.sum_apply]
    conv_rhs => enter [2, j]; rw [← Finset.sum_apply]
    have h3 (j : Fin n) : (∑ k, wedge (Pi.single j 1) (wedge (Pi.single k 1) (V j k))) K =
        if j ∈ K then sgn j K * dzbar j (dbar u (K.erase j)) z else 0 := by
      have e : (∑ k, wedge (Pi.single j 1) (wedge (Pi.single k 1) (V j k))) K =
          wedge (Pi.single j 1) (fun J ↦ ∑ k, wedge (Pi.single k 1) (V j k) J) K := by
        simp only [Finset.sum_apply, wedge_single (j := j)]
        split_ifs
        · rw [mul_sum]
        · exact sum_const_zero
      rw [e, wedge_single, h1]
    simp only [h3, sum_ite_mem, Finset.univ_inter]
    rfl
  rw [h2, sum_wedge_wedge_eq_zero hVs]
  rfl

/-- Stokes' formula on `∂D`: `∫ ∂̄ρ ∧ ∂̄V dσ₀ = 0`. -/
theorem integral_tang_dbar (hρ : IsDefining ρ) (hu : ∀ J, ContDiff ℝ ∞ (u J))
    (K : Finset (Fin n)) : ∫ x, tang ρ (dbar u) x K ∂bdryMeasure ρ = 0 := by
  set ψ : Fin n → (Fin n → ℂ) → ℂ :=
    fun j x ↦ if j ∈ K then sgn j K * dbar u (K.erase j) x else 0 with hψdef
  have hψ (j : Fin n) : ContDiff ℝ ∞ (ψ j) := by
    by_cases hj : j ∈ K
    · simp only [hψdef, ite_eq_left hj]
      exact contDiff_const.mul (limit_contDiff_dbar hu _)
    · simp only [hψdef, ite_eq_right hj]
      exact contDiff_const
  have h1 (x : Fin n → ℂ) : tang ρ (dbar u) x K = ∑ j, ψ j x * dbarRho ρ x j := by
    simp only [hψdef, ite_mul, zero_mul, sum_ite_mem, Finset.univ_inter, tang, wedge]
    exact sum_congr rfl fun j _ ↦ by ring
  have h2 (z : Fin n → ℂ) : ∑ j, dzbar j (ψ j) z = 0 := by
    have h3 (j : Fin n) : dzbar j (ψ j) z =
        if j ∈ K then sgn j K * dzbar j (dbar u (K.erase j)) z else 0 := by
      by_cases hj : j ∈ K
      · simp only [hψdef, ite_eq_left hj]
        exact dzbar_const_mul _ ((limit_contDiff_dbar hu _).differentiable (by simp) z)
      · simp only [hψdef, ite_eq_right hj, dzbar_const]
    simp only [h3, sum_ite_mem, Finset.univ_inter]
    exact limit_dbar_dbar hu K z
  simp only [h1]
  rw [integral_bdryMeasure_mul_dbarRho hρ hψ]
  simp only [h2, integral_zero]

/-- For smooth forms `∂̄_b(u|_b) = (∂̄u)|_b` in the sense of distributions. -/
theorem isWeakDbarB_dbar (hρ : IsDefining ρ) (hu : ∀ J, ContDiff ℝ ∞ (u J)) :
    IsWeakDbarB ρ u (dbar u) := by
  intro φ hφ K
  set v : Form n := fun J z ↦ φ z * u J z with hv
  have hvc (J) : ContDiff ℝ ∞ (v J) := hφ.mul (hu J)
  have hd (x : Fin n → ℂ) : (dbar v · x) =
      wedge (fun j ↦ dzbar j φ x) (u · x) + φ x • (dbar u · x) := by
    funext J
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dbar, wedge, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hv, dzbar_mul (hφ.differentiable (by simp) x) ((hu _).differentiable (by simp) x)]
    ring
  have ht (x : Fin n → ℂ) : tang ρ (dbar v) x K = tang ρ (dbar u) x K * φ x -
      wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K := by
    have h1 : tang ρ (dbar v) x = wedge (dbarRho ρ x) (wedge (fun j ↦ dzbar j φ x) (u · x)) +
        φ x • tang ρ (dbar u) x := by
      funext J
      rw [tang, hd]
      simp only [tang, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
        mul_sum]
      congr 1
      exact sum_congr rfl fun j _ ↦ by ring
    rw [h1, wedge_wedge]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, tang]
    ring
  have ha (j : Fin n) : Continuous fun x ↦ dbarRho ρ x j := (contDiff_iff_contDiffAt.2 fun z ↦
    contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j).continuous
  have hw (a : (Fin n → ℂ) → Fin n → ℂ) (w : (Fin n → ℂ) → Finset (Fin n) → ℂ)
      (ha : ∀ j, Continuous fun x ↦ a x j) (hw : ∀ J, Continuous fun x ↦ w x J)
      (J : Finset (Fin n)) : Continuous fun x ↦ wedge (a x) (w x) J := by
    simp only [wedge]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (ha j)).mul (hw _)
  have i1 : Integrable (fun x ↦ tang ρ (dbar u) x K * φ x) (bdryMeasure ρ) :=
    level_integrable_bdryMeasure hρ ((hw _ _ ha
      (fun J ↦ (limit_contDiff_dbar hu J).continuous) K).mul hφ.continuous)
  have i2 : Integrable (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K) (bdryMeasure ρ) :=
    level_integrable_bdryMeasure hρ (hw _ _ (fun j ↦ (limit_contDiff_dzbar hφ j).continuous)
      (fun J ↦ hw _ _ ha (fun I ↦ (hu I).continuous) J) K)
  have h0 := integral_tang_dbar hρ hvc K
  simp only [ht] at h0
  rw [integral_sub i1 i2, sub_eq_zero] at h0
  exact h0

end CH
