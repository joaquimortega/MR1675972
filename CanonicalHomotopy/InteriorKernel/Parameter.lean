/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Integrals that are analytic in the weight

`β ↦ ∫ r^{β-1} A^{-β} h` is real analytic for `β > 0` when `0 < r ≤ 1`, `A` is in the right half
plane and away from `0`, and `r^{ε-1} h` is integrable for every `ε > 0`.
-/

public section

open MeasureTheory Set Filter Topology

namespace CH.Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → ℝ} {A h : X → ℂ} {δ : ℝ}

/-- The bound for `A^{-s}`. -/
theorem norm_cpow_neg_le {w s : ℂ} {R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : δ ≤ ‖w‖)
    (h0 : 0 ≤ s.re) (hs : ‖s‖ ≤ R) :
    ‖w ^ (-s)‖ ≤ δ ^ (-R) * Real.exp (Real.pi * R) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hδ.trans_le hw)
  have _ : 0 ≤ R := (norm_nonneg _).trans hs
  rw [Complex.norm_cpow_of_ne_zero hw0, div_eq_mul_inv, ← Real.exp_neg]
  have h1 : ‖w‖ ^ (-s).re ≤ δ ^ (-R) := by
    rw [Complex.neg_re]
    exact (Real.rpow_le_rpow_of_nonpos hδ hw (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1
        (neg_le_neg ((Complex.re_le_norm s).trans hs)))
  have h2 : -(w.arg * (-s).im) ≤ Real.pi * R := by
    rw [Complex.neg_im, mul_neg, neg_neg]
    calc w.arg * s.im ≤ |w.arg * s.im| := le_abs_self _
      _ = |w.arg| * |s.im| := abs_mul _ _
      _ ≤ Real.pi * R := mul_le_mul (Complex.abs_arg_le_pi w)
          ((Complex.abs_im_le_norm s).trans hs) (abs_nonneg _) Real.pi_pos.le
  exact mul_le_mul h1 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.rpow_nonneg hδ.le _)

/-- **Analyticity in the weight.** -/
theorem analyticOnNhd_weight (hrm : AEMeasurable r μ) (hAm : AEMeasurable A μ)
    (hhm : AEStronglyMeasurable h μ) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μ, 0 < r x ∧ r x ≤ 1)
    (hA : ∀ᵐ x ∂μ, δ ≤ ‖A x‖)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ r x ^ (ε - 1) * ‖h x‖) μ) :
    AnalyticOnNhd ℝ (fun β : ℝ ↦ ∫ x, ((r x ^ (β - 1) : ℝ) : ℂ) * A x ^ (-(β : ℂ)) * h x ∂μ)
      (Ioi 0) := by
  set F : ℂ → X → ℂ := fun s x ↦ (r x : ℂ) ^ (s - 1) * A x ^ (-s) * h x with hF
  set δ' := min δ 1
  have hδ0 : 0 < δ' := lt_min hδ one_pos
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : AnalyticOnNhd ℂ (fun s ↦ ∫ x, F s x ∂μ) {s : ℂ | 0 < s.re} := by
    refine TauCeti.analyticOnNhd_integral_of_dominated hU (fun s _ ↦ ?_) (fun s₀ hs₀ ↦ ?_) ?_
    · exact (((Complex.measurable_ofReal.comp_aemeasurable hrm).pow_const _).mul
        (hAm.pow_const _)).aestronglyMeasurable.mul hhm
    · have hs : 0 < s₀.re := hs₀
      have hn := Complex.re_le_norm s₀
      refine ⟨Metric.ball s₀ (s₀.re / 2), Metric.ball_mem_nhds _ (by linarith),
        fun x ↦ δ' ^ (-(2 * ‖s₀‖)) * Real.exp (Real.pi * (2 * ‖s₀‖)) *
          (r x ^ (s₀.re / 2 - 1) * ‖h x‖), (hi _ (by linarith)).const_mul _, ?_⟩
      filter_upwards [hr, hA] with x hrx hAx s hs'
      have h2 : ‖s - s₀‖ < s₀.re / 2 := by rwa [← dist_eq_norm]
      have h3 : s₀.re / 2 < s.re := by
        have := (abs_le.1 (Complex.abs_re_le_norm (s - s₀))).1
        rw [Complex.sub_re] at this
        linarith
      have h4 : ‖s‖ ≤ 2 * ‖s₀‖ := by
        have := norm_add_le (s - s₀) s₀
        rw [sub_add_cancel] at this
        linarith
      have h5 := norm_cpow_neg_le hδ0 (min_le_right _ _) ((min_le_left _ _).trans hAx)
        (by linarith : 0 ≤ s.re) h4
      have h6 : ‖(r x : ℂ) ^ (s - 1)‖ ≤ r x ^ (s₀.re / 2 - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hrx.1, Complex.sub_re, Complex.one_re]
        exact Real.rpow_le_rpow_of_exponent_ge hrx.1 hrx.2 (by linarith)
      have h7 := Real.rpow_nonneg hrx.1.le (s₀.re / 2 - 1)
      simp only [hF, norm_mul]
      calc _ ≤ r x ^ (s₀.re / 2 - 1) *
            (δ' ^ (-(2 * ‖s₀‖)) * Real.exp (Real.pi * (2 * ‖s₀‖))) * ‖h x‖ := by gcongr
        _ = _ := by ring
    · filter_upwards [hr, hA] with x hrx hAx
      have h2 : (r x : ℂ) ≠ 0 := by exact_mod_cast hrx.1.ne'
      have h3 : A x ≠ 0 := norm_pos_iff.1 (hδ.trans_le hAx)
      refine DifferentiableOn.mul_const (DifferentiableOn.mul ?_ ?_) _
      · exact DifferentiableOn.const_cpow (by fun_prop) (Or.inl h2)
      · exact DifferentiableOn.const_cpow (by fun_prop) (Or.inl h3)
  intro β hβ
  have h2 := (h1 (β : ℂ) (by simpa using hβ)).restrictScalars (𝕜 := ℝ)
  have h3 := h2.comp_of_eq (f := fun β : ℝ ↦ (β : ℂ)) (Complex.ofRealCLM.analyticAt β) rfl
  refine h3.congr (.of_forall fun β ↦ ?_)
  refine integral_congr_ae ?_
  filter_upwards [hr] with x hrx
  simp only [hF]
  rw [Complex.ofReal_cpow hrx.1.le]
  push_cast
  rfl

/-- Integrability of the integrand. -/
theorem integrable_weight (hrm : AEMeasurable r μ) (hAm : AEMeasurable A μ)
    (hhm : AEStronglyMeasurable h μ) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μ, 0 < r x ∧ r x ≤ 1)
    (hA : ∀ᵐ x ∂μ, δ ≤ ‖A x‖)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (fun x ↦ r x ^ (ε - 1) * ‖h x‖) μ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ ((r x ^ (β - 1) : ℝ) : ℂ) * A x ^ (-(β : ℂ)) * h x) μ := by
  have hδ0 : 0 < min δ 1 := lt_min hδ one_pos
  refine ((hi β hβ).const_mul (min δ 1 ^ (-β) * Real.exp (Real.pi * β))).mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp_aemeasurable (hrm.pow_const _)).mul
      (hAm.pow_const _)).aestronglyMeasurable.mul hhm
  · filter_upwards [hr, hA] with x hrx hAx
    have h5 := norm_cpow_neg_le hδ0 (min_le_right _ _) ((min_le_left _ _).trans hAx)
      (s := β) (by simpa using hβ.le) (by rw [Complex.norm_real, Real.norm_of_nonneg hβ.le])
    have h6 := Real.rpow_nonneg hrx.1.le (β - 1)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h6]
    calc _ ≤ r x ^ (β - 1) * (min δ 1 ^ (-β) * Real.exp (Real.pi * β)) * ‖h x‖ := by gcongr
      _ = _ := by ring

end CH.Kernel
