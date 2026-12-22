/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Series
public import TauCeti.Analysis.SpecialFunctions.Zonal.Disk.Orthogonality

/-!
# The fibre integrals `m_{γ,j,k}` and `m'_{γ,j,k}`

For `γ > -1` and `|a| < 1`,
`m_{γ,j,k} = (γ+1)/π ∫_{|τ|<1} (1-|τ|²)^γ (1-aτ̄)^{-j} (1-āτ)^{-k} = ₂F₁(j, k; γ+2; |a|²)`,
and with an additional factor `τ` the integral is `m'_{γ,j,k} = a j/(γ+2) ₂F₁(j+1, k; γ+3; |a|²)`.
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH

/-- The weight of the fibre integrals is integrable. -/
theorem integrableOn_diskWeight {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun τ : ℂ ↦ (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ))
      (Metric.ball 0 1) := by
  by_contra h
  have h1 := TauCeti.integral_diskPolynomial_mul_conj hγ 0 0 0 0
  have h2 : (γ + 1) ≠ 0 := by linarith
  simp only [TauCeti.diskPolynomial_zero_right, pow_zero, map_one, mul_one] at h1
  rw [integral_undef h] at h1
  simp [h2] at h1

/-- The moments of the disc. -/
theorem integral_disk_moment {γ : ℝ} (hγ : -1 < γ) (k l : ℕ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ ^ k * conj τ ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) else 0 := by
  have h1 := TauCeti.integral_diskPolynomial_mul_conj hγ k 0 l 0
  simp only [TauCeti.diskPolynomial_zero_right, map_pow, and_true, mul_assoc] at h1
  rw [h1]
  split_ifs with h
  · have h2 : (0 : ℝ) < γ + 1 := by linarith
    have h3 : ((k : ℝ) + γ + 1) ≠ 0 := by
      have := (k.cast_nonneg : (0 : ℝ) ≤ k)
      linarith
    have h4 : (ascPochhammer ℝ k).eval (γ + 1) * (γ + 1 + k) =
        (γ + 1) * (ascPochhammer ℝ k).eval (γ + 2) := by
      rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, add_assoc, one_add_one_eq_two]
    have h5 : (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) =
        ((ascPochhammer ℝ k).eval (γ + 2) : ℝ) := by
      rw [ofReal_ascPochhammer]
      push_cast
      rfl
    have h6 : (ascPochhammer ℝ k).eval (γ + 1) ≠ 0 := (ascPochhammer_pos k _ h2).ne'
    have h7 : (ascPochhammer ℝ k).eval (γ + 2) ≠ 0 :=
      (ascPochhammer_pos k _ (by linarith)).ne'
    rw [h5, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    congr 1
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, ascPochhammer_zero,
      Polynomial.eval_one, mul_one, add_zero]
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero h3 h6) h7]
    linear_combination (-(k ! : ℝ)) * h4
  · simp

section

variable {γ : ℝ} {a : ℂ}

theorem norm_conj_mul_le (a : ℂ) :
    ∀ᵐ τ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)), ‖conj a * τ‖ ≤ ‖a‖ := by
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with τ hτ
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using (mem_ball_zero_iff.1 hτ).le)

theorem integral_disk_moment_mul (hγ : -1 < γ) (a : ℂ) (k l : ℕ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        ((conj a * τ) ^ k * conj (conj a * τ) ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((γ : ℂ) + 2) *
        ((‖a‖ ^ 2 : ℝ) : ℂ) ^ k else 0 := by
  have h1 : ∀ τ : ℂ, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
      ((conj a * τ) ^ k * conj (conj a * τ) ^ l) = conj a ^ k * a ^ l *
        ((((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) * (τ ^ k * conj τ ^ l)) := fun τ ↦ by
    rw [map_mul, Complex.conj_conj]; ring
  simp_rw [h1, integral_const_mul, integral_disk_moment hγ]
  split_ifs with h
  · rw [← h, ← mul_pow, mul_comm (conj a), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    ring
  · simp

/-- `m_{γ,j,k} = ₂F₁(j, k; γ+2; |a|²)`. -/
theorem integral_fibre (hγ : -1 < γ) (ha : ‖a‖ < 1) (j k : ℂ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        ((1 - a * conj τ) ^ (-j) * (1 - conj a * τ) ^ (-k)) =
      ordinaryHypergeometric j k ((γ : ℂ) + 2) ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ‖((‖a‖ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have h2 := integral_cpow_mul_cpow (integrableOn_diskWeight hγ)
    (X := fun τ ↦ conj a * τ) (by fun_prop) (norm_nonneg a) ha (norm_conj_mul_le a) j k
    ((γ : ℂ) + 2) h1 (integral_disk_moment_mul hγ a)
  simpa only [map_mul, Complex.conj_conj] using h2

/-- `m'_{γ,j,k} = a j/(γ+2) ₂F₁(j+1, k; γ+3; |a|²)`. -/
theorem integral_fibre_mul (hγ : -1 < γ) (ha : ‖a‖ < 1) (j k : ℂ) :
    ∫ τ in Metric.ball (0 : ℂ) 1, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ * ((1 - a * conj τ) ^ (-j) * (1 - conj a * τ) ^ (-k))) =
      a * j / (γ + 2) *
        ordinaryHypergeometric (j + 1) k ((γ : ℂ) + 3) ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  by_cases h0 : a = 0
  · have := integral_disk_moment hγ 1 0
    simp only [pow_one, pow_zero, mul_one, one_ne_zero, ite_false] at this
    simpa [h0] using this
  have h1 : ‖((‖a‖ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have h2 := integral_mul_cpow_mul_cpow (integrableOn_diskWeight hγ)
    (X := fun τ ↦ conj a * τ) (by fun_prop) (norm_nonneg a) ha (norm_conj_mul_le a) j k
    ((γ : ℂ) + 2) h1 (integral_disk_moment_mul hγ a)
  have h3 : ∀ τ : ℂ, (((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
      (conj a * τ * ((1 - conj (conj a * τ)) ^ (-j) * (1 - conj a * τ) ^ (-k))) =
      conj a * ((((γ + 1) / π * (1 - ‖τ‖ ^ 2) ^ γ : ℝ) : ℂ) *
        (τ * ((1 - a * conj τ) ^ (-j) * (1 - conj a * τ) ^ (-k)))) := fun τ ↦ by
    rw [map_mul, Complex.conj_conj]; ring
  simp_rw [h3, integral_const_mul] at h2
  have h4 : conj a ≠ 0 := by simpa using h0
  refine mul_left_cancel₀ h4 (h2.trans ?_)
  have h5 : ((‖a‖ ^ 2 : ℝ) : ℂ) = conj a * a := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show (γ : ℂ) + 2 + 1 = γ + 3 by ring]
  nth_rewrite 1 [h5]
  ring

end

end CH
