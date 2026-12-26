/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import CanonicalHomotopy.InteriorKernel

/-!
# Remark 6: the fibre integrals

The function `Φ` of Remark 6 and the derivative of `m_{γ,j,k}`, with corrected constants; see
`blueprint/M16_Omitted.md`, part D, and NOTEBOOK N-81, N-82.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate

namespace CH

variable {n : ℕ} {α γ : ℝ}

/-- `m_{γ,j,k} = ₂F₁(j, k; γ + 2; |a|²)`. -/
theorem mInt_eq_hyp (hγ : -1 < γ) {a : ℂ} (ha : ‖a‖ < 1) (j k : ℝ) :
    mInt γ j k a =
      ordinaryHypergeometric (j : ℂ) (k : ℂ) ((γ : ℂ) + 2) ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mInt, ← integral_fibre hγ ha, ← integral_const_mul]
  congr 1
  funext τ
  push_cast
  ring

/-- The series `Φ(x) = -∑_{k ≥ 1} (α + n - 1)_k / (k (α)_k) x^k` of Remark 6. -/
@[expose] noncomputable def phiSeries (n : ℕ) (α x : ℝ) : ℝ :=
  -∑' k : ℕ, (ascPochhammer ℝ (k + 1)).eval (α + n - 1) /
    ((k + 1) * (ascPochhammer ℝ (k + 1)).eval α) * x ^ (k + 1)

/-- The integral of Remark 6 with the logarithm is `Φ(|a|²)`. -/
theorem integral_log_eq_phiSeries (n : ℕ) (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) :
    ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
        (Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-(α + n - 1 : ℝ) : ℂ)) =
      (phiSeries n α (‖a‖ ^ 2) : ℂ) := by
  have hγ : -1 < α - 2 := by linarith
  have hB : Summable fun k : ℕ ↦ ‖-(k : ℂ)⁻¹‖ * ‖a‖ ^ k := by
    refine (summable_geometric_of_lt_one (norm_nonneg a) ha).of_nonneg_of_le
      (fun k ↦ by positivity) fun k ↦ mul_le_of_le_one_left (by positivity) ?_
    rw [norm_neg, norm_inv, Complex.norm_natCast]
    exact Nat.cast_inv_le_one k
  have h := hasSum_integral_pairing (integrableOn_diskWeight hγ)
    (X := fun τ ↦ conj a * τ) (by fun_prop) (norm_conj_mul_le a)
    (summable_norm_binCoeff (α + n - 1 : ℝ) (norm_nonneg a) ha) hB
    (integral_disk_moment_mul hγ a)
  have h1 : ∫ τ in Metric.ball (0 : ℂ) 1,
      (((α - 2 + 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
        ((∑' k, binCoeff (α + n - 1 : ℝ) k * conj (conj a * τ) ^ k) *
          ∑' k : ℕ, -(k : ℂ)⁻¹ * (conj a * τ) ^ k) =
      ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1,
        ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) * (Complex.log (1 - conj a * τ) *
          (1 - a * conj τ) ^ (-(α + n - 1 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((norm_conj_mul_le a).mono fun τ hτ ↦ ?_)
    have h2 : ‖conj a * τ‖ < 1 := hτ.trans_lt ha
    have h3 : HasSum (fun k : ℕ ↦ -(k : ℂ)⁻¹ * (conj a * τ) ^ k)
        (Complex.log (1 - conj a * τ)) := by
      have := (Complex.hasSum_taylorSeries_neg_log h2).neg
      rw [neg_neg] at this
      exact this.congr_fun fun k ↦ by ring
    dsimp only
    rw [h3.tsum_eq, (hasSum_binCoeff _ (x := conj (conj a * τ)) (by simpa using h2)).tsum_eq,
      map_mul, Complex.conj_conj, show α - 2 + 1 = α - 1 by ring]
    push_cast
    ring
  rw [h1] at h
  have h4 := (hasSum_nat_add_iff' 1).2 h
  have e1 : ((α - 2 : ℝ) : ℂ) + 2 = α := by push_cast; ring
  simp only [sum_range_one, Nat.cast_zero, inv_zero, neg_zero, mul_zero, zero_mul,
    sub_zero] at h4
  rw [phiSeries, Complex.ofReal_neg, Complex.ofReal_tsum, ← tsum_neg, ← h4.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have e2 : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
  have e3 : (ascPochhammer ℂ (k + 1)).eval (α : ℂ) ≠ 0 := by
    rw [← ofReal_ascPochhammer]
    exact_mod_cast (ascPochhammer_pos _ _ (by linarith : (0 : ℝ) < α)).ne'
  have e4 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [binCoeff, e1]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, ofReal_ascPochhammer]
  push_cast
  field_simp

/-- The derivative of `₂F₁(a, b; c; ·)` along the real axis, inside the unit disc. -/
theorem hasDerivAt_ordinaryHypergeometric_ofReal (a b c : ℂ) (hc : ∀ j : ℕ, c ≠ -j) {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ ↦ ordinaryHypergeometric a b c (y : ℂ))
      (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (x : ℂ)) x := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ j : ℕ, c + 1 ≠ -j := fun j h ↦ hc (j + 1) (by
    push_cast
    linear_combination h)
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have h := ((Complex.hasDerivAt_regularizedGaussHGFun a b c hx').const_mul
    (Complex.Gamma c)).comp_ofReal
  have e : a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (x : ℂ) =
      Complex.Gamma c * (a * b * Complex.regularizedGaussHGFun (a + 1) (b + 1) (c + 1) x) := by
    rw [← Complex.Gamma_mul_regularizedGaussHGFun hc1, Complex.Gamma_add_one c hc0]
    field_simp
  rw [e]
  refine h.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y : ℝ in nhds x, |y| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [h1] with y _
  exact (Complex.Gamma_mul_regularizedGaussHGFun hc).symm

/-- The hypergeometric function of real arguments, as a complex number. -/
theorem ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, ofReal_ascPochhammer]

/-- The coefficients of `Φ'`. -/
private theorem phiCoeff_eq (n : ℕ) (hα : 0 < α) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval (α + n - 1) / (ascPochhammer ℝ (k + 1)).eval α =
      (α + n - 1) / α *
        ordinaryHypergeometricCoefficient (α + n - 1 + 1) 1 (α + 1) k := by
  have h1 : (ascPochhammer ℝ k).eval (α + 1) ≠ 0 := (ascPochhammer_pos _ _ (by linarith)).ne'
  have h2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left]
  field_simp

/-- The series `Φ` converges in the unit disc. -/
private theorem summable_phiSeries (n : ℕ) (hα : 0 < α) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ (ascPochhammer ℝ (k + 1)).eval (α + n - 1) /
      ((k + 1) * (ascPochhammer ℝ (k + 1)).eval α) * x ^ (k + 1) := by
  have h := (TauCeti.summable_norm_ordinaryHypergeometricCoefficient_smul_pow (𝔸 := ℝ)
    (α + n - 1 + 1) 1 (α + 1) (x := x) (by rwa [Real.norm_eq_abs])).mul_left
      ‖(α + n - 1) / α‖
  refine h.of_norm_bounded fun k ↦ ?_
  have e : (ascPochhammer ℝ (k + 1)).eval (α + n - 1) /
      ((k + 1) * (ascPochhammer ℝ (k + 1)).eval α) * x ^ (k + 1) =
      (α + n - 1) / α * (ordinaryHypergeometricCoefficient (α + n - 1 + 1) 1 (α + 1) k • x ^ k) *
        (x / (k + 1)) := by
    rw [mul_comm ((k : ℝ) + 1), ← div_div, phiCoeff_eq n hα, smul_eq_mul, pow_succ]
    ring
  rw [e, norm_mul, norm_mul]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1),
    div_le_one (by positivity)]
  exact hx.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg k))

/-- `Φ'(x) = -(N/α) ₂F₁(N + 1, 1; α + 1; x)`, `N = α + n - 1`. -/
theorem hasDerivAt_phiSeries (n : ℕ) (hα : 0 < α) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (phiSeries n α) (-((α + n - 1) / α *
      ordinaryHypergeometric (α + n - 1 + 1) 1 (α + 1) x)) x := by
  obtain ⟨r, h1, h2⟩ := exists_between hx
  have h0 : 0 < r := (abs_nonneg x).trans_lt h1
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  set c := ordinaryHypergeometricCoefficient (α + n - 1 + 1) 1 (α + 1) with hc
  have hu := (TauCeti.summable_norm_ordinaryHypergeometricCoefficient_smul_pow (𝔸 := ℝ)
    (α + n - 1 + 1) 1 (α + 1) hr).mul_left ‖(α + n - 1) / α‖
  have hderiv : ∀ (k : ℕ) (y : ℝ), HasDerivAt
      (fun y ↦ (ascPochhammer ℝ (k + 1)).eval (α + n - 1) /
        ((k + 1) * (ascPochhammer ℝ (k + 1)).eval α) * y ^ (k + 1))
      ((α + n - 1) / α * (c k • y ^ k)) y := fun k y ↦ by
    refine ((hasDerivAt_pow (k + 1) y).const_mul _).congr_deriv ?_
    have h4 := phiCoeff_eq n hα k
    rw [← hc] at h4
    rw [Nat.add_sub_cancel, smul_eq_mul, ← mul_assoc _ (c k), ← h4]
    push_cast
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected (fun k y _ ↦ hderiv k y)
    (fun k y hy ↦ ?_) (mem_Ioo.2 ⟨neg_neg_of_pos h0, h0⟩)
    (summable_phiSeries n hα (by simp)) (abs_lt.1 h1)
  · refine h.neg.congr_deriv ?_
    rw [tsum_mul_left, (TauCeti.hasSum_ordinaryHypergeometric (𝔸 := ℝ) (α + n - 1 + 1) 1
      (α + 1) (by rwa [Real.norm_eq_abs])).tsum_eq]
  · rw [norm_mul, norm_smul, norm_smul, norm_pow, norm_pow]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
    exact (abs_lt.2 hy).le

/-- **Remark 6**: the first term in the integral for `h⁰_α` does not depend on `a`. -/
theorem remark6_first (hα : 1 < α) (N : ℝ) {a : ℂ} (ha : ‖a‖ < 1) : mInt (α - 2) N 0 a = 1 := by
  rw [mInt_eq_hyp (by linarith) ha, TauCeti.ordinaryHypergeometric_symm, Complex.ofReal_zero,
    ← neg_zero, ← Nat.cast_zero, TauCeti.ordinaryHypergeometric_neg_nat_eq_sum]
  simp

/-- `Φ_{n+1} - Φ_n = -(₂F₁(N, 1; α; x) - 1)/N`, `N = α + n - 1`. -/
private theorem phiSeries_succ (n : ℕ) (hn : 0 < n) (hα : 1 < α) {x : ℝ} (hx : |x| < 1) :
    phiSeries (n + 1) α x =
      phiSeries n α x - (ordinaryHypergeometric (α + n - 1) 1 α x - 1) / (α + n - 1) := by
  have hα0 : 0 < α := by linarith
  have hN : α + n - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (by linarith : (0 : ℝ) < α + n - 1).ne'
  have hF := TauCeti.hasSum_ordinaryHypergeometric (𝔸 := ℝ) (α + n - 1) 1 α
    (x := x) (by rwa [Real.norm_eq_abs])
  have h1 := (hasSum_nat_add_iff' 1).2 hF
  simp only [sum_range_one, ordinaryHypergeometricCoefficient, pow_zero, smul_eq_mul,
    Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one,
    mul_one] at h1
  have h2 := (summable_phiSeries n hα0 hx).hasSum.add (h1.div_const (α + n - 1))
  have h3 : -phiSeries (n + 1) α x =
      -phiSeries n α x + (ordinaryHypergeometric (α + n - 1) 1 α x - 1) / (α + n - 1) := by
    rw [phiSeries, phiSeries, neg_neg, neg_neg]
    refine (h2.congr_fun fun k ↦ ?_).tsum_eq
    have e1 : (ascPochhammer ℝ (k + 1)).eval (α + (n + 1 : ℕ) - 1) =
        (ascPochhammer ℝ (k + 1)).eval (α + n - 1) * (α + n - 1 + (k + 1 : ℕ)) /
          (α + n - 1) := by
      rw [eq_div_iff hN, show α + (n + 1 : ℕ) - 1 = α + n - 1 + 1 by push_cast; ring,
        mul_comm, ← TauCeti.ascPochhammer_succ_eval_left, ascPochhammer_succ_eval]
    have e2 : (ascPochhammer ℝ (k + 1)).eval α ≠ 0 := (ascPochhammer_pos _ _ hα0).ne'
    have e3 : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
    have e4 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [e1, ascPochhammer_eval_one]
    push_cast
    field_simp
  linear_combination -h3

/-- Euler's transformation: `₂F₁(α + n - 1, 1; α; x)` is a polynomial over `(1 - x)^n`. -/
private theorem hyp_one_eq_div (m : ℕ) (hα : 1 < α) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ordinaryHypergeometric (α + (m + 1 : ℕ) - 1) 1 α x =
      (∑ k ∈ range (m + 1), ordinaryHypergeometricCoefficient (-(m : ℝ)) (α - 1) α k * x ^ k) /
        (1 - x) ^ (m + 1) := by
  have hx : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have hc : ∀ k : ℕ, (α : ℂ) ≠ -k := fun k h ↦ by
    have h' : α = -k := by exact_mod_cast h
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have e := Complex.ordinaryHypergeometric_euler ((α + (m + 1 : ℕ) - 1 : ℝ) : ℂ) 1 hc hx
  have e1 : (α : ℂ) - (α + (m + 1 : ℕ) - 1 : ℝ) - 1 = -((m + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : (α : ℂ) - (α + (m + 1 : ℕ) - 1 : ℝ) = ((-(m : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have e3 : (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e3, e2, ← ofReal_ordinaryHypergeometric, Complex.cpow_neg, Complex.cpow_natCast,
    ← Complex.ofReal_one, ← ofReal_ordinaryHypergeometric] at e
  have e4 : ordinaryHypergeometric (α + (m + 1 : ℕ) - 1) 1 α x =
      ((1 - x) ^ (m + 1))⁻¹ * ordinaryHypergeometric (-(m : ℝ)) (α - 1) α x := by
    exact_mod_cast e
  rw [e4, TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, inv_mul_eq_div]
  simp only [smul_eq_mul]

/-- `Φ` is `log (1 - x)` plus a rational function. -/
private theorem exists_phiSeries_eq (hα : 1 < α) (m : ℕ) : ∃ Q : Polynomial ℝ,
    ∀ x ∈ Ico (0 : ℝ) 1, phiSeries (m + 1) α x = Real.log (1 - x) + Q.eval x / (1 - x) ^ m := by
  induction m with
  | zero =>
    refine ⟨0, fun x hx ↦ ?_⟩
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
      (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have h1 : phiSeries (0 + 1) α x = Real.log (1 - x) := by
      rw [phiSeries, neg_eq_iff_eq_neg, ← h.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      have e : (ascPochhammer ℝ (k + 1)).eval α ≠ 0 :=
        (ascPochhammer_pos _ _ (by linarith)).ne'
      rw [show α + ((0 + 1 : ℕ) : ℝ) - 1 = α by push_cast; ring]
      field_simp
    simp [h1]
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih
    set P : Polynomial ℝ := ∑ k ∈ range (m + 1),
      Polynomial.C (ordinaryHypergeometricCoefficient (-(m : ℝ)) (α - 1) α k) * Polynomial.X ^ k
      with hP
    set N : ℝ := α + (m + 1 : ℕ) - 1 with hN
    refine ⟨Q * (1 - Polynomial.X) - Polynomial.C N⁻¹ *
      (P - (1 - Polynomial.X) ^ (m + 1)), fun x hx ↦ ?_⟩
    have h1 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have h2 : P.eval x = ∑ k ∈ range (m + 1),
        ordinaryHypergeometricCoefficient (-(m : ℝ)) (α - 1) α k * x ^ k := by
      simp [hP, Polynomial.eval_finsetSum]
    have hN0 : N ≠ 0 := by
      have : N = α + m := by rw [hN]; push_cast; ring
      rw [this]
      positivity
    rw [phiSeries_succ (m + 1) m.succ_pos hα (by rw [abs_of_nonneg hx.1]; exact hx.2), hQ x hx,
      ← hN, hN, hyp_one_eq_div m hα hx.1 hx.2, ← h2, ← hN]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X]
    rw [pow_succ]
    field_simp
    ring

/-- `Φ'(|a|²)` as an integral over the disc. -/
private theorem phiSeries_deriv_eq_integral (n : ℕ) (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) :
    ((-((α + n - 1) / α * ordinaryHypergeometric (α + n - 1 + 1) 1 (α + 1) (‖a‖ ^ 2)) : ℝ) : ℂ) =
      (-(α + n - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 1) : ℝ) *
        ((1 - a * conj τ) ^ (-(α + n : ℝ) : ℂ) * (1 - conj a * τ)⁻¹) := by
  have h := mInt_eq_hyp (γ := α - 1) (by linarith) ha (α + n) 1
  simp only [mInt, Complex.ofReal_one, Complex.cpow_neg_one, sub_add_cancel] at h
  have e1 : ((α - 1 : ℝ) : ℂ) + 2 = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
  have key : ((ordinaryHypergeometric (α + n - 1 + 1) 1 (α + 1) (‖a‖ ^ 2) : ℝ) : ℂ) =
      ordinaryHypergeometric ((α + n : ℝ) : ℂ) 1 ((α + 1 : ℝ) : ℂ) ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_add_cancel, ofReal_ordinaryHypergeometric, Complex.ofReal_one]
  rw [e1, ← key] at h
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith : α ≠ 0)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.ofReal_neg, Complex.ofReal_mul, ← h]
  push_cast
  field_simp

/-- **Remark 6**: the integral with the logarithm is `Φ(|a|²)` with `Φ(0) = 0`; the formula for `Φ'`
has the factor `-(α + n - 1)` (in the paper `α + n`); and `Φ` is `log (1 - x)` plus a rational
function. -/
theorem remark6_phi (hn : 0 < n) (hα : 1 < α) : ∃ Φ Φ' : ℝ → ℝ, Φ 0 = 0 ∧
    (∀ a : ℂ, ‖a‖ < 1 →
      ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
        (Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-(α + n - 1 : ℝ) : ℂ)) =
      (Φ (‖a‖ ^ 2) : ℂ)) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt Φ (Φ' x) x) ∧
    (∀ a : ℂ, ‖a‖ < 1 → (Φ' (‖a‖ ^ 2) : ℂ) =
      (-(α + n - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 1) : ℝ) *
        ((1 - a * conj τ) ^ (-(α + n : ℝ) : ℂ) * (1 - conj a * τ)⁻¹)) ∧
    ∃ Q : Polynomial ℝ, ∀ x ∈ Ico (0 : ℝ) 1,
      Φ x = Real.log (1 - x) + Q.eval x / (1 - x) ^ (n - 1) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨phiSeries (m + 1) α, fun x ↦ -((α + (m + 1 : ℕ) - 1) / α *
    ordinaryHypergeometric (α + (m + 1 : ℕ) - 1 + 1) 1 (α + 1) x), by simp [phiSeries],
    fun a ha ↦ integral_log_eq_phiSeries (m + 1) hα ha,
    fun x hx ↦ hasDerivAt_phiSeries (m + 1) hα0 (abs_lt.2 hx),
    fun a ha ↦ phiSeries_deriv_eq_integral (m + 1) hα ha, ?_⟩
  rw [Nat.add_sub_cancel]
  exact exists_phiSeries_eq hα m

/-- `|a|²` is `absASq`. -/
theorem norm_aFun_sq {ζ z : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) :
    ‖aFun ζ z‖ ^ 2 = absASq ζ z := by
  rw [← Kernel.norm_aPar_sq (Kernel.mem_dom_iff.1 hz).le (Kernel.mem_dom_iff.1 hζ).le]
  simp only [aFun, Kernel.aPar, Kernel.rhoBall_eq, neg_sub, Complex.ofReal_mul]

/-- `|a|² < 1` off the diagonal. -/
theorem norm_aFun_lt_one {ζ z : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) : ‖aFun ζ z‖ < 1 := by
  have h1 := Kernel.absASq_lt_one (Kernel.mem_dom_iff.1 hz) (Kernel.mem_dom_iff.1 hζ).le h
  rw [← norm_aFun_sq hζ hz] at h1
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1

/-- `ζ ↦ |a|²` is differentiable. -/
theorem differentiableAt_absASq {ζ z : Fin n → ℂ} (h : 1 - bdot ζ z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ absASq w z) ζ := by
  have h1 : DifferentiableAt ℝ (fun w ↦ 1 - bdot w z) ζ := by
    unfold bdot
    fun_prop
  have h2 : DifferentiableAt ℝ (fun w ↦ rhoBall n w) ζ :=
    ((contDiff_rhoBall n).differentiable (by simp)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun w ↦ ‖1 - bdot w z‖ ^ 2) ζ := h1.norm_sq ℝ
  have h4 : DifferentiableAt ℝ (fun w ↦ rhoBall n w * rhoBall n z) ζ := h2.mul_const _
  have h5 : ‖1 - bdot ζ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have h6 := h4.fun_mul (h3.fun_inv h5)
  simpa only [absASq, div_eq_mul_inv] using h6

/-- The chain rule for `∂/∂z_j` of a complex function of a real function; `dz_ofReal_comp` is the
case of real values. -/
theorem dz_comp_ofReal {G : ℝ → ℂ} {G' : ℂ} {r : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ} (j : Fin n)
    (hG : HasDerivAt G G' (r z)) (hr : DifferentiableAt ℝ r z) :
    dz j (fun w ↦ G (r w)) z = G' * dz j (fun w ↦ (r w : ℂ)) z := by
  have h1 : HasFDerivAt (fun w ↦ G (r w)) _ z := hG.hasFDerivAt.comp z hr.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ (r w : ℂ)) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt
  simp only [dz, h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, Complex.real_smul]
  ring

/-- **Remark 6**: `∂m_{γ,j,k} = (jk/(γ+2)) m_{γ+1,j+1,k+1} ∂|a|²`; the paper has `jk/γ`. -/
theorem remark6_dm (hγ : -1 < γ) (j k : ℝ) {ζ z : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (i : Fin n) :
    dz i (fun w ↦ mInt γ j k (aFun w z)) ζ =
      (j * k / (γ + 2) : ℝ) * mInt (γ + 1) (j + 1) (k + 1) (aFun ζ z) *
        dz i (fun w ↦ ((‖aFun w z‖ ^ 2 : ℝ) : ℂ)) ζ := by
  have hev : ∀ᶠ w in nhds ζ, w ∈ dom (rhoBall n) ∧ w ≠ z :=
    ((isOpen_lt (contDiff_rhoBall n).continuous continuous_const).eventually_mem
      hζ).and (isOpen_ne.eventually_mem h)
  have e1 : (fun w ↦ mInt γ j k (aFun w z)) =ᶠ[nhds ζ] fun w ↦
      ordinaryHypergeometric (j : ℂ) k ((γ : ℂ) + 2) ((absASq w z : ℝ) : ℂ) :=
    hev.mono fun w hw ↦ by
      dsimp only
      rw [mInt_eq_hyp hγ (norm_aFun_lt_one hw.1 hz hw.2), norm_aFun_sq hw.1 hz]
  have e2 : (fun w ↦ ((‖aFun w z‖ ^ 2 : ℝ) : ℂ)) =ᶠ[nhds ζ] fun w ↦ (absASq w z : ℂ) :=
    hev.mono fun w hw ↦ by
      dsimp only
      rw [norm_aFun_sq hw.1 hz]
  have hx : |absASq ζ z| < 1 := by
    rw [← norm_aFun_sq hζ hz, abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (norm_nonneg _) (norm_aFun_lt_one hζ hz h) two_ne_zero
  have hc : ∀ l : ℕ, (γ : ℂ) + 2 ≠ -l := fun l hl ↦ by
    have h' : γ + 2 = -l := by exact_mod_cast hl
    linarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]
  have hA : 1 - bdot ζ z ≠ 0 := fun h' ↦ by
    have := Kernel.re_pos (Kernel.mem_dom_iff.1 hζ).le (Kernel.mem_dom_iff.1 hz)
    simp [h'] at this
  rw [dz_congr e1, dz_congr e2, dz_comp_ofReal (r := fun w ↦ absASq w z) i
    (hasDerivAt_ordinaryHypergeometric_ofReal (j : ℂ) k _ hc hx) (differentiableAt_absASq hA),
    mInt_eq_hyp (by linarith) (norm_aFun_lt_one hζ hz h), norm_aFun_sq hζ hz]
  have e3 : ((γ + 1 : ℝ) : ℂ) + 2 = (γ : ℂ) + 2 + 1 := by push_cast; ring
  rw [e3]
  push_cast
  rfl

/-- **Remark 6**: for `1 ≤ q ≤ n - 1` the fibre integrals of the kernel `h^q_α` are Jacobi
polynomials in `|a|²` divided by `(1 - |a|²)^{n-1}`. -/
theorem remark6_jacobi {q : ℕ} (hα : 1 < α) (hq : 1 ≤ q) (hqn : q + 1 ≤ n) {a : ℂ}
    (ha : ‖a‖ < 1) :
    mInt (α - 2) (α + n - q - 1) q a =
      (((1 - ‖a‖ ^ 2) ^ (n - 1))⁻¹ * ((n - q - 1).factorial /
        (ascPochhammer ℝ (n - q - 1)).eval α) *
          jacobiAt (n - q - 1) (α - 1) (1 - n) (‖a‖ ^ 2) : ℝ) ∧
    mInt (α - 1) (α + n - q) q a =
      (((1 - ‖a‖ ^ 2) ^ (n - 1))⁻¹ * ((n - q - 1).factorial /
        (ascPochhammer ℝ (n - q - 1)).eval (α + 1)) *
          jacobiAt (n - q - 1) α (1 - n) (‖a‖ ^ 2) : ℝ) := by
  have h0 : 0 ≤ ‖a‖ ^ 2 := by positivity
  have h1 : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have hn : n - 1 = (n - q - 1) + (q - 1) + 1 := by omega
  have hq1 : q - 1 + 1 = q := by omega
  have hM : ((n - q - 1 : ℕ) : ℝ) = n - q - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hqn]
    push_cast
    ring
  have hb : -((n - 1 : ℕ) : ℝ) = 1 - n := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have e1 := Kernel.hyp_eq_jacobiAt (a := α - 1) (m := α + n - q - 1) hn (by linarith)
    (by rw [hM]; ring) h0 h1
  have e2 := Kernel.hyp_eq_jacobiAt (a := α) (m := α + n - q) hn (by linarith)
    (by rw [hM]; ring) h0 h1
  rw [hq1, hb] at e1 e2
  rw [sub_add_cancel] at e1
  rw [mInt_eq_hyp (by linarith) ha, mInt_eq_hyp (by linarith) ha]
  have c1 : ((α - 2 : ℝ) : ℂ) + 2 = (α : ℂ) := by push_cast; ring
  have c2 : ((α - 1 : ℝ) : ℂ) + 2 = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, Complex.ofReal_natCast]
  exact ⟨e1, e2⟩

end CH
