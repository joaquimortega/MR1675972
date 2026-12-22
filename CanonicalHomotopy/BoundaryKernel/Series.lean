/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Elementary
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.CoefficientAsymptotics

/-!
# Binomial kernels against orthogonal powers

If the powers of a bounded function `X` are orthogonal for a weight `w`, with
`∫ w X^k X̄^l = δ_{kl} k!/(c)_k t^k`, then `∫ w (1 - X̄)^{-a} (1 - X)^{-b} = ₂F₁(a, b; c; t)`.
This is used for `X = ζ·z̄` in the ball (module M07) and for `X = āτ` in the disc: the function
`m_{γ,j,k}` of the proof of Theorem 5.1 (module M08).
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat

namespace CH

theorem ofReal_ascPochhammer (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- The coefficients of `(1 - x)^{-a}`. -/
@[expose] noncomputable def binCoeff (a : ℂ) (k : ℕ) : ℂ := (ascPochhammer ℂ k).eval a / k !

theorem hasSum_binCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ binCoeff a k * x ^ k) ((1 - x) ^ (-a)) := by
  have h1 : ∀ k : ℕ, (1 : ℂ) ≠ -k := fun k h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h := TauCeti.hasSum_ordinaryHypergeometric a 1 1 hx
  rw [Complex.ordinaryHypergeometric_eq_one_sub_cpow_neg a h1 hx] at h
  refine h.congr_fun fun k ↦ ?_
  have h3 : (ascPochhammer ℂ k).eval 1 ≠ 0 := by
    rw [ascPochhammer_eval_one]; exact_mod_cast k.factorial_ne_zero
  rw [binCoeff, smul_eq_mul]
  field_simp

theorem summable_norm_binCoeff (a : ℂ) {R : ℝ} (h0 : 0 ≤ R) (hR : R < 1) :
    Summable fun k ↦ ‖binCoeff a k‖ * R ^ k := by
  obtain ⟨S, h1, h2⟩ := exists_between hR
  have h3 : ‖(S : ℂ)‖ = S := by simp [abs_of_nonneg (h0.trans h1.le)]
  have h4 := ((hasSum_binCoeff a (x := S) (by rwa [h3])).summable.tendsto_atTop_zero).norm
  simp only [norm_mul, norm_pow, h3, norm_zero] at h4
  have hS : 0 < S := h0.trans_lt h1
  obtain ⟨M, hM⟩ := h4.bddAbove_range
  have h5 : Summable fun k ↦ M * (R / S) ^ k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hS).2 h1)).mul_left M
  refine h5.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have h6 : ‖binCoeff a k‖ * S ^ k ≤ M := hM ⟨k, rfl⟩
  calc ‖binCoeff a k‖ * R ^ k = ‖binCoeff a k‖ * S ^ k * (R / S) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ M * (R / S) ^ k := by gcongr

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w X : Ω → ℂ} {R : ℝ} {A B : ℕ → ℂ}

/-- Integration of a power series in `X` term by term. -/
theorem hasSum_integral_mul_pow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k) :
    HasSum (fun k ↦ A k * ∫ x, w x * X x ^ k ∂μ) (∫ x, w x * ∑' k, A k * X x ^ k ∂μ) := by
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (fun k x ↦ ‖w x‖ * (‖A k‖ * R ^ k))
    (fun k ↦ ((hw.1.mul (hX.pow k)).const_mul _)) (fun k ↦ ?_)
    (Eventually.of_forall fun x ↦ hA.mul_left _) ?_ ?_
  · filter_upwards [hXR] with x hx
    rw [norm_mul, norm_mul, norm_pow, mul_left_comm]
    gcongr
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · filter_upwards [hXR] with x hx
    have h1 : Summable fun k ↦ A k * X x ^ k := by
      refine hA.of_norm_bounded fun k ↦ ?_
      rw [norm_mul, norm_pow]
      gcongr
    simpa only [mul_left_comm] using h1.hasSum.mul_left (w x)

theorem norm_tsum_mul_pow_le (hA : Summable fun k ↦ ‖A k‖ * R ^ k) {x : ℂ}
    (hx : ‖x‖ ≤ R) : ‖∑' k, A k * x ^ k‖ ≤ ∑' k, ‖A k‖ * R ^ k := by
  refine tsum_of_norm_bounded hA.hasSum fun k ↦ ?_
  rw [norm_mul, norm_pow]
  gcongr

theorem aestronglyMeasurable_tsum_mul_pow (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k) :
    AEStronglyMeasurable (fun x ↦ ∑' k, A k * X x ^ k) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N x ↦ ∑ k ∈ range N, A k * X x ^ k) (fun N ↦ ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hX.pow k).const_mul _
  · filter_upwards [hXR] with x hx
    have h1 : Summable fun k ↦ A k * X x ^ k := by
      refine hA.of_norm_bounded fun k ↦ ?_
      rw [norm_mul, norm_pow]
      gcongr
    exact h1.hasSum.tendsto_sum_nat

/-- Two power series, in `X̄` and in `X`, against a weight for which the powers of `X` are
orthogonal. -/
theorem hasSum_integral_pairing (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (hA : Summable fun k ↦ ‖A k‖ * R ^ k)
    (hB : Summable fun k ↦ ‖B k‖ * R ^ k) {M : ℕ → ℂ}
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ = if k = l then M k else 0) :
    HasSum (fun k ↦ A k * B k * M k)
      (∫ x, w x * ((∑' k, A k * conj (X x) ^ k) * ∑' k, B k * X x ^ k) ∂μ) := by
  have hX' : AEStronglyMeasurable (fun x ↦ conj (X x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hX
  have hXR' : ∀ᵐ x ∂μ, ‖conj (X x)‖ ≤ R := by simpa using hXR
  have hGm := aestronglyMeasurable_tsum_mul_pow hX hXR hB
  have hw' : Integrable (fun x ↦ w x * ∑' k, B k * X x ^ k) μ :=
    hw.mul_bdd hGm (hXR.mono fun x hx ↦ norm_tsum_mul_pow_le hB hx)
  have h1 := hasSum_integral_mul_pow hw' hX' hXR' hA
  have h2 : ∀ k, ∫ x, w x * (∑' k, B k * X x ^ k) * conj (X x) ^ k ∂μ = B k * M k := by
    intro k
    have hw2 : Integrable (fun x ↦ w x * conj (X x) ^ k) μ :=
      hw.mul_bdd (c := R ^ k) (hX'.pow k) (hXR'.mono fun x hx ↦ by
        rw [norm_pow]; gcongr)
    have h3 := hasSum_integral_mul_pow hw2 hX hXR hB
    have h4 : ∀ l, B l * ∫ x, w x * conj (X x) ^ k * X x ^ l ∂μ =
        if l = k then B k * M k else 0 := by
      intro l
      have : ∀ x, w x * conj (X x) ^ k * X x ^ l = w x * (X x ^ l * conj (X x) ^ k) :=
        fun x ↦ by ring
      simp_rw [this, hM]
      split_ifs with h
      · rw [h]
      · simp
    simp_rw [h4] at h3
    rw [← h3.unique (hasSum_ite_eq k (B k * M k))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  simp_rw [h2, ← mul_assoc] at h1
  convert h1 using 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- **The master integral**: `∫ w (1 - X̄)^{-a} (1 - X)^{-b} = ₂F₁(a, b; c; t)`. -/
theorem integral_cpow_mul_cpow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hR : R < 1) (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1)
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ =
      if k = l then k ! / (ascPochhammer ℂ k).eval c * t ^ k else 0) :
    ∫ x, w x * ((1 - conj (X x)) ^ (-a) * (1 - X x) ^ (-b)) ∂μ =
      ordinaryHypergeometric a b c t := by
  have h0 : 0 ≤ R := by
    have : NeZero μ := ⟨fun h ↦ by simpa [h] using hM 0 0⟩
    obtain ⟨x, hx⟩ := hXR.exists
    exact (norm_nonneg _).trans hx
  have h1 := hasSum_integral_pairing hw hX hXR (summable_norm_binCoeff a h0 hR)
    (summable_norm_binCoeff b h0 hR) hM
  have h2 := TauCeti.hasSum_ordinaryHypergeometric a b c ht
  have h3 : (fun k ↦ binCoeff a k * binCoeff b k *
      (k ! / (ascPochhammer ℂ k).eval c * t ^ k)) =
      fun k ↦ ordinaryHypergeometricCoefficient a b c k • t ^ k := by
    ext k
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp only [binCoeff, ordinaryHypergeometricCoefficient, smul_eq_mul]
    field_simp
  rw [h3] at h1
  rw [← h1.unique h2]
  refine integral_congr_ae (hXR.mono fun x hx ↦ ?_)
  have h4 : ‖X x‖ < 1 := hx.trans_lt hR
  simp only [(hasSum_binCoeff a (x := conj (X x)) (by simpa using h4)).tsum_eq,
    (hasSum_binCoeff b h4).tsum_eq]

/-- The master integral with an additional factor `X`:
`∫ w X (1 - X̄)^{-a} (1 - X)^{-b} = (a/c) t ₂F₁(a + 1, b; c + 1; t)`. -/
theorem integral_mul_cpow_mul_cpow (hw : Integrable w μ) (hX : AEStronglyMeasurable X μ)
    (hR : R < 1) (hXR : ∀ᵐ x ∂μ, ‖X x‖ ≤ R) (a b c : ℂ) {t : ℂ} (ht : ‖t‖ < 1)
    (hM : ∀ k l, ∫ x, w x * (X x ^ k * conj (X x) ^ l) ∂μ =
      if k = l then k ! / (ascPochhammer ℂ k).eval c * t ^ k else 0) :
    ∫ x, w x * (X x * ((1 - conj (X x)) ^ (-a) * (1 - X x) ^ (-b))) ∂μ =
      a / c * t * ordinaryHypergeometric (a + 1) b (c + 1) t := by
  have h0 : 0 ≤ R := by
    have : NeZero μ := ⟨fun h ↦ by simpa [h] using hM 0 0⟩
    obtain ⟨x, hx⟩ := hXR.exists
    exact (norm_nonneg _).trans hx
  set B : ℕ → ℂ := fun k ↦ if k = 0 then 0 else binCoeff b (k - 1) with hBdef
  have hBs : Summable fun k ↦ ‖B k‖ * R ^ k := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_norm_binCoeff b h0 hR).mul_left R).congr fun k ↦ ?_
    simp only [hBdef, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, pow_succ]
    ring
  have h1 := hasSum_integral_pairing hw hX hXR (summable_norm_binCoeff a h0 hR) hBs hM
  have h2 := (TauCeti.hasSum_ordinaryHypergeometric (a + 1) b (c + 1) ht).mul_left (a / c * t)
  rw [← hasSum_nat_add_iff' 1] at h1
  have h3 : (fun k ↦ binCoeff a (k + 1) * B (k + 1) *
      ((k + 1)! / (ascPochhammer ℂ (k + 1)).eval c * t ^ (k + 1))) =
      fun k ↦ a / c * t * (ordinaryHypergeometricCoefficient (a + 1) b (c + 1) k • t ^ k) := by
    ext k
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hk' : ((k + 1)! : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
    simp only [binCoeff, ordinaryHypergeometricCoefficient, smul_eq_mul, hBdef,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one, pow_succ]
    field_simp
  rw [h3] at h1
  have hB0 : B 0 = 0 := by simp [hBdef]
  simp only [Finset.range_one, Finset.sum_singleton, hB0, mul_zero, zero_mul, sub_zero] at h1
  rw [← h1.unique h2]
  refine integral_congr_ae (hXR.mono fun x hx ↦ ?_)
  have h4 : ‖X x‖ < 1 := hx.trans_lt hR
  have h5 : ∑' k, B k * X x ^ k = X x * (1 - X x) ^ (-b) := by
    have h6 := (hasSum_binCoeff b h4).mul_left (X x)
    refine HasSum.tsum_eq ?_
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, hBdef, ite_true, zero_mul, sub_zero]
    refine h6.congr_fun fun k ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      pow_succ]
    ring
  simp only [h5, (hasSum_binCoeff a (x := conj (X x)) (by simpa using h4)).tsum_eq]
  ring

end Pairing

end CH
