/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
public import CanonicalHomotopy.BoundaryKernel.Series
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation

/-!
# The Jacobi polynomials of the kernel (5.3)

`jacobiAt M a b t` as a hypergeometric polynomial, Euler's transformation, and the difference of
two consecutive values of the first parameter, which vanishes at `t = 1`.
-/

public section

open Finset
open scoped Nat

namespace CH.Kernel

/-- The identity of the coefficients of `t^{k+1}` in `jacobiAt_sub`. -/
private theorem jacobiAt_sub_coeff {m k : ℕ} (hk : k ≤ m) (a s : ℝ) :
    ((m + 1).choose (k + 1) : ℝ) *
        ((ascPochhammer ℝ (k + 1)).eval s *
            (ascPochhammer ℝ (m + 1 - (k + 1))).eval (a + ((k + 1 : ℕ) : ℝ) + 1) -
          (ascPochhammer ℝ (k + 1)).eval (s - 1) *
            (ascPochhammer ℝ (m + 1 - (k + 1))).eval (a + ((k + 1 : ℕ) : ℝ))) / (m + 1)! =
      (m.choose (k + 1) : ℝ) * (ascPochhammer ℝ (k + 1)).eval s *
          (ascPochhammer ℝ (m - (k + 1))).eval (a + ((k + 1 : ℕ) : ℝ) + 1) / m ! +
        (m.choose k : ℝ) * (ascPochhammer ℝ k).eval s *
          (ascPochhammer ℝ (m - k)).eval (a + k + 1) / m ! := by
  have hf : ((m + 1)! : ℝ) = (m + 1) * m ! := by push_cast [Nat.factorial_succ]; ring
  have hf0 : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hs1 : (ascPochhammer ℝ (k + 1)).eval (s - 1) = (s - 1) * (ascPochhammer ℝ k).eval s := by
    rw [TauCeti.ascPochhammer_succ_eval_left, sub_add_cancel]
  rcases hk.eq_or_lt with rfl | hk
  · simp only [Nat.choose_self, Nat.choose_succ_self, Nat.sub_self, ascPochhammer_zero,
      Polynomial.eval_one, hf, hs1, ascPochhammer_succ_eval]
    push_cast
    field_simp
    ring
  · obtain ⟨l, rfl⟩ : ∃ l, m = k + 1 + l := ⟨m - k - 1, by omega⟩
    have e1 : k + 1 + l + 1 - (k + 1) = l + 1 := by omega
    have e2 : k + 1 + l - (k + 1) = l := by omega
    have e3 : k + 1 + l - k = l + 1 := by omega
    have c1 : ((k + 1 + l + 1).choose (k + 1) : ℝ) =
        (k + 1 + l).choose k + (k + 1 + l).choose (k + 1) := by
      exact_mod_cast Nat.choose_succ_succ _ _
    have c2 : ((k + 1 + l).choose (k + 1) : ℝ) * (k + 1) = (k + 1 + l).choose k * (l + 1) := by
      have := Nat.choose_succ_right_eq (k + 1 + l) k
      rw [e3] at this
      exact_mod_cast this
    have p1 : (ascPochhammer ℝ (l + 1)).eval (a + ((k + 1 : ℕ) : ℝ) + 1) =
        (ascPochhammer ℝ l).eval (a + ((k + 1 : ℕ) : ℝ) + 1) * (a + (k + 1) + 1 + l) := by
      rw [ascPochhammer_succ_eval]; push_cast; ring
    have p2 : (ascPochhammer ℝ (l + 1)).eval (a + ((k + 1 : ℕ) : ℝ)) =
        (a + (k + 1)) * (ascPochhammer ℝ l).eval (a + ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [TauCeti.ascPochhammer_succ_eval_left]; push_cast; ring
    have p3 : a + (k : ℝ) + 1 = a + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [e1, e2, e3, p1, p3, p2, hs1, ascPochhammer_succ_eval, hf, c1]
    set X := (ascPochhammer ℝ l).eval (a + ((k + 1 : ℕ) : ℝ) + 1)
    set Y := (ascPochhammer ℝ k).eval s
    set u : ℝ := ((k + 1 + l).choose k : ℝ)
    set v : ℝ := ((k + 1 + l).choose (k + 1) : ℝ)
    push_cast at hm0 ⊢
    field_simp
    linear_combination (Y * X * (a + (k + 1) - s - k)) * c2

/-- `P_{m+1}^{(a,b)} - P_{m+1}^{(a-1,b)} = (1 - t) P_m^{(a,b+1)}` at `1 - 2t`. -/
theorem jacobiAt_sub (m : ℕ) (a b t : ℝ) :
    jacobiAt (m + 1) a b t - jacobiAt (m + 1) (a - 1) b t = (1 - t) * jacobiAt m a (b + 1) t := by
  set s := a + b + (m + 1 : ℕ) + 1 with hs
  set d : ℕ → ℝ := fun k ↦ (-1) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ k).eval s *
    (ascPochhammer ℝ (m - k)).eval (a + k + 1) / m ! with hd
  set c : ℕ → ℝ := fun k ↦ (-1) ^ k * ((m + 1).choose k : ℝ) *
    ((ascPochhammer ℝ k).eval s * (ascPochhammer ℝ (m + 1 - k)).eval (a + k + 1) -
      (ascPochhammer ℝ k).eval (s - 1) * (ascPochhammer ℝ (m + 1 - k)).eval (a + k)) /
        (m + 1)! with hc
  have hf : ((m + 1)! : ℝ) = (m + 1) * m ! := by push_cast [Nat.factorial_succ]; ring
  have hf0 : (m ! : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
  have h0 : c 0 = d 0 := by
    simp only [hc, hd, pow_zero, Nat.choose_zero_right, ascPochhammer_zero, Polynomial.eval_one,
      Nat.sub_zero, Nat.cast_zero, add_zero, hf]
    rw [ascPochhammer_succ_eval, TauCeti.ascPochhammer_succ_eval_left]
    push_cast
    field_simp
    ring
  have hsucc : ∀ k ≤ m, c (k + 1) = d (k + 1) - d k := fun k hk ↦ by
    simp only [hc, hd, pow_succ]
    linear_combination (-(-1) ^ k) * jacobiAt_sub_coeff hk a s
  have h1 : jacobiAt (m + 1) a b t - jacobiAt (m + 1) (a - 1) b t =
      ∑ k ∈ range (m + 1 + 1), c k * t ^ k := by
    rw [jacobiAt, jacobiAt, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hc]
    rw [show a - 1 + b + ((m + 1 : ℕ) : ℝ) + 1 = s - 1 by rw [hs]; ring,
      show a - 1 + (k : ℝ) + 1 = a + k by ring, ← hs]
    ring
  have h2 : jacobiAt m a (b + 1) t = ∑ k ∈ range (m + 1), d k * t ^ k := by
    rw [jacobiAt]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hd]
    rw [show a + (b + 1) + (m : ℝ) + 1 = s by rw [hs]; push_cast; ring]
    ring
  have hd0 : d (m + 1) = 0 := by simp [hd]
  have h3 : ∑ k ∈ range (m + 1), d k * t ^ k = ∑ k ∈ range (m + 1), d (k + 1) * t ^ (k + 1) +
      d 0 := by
    have h4 := sum_range_succ' (fun k ↦ d k * t ^ k) (m + 1)
    rw [sum_range_succ, hd0, zero_mul, add_zero, pow_zero, mul_one] at h4
    exact h4
  rw [h1, h2, sum_range_succ', h0, pow_zero, mul_one, sub_mul, one_mul]
  nth_rewrite 1 [h3]
  rw [mul_sum, add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hsucc k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  ring

/-- `P_0 = 1`. -/
theorem jacobiAt_zero (a b t : ℝ) : jacobiAt 0 a b t = 1 := by simp [jacobiAt]

theorem continuous_jacobiAt (m : ℕ) (a b : ℝ) : Continuous (jacobiAt m a b) := by
  unfold jacobiAt
  fun_prop

/-- `P_M^{(a,b)}(1 - 2t) = (a+1)_M/M! ₂F₁(-M, a+b+M+1; a+1; t)`. -/
theorem jacobiAt_eq_hyp (M : ℕ) {a : ℝ} (ha : 0 < a + 1) (b : ℝ) {t : ℝ} (ht : |t| < 1) :
    ((jacobiAt M a b t : ℝ) : ℂ) = ((ascPochhammer ℝ M).eval (a + 1) / M ! : ℝ) *
      ordinaryHypergeometric (-M : ℂ) ((a + b + M + 1 : ℝ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ) := by
  have ht' : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have h := TauCeti.hasSum_ordinaryHypergeometric (-M : ℂ) ((a + b + M + 1 : ℝ) : ℂ)
    ((a + 1 : ℝ) : ℂ) ht'
  have hneg : ∀ k, (ascPochhammer ℂ k).eval (-M : ℂ) = (-1) ^ k * (M.descFactorial k : ℂ) :=
    fun k ↦ by rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have h0 : ∀ k ∉ range (M + 1), ordinaryHypergeometricCoefficient (-M : ℂ)
      ((a + b + M + 1 : ℝ) : ℂ) ((a + 1 : ℝ) : ℂ) k • (t : ℂ) ^ k = 0 := fun k hk ↦ by
    have : M.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hk)
    simp [ordinaryHypergeometricCoefficient, hneg, this]
  rw [h.unique (hasSum_sum_of_ne_finset_zero h0), jacobiAt, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have e1 : (M.descFactorial k : ℂ) = (k ! : ℂ) * (M.choose k : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M k
  have e2 : (ascPochhammer ℝ M).eval (a + 1) = (ascPochhammer ℝ k).eval (a + 1) *
      (ascPochhammer ℝ (M - k)).eval (a + k + 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hk, ← ascPochhammer_mul]
    simp [add_right_comm]
  have e3 : (((ascPochhammer ℝ k).eval (a + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ascPochhammer_pos k _ ha).ne'
  have e4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [ordinaryHypergeometricCoefficient, hneg, e1, e2, ← ofReal_ascPochhammer,
    ← ofReal_ascPochhammer, smul_eq_mul]
  push_cast
  field_simp

/-- Euler's transformation for the parameters of the kernel. -/
theorem hyp_eq_jacobiAt {n M q : ℕ} (hn : n = M + q + 1) {a : ℝ} (ha : 0 < a + 1) {m : ℝ}
    (hm : m = a + 1 + M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ordinaryHypergeometric (m : ℂ) ((q + 1 : ℕ) : ℂ) ((a + 1 : ℝ) : ℂ) (t : ℂ) =
      ((((1 - t) ^ n)⁻¹ * (M ! / (ascPochhammer ℝ M).eval (a + 1)) *
        jacobiAt M a (-n) t : ℝ) : ℂ) := by
  have ht : |t| < 1 := by rwa [abs_of_nonneg h0]
  have ht' : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have hc : ∀ k : ℕ, ((a + 1 : ℝ) : ℂ) ≠ -k := fun k h ↦ by
    have h' : a + 1 = -k := by exact_mod_cast h
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have e1 : ((a + 1 : ℝ) : ℂ) - m - ((q + 1 : ℕ) : ℂ) = -(n : ℂ) := by
    rw [hm, hn]; push_cast; ring
  have e2 : ((a + 1 : ℝ) : ℂ) - m = -(M : ℂ) := by rw [hm]; push_cast; ring
  have e3 : ((a + 1 : ℝ) : ℂ) - ((q + 1 : ℕ) : ℂ) = ((a + -(n : ℝ) + M + 1 : ℝ) : ℂ) := by
    rw [hn]; push_cast; ring
  have h2 := jacobiAt_eq_hyp M ha (-n) ht
  have e4 := (ascPochhammer_pos M _ ha).ne'
  have e5 : (M ! : ℝ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  rw [Complex.ordinaryHypergeometric_euler _ _ hc ht', e1, e2, e3, Complex.cpow_neg,
    Complex.cpow_natCast, Complex.ofReal_mul, h2, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [mul_assoc, div_mul_div_cancel₀ e4, div_self e5, mul_one]
  push_cast
  rfl

end CH.Kernel
