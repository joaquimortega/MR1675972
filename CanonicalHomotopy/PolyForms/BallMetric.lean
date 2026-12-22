/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms.Pev
public import CanonicalHomotopy.HilbertComplex.Canonical

/-!
# The metric of the ball

For `ρ = |z|² - 1` the matrix of `β` is the identity, `B = 1` and `L²_α` is explicit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {α : ℝ}

/-- `|z|² - 1` as a polynomial in `(z, z̄)`. -/
def rhoPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j, MvPolynomial.X (.inl j) * MvPolynomial.X (.inr j) - 1

theorem pev_rhoPoly : (fun w ↦ (rhoBall n w : ℂ)) = pev (rhoPoly n) := by
  ext z
  simp [pev, rhoPoly, rhoBall, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem dzbar_rhoBall (k : Fin n) : dzbar k (fun w ↦ (rhoBall n w : ℂ)) = fun z ↦ z k := by
  classical
  rw [pev_rhoPoly, dzbar_pev]
  ext z
  simp [rhoPoly, pev, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

/-- The ball `{|z| < 1}` is open. -/
theorem isOpen_domBall : IsOpen (dom (rhoBall n)) :=
  isOpen_lt (contDiff_rhoBall _).continuous continuous_const

/-- The ball `{|z| < 1}` is measurable. -/
theorem measurableSet_domBall : MeasurableSet (dom (rhoBall n)) := isOpen_domBall.measurableSet

theorem bigB_rhoBall (z : Fin n → ℂ) : bigB (rhoBall n) z = 1 := by
  simp only [bigB, betaMatrix_rhoBall, dbarRho_rhoBall, inv_one, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, rhoBall]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  ring

/-- The density of `(,)_α` on the ball. -/
theorem density_rhoBall (f g : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f g z = 2 ^ n * ((-rhoBall n z) ^ (α - 1) : ℝ) *
      (-rhoBall n z * ∑ J, f J z * conj (g J z) +
        ∑ J, wedge z (f · z) J * conj (wedge z (g · z) J)) := by
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  have h1 := lemma21_inner (isDefining_rhoBall n) hz (f · z) (g · z)
  have h2 := lemma21_volume (isDefining_rhoBall n) hz
  rw [bigB_rhoBall, betaMatrix_rhoBall, Matrix.det_one, Complex.ofReal_one, mul_one] at h2
  rw [bigB_rhoBall, betaMatrix_rhoBall, dbarRho_rhoBall, inv_one, formInner_one, formInner_one,
    Complex.ofReal_one, div_one] at h1
  have hr' : (-(rhoBall n z : ℂ)) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (((-rhoBall n z) ^ α : ℝ) : ℂ) =
      ((-rhoBall n z) ^ (α - 1) : ℝ) * -(rhoBall n z : ℂ) := by
    rw [Real.rpow_sub_one hr.ne', Complex.ofReal_div, Complex.ofReal_neg, div_mul_cancel₀ _ hr']
  rw [density, h1, h3]
  linear_combination (((-rhoBall n z) ^ (α - 1) : ℝ) : ℂ) * (-(rhoBall n z : ℂ) *
    ∑ J, f J z * conj (g J z) + ∑ J, wedge z (f · z) J * conj (wedge z (g · z) J)) * 2 ^ n * h2

theorem sum_erase_le (j : Fin n) (u : Finset (Fin n) → ℝ) (hu : ∀ J, 0 ≤ u J) :
    ∑ J : Finset (Fin n) with j ∈ J, u (J.erase j) ≤ ∑ J, u J := by
  have h : Set.InjOn (fun J : Finset (Fin n) ↦ J.erase j)
      (({J | j ∈ J} : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    intro J hJ J' hJ' h
    have h3 : j ∈ J := by simpa using hJ
    have h4 : j ∈ J' := by simpa using hJ'
    rw [← insert_erase h3, ← insert_erase h4]
    exact congrArg (insert j) h
  rw [← sum_image (f := u) h]
  exact sum_le_univ_sum_of_nonneg hu

theorem norm_wedge_sq_le (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ‖wedge z v J‖ ^ 2 ≤ n * ∑ j ∈ J, ‖z j‖ ^ 2 * ‖v (J.erase j)‖ ^ 2 := by
  have hs (j : Fin n) : ‖sgn j J‖ = 1 := by simp [sgn]
  have h1 : ‖wedge z v J‖ ≤ ∑ j ∈ J, ‖z j‖ * ‖v (J.erase j)‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, hs, one_mul]
  have h2 : (#J : ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ J : #J ≤ n)
  have h3 : ∑ j ∈ J, (‖z j‖ * ‖v (J.erase j)‖) ^ 2 =
      ∑ j ∈ J, ‖z j‖ ^ 2 * ‖v (J.erase j)‖ ^ 2 := sum_congr rfl fun j _ ↦ mul_pow _ _ _
  rw [← h3]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- `|z ∧ v|² ≤ n |z|² |v|²`. -/
theorem sum_norm_wedge_sq_le (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge z v J‖ ^ 2 ≤ n * (∑ j, ‖z j‖ ^ 2) * ∑ J, ‖v J‖ ^ 2 := by
  have h1 : ∑ J : Finset (Fin n), ∑ j ∈ J, ‖z j‖ ^ 2 * ‖v (J.erase j)‖ ^ 2 =
      ∑ j, ‖z j‖ ^ 2 * ∑ J : Finset (Fin n) with j ∈ J, ‖v (J.erase j)‖ ^ 2 := by
    simp only [mul_sum]
    exact sum_comm' fun _ _ ↦ by simp
  refine (sum_le_sum fun J _ ↦ norm_wedge_sq_le z v J).trans ?_
  rw [← mul_sum, h1, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) n.cast_nonneg
  exact mul_le_mul_of_nonneg_left (sum_erase_le j (fun J ↦ ‖v J‖ ^ 2) fun _ ↦ sq_nonneg _)
    (sq_nonneg _)

end CH
