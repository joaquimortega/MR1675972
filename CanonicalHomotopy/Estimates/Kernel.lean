/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Norm

/-!
# The kernel (5.3) in the metric `Ω` (task T2)

A bound that is uniform up to the boundary, in the norms of `Ω` at `ζ` and at `z`. It holds for the
sum of the three terms of (5.3) and is false for the first two terms separately.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ} {α κ : ℝ} {z ζ : Fin n → ℂ}

/-! ### Geometry -/

private theorem one_sub_bdot_ne (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) : 1 - bdot ζ z ≠ 0 :=
  fun h ↦ by
    have := re_pos hζ hz
    simp [h] at this

private theorem absASq_nonneg' (hζ : nsq ζ ≤ 1) (hz : nsq z ≤ 1) : 0 ≤ absASq ζ z := by
  rw [← norm_aPar_sq hz hζ]
  positivity

/-- `d² |A|² = s |h|² + |h̄·z|²`. -/
private theorem dsq_mul (h0 : 1 - bdot ζ z ≠ 0) : (1 - absASq ζ z) * ‖1 - bdot ζ z‖ ^ 2 =
    (1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2 := by
  have h : ‖1 - bdot ζ z‖ ^ 2 ≠ 0 := by positivity
  rw [one_sub_absASq h0, div_mul_cancel₀ _ h]

private theorem one_sub_absASq_nonneg (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) :
    0 ≤ 1 - absASq ζ z :=
  (mul_nonneg (by linarith) (sq_nonneg _)).trans (one_sub_absASq_ge hz hζ)

private theorem one_sub_nsq_le' (hζ : nsq ζ ≤ 1) : 1 - nsq z ≤ 2 * ‖1 - bdot ζ z‖ := by
  rw [← norm_one_sub_comm]
  exact one_sub_nsq_le hζ

private theorem sum_norm_add_sq_le {ι : Type*} (t : Finset ι) (x y : ι → ℂ) :
    ∑ J ∈ t, ‖x J + y J‖ ^ 2 ≤ 2 * ∑ J ∈ t, ‖x J‖ ^ 2 + 2 * ∑ J ∈ t, ‖y J‖ ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J _ ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x J) (y J)) 2
  nlinarith [sq_nonneg (‖x J‖ - ‖y J‖)]

private theorem sum_norm_mul_sq {ι : Type*} (t : Finset ι) (c : ℂ) (x : ι → ℂ) :
    ∑ J ∈ t, ‖c * x J‖ ^ 2 = ‖c‖ ^ 2 * ∑ J ∈ t, ‖x J‖ ^ 2 := by
  simp only [norm_mul, mul_pow, mul_sum]

private theorem wedge_sub_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge (a - b) v = wedge a v - wedge b v := by
  ext J
  simp only [wedge, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- `|ζ - z|² ≤ 4 (1 - |a|²) |A|`. -/
theorem nsq_sub_le_mul (hζ : nsq ζ < 1) (hz : nsq z < 1) :
    nsq (ζ - z) ≤ 4 * (1 - absASq ζ z) * ‖1 - bdot ζ z‖ := by
  have h0 := one_sub_bdot_ne hζ.le hz
  have ha : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h0
  have h0' : 1 - bdot z ζ ≠ 0 := one_sub_bdot_ne hz.le hζ
  have hsym : absASq z ζ = absASq ζ z := by
    rw [absASq, absASq, norm_one_sub_comm, mul_comm]
  have hsw : nsq (z - ζ) = nsq (ζ - z) := by
    simp only [nsq, Pi.sub_apply, norm_sub_rev]
  have e1 := dsq_mul h0
  have e2 := dsq_mul h0'
  rw [hsym, hsw, norm_one_sub_comm] at e2
  have hrs : (1 - nsq ζ) * (1 - nsq z) = absASq ζ z * ‖1 - bdot ζ z‖ ^ 2 := by
    rw [absASq, rhoBall_eq, rhoBall_eq, div_mul_cancel₀ _ (by positivity)]
    ring
  have hH := nsq_sub_le hζ.le hz.le
  have hr : 1 - nsq ζ ≤ 2 * ‖1 - bdot ζ z‖ := one_sub_nsq_le hz.le
  have hs : 1 - nsq z ≤ 2 * ‖1 - bdot ζ z‖ := one_sub_nsq_le' hζ.le
  have hd : 0 ≤ 1 - absASq ζ z := one_sub_absASq_nonneg hζ.le hz
  have k1 : (1 - nsq z) * nsq (ζ - z) ≤ (1 - absASq ζ z) * ‖1 - bdot ζ z‖ ^ 2 := by
    rw [e1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have k2 : (1 - nsq ζ) * nsq (ζ - z) ≤ (1 - absASq ζ z) * ‖1 - bdot ζ z‖ ^ 2 := by
    rw [e2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hH0 := nsq_nonneg (ζ - z)
  have hr0 : 0 < 1 - nsq ζ := by linarith
  have hs0 : 0 < 1 - nsq z := by linarith
  have ht : absASq ζ z = 1 - (1 - absASq ζ z) := by ring
  rw [ht] at hrs
  generalize 1 - absASq ζ z = D at *
  generalize ‖1 - bdot ζ z‖ = a at *
  generalize nsq (ζ - z) = H at *
  generalize 1 - nsq ζ = r at *
  generalize 1 - nsq z = s at *
  by_cases hD : 1 / 2 ≤ D
  · nlinarith [mul_le_mul_of_nonneg_right hD ha.le]
  have hmax : a / 2 ≤ r ∨ a / 2 ≤ s := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have h1 : r * s < a / 2 * (a / 2) := mul_lt_mul'' hc.1 hc.2 hr0.le hs0.le
    nlinarith [mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 hD)) (sq_nonneg a)]
  have h2 : a / 2 * H ≤ D * a ^ 2 := by
    rcases hmax with h | h
    · exact (mul_le_mul_of_nonneg_right h hH0).trans k2
    · exact (mul_le_mul_of_nonneg_right h hH0).trans k1
  have h3 : H ≤ 2 * D * a := by
    refine le_of_mul_le_mul_left ?_ (half_pos ha)
    linarith [show a / 2 * (2 * D * a) = D * a ^ 2 by ring]
  nlinarith [mul_nonneg hd ha.le]

private theorem xi_eq (h0' : 1 - bdot z ζ ≠ 0) :
    z - (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹) • ζ =
      (-(1 - bdot z ζ)⁻¹) • (bdot z (ζ - z) • z + ((1 - nsq z : ℝ) : ℂ) • (ζ - z)) := by
  have hb : bdot z (ζ - z) = bdot z ζ - (nsq z : ℝ) := by
    rw [← bdot_self]
    simp only [bdot, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hb]
  field_simp
  push_cast
  ring

/-- `ξ = z - (s/Ā) ζ` satisfies `|ξ ∧ g| ≤ √2 d |g|_z`. -/
theorem sum_norm_xi_wedge_sq_le (hζ : nsq ζ < 1) (hz : nsq z < 1) (g : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge (z - (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹) • ζ) g J‖ ^ 2 ≤
      2 * (1 - absASq ζ z) * nrmSq z g := by
  have h0 := one_sub_bdot_ne hζ.le hz
  have h0' : 1 - bdot z ζ ≠ 0 := one_sub_bdot_ne hz.le hζ
  have ha : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h0
  have hs0 : 0 ≤ 1 - nsq z := by linarith
  have hn : ‖-(1 - bdot z ζ)⁻¹‖ = ‖1 - bdot ζ z‖⁻¹ := by
    rw [norm_neg, norm_inv, norm_one_sub_comm]
  have e1 := dsq_mul h0
  have hc : ‖bdot z (ζ - z)‖ = ‖bdot (ζ - z) z‖ := by
    rw [← conj_bdot, Complex.norm_conj]
  have k1 : (1 - nsq z) * nsq (ζ - z) ≤ (1 - absASq ζ z) * ‖1 - bdot ζ z‖ ^ 2 := by
    rw [e1]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have k2 : ‖bdot z (ζ - z)‖ ^ 2 ≤ (1 - absASq ζ z) * ‖1 - bdot ζ z‖ ^ 2 := by
    rw [e1, hc]
    exact le_add_of_nonneg_left (mul_nonneg hs0 (nsq_nonneg _))
  rw [xi_eq h0', wedge_smul_left, wedge_add_left, wedge_smul_left, wedge_smul_left]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [sum_norm_mul_sq, hn]
  refine (mul_le_mul_of_nonneg_left (sum_norm_add_sq_le _ _ _) (sq_nonneg _)).trans ?_
  rw [sum_norm_mul_sq, sum_norm_mul_sq, Complex.norm_real, Real.norm_of_nonneg hs0, nrmSq]
  have hw := sum_norm_wedge_sq_le (ζ - z) g
  have hX : 0 ≤ ∑ J, ‖wedge z g J‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG : 0 ≤ ∑ J, ‖g J‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  generalize ∑ J, ‖wedge z g J‖ ^ 2 = X at *
  generalize ∑ J, ‖wedge (ζ - z) g J‖ ^ 2 = Y at *
  generalize ∑ J, ‖g J‖ ^ 2 = G at *
  generalize ‖bdot z (ζ - z)‖ = c at *
  generalize 1 - absASq ζ z = D at *
  generalize ‖1 - bdot ζ z‖ = a at *
  generalize nsq (ζ - z) = H at *
  generalize 1 - nsq z = s at *
  have m1 : c ^ 2 * X ≤ D * a ^ 2 * X := mul_le_mul_of_nonneg_right k2 hX
  have m2 : s ^ 2 * Y ≤ D * a ^ 2 * (s * G) := by
    calc s ^ 2 * Y ≤ s ^ 2 * (H * G) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = s * H * (s * G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 (mul_nonneg hs0 hG)
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos ha 2)]
  linarith [show a ^ 2 * (2 * D * (s * G + X)) =
    2 * (D * a ^ 2 * X) + 2 * (D * a ^ 2 * (s * G)) by ring]

/-! ### The kernel -/

/-- The bracket of (5.3) applied to `G_z g`. -/
noncomputable def brk (α : ℝ) (q : ℕ) (ζ z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  (jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) • wedge z g -
    ((jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ) *
      (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹)) • wedge ζ g

private theorem sum_smul_basisForm (c : Finset (Fin n) → ℂ) : ∑ J, c J • basisForm J = c := by
  ext L
  simp [basisForm, Finset.sum_apply, Pi.single_apply]

private theorem sum_mul_wedge_basisForm (a : Fin n → ℂ) (c : Finset (Fin n) → ℂ)
    (I : Finset (Fin n)) : ∑ J, c J * wedge a (basisForm J) I = wedge a c I := by
  conv_rhs => rw [← sum_smul_basisForm c, wedge_sum_right]
  simp only [wedge_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem sum_mul_wedge_topV (z a : Fin n → ℂ) (c : Finset (Fin n) → ℂ)
    (I : Finset (Fin n)) : ∑ J, c J * wedge a (topV z J) I =
      wedge a (((1 - nsq z : ℝ) : ℂ) • c + wedge z (contract (fun j ↦ conj (z j)) c)) I := by
  have h : ∑ J, c J • topV z J =
      ((1 - nsq z : ℝ) : ℂ) • c + wedge z (contract (fun j ↦ conj (z j)) c) := by
    have e : wedge z (contract (fun j ↦ conj (z j)) c) =
        ∑ J, c J • wedge z (contract (fun j ↦ conj (z j)) (basisForm J)) := by
      conv_lhs => rw [← sum_smul_basisForm c, contract_sum, wedge_sum_right]
      simp only [contract_smul, wedge_smul_right]
    simp only [e, topV, smul_add, sum_add_distrib, smul_comm (c _), ← Finset.smul_sum,
      sum_smul_basisForm]
  rw [← h, wedge_sum_right]
  simp only [wedge_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The kernel (5.3), summed against `G_z g`, collapses to two terms. -/
theorem sum_opG_mul_conj_kernelInt (hζ : nsq ζ < 1) (hz : nsq z < 1) {q : ℕ}
    {g : Finset (Fin n) → ℂ} (hg : ∀ J, #J ≠ q → g J = 0) (I : Finset (Fin n)) :
    ∑ J, opG z g J * conj (kernelInt α J ζ z I) =
      cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ *
        brk α q ζ z g I := by
  set K : ℂ := cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ
    with hK
  set P₁ : ℂ := (jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) with hP₁
  set P₂ : ℂ := (jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ) with hP₂
  have h : ∀ J, opG z g J * conj (kernelInt α J ζ z I) =
      K * P₁ * (opG z g J * wedge z (basisForm J) I) -
        K * P₂ * (1 - bdot z ζ)⁻¹ * (opG z g J * wedge ζ (topV z J) I) := by
    intro J
    by_cases hJ : #J = q
    · rw [conj_kernelInt α hz hζ.le J I, hJ, ← hK, ← hP₁, ← hP₂]
      ring
    · rw [opG_eq_zero_of_card hg hJ]
      ring
  rw [sum_congr rfl fun J _ ↦ h J, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_mul_wedge_basisForm, sum_mul_wedge_topV, wedge_opG, smul_opG_add_wedge, wedge_smul_right]
  simp only [brk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hP₁, ← hP₂]
  ring

private theorem abs_sum_mul_pow_le (m : ℕ) (c : ℕ → ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |∑ k ∈ range m, c k * t ^ k| ≤ ∑ k ∈ range m, |c k| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 k)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)

theorem exists_abs_jacobi_sub_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 →
    |jacobiAt (n - q - 1) (α - 1) (-n) t| ≤ C ∧ |jacobiAt (n - q - 1) α (-n) t| ≤ C ∧
      |jacobiAt (n - q - 1) (α - 1) (-n) t - jacobiAt (n - q - 1) α (-n) t| ≤ C * (1 - t) := by
  set M := n - q - 1
  set C₁ := ∑ k ∈ range (M + 1), |jc M (-n) k (α - 1)| with hC₁
  set C₂ := ∑ k ∈ range (M + 1), |jc M (-n) k α| with hC₂
  set C₃ := ∑ k ∈ range M, |jc (M - 1) (-n + 1) k α| with hC₃
  have h₁ : 0 ≤ C₁ := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ C₂ := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ C₃ := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C₁ + C₂ + C₃, by positivity, fun t h0 h1 ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [jacobiAt_eq_sum]
    exact (abs_sum_mul_pow_le _ _ h0 h1).trans (by rw [← hC₁]; linarith)
  · rw [jacobiAt_eq_sum]
    exact (abs_sum_mul_pow_le _ _ h0 h1).trans (by rw [← hC₂]; linarith)
  · rw [jacobiAt_prev, sub_sub_cancel_left, abs_neg, abs_mul,
      abs_of_nonneg (show 0 ≤ 1 - t by linarith), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact (abs_sum_mul_pow_le _ _ h0 h1).trans (by rw [← hC₃]; linarith)

/-- The bracket written with `ξ = z - (s/Ā) ζ`. -/
private theorem brk_eq (q : ℕ) (g : Finset (Fin n) → ℂ) : brk α q ζ z g =
    ((jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) -
        (jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ)) • wedge z g +
      (jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ) •
        wedge (z - (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹) • ζ) g := by
  rw [wedge_sub_left, wedge_smul_left, brk]
  ext J
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private theorem wedge_brk (q : ℕ) (g : Finset (Fin n) → ℂ) : wedge ζ (brk α q ζ z g) =
    (jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) • wedge (ζ - z) (wedge z g) := by
  rw [brk, sub_eq_add_neg, ← neg_one_smul ℂ (_ • wedge ζ g), wedge_add_right, wedge_smul_right,
    wedge_smul_right, wedge_smul_right, wedge_wedge_self, smul_zero, smul_zero, add_zero,
    wedge_sub_left, wedge_wedge_self, sub_zero]

private theorem sum_norm_brk_sq_le {q : ℕ} {C : ℝ} (hζ : nsq ζ < 1) (hz : nsq z < 1)
    (hD1 : 1 - absASq ζ z ≤ 1)
    (h2 : |jacobiAt (n - q - 1) α (-n) (absASq ζ z)| ≤ C)
    (h3 : |jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) -
      jacobiAt (n - q - 1) α (-n) (absASq ζ z)| ≤ C * (1 - absASq ζ z))
    (hD0 : 0 ≤ 1 - absASq ζ z) (g : Finset (Fin n) → ℂ) :
    ∑ J, ‖brk α q ζ z g J‖ ^ 2 ≤ 6 * C ^ 2 * (1 - absASq ζ z) * nrmSq z g := by
  have hξ := sum_norm_xi_wedge_sq_le hζ hz g
  have hXN : ∑ J, ‖wedge z g J‖ ^ 2 ≤ nrmSq z g :=
    le_add_of_nonneg_left (mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [brk_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (sum_norm_add_sq_le _ _ _).trans ?_
  rw [sum_norm_mul_sq, sum_norm_mul_sq, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have p2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have p3 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hX : 0 ≤ ∑ J, ‖wedge z g J‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN : 0 ≤ nrmSq z g := nrmSq_nonneg hz.le g
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul p3 hXN hX (sq_nonneg _)) zero_le_two) (mul_le_mul_of_nonneg_left
    (mul_le_mul p2 hξ (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) zero_le_two)).trans ?_
  generalize 1 - absASq ζ z = D at *
  generalize nrmSq z g = N at *
  have : D ^ 2 ≤ D := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg C) hN)]

private theorem sum_norm_wedge_brk_sq_le {q : ℕ} {C : ℝ} (hζ : nsq ζ < 1) (hz : nsq z < 1)
    (h1 : |jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z)| ≤ C) (g : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge ζ (brk α q ζ z g) J‖ ^ 2 ≤
      4 * C ^ 2 * (1 - absASq ζ z) * ‖1 - bdot ζ z‖ * nrmSq z g := by
  have hXN : ∑ J, ‖wedge z g J‖ ^ 2 ≤ nrmSq z g :=
    le_add_of_nonneg_left (mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hw := sum_norm_wedge_sq_le (ζ - z) (wedge z g)
  have hH := nsq_sub_le_mul hζ hz
  rw [wedge_brk]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_norm_mul_sq, Complex.norm_real, Real.norm_eq_abs]
  have p1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hH0 := nsq_nonneg (ζ - z)
  have hX : 0 ≤ ∑ J, ‖wedge z g J‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine (mul_le_mul p1 (hw.trans (mul_le_mul hH hXN hX (hH0.trans hH)))
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

theorem exists_nrm_brk_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (ζ z : Fin n → ℂ)
    (g : Finset (Fin n) → ℂ), nsq ζ < 1 → nsq z < 1 →
      nrm ζ (brk α q ζ z g) ≤ C * √(1 - absASq ζ z) * √‖1 - bdot ζ z‖ * nrm z g := by
  obtain ⟨C, hC, h⟩ := exists_abs_jacobi_sub_le n q α
  refine ⟨4 * C, by positivity, fun ζ z g hζ hz ↦ ?_⟩
  have h0 := one_sub_bdot_ne hζ.le hz
  have ht0 := absASq_nonneg' hζ.le hz.le
  have hD0 : 0 ≤ 1 - absASq ζ z := one_sub_absASq_nonneg hζ.le hz
  obtain ⟨h1, h2, h3⟩ := h (absASq ζ z) ht0 (by linarith)
  have b1 := sum_norm_brk_sq_le (α := α) (q := q) hζ hz (by linarith) h2 h3 hD0 g
  have b2 := sum_norm_wedge_brk_sq_le (α := α) (q := q) hζ hz h1 g
  have hr : 1 - nsq ζ ≤ 2 * ‖1 - bdot ζ z‖ := one_sub_nsq_le hz.le
  have hN : 0 ≤ nrmSq z g := nrmSq_nonneg hz.le g
  rw [nrm, nrm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD0, Real.sq_sqrt (norm_nonneg _),
    Real.sq_sqrt hN, nrmSq]
  refine (add_le_add (mul_le_mul hr b1 (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    b2).trans_eq ?_
  ring

private theorem nrm_zero (z : Fin n → ℂ) : nrm z 0 = 0 := by
  simp [nrm, nrmSq]

private theorem nrm_sum_le (hz : nsq z ≤ 1) {ι : Type*} (t : Finset ι)
    (v : ι → Finset (Fin n) → ℂ) : nrm z (∑ i ∈ t, v i) ≤ ∑ i ∈ t, nrm z (v i) :=
  le_sum_of_subadditive (nrm z) (nrm_zero z).le (nrm_add_le hz) t v

private theorem le_of_sq_le_mul {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y * x) : x ≤ y := by
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_pos (sub_pos.2 hc) (hy.trans_lt hc)]

/-- The exponents of `d²` and of `|A|` in the kernel estimate. -/
private theorem rpow_exponents {D a : ℝ} (hD : 0 < D) (ha : 0 < a) (m : ℕ) (e : ℝ) :
    (D ^ m)⁻¹ * √D = D ^ (1 / 2 - m : ℝ) ∧
      a ^ (-(e + m)) * √a = a ^ (1 / 2 + 0 - m - e : ℝ) := by
  constructor
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hD.le, ← Real.rpow_add hD]
    ring_nf
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    ring_nf

/-- The squared norm of the part of degree `q` of `kVec`, as a pairing with the bracket. -/
private theorem ofReal_nrmSq_kVec_degree {q : ℕ} (hq : q < n) (f : Form n) (hζ : nsq ζ < 1)
    (hz : nsq z < 1) {U : Finset (Fin n) → ℂ}
    (hU : U = fun J ↦ if #J = q then kVec α f z ζ J else 0) :
    (nrmSq z U : ℂ) = (ballW n α ζ : ℂ) *
      (conj (cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ) *
        ballInner ζ (f · ζ) (brk α q ζ z U)) := by
  have hU0 : ∀ J, #J ≠ q → U J = 0 := fun J hJ ↦ by rw [hU]; exact ite_eq_right hJ
  set S : ℂ := cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ
  have hterm : ∀ J, U J * conj (opG z U J) = (ballW n α ζ : ℂ) * ballInner ζ (f · ζ)
      (opG z U J • fun I ↦ conj (kernelInt α J ζ z I)) := by
    intro J
    rw [ballInner_smul]
    by_cases hJ : #J = q
    · have hJu : J ≠ Finset.univ := fun h ↦ by
        rw [h, card_univ, Fintype.card_fin] at hJ
        omega
      have : U J = iInt α f z J ζ := by
        simp only [hU, ite_eq_left hJ, kVec, ite_eq_right hJu]
      rw [this, iInt]
      ring
    · rw [opG_eq_zero_of_card hU0 hJ]
      simp
  have hsum : (∑ J, opG z U J • fun I ↦ conj (kernelInt α J ζ z I)) = S • brk α q ζ z U := by
    funext I
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_opG_mul_conj_kernelInt hζ hz hU0 I
  rw [ofReal_nrmSq, ballInner_eq_sum_opG, sum_congr rfl fun J _ ↦ hterm J, ← mul_sum,
    ← ballInner_sum, hsum, ballInner_smul]

/-- The kernel estimate for the part of degree `q` of the output. -/
private theorem nrm_kVec_degree_le (hα : 0 < α) {q : ℕ} (hq : q < n) {C : ℝ} (hC : 0 ≤ C)
    (hbrk : ∀ (ζ z : Fin n → ℂ) (g : Finset (Fin n) → ℂ), nsq ζ < 1 → nsq z < 1 →
      nrm ζ (brk α q ζ z g) ≤ C * √(1 - absASq ζ z) * √‖1 - bdot ζ z‖ * nrm z g)
    (f : Form n) (hζ : nsq ζ < 1) (hz : nsq z < 1) (hne : ζ ≠ z) :
    nrm z (fun J ↦ if #J = q then kVec α f z ζ J else 0) ≤
      ballC n α * |cInt n α q| * C * kMaj n α 0 ζ z * nrm ζ (f · ζ) := by
  set U : Finset (Fin n) → ℂ := fun J ↦ if #J = q then kVec α f z ζ J else 0 with hU
  set S : ℂ := cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ
    with hS
  have hid := ofReal_nrmSq_kVec_degree (α := α) hq f hζ hz hU
  rw [← hS] at hid
  have h0 := one_sub_bdot_ne hζ.le hz
  have ha : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h0
  have hD : 0 < 1 - absASq ζ z := by linarith [absASq_lt_one hz hζ.le hne]
  have hr : 0 ≤ 1 - nsq ζ := by linarith
  have hW : 0 ≤ ballW n α ζ :=
    mul_nonneg (ballC_pos n hα).le (Real.rpow_nonneg hr _)
  have hSn : ‖S‖ = |cInt n α q| * ((1 - absASq ζ z) ^ n)⁻¹ *
      ‖1 - bdot ζ z‖ ^ (-(α + n)) := by
    have he : expM n α q + ((q + 1 : ℕ) : ℝ) = α + n := by
      rw [expM]
      push_cast
      ring
    rw [hS, norm_mul, norm_mul, norm_scalarG _ _ _ _ h0, he, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hD.le _))]
  have hN : 0 ≤ nrmSq z U := nrmSq_nonneg hz.le U
  have hsq : nrm z U ^ 2 = nrmSq z U := Real.sq_sqrt hN
  have hmain : nrm z U ^ 2 ≤ ballW n α ζ * ‖S‖ *
      (nrm ζ (f · ζ) * (C * √(1 - absASq ζ z) * √‖1 - bdot ζ z‖)) * nrm z U := by
    have h1 : nrmSq z U = ‖(nrmSq z U : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hN]
    rw [hsq, h1, hid, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hW,
      Complex.norm_conj]
    have h2 := (norm_ballInner_le_nrm hζ.le (f · ζ) (brk α q ζ z U)).trans
      (mul_le_mul_of_nonneg_left (hbrk ζ z U hζ hz) (Real.sqrt_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg S)) hW).trans_eq ?_
    ring
  have hv : 0 ≤ nrm ζ (f · ζ) := Real.sqrt_nonneg _
  refine (le_of_sq_le_mul (by positivity) hmain).trans_eq ?_
  obtain ⟨e1, e2⟩ := rpow_exponents hD ha n α
  rw [hSn, kMaj, ← e1, ← e2, sub_zero, ballW, ballC]
  ring

/-- The kernel estimate for `(0,q)`-forms. -/
theorem exists_nrm_kVec_le (n : ℕ) (hα : 0 < α) : ∃ C, 0 ≤ C ∧ ∀ (f : Form n)
    (ζ z : Fin n → ℂ), nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
      nrm z (kVec α f z ζ) ≤ C * kMaj n α 0 ζ z * nrm ζ (f · ζ) := by
  choose C hC hbrk using fun q ↦ exists_nrm_brk_le n q α
  refine ⟨∑ q ∈ range n, ballC n α * |cInt n α q| * C q,
    sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (ballC_pos n hα).le (abs_nonneg _)) (hC q),
    fun f ζ z hζ hz hne ↦ ?_⟩
  have hdec : kVec α f z ζ =
      ∑ q ∈ range n, fun J ↦ if #J = q then kVec α f z ζ J else 0 := by
    funext J
    rw [Finset.sum_apply, sum_ite_eq]
    split_ifs with h
    · rfl
    · have hJ : J = Finset.univ := by
        refine (card_eq_iff_eq_univ J).1 (le_antisymm (card_le_univ J) ?_)
        rw [Finset.mem_range, not_lt] at h
        rwa [Fintype.card_fin]
      simp [kVec, hJ]
  conv_lhs => rw [hdec]
  refine (nrm_sum_le hz.le _ _).trans ?_
  rw [sum_mul, sum_mul]
  exact sum_le_sum fun q hq ↦
    nrm_kVec_degree_le hα (Finset.mem_range.1 hq) (hC q) (hbrk q) f hζ hz hne

/-! ### `(p,q)`-forms -/

private theorem nrmSq_sub_le (hζ : nsq ζ ≤ 1) (u v : Finset (Fin n) → ℂ) :
    nrmSq ζ (u - v) ≤ 2 * nrmSq ζ u + 2 * nrmSq ζ v := by
  have h : ∀ x y : Finset (Fin n) → ℂ, ∑ J, ‖x J - y J‖ ^ 2 ≤
      2 * ∑ J, ‖x J‖ ^ 2 + 2 * ∑ J, ‖y J‖ ^ 2 := fun x y ↦ by
    simpa only [← sub_eq_add_neg, norm_neg] using sum_norm_add_sq_le univ x (fun J ↦ -y J)
  have hw : wedge ζ (u - v) = wedge ζ u - wedge ζ v := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ v, wedge_add_right, wedge_smul_right, neg_one_smul,
      ← sub_eq_add_neg]
  simp only [nrmSq, hw, Pi.sub_apply]
  have h1 := mul_le_mul_of_nonneg_left (h u v) (show 0 ≤ 1 - nsq ζ by linarith)
  have h2 := h (wedge ζ u) (wedge ζ v)
  linarith

private theorem sum_nrmSq_wedge_le (hζ : nsq ζ ≤ 1) (a : Fin n → ℂ)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    ∑ I, nrmSq ζ (fun J ↦ wedge a (fun I' ↦ F I' J) I) ≤ nsq a * ∑ I, nrmSq ζ (F I) := by
  have h : ∀ G : Finset (Fin n) → Finset (Fin n) → ℂ,
      ∑ I, ∑ J, ‖wedge a (fun I' ↦ G I' J) I‖ ^ 2 ≤ nsq a * ∑ I, ∑ J, ‖G I J‖ ^ 2 := fun G ↦ by
    rw [sum_comm, sum_comm (f := fun I J ↦ ‖G I J‖ ^ 2), mul_sum]
    exact sum_le_sum fun J _ ↦ sum_norm_wedge_sq_le a fun I' ↦ G I' J
  simp only [nrmSq, wedge_wedge_index a ζ F, sum_add_distrib, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (h F) (show 0 ≤ 1 - nsq ζ by linarith)
  have h2 := h fun I J ↦ wedge ζ (F I) J
  linarith

/-- Transport of the `dz_I`-part from `ζ` to `z`; it replaces the commutator of the paper. -/
theorem mixNrmSq_le (hζ : nsq ζ < 1) (hz : nsq z < 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    mixNrmSq z ζ F ≤ 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * pqNrmSq ζ F := by
  have hr0 : 0 < 1 - nsq ζ := by linarith
  have hr : 1 - nsq ζ ≤ 2 * ‖1 - bdot ζ z‖ := one_sub_nsq_le hz.le
  have hs : 1 - nsq z ≤ 2 * ‖1 - bdot ζ z‖ := one_sub_nsq_le' hζ.le
  have hH := nsq_sub_le hζ.le hz.le
  set zb : Fin n → ℂ := fun j ↦ conj (z j) with hzb
  set ζb : Fin n → ℂ := fun j ↦ conj (ζ j) with hζb
  have hh : nsq (ζb - zb) = nsq (ζ - z) := by
    simp only [nsq, hzb, hζb, Pi.sub_apply, ← map_sub, Complex.norm_conj]
  set T := ∑ I, nrmSq ζ (F I) with hT
  set V := ∑ I, nrmSq ζ (fun J ↦ wedge ζb (fun I' ↦ F I' J) I) with hV
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ nrmSq_nonneg hζ.le _
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ ↦ nrmSq_nonneg hζ.le _
  have hsplit : ∑ I, nrmSq ζ (fun J ↦ wedge zb (fun I' ↦ F I' J) I) ≤
      2 * V + 2 * (nsq (ζ - z) * T) := by
    have e : ∀ I, (fun J ↦ wedge zb (fun I' ↦ F I' J) I) =
        (fun J ↦ wedge ζb (fun I' ↦ F I' J) I) -
          fun J ↦ wedge (ζb - zb) (fun I' ↦ F I' J) I := fun I ↦ by
      funext J
      rw [Pi.sub_apply, wedge_sub_left, Pi.sub_apply, sub_sub_cancel]
    refine (sum_le_sum fun I _ ↦ (congrArg (nrmSq ζ) (e I)).trans_le
      (nrmSq_sub_le hζ.le _ _)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hV, ← hh]
    have := sum_nrmSq_wedge_le hζ.le (ζb - zb) F
    linarith
  rw [pqNrmSq_eq_mixNrmSq]
  unfold mixNrmSq
  rw [← hzb, ← hζb, ← hT, ← hV]
  refine (add_le_add le_rfl hsplit).trans ?_
  have hx : 1 ≤ 2 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) := by
    rw [mul_div, one_le_div hr0]
    exact hr
  have hxr : ‖1 - bdot ζ z‖ / (1 - nsq ζ) * (1 - nsq ζ) = ‖1 - bdot ζ z‖ :=
    div_mul_cancel₀ _ hr0.ne'
  have m1 : (1 - nsq z + 2 * nsq (ζ - z)) * T ≤ 6 * ‖1 - bdot ζ z‖ * T :=
    mul_le_mul_of_nonneg_right (by linarith) hT0
  have m2 : 2 * V ≤ 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * V :=
    mul_le_mul_of_nonneg_right (by linarith) hV0
  have e3 : 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * ((1 - nsq ζ) * T + V) =
      6 * ‖1 - bdot ζ z‖ * T + 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * V := by
    conv_rhs => rw [← hxr]
    rw [hxr]
    linear_combination (6 * T) * hxr
  rw [e3]
  linarith

private theorem ballInner_sum_left {ι : Type*} (t : Finset ι) (ζ : Fin n → ℂ)
    (v : ι → Finset (Fin n) → ℂ) (w : Finset (Fin n) → ℂ) :
    ballInner ζ (∑ i ∈ t, v i) w = ∑ i ∈ t, ballInner ζ (v i) w :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ballInner ζ x w) fun x y ↦ ballInner_add_left ζ x y w) v t

/-- `kVec` is linear in the value of the form at `ζ`. -/
private theorem wedge_kVec (a : Fin n → ℂ) (f : PQForm n) (I J : Finset (Fin n)) :
    wedge a (fun I' ↦ kVec α (f I') z ζ J) I =
      kVec α (fun J' ζ' ↦ wedge a (fun I' ↦ f I' J' ζ') I) z ζ J := by
  by_cases hJ : J = Finset.univ
  · simp [wedge, kVec, hJ]
  have e : (fun J' ↦ wedge a (fun I' ↦ f I' J' ζ) I) =
      ∑ j ∈ I, (sgn j I * a j) • fun J' ↦ f (I.erase j) J' ζ := by
    funext J'
    simp only [wedge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [kVec, ite_eq_right hJ, iInt]
  rw [e, ballInner_sum_left]
  simp only [ballInner_smul_left, wedge, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem kMaj_nonneg (hζ : nsq ζ < 1) (hz : nsq z < 1) (hne : ζ ≠ z) (κ : ℝ) :
    0 ≤ kMaj n α κ ζ z := by
  have h1 : 0 ≤ 1 - nsq ζ := by linarith
  have h2 : 0 ≤ 1 - absASq ζ z := by linarith [absASq_lt_one hz hζ.le hne]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1 _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg h2 _)

private theorem kMaj_half (hζ : nsq ζ < 1) (hz : nsq z < 1) :
    kMaj n α (1 / 2) ζ z = kMaj n α 0 ζ z * √(‖1 - bdot ζ z‖ / (1 - nsq ζ)) := by
  have ha : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 (one_sub_bdot_ne hζ.le hz)
  have hr : 0 < 1 - nsq ζ := by linarith
  have e1 : (1 - nsq ζ) ^ (α - 1 - 1 / 2) = (1 - nsq ζ) ^ (α - 1 - 0) / √(1 - nsq ζ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hr, sub_zero]
  have e2 : ‖1 - bdot ζ z‖ ^ (1 / 2 + 1 / 2 - n - α : ℝ) =
      ‖1 - bdot ζ z‖ ^ (1 / 2 + 0 - n - α : ℝ) * √‖1 - bdot ζ z‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]
    ring_nf
  rw [kMaj, kMaj, e1, e2, Real.sqrt_div (norm_nonneg _)]
  ring

/-- The kernel estimate for `(p,q)`-forms, pointwise. -/
theorem exists_sqrt_pqNrmSq_kVec_le (n : ℕ) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) → ∀ ζ z : Fin n → ℂ,
      nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
        √(pqNrmSq z fun I ↦ kVec α (f I) z ζ) ≤ C * kMaj n α κ ζ z * pqNrm f ζ := by
  obtain ⟨C, hC, h⟩ := exists_nrm_kVec_le n hα
  refine ⟨3 * C, by positivity, fun f hf ζ z hζ hz hne ↦ ?_⟩
  set F : Finset (Fin n) → Finset (Fin n) → ℂ := fun I J ↦ f I J ζ with hF
  set B := C * kMaj n α 0 ζ z with hB
  have hk := kMaj_nonneg (α := α) hζ hz hne 0
  have hB0 : 0 ≤ B := mul_nonneg hC hk
  have hsq : ∀ g : Form n, nrmSq z (kVec α g z ζ) ≤ B ^ 2 * nrmSq ζ (g · ζ) := fun g ↦ by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h g ζ z hζ hz hne) 2
    simp only [nrm] at h1
    rwa [mul_pow, Real.sq_sqrt (nrmSq_nonneg hz.le _),
      Real.sq_sqrt (nrmSq_nonneg hζ.le _)] at h1
  have hmix : pqNrmSq z (fun I ↦ kVec α (f I) z ζ) ≤ B ^ 2 * mixNrmSq z ζ F := by
    rw [pqNrmSq_eq_mixNrmSq]
    unfold mixNrmSq
    rw [mul_add, mul_left_comm, mul_sum univ _ (B ^ 2), mul_sum univ _ (B ^ 2)]
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun I _ ↦ hsq (f I))
      (by linarith)) (sum_le_sum fun I _ ↦ ?_)
    simp only [wedge_kVec]
    exact hsq _
  have hP : pqNrm f ζ = √(pqNrmSq ζ F) := rfl
  have hP0 : 0 ≤ pqNrm f ζ := Real.sqrt_nonneg _
  rcases hκ with rfl | rfl
  · have hF0 : ∀ I, I ≠ ∅ → F I = 0 := fun I hI ↦ by
      funext J
      simp [hF, hf rfl I hI]
    have e : mixNrmSq z ζ F = pqNrmSq ζ F := by
      rw [pqNrmSq_eq_mixNrmSq, mixNrmSq_of_eq_zero hF0, mixNrmSq_of_eq_zero hF0]
    rw [e] at hmix
    have h1 := Real.sqrt_le_sqrt hmix
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0, ← hP] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hB]
    exact mul_le_mul_of_nonneg_right (by linarith) hk
  · set x := ‖1 - bdot ζ z‖ / (1 - nsq ζ) with hx
    have hx0 : 0 ≤ x := div_nonneg (norm_nonneg _) (by linarith)
    have h1 := Real.sqrt_le_sqrt (hmix.trans
      (mul_le_mul_of_nonneg_left (mixNrmSq_le hζ hz F) (sq_nonneg B)))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0, ← hx,
      Real.sqrt_mul (mul_nonneg (by norm_num) hx0), Real.sqrt_mul (by norm_num), ← hP] at h1
    have h6 : √6 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    refine h1.trans ?_
    rw [kMaj_half hζ hz, ← hx, hB]
    have : 0 ≤ C * kMaj n α 0 ζ z * √x * pqNrm f ζ :=
      mul_nonneg (mul_nonneg hB0 (Real.sqrt_nonneg _)) hP0
    nlinarith [mul_le_mul_of_nonneg_right h6 this]

theorem aestronglyMeasurable_kVec {f : Form n}
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hz : nsq z < 1) (J : Finset (Fin n)) :
    AEStronglyMeasurable (fun ζ ↦ kVec α f z ζ J) (volume.restrict (dom (rhoBall n))) := by
  by_cases hJ : J = Finset.univ
  · simp only [kVec, ite_eq_left hJ]
    exact aestronglyMeasurable_const
  simp only [kVec, ite_eq_right hJ, iInt]
  have hn : Measurable (nsq (n := n)) := continuous_nsq.measurable
  set w : (Fin n → ℂ) → Finset (Fin n) → ℂ := fun ζ I ↦
    cInt n α #J * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α #J) (#J + 1) z ζ *
      ((jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ) * wedge z (basisForm J) I -
        (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) * (1 - bdot z ζ)⁻¹ *
          wedge ζ (topV z J) I) with hw
  have hwm : ∀ I, Measurable fun ζ ↦ w ζ I := fun I ↦ by
    have hj : ∀ β : ℝ, Measurable fun ζ ↦ jacobiAt (n - #J - 1) β (-n) (absASq ζ z) := fun β ↦ by
      have : Continuous (jacobiAt (n - #J - 1) β (-n)) := by
        unfold jacobiAt
        fun_prop
      exact this.measurable.comp (measurable_absASq z)
    have : Measurable fun ζ ↦ jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) := hj _
    have : Measurable fun ζ ↦ jacobiAt (n - #J - 1) α (-n) (absASq ζ z) := hj _
    have : Measurable fun ζ : Fin n → ℂ ↦ wedge ζ (topV z J) I := by
      have : Continuous fun ζ : Fin n → ℂ ↦ wedge ζ (topV z J) I := by
        unfold wedge
        fun_prop
      exact this.measurable
    have := measurable_absASq z
    have := measurable_bdot_left z
    have := measurable_bdot_right z
    simp only [hw, scalarG]
    fun_prop
  have hW : Measurable fun ζ : Fin n → ℂ ↦ (ballW n α ζ : ℂ) := by
    unfold ballW
    fun_prop
  refine (hW.aestronglyMeasurable.mul (aestronglyMeasurable_ballInner hf hwm)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
  have e : w ζ = fun I ↦ conj (kernelInt α J ζ z I) :=
    funext fun I ↦ (conj_kernelInt α hz (mem_dom_iff.1 hζ).le J I).symm
  simp only [Pi.mul_apply, e]

theorem opKInt_eq_integral_kVec (α : ℝ) (f : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    opKInt α f J z = ∫ ζ in dom (rhoBall n), kVec α f z ζ J := by
  by_cases hJ : J = Finset.univ
  · simp [opKInt, kVec, hJ]
  · simp [opKInt_eq hJ, kVec, hJ]

/-- The kernel estimate (2) for `(p,q)`-forms. -/
theorem exists_pqNrm_opKInt_le (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∀ z, nsq z < 1 → ENNReal.ofReal (pqNrm (fun I ↦ opKInt α (f I)) z) ≤
        ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal (C * kMaj n α κ ζ z * pqNrm f ζ) := by
  obtain ⟨C, hC, h⟩ := exists_sqrt_pqNrmSq_kVec_le n hα hκ
  refine ⟨C, hC, fun f hf hm z hz ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun I ↦ opKInt α (f I)) = 0 := by
      funext I J w
      simp [opKInt, Subsingleton.elim J univ]
    rw [h0]
    simp [pqNrm, pqNrmSq, wedge]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [pqNrm, opKInt_eq_integral_kVec]
  refine (ofReal_sqrt_pqNrmSq_integral_le hz (W := fun ζ I J ↦ kVec α (f I) z ζ J)
    fun I J ↦ aestronglyMeasurable_kVec (hm I) hz J).trans (lintegral_mono_ae ?_)
  have h1 : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ≠ z :=
    ae_restrict_of_ae (Measure.ae_ne volume z)
  filter_upwards [ae_restrict_mem measurableSet_dom, h1] with ζ hζ hne
  exact ENNReal.ofReal_le_ofReal (h f hf ζ z (mem_dom_iff.1 hζ) hz hne)

end CH.Kernel
