/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Forms

/-!
# The size of `1 - ζ̄·z`

Elementary inequalities on the closed ball for `A = 1 - ζ̄·z`.
-/

public section

open Set Finset
open scoped ComplexConjugate

namespace CH.Kernel

variable {n : ℕ} {ζ z ω : Fin n → ℂ}

theorem rhoBall_eq (z : Fin n → ℂ) : rhoBall n z = nsq z - 1 := rfl

theorem mem_dom_iff : z ∈ dom (rhoBall n) ↔ nsq z < 1 := by
  simp [dom, rhoBall_eq]

theorem nsq_nonneg (z : Fin n → ℂ) : 0 ≤ nsq z := sum_nonneg fun _ _ ↦ by positivity

theorem continuous_nsq : Continuous (nsq (n := n)) := by
  unfold nsq
  fun_prop

theorem nsq_smul (c : ℂ) (z : Fin n → ℂ) : nsq (c • z) = ‖c‖ ^ 2 * nsq z := by
  simp [nsq, mul_sum, mul_pow]

theorem closure_dom_subset : closure (dom (rhoBall n)) ⊆ {z | nsq z ≤ 1} :=
  closure_minimal (fun _ hz ↦ (mem_dom_iff.1 hz).le) (isClosed_le continuous_nsq continuous_const)

theorem smul_mem_dom {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hz : nsq z ≤ 1) :
    (s : ℂ) • z ∈ dom (rhoBall n) := by
  rw [mem_dom_iff, nsq_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  nlinarith [nsq_nonneg z]

theorem mem_closure_dom_iff : z ∈ closure (dom (rhoBall n)) ↔ nsq z ≤ 1 := by
  refine ⟨fun h ↦ closure_dom_subset h, fun h ↦ ?_⟩
  have h1 : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) • z) (nhdsWithin 1 (Iio 1)) (nhds z) := by
    have : Continuous fun s : ℝ ↦ (s : ℂ) • z := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
    with s hs hs0
  exact smul_mem_dom (le_of_lt hs0) hs h

theorem norm_bdot_sq_le (ζ z : Fin n → ℂ) : ‖bdot ζ z‖ ^ 2 ≤ nsq ζ * nsq z := by
  have h1 : ‖bdot ζ z‖ ≤ ∑ j, ‖ζ j‖ * ‖z j‖ := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ by simp)
  calc _ ≤ (∑ j, ‖ζ j‖ * ‖z j‖) ^ 2 := by gcongr
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_bdot_le_one (hζ : nsq ζ ≤ 1) (hz : nsq z ≤ 1) : ‖bdot ζ z‖ ≤ 1 := by
  have h := norm_bdot_sq_le ζ z
  have h1 : ‖bdot ζ z‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [nsq_nonneg ζ, nsq_nonneg z]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h1

theorem norm_bdot_lt_one (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) : ‖bdot ζ z‖ < 1 := by
  have h := norm_bdot_sq_le ζ z
  have h1 : ‖bdot ζ z‖ ^ 2 < 1 ^ 2 := by nlinarith [nsq_nonneg ζ, nsq_nonneg z]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1 h1

theorem re_pos_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  have := (Complex.abs_re_le_norm w).trans_lt hw
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_lt.1 this).2]

theorem re_pos (hζ : nsq ζ ≤ 1) (hz : nsq z < 1) : 0 < (1 - bdot ζ z).re :=
  re_pos_of_norm_lt (norm_bdot_lt_one hζ hz)

theorem re_pos' (hζ : nsq ζ < 1) (hz : nsq z ≤ 1) : 0 < (1 - bdot ζ z).re := by
  rw [← conj_bdot]
  have := re_pos hz hζ
  simpa using this

/-- `|ζ - z|² + (1 - |ζ|²) + (1 - |z|²) = 2 Re(1 - ζ̄·z)`. -/
theorem nsq_sub (ζ z : Fin n → ℂ) :
    nsq (ζ - z) + (1 - nsq ζ) + (1 - nsq z) = 2 * (1 - bdot ζ z).re := by
  have h : ∀ j, ‖ζ j - z j‖ ^ 2 = ‖ζ j‖ ^ 2 + ‖z j‖ ^ 2 - 2 * (conj (ζ j) * z j).re := fun j ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    congr 2
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  simp only [nsq, Pi.sub_apply, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, bdot,
    Complex.sub_re, Complex.one_re, Complex.re_sum]
  ring

theorem nsq_sub_le (hζ : nsq ζ ≤ 1) (hz : nsq z ≤ 1) : nsq (ζ - z) ≤ 2 * ‖1 - bdot ζ z‖ := by
  have h1 := nsq_sub ζ z
  have h2 := Complex.re_le_norm (1 - bdot ζ z)
  linarith

theorem one_sub_nsq_le (hz : nsq z ≤ 1) : 1 - nsq ζ ≤ 2 * ‖1 - bdot ζ z‖ := by
  have h1 := nsq_sub ζ z
  have h2 := Complex.re_le_norm (1 - bdot ζ z)
  linarith [nsq_nonneg (ζ - z)]

/-- Radial approach: `|1 - s w| ≥ |1 - w|/2` for `|w| ≤ 1`, `0 ≤ s ≤ 1`. -/
theorem norm_one_sub_le_two_mul {w : ℂ} (hw : ‖w‖ ≤ 1) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - s * w‖ := by
  have h2 : 1 - s ≤ ‖1 - s * w‖ := by
    have h3 := norm_sub_norm_le (1 : ℂ) (s * w)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0] at h3
    nlinarith
  have h4 : ‖(1 - s : ℂ) * w‖ ≤ 1 - s := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg w]
  calc ‖1 - w‖ = ‖(1 - s * w) - (1 - s) * w‖ := by ring_nf
    _ ≤ ‖1 - s * w‖ + ‖(1 - s : ℂ) * w‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem bdot_smul (s : ℝ) (ζ z : Fin n → ℂ) : bdot ζ ((s : ℂ) • z) = s * bdot ζ z := by
  simp only [bdot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem smul_bdot (s : ℝ) (ζ z : Fin n → ℂ) : bdot ((s : ℂ) • z) ζ = s * bdot z ζ := by
  simp only [bdot, Pi.smul_apply, smul_eq_mul, mul_sum, map_mul, Complex.conj_ofReal]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The modulus of the scalar kernel. -/
theorem norm_scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) (h : 1 - bdot ζ z ≠ 0) :
    ‖scalarG m p z ζ‖ = ‖1 - bdot ζ z‖ ^ (-(m + p)) := by
  have h1 : ‖1 - bdot z ζ‖ = ‖1 - bdot ζ z‖ := by
    rw [← conj_bdot, ← Complex.norm_conj]; simp
  have h2 : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h
  rw [scalarG, norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real, h1, norm_inv, norm_pow,
    neg_add, Real.rpow_add h2, Real.rpow_neg h2.le (p : ℝ), Real.rpow_natCast]

/-- The conjugate of the scalar kernel. -/
theorem conj_scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) (h : 0 < (1 - bdot ζ z).re) :
    conj (scalarG m p z ζ) = (1 - bdot ζ z) ^ (-m : ℂ) * ((1 - bdot z ζ) ^ p)⁻¹ := by
  have h0 : 0 < (1 - bdot z ζ).re := by
    rw [← conj_bdot]
    simpa using h
  have h1 : (1 - bdot z ζ).arg ≠ Real.pi := fun h' ↦ by
    have := Complex.arg_eq_pi_iff.1 h'
    linarith [this.1]
  have h2 := Complex.cpow_conj (1 - bdot z ζ) (-m : ℂ) h1
  simp only [map_sub, map_one, conj_bdot, map_neg, Complex.conj_ofReal] at h2
  rw [scalarG, map_mul, map_inv₀, map_pow, map_sub, map_one, conj_bdot, h2, Complex.conj_conj]

end CH.Kernel
