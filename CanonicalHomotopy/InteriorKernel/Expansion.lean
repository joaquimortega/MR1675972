/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.InteriorKernel.Singularity

/-!
# Analyticity in `β` of the operator with kernel (5.3)

The integrand of `opKInt β g J z` is a finite sum of terms `p(β) r^{β-1} A^{-β} h` with `p`
polynomial and `h = O(|ζ - z|^{1-2n})` independent of `β`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH.Kernel

variable {n : ℕ} {β : ℝ} {g g' : Form n} {z ζ : Fin n → ℂ} {J : Finset (Fin n)}

/-! ### The coefficients of the Jacobi polynomials -/

/-- The coefficient of `t^k` in `jacobiAt M β b t`. -/
noncomputable def jc (M : ℕ) (b : ℝ) (k : ℕ) (β : ℝ) : ℝ :=
  (-1) ^ k * (M.choose k : ℝ) * (ascPochhammer ℝ k).eval (β + b + M + 1) *
    (ascPochhammer ℝ (M - k)).eval (β + k + 1) / M !

theorem jacobiAt_eq_sum (M : ℕ) (β b t : ℝ) :
    jacobiAt M β b t = ∑ k ∈ range (M + 1), jc M b k β * t ^ k :=
  sum_congr rfl fun k _ ↦ by unfold jc; ring

theorem jacobiAt_prev (M : ℕ) (β b t : ℝ) : jacobiAt M (β - 1) b t =
    jacobiAt M β b t - (1 - t) * ∑ k ∈ range M, jc (M - 1) (b + 1) k β * t ^ k := by
  rcases M with _ | m
  · simp [jacobiAt_zero]
  · rw [Nat.add_sub_cancel, ← jacobiAt_eq_sum, ← jacobiAt_sub]
    ring

theorem analyticAt_jc (M : ℕ) (b : ℝ) (k : ℕ) (β : ℝ) :
    AnalyticAt ℝ (fun β ↦ ((jc M b k β : ℝ) : ℂ)) β := by
  have h : ∀ (p : Polynomial ℝ) (c : ℝ), AnalyticAt ℝ (fun β : ℝ ↦ p.eval (β + c)) β :=
    fun p c ↦ by
      have h1 : AnalyticAt ℝ (fun β : ℝ ↦ β + c) β := analyticAt_id.add analyticAt_const
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1.aeval_polynomial p
  have h2 : AnalyticAt ℝ (jc M b k) β := by
    have e : jc M b k = fun β ↦ (-1) ^ k * (M.choose k : ℝ) *
        (ascPochhammer ℝ k).eval (β + (b + M + 1)) *
          (ascPochhammer ℝ (M - k)).eval (β + (k + 1)) / M ! := by
      ext β; simp only [jc, add_assoc]
    rw [e]
    exact ((analyticAt_const.mul (h _ _)).mul (h _ _)).div_const
  exact (Complex.ofRealCLM.analyticAt _).comp h2

/-! ### The factors that do not depend on `β` -/

/-- The bounded factor. -/
noncomputable def preF (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ) (ζ : Fin n → ℂ) : ℂ :=
  ((#J)! * Real.Gamma (n - #J) / π ^ n : ℝ) * ((1 - bdot ζ z) ^ (n - #J - 1))⁻¹ *
    ((1 - bdot z ζ) ^ (#J + 1))⁻¹ * ((absASq ζ z ^ k : ℝ) : ℂ)

/-- The first family of densities. -/
noncomputable def gY (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ)
    (ζ : Fin n → ℂ) : ℂ :=
  preF z J k ζ * ((((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * ballInner ζ (g · ζ) (numV z J ζ))

/-- The second family of densities. -/
noncomputable def gX (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ)
    (ζ : Fin n → ℂ) : ℂ :=
  preF z J k ζ * ((((1 - absASq ζ z) ^ n)⁻¹ : ℝ) *
    ((1 - absASq ζ z : ℝ) * ballInner ζ (g · ζ) (wedge z (basisForm J))))

/-- The weight `r^{β-1} A^{-β}`. -/
noncomputable def wgt (z : Fin n → ℂ) (β : ℝ) (ζ : Fin n → ℂ) : ℂ :=
  (((1 - nsq ζ) ^ (β - 1) : ℝ) : ℂ) * (1 - bdot ζ z) ^ (-(β : ℂ))

/-- The integrand of `opKInt`. -/
noncomputable def iInt (β : ℝ) (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n))
    (ζ : Fin n → ℂ) : ℂ :=
  (ballW n β ζ : ℂ) * ballInner ζ (g · ζ) fun I ↦ conj (kernelInt β J ζ z I)

theorem opKInt_eq (hJ : J ≠ Finset.univ) (β : ℝ) (g : Form n) (z : Fin n → ℂ) :
    opKInt β g J z = ∫ ζ in dom (rhoBall n), iInt β g z J ζ := by
  rw [opKInt, ite_eq_right hJ, pairing, ip_eq_integral]
  rfl

/-- The conjugate of the kernel (5.3) as a combination of `numV` and `z ∧ dζ̄_J`. -/
theorem conj_kernelInt_eq_numV (β : ℝ) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1)
    (J : Finset (Fin n)) :
    (fun I ↦ conj (kernelInt β J ζ z I)) =
      (cInt n β #J * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n β #J) (#J + 1) z ζ) •
        ((jacobiAt (n - #J - 1) β (-n) (absASq ζ z) : ℂ) • numV z J ζ +
          (-((1 - absASq ζ z) * ∑ k ∈ range (n - #J - 1),
            jc (n - #J - 1 - 1) (-n + 1) k β * absASq ζ z ^ k : ℝ) : ℂ) •
              wedge z (basisForm J)) := by
  ext I
  have h := jacobiAt_prev (n - #J - 1) β (-n) (absASq ζ z)
  rw [conj_kernelInt β hz hζ]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, numV, h]
  push_cast
  ring

theorem iInt_expand (hβ : 0 < β) (hz : nsq z < 1) (hζ : nsq ζ < 1) (hJ : #J < n) :
    iInt β g z J ζ = ∑ k ∈ range (n - #J - 1 + 1), (jc (n - #J - 1) (-n) k β : ℂ) *
        (wgt z β ζ * gY g z J k ζ) -
      ∑ k ∈ range (n - #J - 1), (jc (n - #J - 1 - 1) (-n + 1) k β : ℂ) *
        (wgt z β ζ * gX g z J k ζ) := by
  have hA := re_pos hζ.le hz
  have hA0 : 1 - bdot ζ z ≠ 0 := fun h' ↦ by simp [h'] at hA
  set M := n - #J - 1 with hM
  set t := absASq ζ z
  set E := ∑ k ∈ range M, jc (M - 1) (-n + 1) k β * t ^ k with hE
  set c : ℂ := cInt n β #J * (((1 - t) ^ n)⁻¹ : ℝ) * scalarG (expM n β #J) (#J + 1) z ζ with hc
  have h1 := conj_kernelInt_eq_numV β hz hζ.le J
  rw [← hM, show absASq ζ z = t from rfl, ← hE, ← hc] at h1
  have hm : (expM n β #J : ℂ) = β + (M : ℕ) := by
    have : expM n β #J = β + (M : ℕ) := by
      have h2 : (n : ℝ) = (M : ℝ) + #J + 1 := by
        exact_mod_cast (show n = M + #J + 1 by omega)
      rw [expM]
      linarith
    rw [this]; push_cast; rfl
  have h2 : conj c = cInt n β #J * (((1 - t) ^ n)⁻¹ : ℝ) * ((1 - bdot ζ z) ^ (-(β : ℂ)) *
      ((1 - bdot ζ z) ^ M)⁻¹ * ((1 - bdot z ζ) ^ (#J + 1))⁻¹) := by
    rw [hc, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_scalarG _ _ _ _ hA,
      hm, neg_add, Complex.cpow_add _ _ hA0, Complex.cpow_neg _ ((M : ℕ) : ℂ),
      Complex.cpow_natCast]
  have h3 : (ballC n β * cInt n β #J : ℝ) = (#J)! * Real.Gamma (n - #J) / π ^ n := by
    have e1 := (Real.Gamma_pos_of_pos hβ).ne'
    have e2 := (Real.Gamma_pos_of_pos (show 0 < n + β by positivity)).ne'
    rw [ballC, cInt]
    field_simp
  have h4 : iInt β g z J ζ = wgt z β ζ * (((#J)! * Real.Gamma (n - #J) / π ^ n : ℝ) *
      ((1 - bdot ζ z) ^ M)⁻¹ * ((1 - bdot z ζ) ^ (#J + 1))⁻¹ * (((1 - t) ^ n)⁻¹ : ℝ) *
      ((jacobiAt M β (-n) t : ℂ) * ballInner ζ (g · ζ) (numV z J ζ) -
        ((1 - t) * E : ℝ) * ballInner ζ (g · ζ) (wedge z (basisForm J)))) := by
    rw [iInt, h1, ballInner_smul, ballInner_add, ballInner_smul, ballInner_smul, h2, ← h3, ballW,
      ← ballC, wgt]
    simp only [map_neg, Complex.conj_ofReal]
    push_cast
    ring
  rw [h4, jacobiAt_eq_sum, hE]
  push_cast
  simp only [mul_sub, sum_mul, mul_sum]
  congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_
  · simp only [gY, preF, ← hM]
    push_cast
    ring
  · simp only [gX, preF, ← hM]
    push_cast
    ring

/-! ### Bounds -/

theorem norm_preF_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (hne : ζ ≠ z) (k : ℕ) :
    ‖preF z J k ζ‖ ≤ |(#J)! * Real.Gamma (n - #J) / π ^ n| * (dlt z ^ (n - #J - 1))⁻¹ *
      (dlt z ^ (#J + 1))⁻¹ := by
  have h0 := dlt_pos hz
  have h1 := dlt_le (z := z) hζ
  have h2 : 0 ≤ absASq ζ z := by rw [← norm_aPar_sq hz.le hζ]; positivity
  have h3 : absASq ζ z ^ k ≤ 1 := pow_le_one₀ h2 (absASq_lt_one hz hζ hne).le
  rw [preF, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, norm_pow,
    norm_one_sub_comm ζ z, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) h3).trans ?_
  gcongr

/-- `|h| ≤ C |ζ - z|^{1-2n}` for the two families. -/
theorem exists_norm_gYX_le (hz : nsq z < 1) {M : ℝ}
    (hg : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M) (J : Finset (Fin n)) (k : ℕ) :
    ∃ C, ∀ ζ ∈ dom (rhoBall n), ζ ≠ z →
      ‖gY g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ) ∧
      ‖gX g z J k ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ) := by
  set K := |(#J)! * Real.Gamma (n - #J) / π ^ n| * (dlt z ^ (n - #J - 1))⁻¹ *
      (dlt z ^ (#J + 1))⁻¹
  set κ := (1 - nsq z) / 4 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have h0 := dlt_pos hz
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg ∅ z (mem_dom_iff.2 hz))
  have hK : 0 ≤ K := by positivity
  set N := (dlt z)⁻¹ * (n * n + n * (1 + n * n)) with hN
  set C1 := 2 ^ n * (M * N) + 2 ^ n * (n * M * (n * N)) with hC1
  set C2 := 4 * n / dlt z ^ 2 * (2 ^ n * (M * n) + 2 ^ n * (n * M * (n * n))) with hC2
  have _ : 0 ≤ N := by positivity
  have _ : 0 ≤ C1 := by positivity
  have _ : 0 ≤ C2 := by positivity
  refine ⟨K * ((C1 + C2) * (κ ^ n)⁻¹), fun ζ hζ hne ↦ ?_⟩
  have hζ1 := (mem_dom_iff.1 hζ).le
  have hd : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hp := norm_preF_le (J := J) hz hζ1 hne k
  have ht := one_sub_absASq_ge hz hζ1
  have key : ∀ H : ℂ, ‖H‖ ≤ (C1 + C2) * ‖ζ - z‖ →
      ‖preF z J k ζ * ((((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * H)‖ ≤
        K * ((C1 + C2) * (κ ^ n)⁻¹) * ‖ζ - z‖ ^ (1 - 2 * n : ℝ) := fun H hH ↦ by
    rw [norm_mul, mul_assoc K]
    exact mul_le_mul hp (mul_inv_pow_le hκ0 hd ht hH n) (norm_nonneg _) hK
  constructor
  · refine key _ ((norm_ballInner_le hζ1 (fun I ↦ hg I ζ hζ)
      (norm_numV_le hz hζ1 J)).trans ?_)
    have : 0 ≤ C2 * ‖ζ - z‖ := by positivity
    calc _ = C1 * ‖ζ - z‖ := by rw [hC1, hN]; ring
      _ ≤ _ := by linarith
  · refine key _ ?_
    have h4 : ∀ j, ‖z j‖ ≤ 1 := fun j ↦
      (norm_apply_le_sqrt z j).trans (Real.sqrt_le_one.2 hz.le)
    have h5 : ∀ I, ‖wedge z (basisForm J) I‖ ≤ n := fun I ↦ by
      simpa using norm_wedge_le zero_le_one h4 (norm_basisForm_le J) I
    have h6 : 0 ≤ 1 - absASq ζ z := by linarith [absASq_lt_one hz hζ1 hne]
    have h7 : 0 ≤ C1 * ‖ζ - z‖ := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h6]
    calc _ ≤ (4 * n / dlt z ^ 2 * ‖ζ - z‖) *
          (2 ^ n * (M * n) + 2 ^ n * (n * M * (n * n))) :=
          mul_le_mul (one_sub_absASq_le hz hζ1)
            (norm_ballInner_le hζ1 (fun I ↦ hg I ζ hζ) h5) (norm_nonneg _) (by positivity)
      _ = C2 * ‖ζ - z‖ := by rw [hC2]; ring
      _ ≤ _ := by linarith

/-! ### Measurability -/

theorem measurable_bdot_left (z : Fin n → ℂ) : Measurable fun ζ ↦ bdot ζ z :=
  (continuous_bdot_left z).measurable

theorem measurable_bdot_right (z : Fin n → ℂ) : Measurable (bdot z) :=
  (continuous_bdot z).measurable

theorem measurable_absASq (z : Fin n → ℂ) : Measurable fun ζ ↦ absASq ζ z := by
  have _ := (continuous_nsq (n := n)).measurable
  have _ := measurable_bdot_left z
  unfold absASq
  simp only [rhoBall_eq]
  fun_prop

theorem measurable_preF (z : Fin n → ℂ) (J : Finset (Fin n)) (k : ℕ) :
    Measurable (preF z J k) := by
  have _ := measurable_absASq z
  have _ := measurable_bdot_left z
  have _ := measurable_bdot_right z
  unfold preF
  fun_prop

theorem aestronglyMeasurable_ballInner
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom (rhoBall n))))
    {w : (Fin n → ℂ) → Finset (Fin n) → ℂ} (hw : ∀ J, Measurable fun ζ ↦ w ζ J) :
    AEStronglyMeasurable (fun ζ ↦ ballInner ζ (g · ζ) (w ζ))
      (volume.restrict (dom (rhoBall n))) := by
  have h5 : Continuous (nsq (n := n)) := continuous_nsq
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  refine AEStronglyMeasurable.add (AEStronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦
      (hg J).mul (hc.comp (hw J)).aestronglyMeasurable
  · refine Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦ AEStronglyMeasurable.mul ?_
      (Measurable.aestronglyMeasurable (hc.comp ?_))
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul (hg _)
    · exact Finset.measurable_fun_sum _ fun j _ ↦
        (Continuous.measurable (by fun_prop)).mul (hw _)

theorem measurable_numV (z : Fin n → ℂ) (J I : Finset (Fin n)) :
    Measurable fun ζ ↦ numV z J ζ I := by
  have h3 := measurable_bdot_right z
  have h4 : Continuous fun ζ : Fin n → ℂ ↦ wedge ζ (topV z J) I := by unfold wedge; fun_prop
  have h5 := h4.measurable
  simp only [numV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

/-! ### Integrability and analyticity -/

section Main

variable {M : ℝ} (hz : nsq z < 1)
  (hm : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom (rhoBall n))))
  (hg : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M)

include hz hm hg

/-- The two families satisfy the hypotheses of `analyticOnNhd_weight`. -/
theorem family_props (k : ℕ) :
    (∀ β : ℝ, 0 < β → IntegrableOn (fun ζ ↦ wgt z β ζ * gY g z J k ζ) (dom (rhoBall n))) ∧
    (∀ β : ℝ, 0 < β → IntegrableOn (fun ζ ↦ wgt z β ζ * gX g z J k ζ) (dom (rhoBall n))) ∧
    AnalyticOnNhd ℝ (fun β ↦ ∫ ζ in dom (rhoBall n), wgt z β ζ * gY g z J k ζ) (Ioi 0) ∧
    AnalyticOnNhd ℝ (fun β ↦ ∫ ζ in dom (rhoBall n), wgt z β ζ * gX g z J k ζ) (Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_norm_gYX_le hz hg J k
  have h1 := measurable_absASq z
  have hYm : AEStronglyMeasurable (gY g z J k) (volume.restrict (dom (rhoBall n))) :=
    (measurable_preF z J k).aestronglyMeasurable.mul
      ((Measurable.aestronglyMeasurable (by fun_prop)).mul
        (aestronglyMeasurable_ballInner hm (measurable_numV z J)))
  have hXm : AEStronglyMeasurable (gX g z J k) (volume.restrict (dom (rhoBall n))) :=
    (measurable_preF z J k).aestronglyMeasurable.mul
      ((Measurable.aestronglyMeasurable (by fun_prop)).mul
        ((Measurable.aestronglyMeasurable (by fun_prop)).mul
          (aestronglyMeasurable_ballInner hm (w := fun _ ↦ wedge z (basisForm J))
            fun _ ↦ measurable_const)))
  have hr : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), 0 < 1 - nsq ζ ∧ 1 - nsq ζ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
    exact ⟨by linarith [mem_dom_iff.1 hζ], by linarith [nsq_nonneg ζ]⟩
  have hA : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), dlt z ≤ ‖1 - bdot ζ z‖ := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
    exact dlt_le (dom_subset hζ)
  have hrm : AEMeasurable (fun ζ : Fin n → ℂ ↦ 1 - nsq ζ) (volume.restrict (dom (rhoBall n))) :=
    (measurable_const.sub continuous_nsq.measurable).aemeasurable
  have hAm : AEMeasurable (fun ζ ↦ 1 - bdot ζ z) (volume.restrict (dom (rhoBall n))) :=
    (measurable_const.sub (measurable_bdot_left z)).aemeasurable
  have iY : ∀ ε : ℝ, 0 < ε → _ := fun ε hε ↦
    integrable_sing hz hYm (fun ζ h h' ↦ (hC ζ h h').1) hε
  have iX : ∀ ε : ℝ, 0 < ε → _ := fun ε hε ↦
    integrable_sing hz hXm (fun ζ h h' ↦ (hC ζ h h').2) hε
  exact ⟨fun β hβ ↦ integrable_weight hrm hAm hYm (dlt_pos hz) hr hA iY hβ,
    fun β hβ ↦ integrable_weight hrm hAm hXm (dlt_pos hz) hr hA iX hβ,
    analyticOnNhd_weight hrm hAm hYm (dlt_pos hz) hr hA iY,
    analyticOnNhd_weight hrm hAm hXm (dlt_pos hz) hr hA iX⟩

/-- The integral (5.3) converges absolutely. -/
theorem integrableOn_iInt (hJ : #J < n) (hβ : 0 < β) :
    IntegrableOn (iInt β g z J) (dom (rhoBall n)) := by
  have hF := fun k ↦ family_props (J := J) hz hm hg k
  have h : IntegrableOn (fun ζ ↦
      ∑ k ∈ range (n - #J - 1 + 1), (jc (n - #J - 1) (-n) k β : ℂ) *
        (wgt z β ζ * gY g z J k ζ) -
      ∑ k ∈ range (n - #J - 1), (jc (n - #J - 1 - 1) (-n + 1) k β : ℂ) *
        (wgt z β ζ * gX g z J k ζ)) (dom (rhoBall n)) :=
    (integrable_finsetSum _ fun k _ ↦ ((hF k).1 β hβ).const_mul _).sub
      (integrable_finsetSum _ fun k _ ↦ ((hF k).2.1 β hβ).const_mul _)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  exact (iInt_expand hβ hz (mem_dom_iff.1 hζ) hJ).symm

/-- **The operator (5.3) is real analytic in the weight.** -/
theorem analyticOnNhd_opKInt : AnalyticOnNhd ℝ (fun β ↦ opKInt β g J z) (Ioi 0) := by
  by_cases hJu : J = Finset.univ
  · simp only [opKInt, hJu, ite_true]
    exact analyticOnNhd_const
  have hJ : #J < n := by simpa using (card_lt_iff_ne_univ J).2 hJu
  have hF := fun k ↦ family_props (J := J) hz hm hg k
  have h : AnalyticOnNhd ℝ (fun β ↦
      ∑ k ∈ range (n - #J - 1 + 1), (jc (n - #J - 1) (-n) k β : ℂ) *
        (∫ ζ in dom (rhoBall n), wgt z β ζ * gY g z J k ζ) -
      ∑ k ∈ range (n - #J - 1), (jc (n - #J - 1 - 1) (-n + 1) k β : ℂ) *
        (∫ ζ in dom (rhoBall n), wgt z β ζ * gX g z J k ζ)) (Ioi 0) := fun β hβ ↦
    (Finset.analyticAt_fun_sum _ fun k _ ↦ (analyticAt_jc _ _ k β).mul ((hF k).2.2.1 β hβ)).sub
      (Finset.analyticAt_fun_sum _ fun k _ ↦
        (analyticAt_jc _ _ k β).mul ((hF k).2.2.2 β hβ))
  refine h.congr isOpen_Ioi fun β hβ ↦ ?_
  have hβ : 0 < β := hβ
  rw [opKInt_eq hJu, setIntegral_congr_fun measurableSet_domBall
    fun ζ hζ ↦ iInt_expand hβ hz (mem_dom_iff.1 hζ) hJ, integral_sub
      (integrable_finsetSum _ fun k _ ↦ ((hF k).1 β hβ).const_mul _)
      (integrable_finsetSum _ fun k _ ↦ ((hF k).2.1 β hβ).const_mul _),
    integral_finsetSum _ fun k _ ↦ ((hF k).1 β hβ).const_mul _,
    integral_finsetSum _ fun k _ ↦ ((hF k).2.1 β hβ).const_mul _]
  simp only [integral_const_mul]

end Main

end CH.Kernel
