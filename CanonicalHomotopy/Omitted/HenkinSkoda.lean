/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
import CanonicalHomotopy.Estimates
import CanonicalHomotopy.Omitted.Remark1

/-!
# The estimate (1.4) of Henkin and Skoda in the ball

See `blueprint/M16_Omitted.md`, part G. For other domains the estimate is only quoted in the paper,
and it is not proved here.
-/

public section

open MeasureTheory Set Finset

namespace CH

variable {n : ℕ}

open Kernel

private theorem pqSmooth_ofForm {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    PQSmooth (ofForm f) := by
  intro I J
  by_cases hI : I = ∅
  · subst hI; simpa [ofForm] using hf J
  · simp only [ofForm, Pi.single_eq_of_ne hI]; exact contDiffOn_const

/-- `∂̄K_2f = f` for closed `f`. -/
private theorem dbar_opK_ofForm {q : ℕ} {f : Form n} (hd : IsDegree (q + 1) f)
    (hf : SmoothUpTo (rhoBall n) f) (hc : ∀ J, ∀ z ∈ dom (rhoBall n), dbar f J z = 0) :
    ∀ J, ∀ z ∈ dom (rhoBall n), dbar (opK 2 (ofForm f) ∅) J z = f J z := by
  have hF := pqSmooth_ofForm hf
  have hcl : EqBall (pqDbar (ofForm f)) 0 := fun I J z hz ↦ by
    by_cases hI : I = ∅
    · subst hI; simpa [pqDbar, ofForm] using hc J z hz
    · simp [pqDbar, ofForm, hI, dbar, dzbar]
  have h1 := opQ_eq_pqDbar_opK two_pos hF (Nat.le_add_left 1 q) (isBidegree_ofForm hd)
  have h2 := opQ_eq_self two_pos hF.pqBall hcl
  intro J z hz
  have := (h1 ∅ J hz).symm.trans (h2 ∅ J hz)
  simpa [pqDbar, ofForm] using this

/-- `K_α` vanishes on the components that vanish, up to the boundary. -/
private theorem opK_eq_zero {F : PQForm n} (hF : PQBall F) {I : Finset (Fin n)} (hI : F I = 0)
    (J : Finset (Fin n)) {z : Fin n → ℂ} (hz : Kernel.nsq z ≤ 1) : opK 2 F I J z = 0 := by
  have h0 : IsCanonical (rhoBall n) 2 (mask (F I)) 0 := by
    have hm : mask (F I) = 0 := by
      rw [hI]; funext K; simp [mask]
    rw [hm]
    exact ⟨rfl, isCoclosedL2_zero, 0, ⟨MemL2.zero, ⟨MemL2.zero, IsWeakDbar.zero⟩,
      by simpa using isCoclosedL2_zero⟩, IsWeakDbar.zero⟩
  have hb : BallSmooth (0 : Form n) :=
    (show SmoothUpTo (rhoBall n) 0 from fun _ ↦ contDiffOn_const).ballSmooth
  have h1 : EqOn (opK 2 F I J) 0 (dom (rhoBall n)) := opK_unique two_pos hF hb h0 J
  exact h1.of_subset_closure (pqSmooth_opK 2 F I J).continuousOn continuousOn_const
    subset_closure Subset.rfl (mem_closure_dom_iff.2 hz)

private theorem dbar_degPart {q : ℕ} (w : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    dbar (degPart q w) J z = if #J = q + 1 then dbar w J z else 0 := by
  have h (j) (hj : j ∈ J) : degPart q w (J.erase j) = if #J = q + 1 then w (J.erase j) else 0 := by
    have := card_erase_add_one hj
    exact if_congr (by omega) rfl rfl
  split_ifs with hJ
  · exact sum_congr rfl fun j hj ↦ by rw [h j hj, ite_eq_left hJ]
  · exact sum_eq_zero fun j hj ↦ by
      rw [h j hj, ite_eq_right hJ]; simp [dzbar]

private theorem sum_wedge_degPart_le (q : ℕ) (a : Fin n → ℂ) (w : Form n) (z : Fin n → ℂ) :
    ∑ J, ‖wedge a (degPart q w · z) J‖ ^ 2 ≤ ∑ J, ‖wedge a (w · z) J‖ ^ 2 := by
  refine sum_le_sum fun J _ ↦ ?_
  have h (j) (hj : j ∈ J) :
      degPart q w (J.erase j) z = if #J = q + 1 then w (J.erase j) z else 0 := by
    have := card_erase_add_one hj
    simp only [degPart]
    split_ifs <;> first | rfl | omega
  by_cases hJ : #J = q + 1
  · have : wedge a (degPart q w · z) J = wedge a (w · z) J :=
      sum_congr rfl fun j hj ↦ by simp only [h j hj, ite_eq_left hJ]
    rw [this]
  · have : wedge a (degPart q w · z) J = 0 :=
      sum_eq_zero fun j hj ↦ by simp only [h j hj, ite_eq_right hJ, mul_zero]
    rw [this, norm_zero, zero_pow two_ne_zero]
    positivity

/-- On the sphere `|K_2f|` is `|∂̄ρ ∧ K_2f|_E`. -/
private theorem pqNrm_opK_sphere (f : Form n) (hF : PQSmooth (ofForm f)) {z : Fin n → ℂ}
    (hz : Kernel.nsq z = 1) :
    pqNrm (opK 2 (ofForm f)) z = √(∑ J, ‖wedge z (opK 2 (ofForm f) ∅ · z) J‖ ^ 2) := by
  have h0 (I : Finset (Fin n)) (hI : I ≠ ∅) : (fun J ↦ opK 2 (ofForm f) I J z) = 0 :=
    funext fun J ↦ opK_eq_zero hF.pqBall (by simp [ofForm, hI]) J hz.le
  rw [pqNrm, pqNrmSq_eq_mixNrmSq, mixNrmSq_of_eq_zero h0, nrmSq, hz, sub_self, zero_mul,
    zero_add]

/-- `|f|_Ω ≤ √(-ρ) |f|_E + |∂̄ρ ∧ f|_E`. -/
private theorem pqNrm_ofForm_le (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    pqNrm (ofForm f) z ≤ hsNorm z (f · z) := by
  have h0 (I : Finset (Fin n)) (hI : I ≠ ∅) : (fun J ↦ ofForm f I J z) = 0 := by
    funext J; simp [ofForm, hI]
  have he (J) : ofForm f ∅ J z = f J z := by simp [ofForm]
  have hr : 0 ≤ 1 - Kernel.nsq z := by linarith [mem_dom_iff.1 hz]
  rw [pqNrm, pqNrmSq_eq_mixNrmSq, mixNrmSq_of_eq_zero h0, nrmSq, hsNorm, neg_rhoBall,
    dbarRho_rhoBall, ← Real.sqrt_mul hr]
  simp only [he]
  have ha : 0 ≤ (1 - Kernel.nsq z) * ∑ J, ‖f J z‖ ^ 2 := mul_nonneg hr (by positivity)
  have hb : 0 ≤ ∑ J, ‖wedge z (f · z) J‖ ^ 2 := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((1 - Kernel.nsq z) * ∑ J, ‖f J z‖ ^ 2))
    (Real.sqrt_nonneg (∑ J, ‖wedge z (f · z) J‖ ^ 2))]

private theorem continuousOn_sqrt_wedge {u : Form n} (hu : SmoothUpTo (rhoBall n) u) :
    ContinuousOn (fun z ↦ √(∑ J, ‖wedge z (u · z) J‖ ^ 2)) {z | Kernel.nsq z ≤ 1} := by
  have h (J) : ContinuousOn (u J) {z | Kernel.nsq z ≤ 1} :=
    (hu J).continuousOn.mono fun _ hz ↦ mem_closure_dom_iff.2 hz
  refine (continuousOn_finsetSum _ fun J _ ↦ (ContinuousOn.norm ?_).pow 2).sqrt
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  exact (continuousOn_const.mul (continuous_apply j).continuousOn).mul (h _)

private theorem integrableOn_hsNorm {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ (-(1 / 2) : ℝ) * hsNorm z (f · z))
      (dom (rhoBall n)) := by
  have h (J) : ContinuousOn (f J) {z | Kernel.nsq z ≤ 1} :=
    (hf J).continuousOn.mono fun _ hz ↦ mem_closure_dom_iff.2 hz
  have hc : ContinuousOn (fun z ↦ hsNorm z (f · z)) {z | Kernel.nsq z ≤ 1} := by
    simp only [hsNorm, dbarRho_rhoBall]
    refine (ContinuousOn.mul ?_ ?_).add (continuousOn_sqrt_wedge hf)
    · exact (contDiff_rhoBall n).continuous.neg.sqrt.continuousOn
    · exact (continuousOn_finsetSum _ fun J _ ↦ (h J).norm.pow 2).sqrt
  obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn hc
  have hw := integrableOn_rpow (isDefining_rhoBall n) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at hw
  refine hw.mul_bdd ((hc.mono dom_subset).aestronglyMeasurable measurableSet_domBall)
    (ae_restrict_of_forall_mem measurableSet_domBall fun z hz ↦ hM z (dom_subset hz))

private theorem smoothUpTo_degPart (q : ℕ) {w : Form n} (hw : SmoothUpTo (rhoBall n) w) :
    SmoothUpTo (rhoBall n) (degPart q w) := fun J ↦ by
  unfold degPart
  split_ifs
  exacts [hw J, contDiffOn_const]

private theorem integral_sphere_le (q : ℕ) {f : Form n} (hF : PQSmooth (ofForm f)) :
    ∫ z, √(∑ J, ‖wedge z (degPart q (opK 2 (ofForm f) ∅) · z) J‖ ^ 2) ∂sphereMeasure n ≤
      ∫ z, pqNrm (opK 2 (ofForm f)) z ∂sphereMeasure n := by
  set w := opK 2 (ofForm f) ∅ with hw
  have hsw : SmoothUpTo (rhoBall n) w := pqSmooth_opK 2 (ofForm f) ∅
  have h1 : ∫ z, √(∑ J, ‖wedge z (degPart q w · z) J‖ ^ 2) ∂sphereMeasure n ≤
      ∫ z, √(∑ J, ‖wedge z (w · z) J‖ ^ 2) ∂sphereMeasure n :=
    integral_mono (integrable_sphereMeasure (continuousOn_sqrt_wedge (smoothUpTo_degPart q hsw)))
      (integrable_sphereMeasure (continuousOn_sqrt_wedge hsw))
      fun z ↦ Real.sqrt_le_sqrt (sum_wedge_degPart_le q z w z)
  refine h1.trans_eq (integral_congr_ae (ae_sphereMeasure.mono fun z hz ↦ ?_))
  rw [hw]
  exact (pqNrm_opK_sphere f hF hz).symm

private theorem integral_pqNrm_ofForm_le {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm (ofForm f) z ≤
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * hsNorm z (f · z) :=
  setIntegral_mono_on (integrableOn_rpow_mul_pqNrm (by norm_num) (pqSmooth_ofForm hf))
    (integrableOn_hsNorm hf) measurableSet_domBall fun z hz ↦
      mul_le_mul_of_nonneg_left (pqNrm_ofForm_le f hz)
        (Real.rpow_nonneg (neg_nonneg.2 (le_of_lt hz)) _)

/-- **(1.4)** in the ball, for forms that are smooth up to the boundary: `∂̄u = f` has a solution,
smooth up to the boundary, with
`∫_{∂𝔹} |∂̄ρ ∧ u|_E ≤ C ∫_𝔹 (-ρ)^{-1/2} (√(-ρ) |f|_E + |∂̄ρ ∧ f|_E)`.
Both integrals converge, and `C` depends only on `n`. Forms that are not smooth up to the boundary
are not covered. -/
theorem estimate14_ball (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (f : Form n), IsDegree (q + 1) f →
    SmoothUpTo (rhoBall n) f → (∀ J, ∀ z ∈ dom (rhoBall n), dbar f J z = 0) →
    ∃ u : Form n, IsDegree q u ∧ SmoothUpTo (rhoBall n) u ∧
      (∀ J, ∀ z ∈ dom (rhoBall n), dbar u J z = f J z) ∧
      IntegrableOn (fun z ↦ (-rhoBall n z) ^ (-(1 / 2) : ℝ) * hsNorm z (f · z))
        (dom (rhoBall n)) ∧
      Integrable (fun z ↦ √(∑ J, ‖wedge (dbarRho (rhoBall n) z) (u · z) J‖ ^ 2))
        (sphereMeasure n) ∧
      ∫ z, √(∑ J, ‖wedge (dbarRho (rhoBall n) z) (u · z) J‖ ^ 2) ∂sphereMeasure n ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * hsNorm z (f · z) := by
  obtain ⟨C, hC, h⟩ := estimate67 (n := n) (p := 0) (α := 2) (by norm_num) (.inl rfl)
  refine ⟨C, hC, fun q f hd hf hc ↦ ?_⟩
  have hF := pqSmooth_ofForm hf
  set w := opK 2 (ofForm f) ∅
  have hsw : SmoothUpTo (rhoBall n) w := pqSmooth_opK 2 (ofForm f) ∅
  have hsu := smoothUpTo_degPart q hsw
  have hint := integrable_sphereMeasure (continuousOn_sqrt_wedge hsu)
  refine ⟨degPart q w, fun J hJ ↦ ite_eq_right hJ, hsu, fun J z hz ↦ ?_, integrableOn_hsNorm hf,
    by simpa only [dbarRho_rhoBall] using hint, ?_⟩
  · rw [dbar_degPart]
    split_ifs with hJ
    · exact dbar_opK_ofForm hd hf hc J z hz
    · rw [hd J hJ]; rfl
  simp only [dbarRho_rhoBall]
  exact (integral_sphere_le q hF).trans ((h (q + 1) _ hF (isBidegree_ofForm hd)).trans
    (mul_le_mul_of_nonneg_left (integral_pqNrm_ofForm_le hf) hC))

end CH
