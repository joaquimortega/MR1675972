/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Solvability.DonnellyFefferman

/-!
# Theorem 2.2: the `∂̄`-equation in `L²_α`

For every `α > 0` and every closed `f ∈ L²_{α+1}` of degree `q + 1` there is `u` with `∂̄u = f` and
`‖u‖²_α ≤ C ‖f‖²_{α+1}` (module M14, part 4; see `blueprint/M14_Solvability.md`).

The estimate is proved on the sublevel sets `{ρ < -t}`, by the argument of Donnelly and Fefferman,
with a constant independent of `t`; then `t → 0` by weak limits.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f : Form n}

/-! ### The weights `-a log(-ρ)` -/

private theorem logWeight_add (a b : ℝ) :
    logWeight ρ a + logWeight ρ b = logWeight ρ (a + b) := by
  ext z; simp only [logWeight, Pi.add_apply]; ring

private theorem exp_logWeight_sub {z : Fin n → ℂ} (hz : ρ z < 0) :
    Real.exp (logWeight ρ 1 z - logWeight ρ α z) = (-ρ z) ^ (α - 1) := by
  rw [Real.rpow_def_of_pos (neg_pos.2 hz)]; congr 1; simp only [logWeight]; ring

private theorem exp_neg_logWeight {z : Fin n → ℂ} (hz : ρ z < 0) :
    Real.exp (-logWeight ρ (α - 1) z) = (-ρ z) ^ (α - 1) := by
  rw [Real.rpow_def_of_pos (neg_pos.2 hz)]; congr 1; simp only [logWeight]; ring

/-- The weight `-a log(-ρ)` is smooth where `ρ < 0`. -/
theorem contDiffOn_logWeight (hρ : ContDiff ℝ ∞ ρ) (a : ℝ) {U : Set (Fin n → ℂ)}
    (hU : ∀ z ∈ U, ρ z < 0) : ContDiffOn ℝ ∞ (logWeight ρ a) U :=
  (contDiffOn_const.mul (hρ.contDiffOn.neg.log fun z hz ↦ (neg_pos.2 (hU z hz)).ne')).neg

/-- The weight `-a log(-ρ)` is bounded where `-ρ` is bounded away from `0` and `∞`. -/
private theorem exists_abs_logWeight_le (a : ℝ) {s T : ℝ} (hs : 0 < s) :
    ∃ B, ∀ z : Fin n → ℂ, s ≤ -ρ z → -ρ z ≤ T → |logWeight ρ a z| ≤ B := by
  refine ⟨|a| * max |Real.log s| |Real.log T|, fun z h1 h2 ↦ ?_⟩
  rw [logWeight, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (Real.log_le_log hs h1)
    (Real.log_le_log (hs.trans_le h1) h2)) (abs_nonneg a)

/-! ### The integrands of the norms -/

private theorem model_nonneg {β : ℝ} {z : Fin n → ℂ} (hz : ρ z < 0)
    (x : Finset (Fin n) → ℂ) : 0 ≤ model ρ β z x :=
  mul_nonneg (Real.rpow_nonneg (neg_pos.2 hz).le _)
    (add_nonneg (mul_nonneg (neg_pos.2 hz).le (normSum_nonneg _)) (normSum_nonneg _))

private theorem aestronglyMeasurable_model (hρ : IsDefining ρ) (β : ℝ)
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) :
    AEStronglyMeasurable (fun z ↦ model ρ β z (f · z)) (volume.restrict (dom ρ)) := by
  have ht : AEMeasurable (fun z ↦ -ρ z) (volume.restrict (dom ρ)) :=
    hρ.contDiff.continuous.neg.aemeasurable
  have hw (J : Finset (Fin n)) : AEStronglyMeasurable
      (fun z ↦ wedge (dbarRho ρ z) (f · z) J) (volume.restrict (dom ρ)) := by
    refine Finset.aestronglyMeasurable_fun_sum J fun j _ ↦ ?_
    exact (aestronglyMeasurable_const.mul
      (contDiff_dbarRho hρ.contDiff j).continuous.aestronglyMeasurable).mul (hf _)
  have h1 : AEMeasurable (fun z ↦ normSum (f · z)) (volume.restrict (dom ρ)) :=
    Finset.aemeasurable_fun_sum _ fun J _ ↦ (hf J).norm.aemeasurable.pow_const 2
  have h2 : AEMeasurable (fun z ↦ normSum (wedge (dbarRho ρ z) (f · z)))
      (volume.restrict (dom ρ)) :=
    Finset.aemeasurable_fun_sum _ fun J _ ↦ (hw J).norm.aemeasurable.pow_const 2
  exact ((ht.pow_const (β - 1)).mul ((ht.mul h1).add h2)).aestronglyMeasurable

private theorem integrableOn_model (hρ : IsDefining ρ) {β : ℝ} (hf : MemL2 ρ β f) :
    IntegrableOn (fun z ↦ model ρ β z (f · z)) (dom ρ) := by
  obtain ⟨c, K, hc, -, h⟩ := exists_density_bounds hρ
  refine (hf.integrable.norm.const_mul c⁻¹).mono'
    (aestronglyMeasurable_model hρ β hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  rw [Real.norm_of_nonneg (model_nonneg hz _), inv_mul_eq_div, le_div_iff₀' hc]
  exact (h β z hz f).1

/-- The square of the norm of `L²_β` is the integral of the norm of its integrand. -/
private theorem re_ip_self (hρ : IsDefining ρ) (β : ℝ) (f : Form n) :
    (ip ρ β f f).re = ipConst n β * ∫ z in dom ρ, ‖density ρ β f f z‖ := by
  have h : ∫ z in dom ρ, density ρ β f f z =
      ((∫ z in dom ρ, ‖density ρ β f f z‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ ?_
    have h0 : 0 ≤ density ρ β f f z := by
      rw [density_eq_weight_mul]
      exact mul_nonneg (weight_pos hρ β hz).le
        (formInner_self_nonneg (posDef_omegaMatrix hρ hz).inv.posSemidef _)
    exact (RCLike.norm_of_nonneg' h0).symm
  rw [ip_eq, h, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Bounds on `{ρ < -t}` -/

private theorem rpow_mul_sq_norm_le_model {s : ℝ} (hs : 0 < s) (hα : 0 < α) {z : Fin n → ℂ}
    (hz : s ≤ -ρ z) (x : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    s ^ (α + 1) * ‖x J‖ ^ 2 ≤ model ρ (α + 1) z x := by
  have ht : 0 < -ρ z := hs.trans_le hz
  calc s ^ (α + 1) * ‖x J‖ ^ 2 ≤ (-ρ z) ^ (α + 1) * normSum x :=
        mul_le_mul (Real.rpow_le_rpow hs.le hz (by linarith)) (sq_norm_le_normSum x J)
          (by positivity) (Real.rpow_nonneg ht.le _)
    _ = (-ρ z) ^ α * (-ρ z * normSum x) := by rw [Real.rpow_add_one ht.ne', mul_assoc]
    _ ≤ model ρ (α + 1) z x := by
      rw [model, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (normSum_nonneg _))
        (Real.rpow_nonneg ht.le _)

private theorem rpow_mul_model_two_le {s T : ℝ} (hs : 0 < s) (hα : 0 < α) {z : Fin n → ℂ}
    (hz : s ≤ -ρ z) (hT : -ρ z ≤ T) (x : Finset (Fin n) → ℂ) :
    s ^ α * model ρ 2 z x ≤ T * model ρ (α + 1) z x := by
  have ht : 0 < -ρ z := hs.trans_le hz
  rw [model, model, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, add_sub_cancel_right]
  set X := -ρ z * normSum x + normSum (wedge (dbarRho ρ z) x)
  have hX : 0 ≤ X := add_nonneg (mul_nonneg ht.le (normSum_nonneg _)) (normSum_nonneg _)
  calc s ^ α * (-ρ z * X) ≤ (-ρ z) ^ α * (T * X) :=
        mul_le_mul (Real.rpow_le_rpow hs.le hz hα.le) (mul_le_mul_of_nonneg_right hT hX)
          (mul_nonneg ht.le hX) (Real.rpow_nonneg ht.le _)
    _ = T * ((-ρ z) ^ α * X) := by ring

private theorem model_two_mul_rpow {z : Fin n → ℂ} (hz : ρ z < 0) (x : Finset (Fin n) → ℂ) :
    model ρ 2 z x * (-ρ z) ^ (α - 1) = model ρ (α + 1) z x := by
  have h : 0 < -ρ z := neg_pos.2 hz
  rw [model, model, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, add_sub_cancel_right,
    Real.rpow_sub_one h.ne', mul_comm, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_left₀ _ h.ne']

private theorem isOpen_sublevel (hρ : IsDefining ρ) (t : ℝ) : IsOpen {z | ρ z < -t} :=
  isOpen_lt hρ.contDiff.continuous continuous_const

/-- A form of `L²_{α+1}` is in `L²` on `{ρ < -t}`. -/
private theorem memLp_sublevel (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ (α + 1) f)
    {t : ℝ} (ht : 0 < t) (J : Finset (Fin n)) :
    MemLp (f J) 2 (volume.restrict {z | ρ z < -t}) := by
  have hsub : {z | ρ z < -t} ⊆ dom ρ := fun z (hz : ρ z < -t) ↦ show ρ z < 0 by linarith
  have hm := (hf.aestronglyMeasurable J).mono_set hsub
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  refine (((integrableOn_model hρ hf).mono_set hsub).const_mul (t ^ (α + 1))⁻¹).mono'
    (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem (isOpen_sublevel hρ t).measurableSet] with z (hz : ρ z < -t)
  rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact rpow_mul_sq_norm_le_model ht hα (by linarith) (f · z) J

private theorem integrableOn_model_two (hρ : IsDefining ρ) (hα : 0 < α)
    (hf : MemL2 ρ (α + 1) f) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z ↦ model ρ 2 z (f · z)) {z | ρ z < -t} := by
  have hsub : {z | ρ z < -t} ⊆ dom ρ := fun z (hz : ρ z < -t) ↦ show ρ z < 0 by linarith
  obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
  refine (((integrableOn_model hρ hf).mono_set hsub).const_mul (T / t ^ α)).mono'
    ((aestronglyMeasurable_model hρ 2 hf.aestronglyMeasurable).mono_set hsub) ?_
  filter_upwards [ae_restrict_mem (isOpen_sublevel hρ t).measurableSet] with z (hz : ρ z < -t)
  have hz0 : ρ z < 0 := by linarith
  rw [Real.norm_of_nonneg (model_nonneg hz0 _), div_mul_eq_mul_div,
    le_div_iff₀' (by positivity)]
  exact rpow_mul_model_two_le ht hα (by linarith) (hT z (subset_closure hz0)) _

/-! ### The exhaustion of `{ρ < -t}` -/

/-- The form of degree `1` with the coefficients `w`. -/
def oneForm (w : Fin n → ℂ) (J : Finset (Fin n)) : ℂ :=
  ∑ j, if J = {j} then w j else 0

/-- The slice of a form of degree `1` for the empty index is its vector of coefficients. -/
theorem slice_oneForm_empty (w : Fin n → ℂ) (j : Fin n) :
    slice (oneForm w) ∅ j = w j := by
  simp [slice, sgn, oneForm, Finset.singleton_inj]

/-- The other slices of a form of degree `1` vanish. -/
theorem slice_oneForm_of_ne (w : Fin n → ℂ) {K : Finset (Fin n)} (hK : K ≠ ∅)
    (j : Fin n) : slice (oneForm w) K j = 0 := by
  by_cases hj : j ∈ K
  · simp [slice, hj]
  have h : oneForm w (insert j K) = 0 := by
    refine sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hK ?_
    have hc := congrArg Finset.card h
    rw [card_insert_of_notMem hj, Finset.card_singleton] at hc
    exact card_eq_zero.1 (by omega)
  simp [slice, hj, h]

/-- On a form of degree `1`, `levi` is the Levi form of the vector of its coefficients. -/
theorem levi_oneForm (φ : (Fin n → ℂ) → ℝ) (z w : Fin n → ℂ) :
    levi φ z (oneForm w) = (∑ j, ∑ k, betaMatrix φ z j k * w j * conj (w k)).re := by
  rw [levi, sum_eq_single (∅ : Finset (Fin n))]
  · simp only [slice_oneForm_empty]
  · intro K _ hK
    simp [slice_oneForm_of_ne w hK]
  · simp

/-- The complex Hessian of `-A log(-ρ - t)` is at least that of `|z|²`, for `A` large. -/
private theorem exists_le_levi_sublevel (hρ : IsDefining ρ) : ∃ A, 0 < A ∧ ∀ t, 0 < t →
    ∀ z, ρ z < -t → ∀ w : Fin n → ℂ, ∑ j, ‖w j‖ ^ 2 ≤
      (∑ j, ∑ k, betaMatrix (logWeight (fun z ↦ ρ z + t) A) z j k * w j * conj (w k)).re := by
  obtain ⟨c, hc, hle⟩ := exists_le_re_betaMatrix hρ
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  refine ⟨T / c, div_pos hT0 hc, fun t ht z hz w ↦ ?_⟩
  have hz0 : ρ z < 0 := by linarith
  have hzt : ρ z + t < 0 := by linarith
  have hzc : z ∈ closure (dom ρ) := subset_closure hz0
  have hcd : ContDiffAt ℝ 2 (fun z ↦ ρ z + t) z :=
    ((hρ.contDiff.of_le (by exact WithTop.coe_le_coe.2 le_top)).add contDiff_const).contDiffAt
  have e : levi (fun z ↦ ρ z + t) z (oneForm w) = levi ρ z (oneForm w) := by
    simp only [levi, betaMatrix_add_const]
  have h1 : c * ∑ j, ‖w j‖ ^ 2 ≤ levi ρ z (oneForm w) := by
    rw [levi_oneForm]; exact hle z hzc w
  rw [← levi_oneForm, levi_logWeight hcd hzt, e]
  have hi : T⁻¹ ≤ (-(ρ z + t))⁻¹ :=
    inv_anti₀ (by linarith) (by linarith [hT z hzc])
  calc ∑ j, ‖w j‖ ^ 2 = T / c * (T⁻¹ * (c * ∑ j, ‖w j‖ ^ 2)) := by field_simp
    _ ≤ T / c * ((-(ρ z + t))⁻¹ * levi ρ z (oneForm w)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hi h1
        (mul_nonneg hc.le (sum_nonneg fun _ _ ↦ by positivity)) (inv_nonneg.2 (by linarith)))
        (div_pos hT0 hc).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (normSum_nonneg _))) (div_pos hT0 hc).le

/-- `-A log(-ρ - t)` is an exhaustion of `{ρ < -t}`, for `A` large. -/
theorem exists_isPshExhaustion_sublevel (hρ : IsDefining ρ) : ∃ A, 0 < A ∧ ∀ t, 0 < t →
    IsPshExhaustion {z | ρ z < -t} (logWeight (fun z ↦ ρ z + t) A) := by
  obtain ⟨A, hA, h⟩ := exists_le_levi_sublevel hρ
  refine ⟨A, hA, fun t ht ↦ ⟨isOpen_sublevel hρ t, ?_, h t ht, fun s ↦ ?_⟩⟩
  · refine contDiffOn_logWeight (hρ.contDiff.add contDiff_const) A fun z (hz : ρ z < -t) ↦ ?_
    linarith
  have key (z : Fin n → ℂ) (hz : ρ z + t < 0) :
      logWeight (fun z ↦ ρ z + t) A z ≤ s ↔ Real.exp (-s / A) ≤ -(ρ z + t) := by
    rw [← Real.le_log_iff_exp_le (neg_pos.2 hz), div_le_iff₀ hA, logWeight, neg_le,
      mul_comm]
  have e : {z ∈ {z | ρ z < -t} | logWeight (fun z ↦ ρ z + t) A z ≤ s} =
      {z | ρ z ≤ -t - Real.exp (-s / A)} := by
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have := (key z (by linarith)).1 h2
      linarith
    · intro h1
      have h2 := Real.exp_pos (-s / A)
      exact ⟨by linarith, (key z (by linarith)).2 (by linarith)⟩
  rw [e]
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hρ.contDiff.continuous continuous_const) (hρ.isBounded.subset fun z hz ↦ ?_)
  have h2 := Real.exp_pos (-s / A)
  change ρ z ≤ -t - Real.exp (-s / A) at hz
  change ρ z < 0
  linarith

/-- The estimate of Donnelly and Fefferman on `{ρ < -t}`, for a given pointwise bound `C₀` of
the data. -/
private theorem exists_isWeakDbar_sublevel_of_pairing (hρ : IsDefining ρ) (hα : 0 < α)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hpair : ∀ z ∈ dom ρ, ∀ f v : Finset (Fin n) → ℂ, f ∅ = 0 →
      ‖∑ J, f J * conj (v J)‖ ^ 2 ≤ C₀ * model ρ 2 z f * levi (logWeight ρ 1) z v)
    (hfq : IsDegree (q + 1) f) (hf : IsClosedL2 ρ (α + 1) f) {t : ℝ} (ht : 0 < t) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict {z | ρ z < -t})) ∧
      IsWeakDbar {z | ρ z < -t} u f ∧
      ∫ z in {z | ρ z < -t}, normSum (u · z) * Real.exp (logWeight ρ 1 z - logWeight ρ α z) ≤
        ((1 - √(α + 1)⁻¹) ^ 2)⁻¹ * ∫ z in {z | ρ z < -t},
          C₀ * model ρ 2 z (f · z) * Real.exp (logWeight ρ 1 z - logWeight ρ α z) := by
  obtain ⟨A, -, hex⟩ := exists_isPshExhaustion_sublevel hρ
  obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
  obtain ⟨K, -, hK⟩ := exists_norm_dbarRho_le hρ
  obtain ⟨B₁, hB₁⟩ := exists_abs_logWeight_le (ρ := ρ) α (T := T) ht
  obtain ⟨B₂, hB₂⟩ := exists_abs_logWeight_le (ρ := ρ) 1 (T := T) ht
  have hsub : {z | ρ z < -t} ⊆ dom ρ := fun z (hz : ρ z < -t) ↦ show ρ z < 0 by linarith
  have hb (z) (hz : z ∈ {z | ρ z < -t}) : t ≤ -ρ z ∧ -ρ z ≤ T :=
    ⟨by have : ρ z < -t := hz; linarith, hT z (subset_closure (hsub hz))⟩
  set B : ℝ := max (max B₁ B₂) (t⁻¹ * K)
  have hα1 : (1 : ℝ) < α + 1 := by linarith
  refine exists_isWeakDbar_of_levi_add (U := {z | ρ z < -t}) (B := B) (κ := (α + 1)⁻¹)
    (H := fun z ↦ C₀ * model ρ 2 z (f · z)) (hex t ht)
    ((contDiffOn_logWeight hρ.contDiff α hsub).of_le (by exact WithTop.coe_le_coe.2 le_top))
    (contDiffOn_logWeight hρ.contDiff 1 hsub)
    (fun z hz ↦ ((hB₁ z (hb z hz).1 (hb z hz).2).trans (le_max_left _ _)).trans
      (le_max_left _ _))
    (fun z hz ↦ ((hB₂ z (hb z hz).1 (hb z hz).2).trans (le_max_right _ _)).trans
      (le_max_left _ _))
    (fun z hz j ↦ le_max_of_le_right ?_) (inv_pos.2 (by linarith)) (inv_lt_one_of_one_lt₀ hα1)
    (fun z hz v ↦ ?_) hfq (memLp_sublevel hρ hα hf.1 ht) (hf.2.mono hsub)
    (fun z hz ↦ mul_nonneg hC₀.le (model_nonneg (hsub hz) _))
    ((integrableOn_model_two hρ hα hf.1 ht).const_mul C₀) (fun z hz v ↦ ?_)
  · have hz0 : 0 < -ρ z := neg_pos.2 (hsub hz)
    rw [dbarRho_logWeight_one ((hρ.contDiff.differentiable (by simp)) z) (hsub hz), Pi.smul_apply,
      norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hz0.le)]
    exact mul_le_mul (inv_anti₀ ht (hb z hz).1) (hK z (subset_closure (hsub hz)) j)
      (norm_nonneg _) (inv_nonneg.2 ht.le)
  · rw [logWeight_add]
    exact normSum_contract_logWeight_le hρ (hsub hz) (by linarith) v
  · have hcd : ContDiffAt ℝ 2 ρ z :=
      (hρ.contDiff.of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffAt
    have h0 : 0 ≤ levi (logWeight ρ 1) z v := by
      have := (normSum_nonneg _).trans (normSum_contract_logWeight_le hρ (hsub hz) one_pos v)
      simpa using this
    have h1 : levi (logWeight ρ 1) z v ≤ levi (logWeight ρ α + logWeight ρ 1) z v := by
      rw [logWeight_add]
      rw [levi_logWeight hcd (hsub hz)] at h0 ⊢
      rw [levi_logWeight hcd (hsub hz)]
      rw [one_mul] at h0 ⊢
      exact le_mul_of_one_le_left h0 hα1.le
    exact (hpair z (hsub hz) _ v (congrFun (hfq ∅ (by simp)) z)).trans
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀.le (model_nonneg (hsub hz) _)))

/-- The estimate on `{ρ < -t}`, with a constant independent of `t`. -/
theorem exists_isWeakDbar_sublevel (hρ : IsDefining ρ) (hα : 0 < α) : ∃ C, 0 < C ∧
    ∀ q (f : Form n), IsDegree (q + 1) f → IsClosedL2 ρ (α + 1) f → ∀ t, 0 < t →
      ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict {z | ρ z < -t})) ∧
        IsWeakDbar {z | ρ z < -t} u f ∧
        ∫ z in {z | ρ z < -t}, normSum (u · z) * (-ρ z) ^ (α - 1) ≤
          C * ∫ z in dom ρ, model ρ (α + 1) z (f · z) := by
  obtain ⟨C₀, hC₀, hpair⟩ := exists_sq_norm_pairing_le hρ
  have hκ : √(α + 1)⁻¹ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  set D : ℝ := ((1 - √(α + 1)⁻¹) ^ 2)⁻¹
  have hD : 0 < D := inv_pos.2 (pow_pos (sub_pos.2 hκ) 2)
  refine ⟨D * C₀, mul_pos hD hC₀, fun q f hfq hf t ht ↦ ?_⟩
  obtain ⟨u, huq, huL, hud, hle⟩ :=
    exists_isWeakDbar_sublevel_of_pairing hρ hα hC₀ hpair hfq hf ht
  have hsub : {z | ρ z < -t} ⊆ dom ρ := fun z (hz : ρ z < -t) ↦ show ρ z < 0 by linarith
  have hm := (isOpen_sublevel hρ t).measurableSet
  have e1 : ∫ z in {z | ρ z < -t}, normSum (u · z) * (-ρ z) ^ (α - 1) =
      ∫ z in {z | ρ z < -t}, normSum (u · z) * Real.exp (logWeight ρ 1 z - logWeight ρ α z) :=
    setIntegral_congr_fun hm fun z hz ↦ by simp only [exp_logWeight_sub (hsub hz)]
  have e2 : ∫ z in {z | ρ z < -t},
        C₀ * model ρ 2 z (f · z) * Real.exp (logWeight ρ 1 z - logWeight ρ α z) =
      C₀ * ∫ z in {z | ρ z < -t}, model ρ (α + 1) z (f · z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hm fun z hz ↦ ?_
    simp only [exp_logWeight_sub (hsub hz), mul_assoc, model_two_mul_rpow (hsub hz)]
  have h3 : ∫ z in {z | ρ z < -t}, model ρ (α + 1) z (f · z) ≤
      ∫ z in dom ρ, model ρ (α + 1) z (f · z) := by
    refine setIntegral_mono_set (integrableOn_model hρ hf.1) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    exact model_nonneg hz _
  refine ⟨u, huq, huL, hud, ?_⟩
  rw [e1, mul_assoc]
  rw [e2] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₀.le) hD.le)

/-! ### The limit `t → 0` -/

/-- The solutions on `{ρ < -1/(k+1)}` give a solution on `D`. -/
private theorem exists_isWeakDbar_weighted (hρ : IsDefining ρ) (hα : 0 < α) : ∃ C, 0 < C ∧
    ∀ q (f : Form n), IsDegree (q + 1) f → IsClosedL2 ρ (α + 1) f →
      ∃ u, IsDegree q u ∧ (∀ J, AEStronglyMeasurable (u J) (volume.restrict (dom ρ))) ∧
        IsWeakDbar (dom ρ) u f ∧
        IntegrableOn (fun z ↦ normSum (u · z) * (-ρ z) ^ (α - 1)) (dom ρ) ∧
        ∫ z in dom ρ, normSum (u · z) * (-ρ z) ^ (α - 1) ≤
          C * ∫ z in dom ρ, model ρ (α + 1) z (f · z) := by
  obtain ⟨C, hC, hsol⟩ := exists_isWeakDbar_sublevel hρ hα
  refine ⟨C, hC, fun q f hfq hf ↦ ?_⟩
  set s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hs (k) : 0 < s k := by positivity
  choose u huq huL hud hle using fun k ↦ hsol q f hfq hf (s k) (hs k)
  have hsub (k) : {z | ρ z < -s k} ⊆ dom ρ := fun z (hz : ρ z < -s k) ↦
    show ρ z < 0 by linarith [hs k]
  have hVm : Monotone fun k ↦ {z | ρ z < -s k} := fun a b hab z (hz : ρ z < -s a) ↦ by
    have : s b ≤ s a := Nat.one_div_le_one_div hab
    change ρ z < -s b
    linarith
  have hVU : ⋃ k, {z | ρ z < -s k} = dom ρ := by
    refine subset_antisymm (iUnion_subset hsub) fun z (hz : ρ z < 0) ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hz)
    exact mem_iUnion.2 ⟨k, show ρ z < -s k by simp only [s]; linarith⟩
  have hφ : ContinuousOn (logWeight ρ (α - 1)) (dom ρ) :=
    (contDiffOn_logWeight hρ.contDiff (α - 1) fun _ hz ↦ hz).continuousOn
  have heq (k) : EqOn (fun z ↦ normSum (u k · z) * Real.exp (-logWeight ρ (α - 1) z))
      (fun z ↦ normSum (u k · z) * (-ρ z) ^ (α - 1)) {z | ρ z < -s k} := fun z hz ↦ by
    simp only [exp_neg_logWeight (hsub k hz)]
  have hui (k) : IntegrableOn
      (fun z ↦ normSum (u k · z) * Real.exp (-logWeight ρ (α - 1) z)) {z | ρ z < -s k} := by
    obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
    obtain ⟨B, hB⟩ := exists_abs_logWeight_le (ρ := ρ) (α - 1) (T := T) (hs k)
    have hn : IntegrableOn (fun z ↦ normSum (u k · z)) {z | ρ z < -s k} :=
      integrable_finsetSum _ fun J _ ↦
        (memLp_two_iff_integrable_sq_norm (huL k J).aestronglyMeasurable).1 (huL k J)
    refine Integrable.mul_bdd (c := Real.exp B) hn
      (Real.continuous_exp.comp_aestronglyMeasurable
        (((hφ.mono (hsub k)).aestronglyMeasurable (isOpen_sublevel hρ _).measurableSet).neg)) ?_
    filter_upwards [ae_restrict_mem (isOpen_sublevel hρ (s k)).measurableSet]
      with z (hz : ρ z < -s k)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    exact (neg_le_abs _).trans (hB z (by linarith) (hT z (subset_closure (hsub k hz))))
  obtain ⟨w, hwq, hwm, hwd, hwi, hwle⟩ := exists_isWeakDbar_of_forall_nat (U := dom ρ)
    (V := fun k ↦ {z | ρ z < -s k}) (φ := logWeight ρ (α - 1)) (f := f) (u := u) (q := q)
    (B := C * ∫ z in dom ρ, model ρ (α + 1) z (f · z))
    (fun k ↦ isOpen_sublevel hρ _) hVm hVU hφ
    (fun J ↦ hf.1.locallyIntegrableOn hρ J) (fun k J ↦ (huL k J).aestronglyMeasurable) hui
    (fun k ↦ by
      rw [setIntegral_congr_fun (isOpen_sublevel hρ _).measurableSet (heq k)]
      exact hle k) huq hud
  have e : EqOn (fun z ↦ normSum (w · z) * Real.exp (-logWeight ρ (α - 1) z))
      (fun z ↦ normSum (w · z) * (-ρ z) ^ (α - 1)) (dom ρ) := fun z hz ↦ by
    simp only [exp_neg_logWeight (show ρ z < 0 from hz)]
  refine ⟨w, hwq, hwm, hwd, hwi.congr_fun e (measurableSet_dom hρ), ?_⟩
  rwa [setIntegral_congr_fun (measurableSet_dom hρ) e] at hwle

/-- `|u|²_α` is bounded by the integrand of the estimate. -/
private theorem exists_norm_density_self_le_normSum (hρ : IsDefining ρ) : ∃ M, 0 < M ∧
    ∀ α, ∀ z ∈ dom ρ, ∀ u : Form n,
      ‖density ρ α u u z‖ ≤ M * (normSum (u · z) * (-ρ z) ^ (α - 1)) := by
  obtain ⟨c, K, -, hK, h⟩ := exists_density_bounds hρ
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  obtain ⟨L, hL0, hL⟩ := exists_norm_dbarRho_le hρ
  set W : ℝ := (∑ _J : Finset (Fin n), (n : ℝ) ^ 2) * L ^ 2
  have hW : 0 ≤ W := mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  refine ⟨K * (T + W), mul_pos hK (by linarith), fun α z hz u ↦ (h α z hz u).2.trans ?_⟩
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have h1 : -ρ z * normSum (u · z) + normSum (wedge (dbarRho ρ z) (u · z)) ≤
      (T + W) * normSum (u · z) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hT z (subset_closure hz)) (normSum_nonneg _))
      (normSum_wedge_le hL0 (hL z (subset_closure hz)) _)
  calc K * model ρ α z (u · z)
      ≤ K * ((-ρ z) ^ (α - 1) * ((T + W) * normSum (u · z))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hz0.le _)) hK.le
    _ = K * (T + W) * (normSum (u · z) * (-ρ z) ^ (α - 1)) := by ring

/-- **Theorem 2.2**, for `‖f‖_{α+1} < ∞`: for `α > 0`, every closed form `f ∈ L²_{α+1}` of degree
`q + 1` is `∂̄u`, with `‖u‖²_α ≤ C ‖f‖²_{α+1}`, estimate (2.3); `C` depends only on `ρ` and `α`. The
solvability for `f` only in `L²_loc`, also stated in the paper, is not claimed. -/
theorem theorem22 (hρ : IsDefining ρ) (hα : 0 < α) : ∃ C, ∀ q (f : Form n), IsDegree (q + 1) f →
    IsClosedL2 ρ (α + 1) f → ∃ u, IsDegree q u ∧ MemL2 ρ α u ∧ IsWeakDbar (dom ρ) u f ∧
      (ip ρ α u u).re ≤ C * (ip ρ (α + 1) f f).re := by
  obtain ⟨C, hC, hsol⟩ := exists_isWeakDbar_weighted hρ hα
  obtain ⟨M, hM, hMu⟩ := exists_norm_density_self_le_normSum hρ
  obtain ⟨c, K, hc, -, h⟩ := exists_density_bounds hρ
  have hα1 : 0 < α + 1 := by linarith
  refine ⟨ipConst n α * (M * (C * c⁻¹)) / ipConst n (α + 1), fun q f hfq hf ↦ ?_⟩
  obtain ⟨u, huq, hum, hud, hui, hle⟩ := hsol q f hfq hf
  have hbd : ∀ᵐ z ∂volume.restrict (dom ρ),
      ‖density ρ α u u z‖ ≤ M * (normSum (u · z) * (-ρ z) ^ (α - 1)) := by
    filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz using hMu α z hz u
  have hL : MemL2 ρ α u :=
    ⟨hum, (hui.const_mul M).mono' (aestronglyMeasurable_density hρ α hum hum) hbd⟩
  refine ⟨u, huq, hL, hud, ?_⟩
  have h1 : ∫ z in dom ρ, ‖density ρ α u u z‖ ≤
      M * ∫ z in dom ρ, normSum (u · z) * (-ρ z) ^ (α - 1) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hL.integrable.norm (hui.const_mul M) hbd
  have h2 : ∫ z in dom ρ, model ρ (α + 1) z (f · z) ≤
      c⁻¹ * ∫ z in dom ρ, ‖density ρ (α + 1) f f z‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_model hρ hf.1)
      (hf.1.integrable.norm.const_mul _) (measurableSet_dom hρ) fun z hz ↦ ?_
    rw [inv_mul_eq_div, le_div_iff₀' hc]
    exact (h (α + 1) z hz f).1
  have h3 : ∫ z in dom ρ, ‖density ρ α u u z‖ ≤
      M * (C * c⁻¹) * ∫ z in dom ρ, ‖density ρ (α + 1) f f z‖ := by
    refine h1.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left h2 hC.le)) hM.le
  rw [re_ip_self hρ, re_ip_self hρ, div_mul_eq_mul_div, le_div_iff₀ (ipConst_pos n hα1)]
  calc ipConst n α * (∫ z in dom ρ, ‖density ρ α u u z‖) * ipConst n (α + 1)
      ≤ ipConst n α * (M * (C * c⁻¹) * ∫ z in dom ρ, ‖density ρ (α + 1) f f z‖) *
          ipConst n (α + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (ipConst_pos n hα).le)
          (ipConst_pos n hα1).le
    _ = _ := by ring

/-- `L²_α ⊆ L²_{α+1}`. -/
private theorem memL2_add_one (hρ : IsDefining ρ) (hf : MemL2 ρ α f) : MemL2 ρ (α + 1) f := by
  obtain ⟨T, -, hT⟩ := exists_neg_rho_le hρ
  refine ⟨hf.aestronglyMeasurable, (hf.integrable.norm.const_mul T).mono'
    (aestronglyMeasurable_density hρ _ hf.aestronglyMeasurable hf.aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have e : density ρ (α + 1) f f z = ((-ρ z : ℝ) : ℂ) * density ρ α f f z := by
    rw [density, density, Real.rpow_add_one hz0.ne', Complex.ofReal_mul]; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz0.le]
  exact mul_le_mul_of_nonneg_right (hT z (subset_closure hz)) (norm_nonneg _)

/-- `∂̄` is solvable in `L²_α`, for every `α > 0`: the weak form of Theorem 2.2. -/
theorem solvable (hρ : IsDefining ρ) (hα : 0 < α) : Solvable ρ α := by
  intro q f hfq hf
  obtain ⟨C, h⟩ := theorem22 hρ hα
  obtain ⟨u, huq, huL, hud, -⟩ := h q f hfq ⟨memL2_add_one hρ hf.1, hf.2⟩
  exact ⟨u, huq, huL, hud⟩

end CH
