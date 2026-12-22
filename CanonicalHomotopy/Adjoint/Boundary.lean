/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Formal

/-!
# Forms that are smooth up to the boundary

The integrals `∫ (-ρ)^{α-1}` and the volume of the strips `{ε < -ρ < 2ε}`, forms in `𝓔_*` are in
`L²_α`, and Propositions 3.3 and 3.6 (module M02, part 3; see `blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}

/-! ### Integrals near the boundary -/

theorem isCompact_closure_dom (hρ : IsDefining ρ) : IsCompact (closure (dom ρ)) :=
  hρ.isBounded.isCompact_closure

theorem volume_dom_lt_top (hρ : IsDefining ρ) : volume (dom ρ) < ⊤ :=
  (measure_mono subset_closure).trans_lt (isCompact_closure_dom hρ).measure_lt_top

/-- `-ρ` is bounded on `D`. -/
theorem exists_neg_rho_le (hρ : IsDefining ρ) : ∃ T, 0 < T ∧ ∀ z ∈ closure (dom ρ), -ρ z ≤ T := by
  obtain ⟨T, hT⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn
    hρ.contDiff.continuous.continuousOn
  exact ⟨max T 1, by positivity, fun z hz ↦
    ((neg_le_abs _).trans (hT z hz)).trans (le_max_left _ _)⟩

/-- A function of `-ρ` that vanishes near `∂D` is a test function. -/
theorem isTest_comp_rho (hρ : IsDefining ρ) {h : ℝ → ℝ} {m : WithTop ℕ∞} (hh : ContDiff ℝ m h)
    {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ≤ δ, h t = 0) (hm : m ≤ ∞) :
    ContDiff ℝ m (fun z ↦ ((h (-ρ z) : ℝ) : ℂ)) ∧ HasCompactSupport (fun z ↦ ((h (-ρ z) : ℝ) : ℂ)) ∧
      tsupport (fun z ↦ ((h (-ρ z) : ℝ) : ℂ)) ⊆ dom ρ := by
  have hc : IsClosed {z | δ ≤ -ρ z} := isClosed_le continuous_const hρ.contDiff.continuous.neg
  have hs : {z | δ ≤ -ρ z} ⊆ dom ρ := fun z hz ↦ by
    have : δ ≤ -ρ z := hz
    exact neg_pos.1 (hδ.trans_le this)
  have ht : tsupport (fun z ↦ ((h (-ρ z) : ℝ) : ℂ)) ⊆ {z | δ ≤ -ρ z} := by
    refine closure_minimal (fun z hz ↦ ?_) hc
    by_contra hz'
    exact hz (by simp [h0 _ (not_le.1 hz').le])
  refine ⟨Complex.ofRealCLM.contDiff.comp (hh.comp (hρ.contDiff.of_le hm).neg), ?_, ht.trans hs⟩
  exact (isCompact_closure_dom hρ).of_isClosed_subset (isClosed_tsupport _)
    (ht.trans (hs.trans subset_closure))

/-- The divergence theorem for the field `h(-ρ) ∂ρ/∂z_j ∂/∂z̄_j`. -/
theorem integral_deriv_mul_norm_dbarRho (hρ : IsDefining ρ) {h g : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (g t) t) (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ≤ δ, h t = 0) (h1 : ∀ t ≤ δ, g t = 0) (j : Fin n) :
    ∫ z in dom ρ, ((g (-ρ z) : ℝ) : ℂ) * (dbarRho ρ z j * conj (dbarRho ρ z j)) =
      ∫ z in dom ρ, ((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j) := by
  have hhc : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hh t).differentiableAt, by rwa [show deriv h = g from
      funext fun t ↦ (hh t).deriv]⟩
  obtain ⟨a1, a2, a3⟩ := isTest_comp_rho hρ hhc hδ h0 (by simp)
  obtain ⟨b1, b2, b3⟩ := isTest_comp_rho hρ (contDiff_zero.2 hg) hδ h1 (by simp)
  have ha := contDiff_dbarRho hρ.contDiff j
  have hac : ContDiff ℝ ∞ fun z ↦ conj (dbarRho ρ z j) := Complex.conjCLE.contDiff.comp ha
  have hb : Continuous fun z ↦ conj (betaMatrix ρ z j j) :=
    Complex.continuous_conj.comp (contDiff_betaMatrix hρ.contDiff j j).continuous
  have hβ (z : Fin n → ℂ) : dzbar j (fun w ↦ conj (dbarRho ρ w j)) z =
      conj (betaMatrix ρ z j j) := dzbar_conj
  have key := integral_dzbar_eq_zero (a1.mul (hac.of_le (by simp))) a2.mul_right j
  have e (z : Fin n → ℂ) : dzbar j (fun w ↦ ((h (-ρ w) : ℝ) : ℂ) * conj (dbarRho ρ w j)) z =
      ((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j) -
        ((g (-ρ z) : ℝ) : ℂ) * (dbarRho ρ z j * conj (dbarRho ρ z j)) := by
    rw [dzbar_mul (a1.differentiable one_ne_zero z) (hac.differentiable (by simp) z), hβ,
      dzbar_ofReal_comp (φ := fun r ↦ h (-r)) (φ' := -g (-ρ z)) (by
        simpa [Function.comp_def] using (hh (-ρ z)).comp (ρ z) (hasDerivAt_neg (ρ z)))
        (hρ.contDiff.differentiable (by simp) z)]
    simp only [dbarRho]; push_cast; ring
  have key' : ∫ z, (((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j) -
        ((g (-ρ z) : ℝ) : ℂ) * (dbarRho ρ z j * conj (dbarRho ρ z j))) = 0 := by
    rw [← key]; exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (e z).symm)
  have i1 : Integrable fun z ↦ ((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j) :=
    (a1.continuous.mul hb).integrable_of_hasCompactSupport a2.mul_right
  have i2 : Integrable fun z ↦
      ((g (-ρ z) : ℝ) : ℂ) * (dbarRho ρ z j * conj (dbarRho ρ z j)) :=
    (b1.continuous.mul (ha.continuous.mul hac.continuous)).integrable_of_hasCompactSupport
      b2.mul_right
  rw [integral_sub i1 i2, sub_eq_zero] at key'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_, key']
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (a3 h), zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (b3 h), zero_mul]

/-- `|∂̄ρ|² - ρ` is bounded below on `D`, because `∂̄ρ ≠ 0` on `∂D`. -/
theorem exists_le_normSq_dbarRho (hρ : IsDefining ρ) :
    ∃ c, 0 < c ∧ ∀ z ∈ closure (dom ρ), c ≤ ∑ j, ‖dbarRho ρ z j‖ ^ 2 + -ρ z := by
  have hc : ContinuousOn (fun z ↦ ∑ j, ‖dbarRho ρ z j‖ ^ 2 + -ρ z) (closure (dom ρ)) := by
    refine Continuous.continuousOn (Continuous.add (continuous_finsetSum _ fun j _ ↦ ?_)
      hρ.contDiff.continuous.neg)
    exact (contDiff_dbarRho hρ.contDiff j).continuous.norm.pow 2
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closure_dom hρ).exists_isMinOn
    (show (dom ρ).Nonempty from hρ.nonempty).closure hc
  refine ⟨_, ?_, fun z hz ↦ hmin hz⟩
  have h1 : 0 ≤ ∑ j, ‖dbarRho ρ z₀ j‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  rcases (rho_nonpos hρ hz₀).lt_or_eq with h | h
  · simp only; linarith
  · have hf : z₀ ∈ frontier (dom ρ) :=
      ⟨hz₀, fun hi ↦ (show ρ z₀ < 0 from interior_subset hi).ne h⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (dbarRho_ne_zero hρ hf)
    have h2 : 0 < ∑ j, ‖dbarRho ρ z₀ j‖ ^ 2 :=
      sum_pos' (fun _ _ ↦ by positivity) ⟨j, Finset.mem_univ _, by
        have : 0 < ‖dbarRho ρ z₀ j‖ := norm_pos_iff.2 hj
        positivity⟩
    simp only [h]; linarith

/-- The diagonal of `β` is bounded on `D`. -/
private theorem exists_norm_betaMatrix_diag_le (hρ : IsDefining ρ) :
    ∃ b, 0 ≤ b ∧ ∀ z ∈ dom ρ, ∀ j, ‖betaMatrix ρ z j j‖ ≤ b := by
  have hβc : ContinuousOn (fun z ↦ ∑ j, ‖betaMatrix ρ z j j‖) (closure (dom ρ)) :=
    Continuous.continuousOn (continuous_finsetSum _ fun j _ ↦
      (contDiff_betaMatrix hρ.contDiff j j).continuous.norm)
  obtain ⟨b, hb⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hβc
  refine ⟨max b 0, le_max_right _ _, fun z hz j ↦ le_max_of_le_left
    (le_trans ?_ (hb z (subset_closure hz)))⟩
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact single_le_sum (f := fun j ↦ ‖betaMatrix ρ z j j‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ j)

/-- Integration by parts bounds `∫ g(-ρ) |∂̄_jρ|²` by a bound for the primitive of `g`. -/
private theorem setIntegral_mul_normSq_dbarRho_le (hρ : IsDefining ρ) {g : ℝ → ℝ}
    (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) (hgδ : ∀ t ≤ δ, g t = 0) {M b : ℝ} (hMn : 0 ≤ M)
    (hM : ∀ z ∈ dom ρ, ‖∫ s in 0..-ρ z, g s‖ ≤ M) (j : Fin n)
    (hb : ∀ z ∈ dom ρ, ‖betaMatrix ρ z j j‖ ≤ b) :
    ∫ z in dom ρ, g (-ρ z) * ‖dbarRho ρ z j‖ ^ 2 ≤ M * b * volume.real (dom ρ) := by
  set h : ℝ → ℝ := fun t ↦ ∫ s in 0..t, g s
  have hh (t) : HasDerivAt h (g t) t := hg.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have h0 : ∀ t ≤ δ, h t = 0 := by
    intro t ht
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun s hs ↦ hgδ s ?_)
    exact hs.2.trans (max_le hδ.le ht)
  have e : ((∫ z in dom ρ, g (-ρ z) * ‖dbarRho ρ z j‖ ^ 2 : ℝ) : ℂ) =
      ∫ z in dom ρ, ((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j) := by
    rw [← integral_deriv_mul_norm_dbarRho hρ hh hg hδ h0 hgδ j, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine norm_setIntegral_le_of_norm_le_const (volume_dom_lt_top hρ) fun z hz ↦ ?_
  rw [norm_mul, Complex.norm_real, RCLike.norm_conj]
  exact mul_le_mul (hM z hz) (hb z hz) (norm_nonneg _) hMn

/-- The integral over `D` of a function of `-ρ` is controlled by an integral in one variable. -/
theorem exists_integral_comp_rho_le (hρ : IsDefining ρ) {T : ℝ}
    (hT : ∀ z ∈ closure (dom ρ), -ρ z ≤ T) :
    ∃ K, 0 ≤ K ∧ ∀ (g : ℝ → ℝ) (M : ℝ), Continuous g → (∀ t, 0 ≤ g t) →
      (∃ δ, 0 < δ ∧ ∀ t ≤ δ, g t = 0) → (∀ t, 0 ≤ t → t ≤ T → t * g t ≤ M) →
        ∫ t in 0..T, g t ≤ M → ∫ z in dom ρ, g (-ρ z) ≤ K * M := by
  obtain ⟨c, hc, hcle⟩ := exists_le_normSq_dbarRho hρ
  obtain ⟨b, hb0, hb'⟩ := exists_norm_betaMatrix_diag_le hρ
  set V := volume.real (dom ρ)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨(n * (b * V) + V) / c, div_nonneg (add_nonneg (mul_nonneg n.cast_nonneg
    (mul_nonneg hb0 hV)) hV) hc.le, fun g M hg hg0 ⟨δ, hδ, hgδ⟩ hM hM' ↦ ?_⟩
  have hD := isOpen_dom hρ
  have hTpos : 0 ≤ T := by
    obtain ⟨z, hz⟩ := hρ.nonempty
    exact (neg_pos.2 hz).le.trans (hT z (subset_closure hz))
  have hMn : 0 ≤ M := by simpa using hM 0 le_rfl hTpos
  have hhM : ∀ z ∈ dom ρ, ‖∫ s in 0..-ρ z, g s‖ ≤ M := by
    intro z hz
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hz0.le fun s _ ↦ hg0 s)]
    refine le_trans ?_ hM'
    exact intervalIntegral.integral_mono_interval le_rfl hz0.le (hT z (subset_closure hz))
      (Filter.Eventually.of_forall fun s ↦ hg0 s) (hg.intervalIntegrable _ _)
  obtain ⟨b1, b2, -⟩ := isTest_comp_rho hρ (contDiff_zero.2 hg) hδ hgδ (by simp)
  have hgi (w : (Fin n → ℂ) → ℝ) (hw : Continuous w) : Integrable fun z ↦ g (-ρ z) * w z := by
    have h1 : Integrable fun z ↦ (((g (-ρ z) : ℝ) : ℂ) * ((w z : ℝ) : ℂ)) :=
      (b1.continuous.mul (Complex.continuous_ofReal.comp hw)).integrable_of_hasCompactSupport
        b2.mul_right
    simpa using h1.re
  have hgρ : Integrable fun z ↦ g (-ρ z) * -ρ z := hgi (fun z ↦ -ρ z) hρ.contDiff.continuous.neg
  have hac (j : Fin n) : Continuous fun z ↦ ‖dbarRho ρ z j‖ ^ 2 :=
    (contDiff_dbarRho hρ.contDiff j).continuous.norm.pow 2
  have h1 (j : Fin n) : ∫ z in dom ρ, g (-ρ z) * ‖dbarRho ρ z j‖ ^ 2 ≤ M * b * V :=
    setIntegral_mul_normSq_dbarRho_le hρ hg hδ hgδ hMn hhM j fun z hz ↦ hb' z hz j
  have h2 : ∫ z in dom ρ, g (-ρ z) * -ρ z ≤ M * V := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (volume_dom_lt_top hρ) fun z hz ↦ ?_
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 _) hz0.le), mul_comm]
    exact hM _ hz0.le (hT z (subset_closure hz))
  have h3 : ∫ z in dom ρ, g (-ρ z) * c ≤
      (∑ j, ∫ z in dom ρ, g (-ρ z) * ‖dbarRho ρ z j‖ ^ 2) +
        ∫ z in dom ρ, g (-ρ z) * -ρ z := by
    rw [← integral_finsetSum _ fun j _ ↦ (hgi _ (hac j)).integrableOn,
      ← integral_add (integrable_finsetSum _ fun j _ ↦ (hgi _ (hac j)).integrableOn)
        hgρ.integrableOn]
    refine setIntegral_mono_on (hgi _ continuous_const).integrableOn
      ((integrable_finsetSum _ fun j _ ↦ (hgi _ (hac j)).integrableOn).add
        hgρ.integrableOn) hD.measurableSet fun z hz ↦ ?_
    rw [← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hcle z (subset_closure hz)) (hg0 _)
  rw [integral_mul_const] at h3
  have h4 := h3.trans (add_le_add (sum_le_sum fun j _ ↦ h1 j) h2)
  rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- A continuous cutoff of the power `t^{α-1}`. -/
noncomputable def powCut (α : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ (α - 1) * min 1 (max 0 ((k + 1) * t - 1))

theorem powCut_eq_zero (α : ℝ) (k : ℕ) {t : ℝ} (ht : t ≤ 1 / (k + 1)) : powCut α k t = 0 := by
  have h : (k + 1) * t - 1 ≤ 0 := by
    rw [le_div_iff₀ (by positivity)] at ht; linarith
  rw [powCut, max_eq_left h]; simp

theorem continuous_powCut (α : ℝ) (k : ℕ) : Continuous (powCut α k) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
  rcases lt_or_ge t (1 / (k + 1)) with ht | ht
  · have : powCut α k =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using powCut_eq_zero α k (le_of_lt hs)
    exact continuousAt_const.congr this.symm
  · exact (Real.continuousAt_rpow_const _ _ (Or.inl (hk.trans_le ht).ne')).mul
      (by fun_prop)

theorem powCut_nonneg (α : ℝ) (k : ℕ) (t : ℝ) : 0 ≤ powCut α k t := by
  rcases le_or_gt t (1 / (k + 1)) with ht | ht
  · exact (powCut_eq_zero α k ht).ge
  · have : 0 < t := lt_trans (by positivity) ht
    exact mul_nonneg (Real.rpow_nonneg this.le _) (le_min zero_le_one (le_max_left _ _))

theorem powCut_le (α : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : powCut α k t ≤ t ^ (α - 1) :=
  mul_le_of_le_one_right (Real.rpow_nonneg ht _) (min_le_left _ _)

theorem exists_integral_powCut_le (hρ : IsDefining ρ) (hα : 0 < α) :
    ∃ C, ∀ k : ℕ, ∫ z in dom ρ, powCut α k (-ρ z) ≤ C := by
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  obtain ⟨K, -, hK⟩ := exists_integral_comp_rho_le hρ hT
  refine ⟨K * max (T ^ α) (T ^ α / α), fun k ↦ hK _ _ (continuous_powCut α k) (powCut_nonneg α k)
    ⟨1 / (k + 1), by positivity, fun t ↦ powCut_eq_zero α k⟩ (fun t ht htT ↦ ?_) ?_⟩
  · refine le_max_of_le_left ?_
    rcases ht.eq_or_lt with rfl | ht0
    · rw [zero_mul]; positivity
    · calc t * powCut α k t ≤ t * t ^ (α - 1) :=
            mul_le_mul_of_nonneg_left (powCut_le α k ht) ht
        _ = t ^ α := by rw [Real.rpow_sub_one ht0.ne']; field_simp
        _ ≤ T ^ α := Real.rpow_le_rpow ht htT hα.le
  · refine le_max_of_le_right ?_
    have h1 : ∫ t in (0 : ℝ)..T, t ^ (α - 1) = T ^ α / α := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
    rw [← h1]
    exact intervalIntegral.integral_mono_on hT0.le ((continuous_powCut α k).intervalIntegrable _ _)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ powCut_le α k ht.1

/-- `(-ρ)^{α-1}` is integrable on `D` for `α > 0`. -/
theorem integrableOn_rpow (hρ : IsDefining ρ) (hα : 0 < α) :
    IntegrableOn (fun z ↦ (-ρ z) ^ (α - 1)) (dom ρ) := by
  obtain ⟨C, hC⟩ := exists_integral_powCut_le hρ hα
  have hm := (isOpen_dom hρ).measurableSet
  have hcont := hρ.contDiff.continuous.neg
  have hcl (k : ℕ) : IsClosed {z | 2 / ((k : ℝ) + 1) ≤ -ρ z} := isClosed_le continuous_const hcont
  have hpos (k : ℕ) {z} (hz : 2 / ((k : ℝ) + 1) ≤ -ρ z) : 0 < -ρ z :=
    lt_of_lt_of_le (by positivity) hz
  have hcov : AECover (volume.restrict (dom ρ)) Filter.atTop
      fun k : ℕ ↦ {z | 2 / ((k : ℝ) + 1) ≤ -ρ z} := by
    refine ⟨?_, fun k ↦ (hcl k).measurableSet⟩
    filter_upwards [ae_restrict_mem hm] with z hz
    have hz0 : 0 < -ρ z := neg_pos.2 hz
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [div_eq_mul_inv] using this
    exact (h1.eventually (Iio_mem_nhds hz0)).mono fun k hk ↦ le_of_lt hk
  have hcut (k : ℕ) : Integrable (fun z ↦ powCut α k (-ρ z)) := by
    obtain ⟨b1, b2, -⟩ := isTest_comp_rho hρ (contDiff_zero.2 (continuous_powCut α k))
      (show (0 : ℝ) < 1 / (k + 1) by positivity) (fun t ↦ powCut_eq_zero α k) (by simp)
    simpa using (b1.continuous.integrable_of_hasCompactSupport b2).re
  have he (k : ℕ) {z} (hz : 2 / ((k : ℝ) + 1) ≤ -ρ z) :
      (-ρ z) ^ (α - 1) = powCut α k (-ρ z) := by
    rw [div_le_iff₀ (by positivity)] at hz
    rw [powCut, max_eq_right (by linarith), min_eq_left (by linarith), mul_one]
  refine hcov.integrable_of_integral_norm_bounded C (fun k ↦ ?_)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  · refine ((hcut k).integrableOn.congr_fun (fun z hz ↦ (he k hz).symm)
      (hcl k).measurableSet).mono_measure Measure.restrict_le_self
  · refine le_trans ?_ (hC k)
    rw [setIntegral_congr_fun (g := fun z ↦ powCut α k (-ρ z)) (hcl k).measurableSet fun z hz ↦ by
      simp only
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos k hz).le _), he k hz]]
    exact setIntegral_le_integral (hcut k).integrableOn
      (Filter.Eventually.of_forall fun z ↦ powCut_nonneg α k _)

/-- A continuous function between `0` and `1`, equal to `1` on `[ε, 2ε]`, with support in
`[ε/2, 3ε]`. -/
private theorem exists_tent {ε T : ℝ} (hε : 0 < ε) (hT0 : 0 < T) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧ (∀ t ≤ ε / 2, g t = 0) ∧
      (∀ t, 3 * ε ≤ t → g t = 0) ∧ (∀ t, ε ≤ t → t ≤ 2 * ε → g t = 1) ∧
      ∫ t in 0..T, g t ≤ 3 * ε := by
  set g : ℝ → ℝ := fun t ↦ max 0 (min 1 (min (2 * t / ε - 1) (3 - t / ε))) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 (t) : 0 ≤ g t := le_max_left _ _
  have hg1 (t) : g t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hgl (t) (ht : t ≤ ε / 2) : g t = 0 := by
    have : 2 * t / ε - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hε]; linarith
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans this))
  have hgr (t) (ht : 3 * ε ≤ t) : g t = 0 := by
    have : 3 - t / ε ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hε]; exact ht
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans this))
  have hgs (t) (h1 : ε ≤ t) (h2 : t ≤ 2 * ε) : g t = 1 := by
    have h3 : 1 ≤ 2 * t / ε - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hε]; linarith
    have h4 : 1 ≤ 3 - t / ε := by
      have : t / ε ≤ 2 := by rwa [div_le_iff₀ hε]
      linarith
    rw [hg]; simp only
    rw [min_eq_left (le_min h3 h4), max_eq_right zero_le_one]
  have hint : ∫ t in 0..T, g t ≤ 3 * ε := by
    have h3 : 0 ≤ 3 * ε := by positivity
    calc ∫ t in 0..T, g t ≤ ∫ t in 0..max T (3 * ε), g t :=
          intervalIntegral.integral_mono_interval le_rfl hT0.le (le_max_left _ _)
            (Filter.Eventually.of_forall hg0) (hgc.intervalIntegrable _ _)
      _ = ∫ t in 0..3 * ε, g t := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 (3 * ε))
            (hgc.intervalIntegrable _ _), add_eq_left]
          refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ hgr t ?_)
          rw [uIoc_of_le (le_max_right _ _)] at ht
          exact ht.1.le
      _ ≤ ∫ _ in 0..3 * ε, (1 : ℝ) := intervalIntegral.integral_mono_on h3
          (hgc.intervalIntegrable _ _) (by simp) fun t _ ↦ hg1 t
      _ = 3 * ε := by simp
  exact ⟨g, hgc, hg0, hg1, hgl, hgr, hgs, hint⟩

/-- The volume of a strip along the boundary is at most proportional to its width. -/
theorem exists_volume_strip_le (hρ : IsDefining ρ) :
    ∃ C, ∀ ε, 0 < ε → volume.real {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε} ≤ C * ε := by
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  obtain ⟨K, -, hK⟩ := exists_integral_comp_rho_le hρ hT
  refine ⟨K * 3, fun ε hε ↦ ?_⟩
  obtain ⟨g, hgc, hg0, hg1, hgl, hgr, hgs, hint⟩ := exists_tent hε hT0
  have key := hK g (3 * ε) hgc hg0 ⟨ε / 2, by positivity, hgl⟩ (fun t _ _ ↦ ?_) hint
  · have hS : {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε} ⊆ dom ρ := fun z hz ↦ neg_pos.1 (hε.trans_le hz.1)
    have hSm : MeasurableSet {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε} :=
      ((isClosed_le continuous_const hρ.contDiff.continuous.neg).inter
        (isClosed_le hρ.contDiff.continuous.neg continuous_const)).measurableSet
    obtain ⟨b1, b2, -⟩ := isTest_comp_rho hρ (contDiff_zero.2 hgc)
      (show (0 : ℝ) < ε / 2 by positivity) hgl (by simp)
    have hi : Integrable (fun z ↦ g (-ρ z)) := by
      simpa using (b1.continuous.integrable_of_hasCompactSupport b2).re
    have e : volume.real {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε} =
        ∫ z in {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε}, g (-ρ z) := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) hSm fun z hz ↦ hgs _ hz.1 hz.2]
      simp
    rw [e, mul_assoc]
    exact (setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall fun z ↦ hg0 _)
      (Filter.Eventually.of_forall hS)).trans key
  · rcases le_or_gt t (3 * ε) with h | h
    · nlinarith [hg0 t, hg1 t]
    · rw [hgr t h.le, mul_zero]; positivity

/-! ### Bounds for the integrand -/

/-- The coefficients of the metric of `L²_α` are `O((-ρ)^{α-1})`. -/
theorem exists_norm_weightedGram_le (hρ : IsDefining ρ) :
    ∃ K, 0 ≤ K ∧ ∀ α, ∀ z ∈ dom ρ, ∀ I J,
      ‖weightedGram ρ α z I J‖ ≤ K * (-ρ z) ^ (α - 1) := by
  set e : Finset (Fin n) → Finset (Fin n) → ℂ := fun I ↦ Pi.single I 1
  set m : Finset (Fin n) → Finset (Fin n) → (Fin n → ℂ) → ℂ := fun I J z ↦
    2 ^ n * (betaMatrix ρ z).det *
      (-ρ z * formInner (betaMatrix ρ z)⁻¹ (e I) (e J) +
        formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) (e I)) (wedge (dbarRho ρ z) (e J)))
  have hβ (z) (_ : z ∈ closure (dom ρ)) (j k) := (contDiffAt_betaMatrix (m := ∞)
    (hρ.contDiff.contDiffAt (x := z)) le_rfl j k)
  have ha (z) (I K : Finset (Fin n)) : ContinuousAt (fun w ↦ wedge (dbarRho ρ w) (e I) K) z := by
    simp only [wedge]
    exact tendsto_finsetSum _ fun j _ ↦ (continuousAt_const.mul (contDiffAt_dbarRho (m := ∞)
      hρ.contDiff.contDiffAt le_rfl j).continuousAt).mul continuousAt_const
  have hm (I J) : ContinuousOn (m I J) (closure (dom ρ)) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have hG (A B : Finset (Fin n)) :=
      (contDiffAt_gramMatrix (contDiffAt_betaMatrix_inv hρ hz) A B).continuousAt
    refine (continuousAt_const.mul (contDiffAt_det (hβ z hz)).continuousAt).mul
      (((contDiffAt_ofReal (m := ∞) hρ.contDiff.contDiffAt).continuousAt.neg.mul ?_).add ?_)
    · simp only [formInner_eq_sum]
      exact tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun B _ ↦
        ((hG A B).mul continuousAt_const).mul continuousAt_const
    · simp only [formInner_eq_sum]
      exact tendsto_finsetSum _ fun A _ ↦ tendsto_finsetSum _ fun B _ ↦
        ((hG A B).mul (ha z I A)).mul (Complex.continuous_conj.continuousAt.comp (ha z J B))
  choose K hK using fun I J ↦ (isCompact_closure_dom hρ).exists_bound_of_continuousOn (hm I J)
  refine ⟨∑ I, ∑ J, max (K I J) 0, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun α z hz I J ↦ ?_⟩
  have h1 : weightedGram ρ α z I J = (((-ρ z) ^ (α - 1) : ℝ) : ℂ) * m I J z := by
    have h2 := density_eq hρ α (fun L _ ↦ e I L) (fun L _ ↦ e J L) hz
    rw [density_eq_sum] at h2
    have h3 : ∑ A, ∑ B, weightedGram ρ α z A B * (e I A * conj (e J B)) =
        weightedGram ρ α z I J := by
      simp [e, Pi.single_apply]
    rw [h3] at h2
    rw [h2]
    simp only [m]; ring
  have hr : 0 ≤ (-ρ z) ^ (α - 1) := Real.rpow_nonneg (neg_pos.2 hz).le _
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hr
  refine ((hK I J z (subset_closure hz)).trans (le_max_left _ 0)).trans ?_
  exact (single_le_sum (f := fun J ↦ max (K I J) 0) (fun _ _ ↦ le_max_right _ _)
    (Finset.mem_univ J)).trans (single_le_sum (f := fun I ↦ ∑ J, max (K I J) 0)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ I))

/-- `|⟨f, g⟩| = O((-ρ)^{α-1} |f| |g|)`. -/
theorem exists_norm_density_le (hρ : IsDefining ρ) :
    ∃ K, 0 ≤ K ∧ ∀ α, ∀ z ∈ dom ρ, ∀ f g : Form n, ‖density ρ α f g z‖ ≤
      K * (-ρ z) ^ (α - 1) * ((∑ I, ‖f I z‖) * ∑ J, ‖g J z‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_weightedGram_le hρ
  refine ⟨K, hK0, fun α z hz f g ↦ ?_⟩
  rw [density_eq_sum, sum_mul_sum, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun I _ ↦ ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun J _ ↦ ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right (hK α z hz I J) (by positivity)

/-- Pointwise Cauchy–Schwarz inequality. -/
theorem norm_density_le (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : ‖density ρ α f g z‖ ≤ ‖density ρ α f f z‖ + ‖density ρ α g g z‖ := by
  have h (w : Form n) : ‖density ρ α w w z‖ = ‖matMul (trivMatrix ρ α) w z‖ ^ 2 := by
    rw [← inner_matMul_trivMatrix hρ α w w hz, inner_self_eq_norm_sq_to_K]
    simp
  rw [h, h, ← inner_matMul_trivMatrix hρ α f g hz]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖matMul (trivMatrix ρ α) f z‖ - ‖matMul (trivMatrix ρ α) g z‖),
    sq_nonneg (‖matMul (trivMatrix ρ α) f z‖), sq_nonneg (‖matMul (trivMatrix ρ α) g z‖)]

theorem integrableOn_const_mul_rpow (hρ : IsDefining ρ) (hα : 0 < α) (C : ℝ) :
    IntegrableOn (fun z ↦ C * (-ρ z) ^ (α - 1)) (dom ρ) :=
  (integrableOn_rpow hρ hα).const_mul C

/-- For forms bounded by `C`, the integrand is at most a constant times `(-ρ)^{α-1}`. -/
theorem exists_norm_density_self_le (hρ : IsDefining ρ) (C : ℝ) :
    ∃ K, ∀ α, ∀ z ∈ dom ρ, ∀ f : Form n, (∀ J, ‖f J z‖ ≤ C) →
      ‖density ρ α f f z‖ ≤ K * (-ρ z) ^ (α - 1) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_density_le hρ
  refine ⟨K * ((∑ _I : Finset (Fin n), C) * ∑ _J : Finset (Fin n), C), fun α z hz f hf ↦ ?_⟩
  have h1 : ∑ I, ‖f I z‖ ≤ ∑ _I : Finset (Fin n), C := sum_le_sum fun I _ ↦ hf I
  have h0 : 0 ≤ ∑ I, ‖f I z‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine (hK α z hz f f).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h1 h0 (h0.trans h1)) hK0) (Real.rpow_nonneg (neg_pos.2 hz).le _)

/-- Measurable forms that are bounded on `D` are in `L²_α`. -/
theorem MemL2.of_bounded (hρ : IsDefining ρ) (hα : 0 < α)
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ)))
    (hb : ∃ C, ∀ J, ∀ z ∈ dom ρ, ‖f J z‖ ≤ C) : MemL2 ρ α f := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨K, hK⟩ := exists_norm_density_self_le hρ C
  refine ⟨hm, (integrableOn_const_mul_rpow hρ hα K).mono'
    (aestronglyMeasurable_density hρ α hm hm) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  exact hK α z hz f fun J ↦ hC J z hz

/-- Dominated convergence in `L²_α` for bounded sequences. -/
theorem tendsto_ip_right (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    {w : ℕ → Form n} {w₀ : Form n}
    (hm : ∀ k J, AEStronglyMeasurable (w k J) (volume.restrict (dom ρ)))
    {C : ℝ} (hb : ∀ k J, ∀ z ∈ dom ρ, ‖w k J z‖ ≤ C)
    (hw : ∀ J, ∀ z ∈ dom ρ, Filter.Tendsto (fun k ↦ w k J z) Filter.atTop (𝓝 (w₀ J z))) :
    Filter.Tendsto (fun k ↦ ip ρ α u (w k)) Filter.atTop (𝓝 (ip ρ α u w₀)) := by
  obtain ⟨K, hK⟩ := exists_norm_density_self_le (n := n) hρ C
  simp only [ip_eq]
  refine Filter.Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence
    (fun z ↦ ‖density ρ α u u z‖ + K * (-ρ z) ^ (α - 1))
    (fun k ↦ aestronglyMeasurable_density hρ α hu.aestronglyMeasurable (hm k))
    (hu.integrable.norm.add (integrableOn_const_mul_rpow hρ hα K)) (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    exact (norm_density_le hρ α u (w k) hz).trans
      (add_le_add le_rfl (hK α z hz _ fun J ↦ hb k J z hz))
  · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    simp only [density_eq_sum]
    exact tendsto_finsetSum _ fun I _ ↦ tendsto_finsetSum _ fun J _ ↦
      tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((Complex.continuous_conj.tendsto _).comp (hw J z hz)))

/-! ### Forms in `𝓔_*` -/

theorem uniqueDiffOn_closure_dom (hρ : IsDefining ρ) : UniqueDiffOn ℝ (closure (dom ρ)) := by
  intro z hz
  by_cases hzD : z ∈ dom ρ
  · exact ((isOpen_dom hρ).uniqueDiffWithinAt hzD).mono subset_closure
  have hz0 : ρ z = 0 := le_antisymm (rho_nonpos hρ hz) (not_lt.1 hzD)
  have hf : z ∈ frontier (dom ρ) := ⟨hz, fun hi ↦ hzD (interior_subset hi)⟩
  have hd : HasFDerivAt ρ (fderiv ℝ ρ z) z :=
    (hρ.contDiff.differentiable (by simp) z).hasFDerivAt
  have hcone : {v | fderiv ℝ ρ z v < 0} ⊆ tangentConeAt ℝ (closure (dom ρ)) z := by
    intro v hv
    have h1 : HasDerivAt (fun s : ℝ ↦ ρ (z + s • v)) (fderiv ℝ ρ z v) 0 := by
      have h2 : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have h3 : HasFDerivAt ρ (fderiv ℝ ρ z) (z + (0 : ℝ) • v) := by simpa using hd
      exact h3.comp_hasDerivAt (0 : ℝ) h2
    have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ρ (z + s • v) < 0 := by
      have h5 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
        (by simp)).1 h1.hasDerivWithinAt
      filter_upwards [h5.eventually (Iio_mem_nhds hv), self_mem_nhdsWithin] with s hs hs0
      have hs0' : (0 : ℝ) < s := hs0
      have h6 : slope (fun s : ℝ ↦ ρ (z + s • v)) 0 s < 0 := hs
      rw [slope_def_field] at h6
      simp only [zero_smul, add_zero, hz0, sub_zero] at h6
      by_contra hcon
      exact absurd h6 (not_lt.2 (div_nonneg (not_lt.1 hcon) hs0'.le))
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := fun s : ℝ ↦ s) ?_ ?_
    · exact tendsto_nhdsWithin_mono_right (fun s hs ↦ ne_of_gt (Set.mem_Ioi.1 hs))
        Filter.tendsto_id
    · exact h4.mono fun s hs ↦ subset_closure hs
  refine ⟨?_, subset_closure hz⟩
  have hopen : IsOpen {v | fderiv ℝ ρ z v < 0} :=
    isOpen_lt (fderiv ℝ ρ z).continuous continuous_const
  have hne : {v | fderiv ℝ ρ z v < 0}.Nonempty := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hρ.fderiv_ne_zero z hf)
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨v, h⟩
    · exact ⟨-v, by simpa using h⟩
  have : Submodule.span ℝ (tangentConeAt ℝ (closure (dom ρ)) z) = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ (hne.mono (interior_maximal
      (hcone.trans Submodule.subset_span) hopen))
  rw [this]
  exact dense_univ

theorem SmoothUpTo.aestronglyMeasurable (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f)
    (J : Finset (Fin n)) : AEStronglyMeasurable (f J) (volume.restrict (dom ρ)) :=
  ((hf J).continuousOn.mono subset_closure).aestronglyMeasurable (measurableSet_dom hρ)

theorem SmoothUpTo.exists_bound (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    ∃ C, 0 ≤ C ∧ ∀ J, ∀ z ∈ closure (dom ρ), ‖f J z‖ ≤ C := by
  choose C hC using fun J ↦
    (isCompact_closure_dom hρ).exists_bound_of_continuousOn (hf J).continuousOn
  refine ⟨∑ J, max (C J) 0, sum_nonneg fun _ _ ↦ le_max_right _ _, fun J z hz ↦ ?_⟩
  exact ((hC J z hz).trans (le_max_left _ 0)).trans (single_le_sum
    (f := fun J ↦ max (C J) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ J))

theorem MemL2.of_smoothUpTo (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f) :
    MemL2 ρ α f := by
  obtain ⟨C, -, hC⟩ := hf.exists_bound hρ
  exact MemL2.of_bounded hρ hα (hf.aestronglyMeasurable hρ)
    ⟨C, fun J z hz ↦ hC J z (subset_closure hz)⟩

theorem MemL2.congr_on (hρ : IsDefining ρ) (hf : MemL2 ρ α f)
    (h : ∀ J, EqOn (g J) (f J) (dom ρ)) : MemL2 ρ α g :=
  hf.congr_ae fun J ↦ by
    filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz using (h J hz).symm

/-- The derivatives extend smoothly to the closure. -/
theorem exists_contDiffOn_fderiv (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : ContDiffOn ℝ ∞ a (closure (dom ρ))) (v : Fin n → ℂ) :
    ∃ b, ContDiffOn ℝ ∞ b (closure (dom ρ)) ∧ EqOn (fun z ↦ fderiv ℝ a z v) b (dom ρ) := by
  refine ⟨fun z ↦ fderivWithin ℝ a (closure (dom ρ)) z v,
    (ha.fderivWithin (uniqueDiffOn_closure_dom hρ) (by simp)).clm_apply contDiffOn_const,
    fun z hz ↦ ?_⟩
  simp only
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset ((isOpen_dom hρ).mem_nhds hz)
    subset_closure)]

theorem exists_contDiffOn_dz (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : ContDiffOn ℝ ∞ a (closure (dom ρ))) (j : Fin n) :
    ∃ b, ContDiffOn ℝ ∞ b (closure (dom ρ)) ∧ EqOn (dz j a) b (dom ρ) := by
  obtain ⟨b, hb, hb'⟩ := exists_contDiffOn_fderiv hρ ha (Pi.single j 1)
  obtain ⟨c, hc, hc'⟩ := exists_contDiffOn_fderiv hρ ha (Pi.single j Complex.I)
  refine ⟨fun z ↦ (b z - Complex.I * c z) / 2,
    (hb.sub (contDiffOn_const.mul hc)).div_const 2, fun z hz ↦ ?_⟩
  simp only [dz, ← hb' hz, ← hc' hz]

theorem exists_contDiffOn_dzbar (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : ContDiffOn ℝ ∞ a (closure (dom ρ))) (j : Fin n) :
    ∃ b, ContDiffOn ℝ ∞ b (closure (dom ρ)) ∧ EqOn (dzbar j a) b (dom ρ) := by
  obtain ⟨b, hb, hb'⟩ := exists_contDiffOn_fderiv hρ ha (Pi.single j 1)
  obtain ⟨c, hc, hc'⟩ := exists_contDiffOn_fderiv hρ ha (Pi.single j Complex.I)
  refine ⟨fun z ↦ (b z + Complex.I * c z) / 2,
    (hb.add (contDiffOn_const.mul hc)).div_const 2, fun z hz ↦ ?_⟩
  simp only [dzbar, ← hb' hz, ← hc' hz]

/-- `∂̄f` is smooth up to the boundary, except that `fderiv` has no meaning on `∂D`. -/
theorem SmoothUpTo.exists_dbar (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (dbar f J) (g J) (dom ρ) := by
  choose b hb hb' using fun J j ↦ exists_contDiffOn_dzbar hρ (hf J) j
  refine ⟨fun J z ↦ ∑ j ∈ J, sgn j J * b (J.erase j) j z,
    fun J ↦ ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hb _ j), fun J z hz ↦ ?_⟩
  simp only [dbar]
  exact sum_congr rfl fun j _ ↦ by rw [hb' _ j hz]

theorem SmoothUpTo.exists_lieDz (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) (j : Fin n) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (lieDz j f J) (g J) (dom ρ) := by
  choose b hb hb' using fun J ↦ exists_contDiffOn_dz hρ (hf J) j
  exact ⟨b, hb, hb'⟩

theorem SmoothUpTo.exists_dbarStar (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (dbarStar ρ α f J) (g J) (dom ρ) := by
  choose b hb hb' using fun J j ↦ exists_contDiffOn_dz hρ (hf J) j
  refine ⟨fun J z ↦ ∑ j ∈ Jᶜ, (∑ k, -(sgn j J * starCoef ρ j k z) * b (insert j J) k z +
      sgn j J * ((α + n - (#J + 1)) * ((bigB ρ z : ℝ) : ℂ)⁻¹ *
        gradVec ρ z j) * f (insert j J) z), fun J ↦ ContDiffOn.sum fun j _ ↦ ?_, fun J z hz ↦ ?_⟩
  · refine (ContDiffOn.sum fun k _ ↦ ContDiffOn.mul (fun z hz ↦ ?_) (hb _ k)).add
      (ContDiffOn.mul (fun z hz ↦ ?_) (hf _))
    · exact (contDiffAt_const.mul (contDiffAt_starCoef hρ hz j k)).neg.contDiffWithinAt
    · exact (contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_bigB_inv hρ hz)).mul
        (contDiffAt_gradVec hρ hz j))).contDiffWithinAt
  · rw [dbarStar_eq]
    simp only
    refine sum_congr rfl fun j _ ↦ ?_
    congr 1
    exact sum_congr rfl fun k _ ↦ by rw [hb' _ k hz]

theorem MemL2.dbar_of_smoothUpTo (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f) :
    MemL2 ρ α (dbar f) := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_dbar hρ
  exact (MemL2.of_smoothUpTo hρ hα hg).congr_on hρ hfg

theorem MemL2.dbarStar_of_smoothUpTo {γ : ℝ} (hρ : IsDefining ρ) (hα : 0 < α)
    (hf : SmoothUpTo ρ f) : MemL2 ρ α (dbarStar ρ γ f) := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_dbarStar (α := γ) hρ
  exact (MemL2.of_smoothUpTo hρ hα hg).congr_on hρ hfg

/-! ### Propositions 3.3 and 3.6 -/

/-- `Ω⁻¹ā = (-ρ/B) c` for the coefficients of `∂̄*_α`. -/
theorem sum_starCoef_mul (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) (j : Fin n) :
    ∑ k, starCoef ρ j k z * conj (dbarRho ρ z k) =
      ((-ρ z / bigB ρ z : ℝ) : ℂ) * gradVec ρ z j := by
  have h := congrFun (omegaMatrix_inv_mulVec hρ hz) j
  rw [Pi.smul_apply, smul_eq_mul] at h
  rw [← h, omegaMatrix_inv_eq hρ hz]
  simp only [mulVec, dotProduct, starCoef, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, smul_eq_mul, Complex.ofReal_inv]
  exact sum_congr rfl fun k _ ↦ by ring

/-- `∂̄*_α(χ(-ρ) f) = χ(-ρ) ∂̄*_α f + (-ρ/B) χ'(-ρ) c⌟f`. -/
theorem dbarStar_cutoff (hρ : IsDefining ρ) {χ : ℝ → ℝ} {χ' : ℝ} {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) (hχ : HasDerivAt χ χ' (-ρ z)) (hf : ∀ J, DifferentiableAt ℝ (f J) z)
    (J : Finset (Fin n)) :
    dbarStar ρ α (fun K w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) J z =
      ((χ (-ρ z) : ℝ) : ℂ) * dbarStar ρ α f J z +
        ((χ' * (-ρ z / bigB ρ z) : ℝ) : ℂ) * contract (gradVec ρ z) (f · z) J := by
  have hdρ := hρ.contDiff.differentiable (by simp) z
  have hχd : DifferentiableAt ℝ (fun w ↦ ((χ (-ρ w) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hχ.differentiableAt.comp z hdρ.neg)
  have h1 (k : Fin n) (K : Finset (Fin n)) :
      dz k (fun w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) z =
        ((χ (-ρ z) : ℝ) : ℂ) * dz k (f K) z - χ' * conj (dbarRho ρ z k) * f K z := by
    rw [dz_mul hχd (hf K), dz_ofReal_comp (φ := fun r ↦ χ (-r)) (φ' := -χ') (by
        simpa [Function.comp_def] using hχ.comp (ρ z) (hasDerivAt_neg (ρ z))) hdρ, dz_rho]
    push_cast; ring
  rw [dbarStar_eq, dbarStar_eq]
  simp only [contract, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have h2 : ∑ k, -(sgn j J * starCoef ρ j k z) *
      dz k (fun w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f (insert j J) w) z =
        ((χ (-ρ z) : ℝ) : ℂ) * ∑ k, -(sgn j J * starCoef ρ j k z) * dz k (f (insert j J)) z +
          sgn j J * χ' * f (insert j J) z * ∑ k, starCoef ρ j k z * conj (dbarRho ρ z k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [h1]; ring
  rw [h2, sum_starCoef_mul hρ hz]
  push_cast
  ring

/-- A smooth step from `0` to `1` on `[1, 2]`, and a bound for `s χ'(s)`. -/
theorem exists_step : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ≤ 1, χ s = 0) ∧ (∀ s, 2 ≤ s → χ s = 1) ∧
    (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧ (∀ s, 2 < s → deriv χ s = 0) ∧ (∀ s < 1, deriv χ s = 0) ∧
      ∃ C, 0 ≤ C ∧ ∀ s, |deriv χ s| ≤ C ∧ |s * deriv χ s| ≤ C := by
  have hc : ContDiff ℝ ∞ fun s : ℝ ↦ Real.smoothTransition (s - 1) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set χ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - 1)
  have h0 (s) (hs : s ≤ 1) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (s) (hs : 2 ≤ s) : χ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have d0 (s) (hs : s < 1) : deriv χ s = 0 := by
    have : χ =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr using h0 r (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  have d1 (s) (hs : 2 < s) : deriv χ s = 0 := by
    have : χ =ᶠ[𝓝 s] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using h1 r (le_of_lt hr)
    rw [this.deriv_eq, deriv_const]
  have hd : Continuous (deriv χ) := hc.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨χ, hc, h0, h1, fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    d1, d0, 2 * max C 0, by positivity, fun s ↦ ?_⟩
  by_cases hs : s ∈ Icc (1 : ℝ) 2
  · have h2 : |deriv χ s| ≤ max C 0 := (hC s hs).trans (le_max_left _ _)
    have h3 : |s| ≤ 2 := by rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.2
    refine ⟨by linarith [le_max_right C 0], ?_⟩
    rw [abs_mul]
    exact mul_le_mul h3 h2 (abs_nonneg _) zero_le_two
  · have h2 : deriv χ s = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      exact hs.elim (d0 s) (d1 s)
    rw [h2]; simp

/-- The form `B⁻¹ c⌟f` is smooth up to the boundary. -/
theorem smoothUpTo_contract_gradVec (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    SmoothUpTo ρ fun J z ↦ ((bigB ρ z : ℝ) : ℂ)⁻¹ * contract (gradVec ρ z) (f · z) J := by
  refine fun J ↦ ContDiffOn.mul (fun z hz ↦ (contDiffAt_bigB_inv hρ hz).contDiffWithinAt) ?_
  simp only [contract]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_const.mul fun z hz ↦
    (contDiffAt_gradVec hρ hz j).contDiffWithinAt).mul (hf _)

theorem isTest_cutoff (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ≤ δ, χ t = 0) (J : Finset (Fin n)) :
    IsTest (dom ρ) fun z ↦ ((χ (-ρ z) : ℝ) : ℂ) * f J z := by
  have h1 : IsTest (dom ρ) fun z ↦ ((χ (-ρ z) : ℝ) : ℂ) := isTest_comp_rho hρ hχ hδ h0 le_rfl
  have h2 := h1.mul_contDiffOn (isOpen_dom hρ) ((hf J).mono subset_closure)
  simpa only [mul_comm] using h2

/-- For fixed `z ∈ D` the cutoff `χ((k+1)(-ρ))` is eventually `1`. -/
theorem eventually_two_lt_mul {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    ∀ᶠ k : ℕ in Filter.atTop, 2 < ((k : ℝ) + 1) * -ρ z := by
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / -ρ z)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  rw [← div_lt_iff₀ hz0]
  have : (N : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The cutoff `χ((k+1)(-ρ)) a` of a form `a` smooth up to the boundary is a test form. -/
theorem isTest_cutoff_step (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (χ0 : ∀ s ≤ 1, χ s = 0) (k : ℕ) (J : Finset (Fin n)) :
    IsTest (dom ρ) fun z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * f J z := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  exact isTest_cutoff hρ hf (χ := fun t ↦ χ ((k + 1) * t))
    (hχ.comp (contDiff_const.mul contDiff_id)) (δ := 1 / (k + 1)) (by positivity)
    (fun t ht ↦ χ0 _ (by rwa [le_div_iff₀ hk, mul_comm] at ht)) J

/-- The cutoffs `χ((k+1)(-ρ)) a` tend to `a` against every form of `L²_α`. -/
theorem tendsto_ip_cutoff (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f)
    (hv : MemL2 ρ α v) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (χ0 : ∀ s ≤ 1, χ s = 0)
    (χ1 : ∀ s, 2 ≤ s → χ s = 1) (χb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ ip ρ α v fun J z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * f J z)
      Filter.atTop (𝓝 (ip ρ α v f)) := by
  obtain ⟨Cf, -, hCf⟩ := hf.exists_bound hρ
  refine tendsto_ip_right hρ hα hv (C := Cf)
    (fun k J ↦ (isTest_cutoff_step hρ hf hχ χ0 k J).1.continuous.aestronglyMeasurable)
    (fun k J z hz ↦ ?_) fun J z hz ↦ tendsto_const_nhds.congr' ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (χb _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χb _).2).trans (hCf J z (subset_closure hz))
  · filter_upwards [eventually_two_lt_mul hz] with k hk
    rw [χ1 _ hk.le, Complex.ofReal_one, one_mul]

/-- The derivative of `t ↦ χ(c t)`. -/
theorem hasDerivAt_comp_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (c t : ℝ) :
    HasDerivAt (fun s ↦ χ (c * s)) (deriv χ (c * t) * c) t := by
  have h1 := (hχ.differentiable (by simp) (c * t)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact h1.comp t h2

/-- **Propositions 3.3 and 3.6**: every form smooth up to the boundary is in `Dom ∂̄*_α`. -/
theorem prop36 (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f) :
    IsAdjointDbar ρ α f (dbarStar ρ α f) := by
  refine ⟨MemL2.of_smoothUpTo hρ hα hf, MemL2.dbarStar_of_smoothUpTo hρ hα hf,
    fun u v hu hv huv ↦ ?_⟩
  obtain ⟨χ, hχ, χ0, χ1, χb, dχ, -, C, hC0, hC⟩ := exists_step
  obtain ⟨g, hg, hfg⟩ := hf.exists_dbarStar (α := α) hρ
  obtain ⟨Cg, -, hCg⟩ := hg.exists_bound hρ
  obtain ⟨Cc, -, hCc⟩ := (smoothUpTo_contract_gradVec hρ hf).exists_bound hρ
  set w : ℕ → Form n := fun k J z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * f J z with hw
  have hwt (k J) : IsTest (dom ρ) (w k J) := isTest_cutoff_step hρ hf hχ χ0 k J
  have hχn (s) : ‖((χ s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (χb s).1]; exact (χb s).2
  have hstar (k J z) (hz : z ∈ dom ρ) : dbarStar ρ α (w k) J z =
      ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * g J z +
        (((k + 1) * -ρ z * deriv χ ((k + 1) * -ρ z) : ℝ) : ℂ) *
          (((bigB ρ z : ℝ) : ℂ)⁻¹ * contract (gradVec ρ z) (f · z) J) := by
    have hd := hasDerivAt_comp_mul hχ (k + 1) (-ρ z)
    have h3 := dbarStar_cutoff (α := α) hρ hz hd (fun K ↦ ((hf K).contDiffAt
      (Filter.mem_of_superset ((isOpen_dom hρ).mem_nhds hz) subset_closure)).differentiableAt
        (by simp)) J
    simp only [hw]
    rw [h3, hfg J hz]
    push_cast; ring
  have key (k) : ip ρ α v (w k) = ip ρ α u (dbarStar ρ α (w k)) :=
    ip_eq_ip_dbarStar_of_isTest hρ huv (hu.locallyIntegrableOn hρ) (hv.locallyIntegrableOn hρ)
      (hwt k)
  have l1 : Filter.Tendsto (fun k ↦ ip ρ α v (w k)) Filter.atTop (𝓝 (ip ρ α v f)) :=
    tendsto_ip_cutoff hρ hα hf hv hχ χ0 χ1 χb
  have l2 : Filter.Tendsto (fun k ↦ ip ρ α u (dbarStar ρ α (w k))) Filter.atTop
      (𝓝 (ip ρ α u (dbarStar ρ α f))) := by
    refine tendsto_ip_right hρ hα hu (C := Cg + C * Cc)
      (fun k J ↦ (isTest_dbarStar hρ (hwt k) J).1.continuous.aestronglyMeasurable)
      (fun k J z hz ↦ ?_) fun J z hz ↦ tendsto_const_nhds.congr' ?_
    · rw [hstar k J z hz]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχn _)).trans (hCg J z (subset_closure hz))
      · rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hC _).2 (hCc J z (subset_closure hz)) (norm_nonneg _) hC0
    · filter_upwards [eventually_two_lt_mul hz] with k hk
      rw [hstar k J z hz, χ1 _ hk.le, dχ _ hk, hfg J hz]
      simp
  exact tendsto_nhds_unique l2 (l1.congr key)

end CH
