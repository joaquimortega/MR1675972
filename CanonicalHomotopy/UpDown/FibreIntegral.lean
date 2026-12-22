/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.UpDown.Domain

/-!
# Fibre integrals of test functions

For a test function `φ` on `D̃` the function `push φ z = ∫ φ(z, w) dw` is a test function on `D`,
`∂̄_j` commutes with `push`, and `push (∂φ/∂w̄) = 0`; every test function on `D` is of the form
`push φ`. See `blueprint/M09_UpDown.md`, section 6.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology Convolution

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {φ : (Fin (n + 1) → ℂ) → ℂ}

/-- The integral over the last variable. -/
def push (φ : (Fin (n + 1) → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ := ∫ w : ℂ, φ (Fin.snoc z w)

/-- `(z, w) ↦ snoc z w` as a continuous real linear map. -/
def snocL (n : ℕ) : ((Fin n → ℂ) × ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.lastCases (motive := fun _ ↦ ((Fin n → ℂ) × ℂ) →L[ℝ] ℂ)
    (ContinuousLinearMap.snd ℝ _ _)
    (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) i

theorem snocL_apply (p : (Fin n → ℂ) × ℂ) : snocL n p = Fin.snoc p.1 p.2 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocL]

/-- The support of `φ` is bounded in the direction of the last coordinate. -/
theorem exists_snoc_notMem (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ (z : Fin n → ℂ) (w : ℂ), w ∉ Metric.closedBall (0 : ℂ) R →
      (Fin.snoc z w : Fin (n + 1) → ℂ) ∉ tsupport φ := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.exists_norm_le
  refine ⟨R, fun z w hw h ↦ hw ?_⟩
  have := (norm_le_pi_norm (Fin.snoc z w : Fin (n + 1) → ℂ) (Fin.last n)).trans (hR _ h)
  simpa using this

theorem contDiff_comp_snoc (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun p : (Fin n → ℂ) × ℂ ↦ φ (Fin.snoc p.1 p.2) := by
  simpa only [Function.comp_def, snocL_apply] using hφ.comp (snocL n).contDiff

/-- The derivative of `φ` along a vector is integrable on the fibres. -/
theorem integrable_fderiv_snoc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : Fin n → ℂ) (v : Fin (n + 1) → ℂ) :
    Integrable fun w : ℂ ↦ fderiv ℝ φ (Fin.snoc z w) v := by
  obtain ⟨R, hR⟩ := exists_snoc_notMem hc
  have h1 : Continuous fun w : ℂ ↦ (Fin.snoc z w : Fin (n + 1) → ℂ) := by
    simpa only [Function.comp_def, snocL_apply] using
      (snocL n).continuous.comp (Continuous.prodMk_right z)
  refine Continuous.integrable_of_hasCompactSupport
    (((hφ.continuous_fderiv (by simp)).comp h1).clm_apply continuous_const) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun w hw ↦ ?_
  simp [fderiv_of_notMem_tsupport ℝ (hR z w hw)]

theorem contDiff_push (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (push φ) := by
  obtain ⟨R, hR⟩ := exists_snoc_notMem hc
  have h := contDiffOn_convolution_right_with_param (μ := (volume : Measure ℂ)) (n := ⊤)
    (f := fun _ : ℂ ↦ (1 : ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ)
    (g := fun (z : Fin n → ℂ) (w : ℂ) ↦ φ (Fin.snoc z w)) isOpen_univ
    (isCompact_closedBall (0 : ℂ) R)
    (fun z w _ hw ↦ image_eq_zero_of_notMem_tsupport (hR z w hw)) (locallyIntegrable_const _)
    (contDiff_comp_snoc hφ).contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  have h2 := h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℂ))))
  convert h2 using 1
  ext z
  simp only [Function.comp_def, id, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply,
    one_smul, zero_sub, push]
  exact (integral_neg_eq_self (fun w ↦ φ (Fin.snoc z w)) volume).symm

theorem fderiv_push (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z v : Fin n → ℂ) :
    fderiv ℝ (push φ) z v = ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Fin.snoc v 0) := by
  obtain ⟨R, hR⟩ := exists_snoc_notMem hc
  have h1 : push φ = fun z ↦ ∫ w in Metric.closedBall (0 : ℂ) R, φ (Fin.snoc z w) := by
    ext z
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
      image_eq_zero_of_notMem_tsupport (hR z w hw)).symm
  have h2 := hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure ℂ)) (𝕜 := ℝ)
    (f := fun (z : Fin n → ℂ) (w : ℂ) ↦ φ (Fin.snoc z w)) (x₀ := z) Filter.univ_mem
    (isCompact_closedBall (0 : ℂ) R) measure_closedBall_lt_top.ne subset_rfl
    ((contDiff_comp_snoc hφ).of_le (by simp)).contDiffOn
  have h3 : ∀ w : ℂ, HasFDerivAt (fun z : Fin n → ℂ ↦ φ (Fin.snoc z w))
      ((fderiv ℝ φ (Fin.snoc z w)).comp ((snocL n).comp (ContinuousLinearMap.inl ℝ _ _))) z := by
    intro w
    have h4 : HasFDerivAt (fun z : Fin n → ℂ ↦ (Fin.snoc z w : Fin (n + 1) → ℂ))
        ((snocL n).comp (ContinuousLinearMap.inl ℝ _ _)) z := by
      have h5 := (snocL n).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
      simpa only [Function.comp_def, snocL_apply] using h5
    exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp z h4
  have h6 : ContinuousOn (fun w : ℂ ↦ fderiv ℝ (fun z : Fin n → ℂ ↦ φ (Fin.snoc z w)) z)
      (Metric.closedBall 0 R) := by
    have h7 : Continuous fun w : ℂ ↦ (Fin.snoc z w : Fin (n + 1) → ℂ) := by
      simpa only [Function.comp_def, snocL_apply] using
        (snocL n).continuous.comp (Continuous.prodMk_right z)
    simp only [fun w ↦ (h3 w).fderiv]
    exact (((hφ.continuous_fderiv (by simp)).comp h7).clm_comp continuous_const).continuousOn
  have h8 : ∫ w in Metric.closedBall (0 : ℂ) R, fderiv ℝ φ (Fin.snoc z w) (Fin.snoc v 0) =
      ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Fin.snoc v 0) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      fun w hw ↦ by simp [fderiv_of_notMem_tsupport ℝ (hR z w hw)]
  rw [h1, h2.fderiv, ContinuousLinearMap.integral_apply
    (h6.integrableOn_compact (isCompact_closedBall _ _)), ← h8]
  refine setIntegral_congr_fun measurableSet_closedBall fun w _ ↦ ?_
  simp only [(h3 w).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    snocL_apply]

theorem single_castSucc_eq_snoc (j : Fin n) (c : ℂ) :
    (Pi.single (Fin.castSucc j) c : Fin (n + 1) → ℂ) =
      Fin.snoc (Pi.single j c : Fin n → ℂ) 0 := by
  have h := Fin.snoc_init_self (Pi.single (Fin.castSucc j) c : Fin (n + 1) → ℂ)
  rw [init_single_castSucc] at h
  simpa using h.symm

/-- The integral of `∂φ/∂z̄_j` over a fibre. -/
theorem push_dzbar (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin (n + 1))
    (z : Fin n → ℂ) : push (dzbar j φ) z =
      ((∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single j 1)) +
        Complex.I * ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single j Complex.I)) / 2 := by
  have h1 := integrable_fderiv_snoc hφ hc z
  simp only [push, dzbar]
  rw [integral_div, integral_add (h1 _) ((h1 _).const_mul _), integral_const_mul]

theorem push_dzbar_castSucc (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin n) :
    push (dzbar (Fin.castSucc j) φ) = dzbar j (push φ) := by
  ext z
  rw [push_dzbar hφ hc, dzbar, fderiv_push hφ hc, fderiv_push hφ hc, single_castSucc_eq_snoc,
    single_castSucc_eq_snoc]

theorem push_dzbar_last (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    push (dzbar (Fin.last n) φ) = 0 := by
  have h : ∀ (z : Fin n → ℂ) (c : ℂ),
      ∫ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single (Fin.last n) c) = 0 := by
    intro z c
    have hs : ∀ w : ℂ, (snocL n) ((ContinuousLinearMap.inr ℝ (Fin n → ℂ) ℂ) w) =
        Pi.single (Fin.last n) w := by
      intro w
      rw [ContinuousLinearMap.inr_apply, snocL_apply]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    have h1 : ∀ w : ℂ, HasFDerivAt (fun w : ℂ ↦ φ (Fin.snoc z w))
        ((fderiv ℝ φ (Fin.snoc z w)).comp ((snocL n).comp (ContinuousLinearMap.inr ℝ _ _))) w := by
      intro w
      have h5 := (snocL n).hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) z w)
      simp only [Function.comp_def, snocL_apply] at h5
      exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp w h5
    have h2 : ∀ w : ℂ, fderiv ℝ φ (Fin.snoc z w) (Pi.single (Fin.last n) c) =
        fderiv ℝ (fun w : ℂ ↦ φ (Fin.snoc z w)) w c := by
      intro w
      rw [(h1 w).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hs]
    have h3 := integrable_fderiv_snoc hφ hc z (Pi.single (Fin.last n) c)
    obtain ⟨R, hR⟩ := exists_snoc_notMem hc
    have h4 : Integrable fun w : ℂ ↦ φ (Fin.snoc z w) :=
      ((contDiff_comp_snoc hφ).continuous.comp
        (Continuous.prodMk_right z)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun w hw ↦
          show φ (Fin.snoc z w) = 0 from image_eq_zero_of_notMem_tsupport (hR z w hw))
    simp only [h2] at h3 ⊢
    have h5 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure ℂ)) (f := fun _ : ℂ ↦ (1 : ℝ))
      (g := fun w : ℂ ↦ φ (Fin.snoc z w)) (v := c) (by simp) (by simpa using h3)
      (by simpa using h4) (fun _ _ ↦ differentiableAt_const _)
      fun w _ ↦ (h1 w).differentiableAt
    simpa using h5
  ext z
  rw [push_dzbar hφ hc, h, h]
  simp

theorem isTest_push (hφ : IsTest (dom (rhoUp ρ)) φ) : IsTest (dom ρ) (push φ) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hK : IsCompact ((fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ)) '' tsupport φ) :=
    h2.isCompact.image (initL n).continuous
  have h4 : ∀ z, z ∉ (fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ)) '' tsupport φ →
      push φ z = 0 := by
    intro z hz
    have h : ∀ w : ℂ, φ (Fin.snoc z w) = 0 := fun w ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨_, h, Fin.init_snoc _ _⟩
    simp [push, h]
  refine ⟨contDiff_push h1 h2, HasCompactSupport.intro hK h4, ?_⟩
  refine (closure_minimal (fun z hz ↦ ?_) hK.isClosed).trans (?_ : _ ⊆ dom ρ)
  · by_contra h
    exact hz (h4 z h)
  · rintro _ ⟨x, hx, rfl⟩
    have h : ρ (Fin.init x) + ‖x (Fin.last n)‖ ^ 2 < 0 := h3 hx
    exact show ρ (Fin.init x) < 0 by nlinarith [sq_nonneg ‖x (Fin.last n)‖]

/-- `push` is onto the test functions. -/
theorem exists_push_eq (hρ : IsDefining ρ) {ψ : (Fin n → ℂ) → ℂ} (hψ : IsTest (dom ρ) ψ) :
    ∃ φ, IsTest (dom (rhoUp ρ)) φ ∧ push φ = ψ := by
  obtain ⟨h1, h2, h3⟩ := hψ
  -- `-ρ ≥ ε` on the support of `ψ`
  obtain ⟨ε, hε, hε'⟩ : ∃ ε, 0 < ε ∧ ∀ z ∈ tsupport ψ, ε ≤ -ρ z := by
    rcases (tsupport ψ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := h2.isCompact.exists_isMinOn hne
        hρ.contDiff.continuous.neg.continuousOn
      exact ⟨-ρ z₀, neg_pos.2 (h3 hz₀), fun z hz ↦ hmin hz⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨√ε / 4, √ε / 2, by positivity, by linarith [Real.sqrt_pos.2 hε]⟩
  have hK : IsCompact (snocL n '' (tsupport ψ ×ˢ Metric.closedBall (0 : ℂ) (√ε / 2))) :=
    (h2.isCompact.prod (isCompact_closedBall _ _)).image (snocL n).continuous
  set φ : (Fin (n + 1) → ℂ) → ℂ := fun x ↦
    ψ (Fin.init x) * (χ.normed volume (x (Fin.last n)) : ℂ) with hφ
  have h4 : ∀ x, x ∉ snocL n '' (tsupport ψ ×ˢ Metric.closedBall (0 : ℂ) (√ε / 2)) →
      φ x = 0 := by
    intro x hx
    by_cases ha : Fin.init x ∈ tsupport ψ
    · have hb : x (Fin.last n) ∉ tsupport (χ.normed volume) := by
        rw [χ.tsupport_normed_eq]
        exact fun hb ↦ hx ⟨(Fin.init x, x (Fin.last n)), ⟨ha, hb⟩, by
          rw [snocL_apply, Fin.snoc_init_self]⟩
      simp [hφ, image_eq_zero_of_notMem_tsupport hb]
    · simp [hφ, image_eq_zero_of_notMem_tsupport ha]
  refine ⟨φ, ⟨?_, HasCompactSupport.intro hK h4, ?_⟩, ?_⟩
  · refine (h1.comp (initL n).contDiff).mul (Complex.ofRealCLM.contDiff.comp ?_)
    exact χ.contDiff_normed.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  · refine (closure_minimal (fun x hx ↦ ?_) hK.isClosed).trans (?_ : _ ⊆ dom (rhoUp ρ))
    · by_contra h
      exact hx (h4 x h)
    · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have h5 := hε' z hz
      have h6 : ‖w‖ ≤ √ε / 2 := by simpa using hw
      have h7 := Real.sq_sqrt hε.le
      have h8 : rhoUp ρ (snocL n (z, w)) = ρ z + ‖w‖ ^ 2 := by
        simp [rhoUp, snocL_apply]
      exact show rhoUp ρ (snocL n (z, w)) < 0 by
        rw [h8]
        nlinarith [norm_nonneg w, Real.sqrt_nonneg ε]
  · ext z
    simp only [push, hφ, Fin.init_snoc, Fin.snoc_last]
    rw [integral_const_mul, integral_complex_ofReal, χ.integral_normed]
    simp

/-- `volume_preserving_snoc` for integrals of functions on `ℂⁿ⁺¹`. -/
theorem integral_snoc (F : (Fin (n + 1) → ℂ) → ℂ) :
    ∫ x, F x = ∫ p : (Fin n → ℂ) × ℂ, F (Fin.snoc p.1 p.2) := by
  have hm : MeasurableEmbedding
      fun p : (Fin n → ℂ) × ℂ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℂ) := by
    convert (upEquiv (ρ := fun _ : Fin n → ℂ ↦ (0 : ℝ)) measurable_const).measurableEmbedding
      using 1
    ext p : 1
    simp [upEquiv_apply, fibreScale]
  exact ((volume_preserving_snoc n).integral_comp hm F).symm

/-- Fubini's theorem on `D̃` for a function of `z` times a test function. -/
theorem setIntegral_rhoUp_mul (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : LocallyIntegrableOn a (dom ρ)) (hφ : IsTest (dom (rhoUp ρ)) φ) :
    ∫ x in dom (rhoUp ρ), a (Fin.init x) * φ x = ∫ z in dom ρ, a z * push φ z := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hD : MeasurableSet (dom ρ) := measurableSet_dom hρ
  have hD' : MeasurableSet (dom (rhoUp ρ)) := measurableSet_dom hρ.rhoUp
  obtain ⟨R, hR⟩ := exists_snoc_notMem h2
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1.continuous
  set K : Set (Fin n → ℂ) := (fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ)) '' tsupport φ
  have hK : IsCompact K := h2.isCompact.image (initL n).continuous
  have hKD : K ⊆ dom ρ := by
    rintro _ ⟨x, hx, rfl⟩
    exact init_dom_of_mem (h3 hx)
  have hzero : ∀ z w, z ∉ K → φ (Fin.snoc z w) = 0 := fun z w hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨_, h, Fin.init_snoc _ _⟩
  have haK : Integrable (K.indicator a) :=
    (integrable_indicator_iff hK.measurableSet).2 (ha.integrableOn_compact_subset hKD hK)
  -- both sides are integrals of `K.indicator a (z) * φ (z, w)`
  have hL : ∫ x in dom (rhoUp ρ), a (Fin.init x) * φ x =
      ∫ x, K.indicator a (Fin.init x) * φ x := by
    rw [← integral_indicator hD']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [indicator_of_mem (h3 hx), indicator_of_mem (show Fin.init x ∈ K from ⟨x, hx, rfl⟩)]
    · simp [indicator, image_eq_zero_of_notMem_tsupport hx]
  have hRr : ∫ z in dom ρ, a z * push φ z = ∫ z, K.indicator a z * push φ z := by
    rw [← integral_indicator hD]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem (hKD hz), indicator_of_mem hz]
    · simp [indicator, push, hzero z _ hz]
  have hi : Integrable (fun p : (Fin n → ℂ) × ℂ ↦ K.indicator a p.1 * φ (Fin.snoc p.1 p.2)) := by
    have hB : Integrable ((Metric.closedBall (0 : ℂ) R).indicator fun _ ↦ C) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine (haK.norm.mul_prod hB).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact haK.aestronglyMeasurable.comp_fst.mul
        (contDiff_comp_snoc h1).continuous.aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hw : p.2 ∈ Metric.closedBall (0 : ℂ) R
      · rw [indicator_of_mem hw]
        exact hC _
      · rw [indicator_of_notMem hw, image_eq_zero_of_notMem_tsupport (hR _ _ hw), norm_zero]
  rw [hL, hRr, integral_snoc]
  simp only [Fin.init_snoc]
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp only [integral_const_mul]
  rfl

end CH
