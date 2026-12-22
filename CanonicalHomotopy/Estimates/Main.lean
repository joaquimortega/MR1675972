/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Integral
public import CanonicalHomotopy.Estimates.Kernel
public import CanonicalHomotopy.Estimates.Sphere

/-!
# The estimates (6.6) and (6.7) (task T5)

* `estimate66_kernel`: (6.6) for the integral operator with kernel (5.3) and measurable forms;
* `estimate66`, `estimate66_printed`: (6.6) for `K_α` on forms smooth up to the boundary, with the
  sharp exponent `ℓ + 1/2` and with the printed exponent `ℓ - 1/2`;
* `estimate67`: (6.7).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n p q : ℕ} {α κ ℓ δ : ℝ} {f : PQForm n}

theorem exists_mul_lintegral_kMaj_le (hδ : 0 < δ) (α κ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (ℓ - 1 / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_mul_lintegral_ball_le (α - 1 / 2 - κ) hδ
  refine ⟨C, hC, fun ℓ hℓ hα ζ hζ ↦ ?_⟩
  have hr : 0 < 1 - nsq ζ := by linarith
  have h1 := h ℓ (α - 1 / 2 - κ - ℓ) hℓ (by linarith) (by ring) ζ hζ
  have e : ∀ z : Fin n → ℂ, ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) =
      ENNReal.ofReal ((1 - nsq ζ) ^ (α - 1 - κ)) * ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (α - 1 / 2 - κ))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), kMaj,
      show -(n + (α - 1 / 2 - κ)) = 1 / 2 + κ - n - α by ring]
    congr 1
    ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hr]
  congr 3
  ring

private theorem measurable_kMaj (α κ : ℝ) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ kMaj n α κ p.2 p.1 := by
  unfold kMaj absASq bdot rhoBall nsq
  fun_prop

private theorem aemeasurable_kernel_integrand (α κ ℓ C : ℝ) {f : PQForm n}
    (hf : ∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) :
    AEMeasurable (Function.uncurry fun z ζ : Fin n → ℂ ↦
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) * ENNReal.ofReal (C * pqNrm f ζ))
      ((volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n)))) := by
  refine AEMeasurable.mul (Measurable.aemeasurable (Measurable.ennreal_ofReal ?_))
    (AEMeasurable.ennreal_ofReal (AEMeasurable.const_mul ?_ _))
  · refine Measurable.mul ?_ (measurable_kMaj α κ)
    unfold nsq
    fun_prop
  · exact (aemeasurable_pqNrm hf).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd

/-- (6.6) for the integral operator, uniformly for `ℓ → 0`. -/
theorem estimate66_kernel_uniform (hn : 0 < n) (hκ : κ = 0 ∨ κ = 1 / 2)
    (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ f : PQForm n,
      (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (fun I ↦ opKInt α (f I)) z) ≤
      ENNReal.ofReal C * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1 / 2) * pqNrm f z) := by
  rcases le_or_gt α 0 with hα | hα
  · exact ⟨0, le_rfl, fun ℓ _ _ ↦ by rcases hκ with rfl | rfl <;> linarith⟩
  obtain ⟨C₁, h1, H1⟩ := exists_pqNrm_opKInt_le hn hα hκ
  obtain ⟨C₂, h2, H2⟩ := exists_mul_lintegral_kMaj_le hδ α κ
  refine ⟨C₁ * C₂, mul_nonneg h1 h2, fun ℓ hℓ hαℓ f hf0 hfm ↦ ?_⟩
  set F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ≥0∞ := fun z ζ ↦
    ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) * ENNReal.ofReal (C₁ * pqNrm f ζ)
    with hF
  have hm : AEMeasurable (Function.uncurry F)
      ((volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n)))) :=
    aemeasurable_kernel_integrand α κ ℓ C₁ hfm
  have step1 : ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (fun I ↦ opKInt α (f I)) z) ≤
      ∫⁻ z in dom (rhoBall n), ∫⁻ ζ in dom (rhoBall n), F z ζ := by
    refine setLIntegral_mono' measurableSet_domBall fun z hz ↦ ?_
    have hz' := mem_dom_iff.1 hz
    have hs : 0 ≤ (1 - nsq z) ^ (ℓ - 1) := Real.rpow_nonneg (by linarith) _
    rw [ENNReal.ofReal_mul hs]
    refine (mul_le_mul_right (H1 f hf0 hfm z hz') _).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ζ ↦ ?_
    simp only [hF]
    rw [ENNReal.ofReal_mul hs, mul_assoc (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul' (mul_nonneg h1 (pqNrm_nonneg f ζ))]
    congr 2
    ring
  have step2 : ∀ ζ ∈ dom (rhoBall n), ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n), F z ζ ≤
      ENNReal.ofReal (C₁ * C₂) * ENNReal.ofReal ((1 - nsq ζ) ^ (ℓ - 1 / 2) * pqNrm f ζ) := by
    intro ζ hζ
    have hζ' := mem_dom_iff.1 hζ
    have hr : 0 ≤ (1 - nsq ζ) ^ (ℓ - 1 / 2) := Real.rpow_nonneg (by linarith) _
    simp only [hF]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    refine (mul_le_mul_left (H2 ℓ hℓ hαℓ ζ hζ') _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg h2 hr), ← ENNReal.ofReal_mul (mul_nonneg h1 h2)]
    congr 1
    ring
  refine (mul_le_mul_right step1 _).trans ?_
  rw [lintegral_lintegral_swap hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_domBall step2

/-- The exponent `κ` of the kernel majorant: `0` for `p = 0` and `1/2` otherwise. -/
private theorem exists_kappa (α δ : ℝ) (p : ℕ) :
    ∃ κ : ℝ, (κ = 0 ∨ κ = 1 / 2) ∧ (κ = 0 → p = 0) ∧
      ∀ ℓ : ℝ, ℓ + 1 / 2 + δ ≤ α → (p = 0 ∨ ℓ + 1 + δ ≤ α) → ℓ + 1 / 2 + κ + δ ≤ α := by
  by_cases h : p = 0
  · exact ⟨0, .inl rfl, fun _ ↦ h, fun ℓ h1 _ ↦ by linarith⟩
  · refine ⟨1 / 2, .inr rfl, fun h0 ↦ by norm_num at h0, fun ℓ _ h2 ↦ ?_⟩
    linarith [h2.resolve_left h]

private theorem pqNrm_mask_le (hf : IsBidegree p q f) (z : Fin n → ℂ) :
    pqNrm (fun I ↦ mask (f I)) z ≤ pqNrm f z := by
  by_cases hq : q = 0
  · have : (fun I ↦ mask (f I)) = (0 : ℂ) • f := by
      funext I J
      by_cases hJ : J = ∅
      · simp [mask, hJ]
      · have : f I J = 0 := hf I J (.inr (by rw [hq]; exact mt Finset.card_eq_zero.1 hJ))
        simp [mask, hJ, this]
    rw [this, pqNrm_smul, norm_zero, zero_mul]
    exact pqNrm_nonneg f z
  · rw [show (fun I ↦ mask (f I)) = f from funext fun I ↦ mask_eq (hf.apply_empty_right hq I)]

private theorem aestronglyMeasurable_mask (hf : PQSmooth f) (I J : Finset (Fin n)) :
    AEStronglyMeasurable (mask (f I) J) (volume.restrict (dom (rhoBall n))) :=
  ((SmoothUpTo.mask (hf I) J).continuousOn.mono subset_closure).aestronglyMeasurable
    measurableSet_domBall

/-- (6.6) with Lebesgue measure, uniformly for `ℓ → 0`. -/
theorem estimate66_uniform (hn : 0 < n) (hδ : 0 < δ) (p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + δ ≤ α → (p = 0 ∨ ℓ + 1 + δ ≤ α) →
      ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ℓ * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z := by
  rcases le_or_gt α 0 with hα | hα
  · exact ⟨0, le_rfl, fun ℓ _ _ _ ↦ by linarith⟩
  obtain ⟨κ, hκ, hκ0, hκα⟩ := exists_kappa α δ p
  obtain ⟨C, hC, H⟩ := estimate66_kernel_uniform (α := α) (κ := κ) hn hκ hδ
  refine ⟨C, hC, fun ℓ hℓ h1 h2 q f hf hpq ↦ ?_⟩
  set f' : PQForm n := fun I ↦ mask (f I) with hf'
  have hf0 : κ = 0 → ∀ I, I ≠ ∅ → f' I = 0 := by
    intro h I hI
    have : f I = 0 := funext fun J ↦
      hpq I J (.inl (by rw [hκ0 h]; exact mt Finset.card_eq_zero.1 hI))
    funext J
    simp [hf', mask, this]
  have hfm : ∀ I J, AEStronglyMeasurable (f' I J) (volume.restrict (dom (rhoBall n))) :=
    aestronglyMeasurable_mask hf
  have hae : ∀ᵐ z ∂volume.restrict (dom (rhoBall n)),
      pqNrm (opK α f) z = pqNrm (fun I ↦ opKInt α (f' I)) z := by
    filter_upwards [ae_all_iff.2 fun I ↦ ae_all_iff.2 fun J ↦ opK_ae_eq_opKInt hα hf I J]
      with z hz
    simp only [pqNrm]
    congr 2
    funext I J
    exact hz I J
  have h0 : ∀ a : ℝ, ∀ g : PQForm n, ∀ᵐ z ∂volume.restrict (dom (rhoBall n)),
      0 ≤ (1 - nsq z) ^ a * pqNrm g z := fun a g ↦
    (ae_restrict_mem measurableSet_domBall).mono fun z hz ↦ mul_nonneg
      (Real.rpow_nonneg (by linarith [mem_dom_iff.1 hz]) _) (pqNrm_nonneg g z)
  have i1 := integrableOn_rpow_mul_pqNrm (n := n) (a := ℓ - 1) (by linarith) (pqSmooth_opK α f)
  have i2 := integrableOn_rpow_mul_pqNrm (n := n) (a := ℓ - 1 / 2) (by linarith) hf
  simp only [neg_rhoBall] at i1 i2 ⊢
  have hb := integral_nonneg_of_ae (h0 (ℓ - 1 / 2) f)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hb), ENNReal.ofReal_mul hℓ.le,
    ENNReal.ofReal_mul hC, ofReal_integral_eq_lintegral_ofReal i1 (h0 _ _),
    ofReal_integral_eq_lintegral_ofReal i2 (h0 _ _)]
  have e : ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (opK α f) z) =
      ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (fun I ↦ opKInt α (f' I)) z) :=
    lintegral_congr_ae (hae.mono fun z hz ↦ by simp only [hz])
  rw [e]
  refine (H ℓ hℓ (hκα ℓ h1 h2) f' hf0 hfm).trans (mul_le_mul_right ?_ _)
  refine setLIntegral_mono' measurableSet_domBall fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (pqNrm_mask_le hpq z)
    (Real.rpow_nonneg (by linarith [mem_dom_iff.1 hz]) _)

private theorem exists_delta (hα : ℓ + 1 / 2 < α) (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ℓ + 1 / 2 + δ ≤ α ∧ (p = 0 ∨ ℓ + 1 + δ ≤ α) := by
  by_cases h : p = 0
  · exact ⟨α - (ℓ + 1 / 2), by linarith, by linarith, .inl h⟩
  · have := hp.resolve_left h
    exact ⟨α - (ℓ + 1), by linarith, by linarith, .inr (by linarith)⟩

/-- (6.6) with Lebesgue measure. -/
theorem estimate66_volume (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_delta hα hp
  obtain ⟨C, hC, h⟩ := estimate66_uniform (α := α) hn hδ p
  refine ⟨C / ℓ, div_nonneg hC hℓ.le, fun q f hf hpq ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hℓ]
  exact h ℓ hℓ h1 h2 q f hf hpq

private theorem measurable_density (n : ℕ) :
    Measurable fun z : Fin n → ℂ ↦ ENNReal.ofReal (2 ^ n / -rhoBall n z) := by
  unfold rhoBall
  fun_prop

private theorem density_mul_rpow {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) (a x : ℝ) :
    2 ^ n / -rhoBall n z * ((-rhoBall n z) ^ a * x) =
      2 ^ n * ((-rhoBall n z) ^ (a - 1) * x) := by
  have h : 0 < -rhoBall n z := neg_pos.2 hz
  rw [Real.rpow_sub_one h.ne']
  ring

private theorem lintegral_omegaVolume (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ a * g z) ∂omegaVolume n =
      ENNReal.ofReal (2 ^ n) *
        ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (a - 1) * g z) := by
  rw [omegaVolume, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_density n)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_domBall fun z hz ↦ ?_
  have h : 0 < -rhoBall n z := neg_pos.2 hz
  simp only [Pi.mul_apply, ← neg_rhoBall]
  rw [← ENNReal.ofReal_mul (div_nonneg (by positivity) h.le),
    ← ENNReal.ofReal_mul (by positivity), density_mul_rpow hz]

theorem integral_omegaVolume (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    ∫ z, (-rhoBall n z) ^ a * g z ∂omegaVolume n =
      2 ^ n * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (a - 1) * g z := by
  rw [omegaVolume, integral_withDensity_eq_integral_toReal_smul (measurable_density n)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_domBall fun z hz ↦ ?_
  have h : 0 < -rhoBall n z := neg_pos.2 hz
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) h.le), density_mul_rpow hz]

theorem integrable_omegaVolume_iff (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    Integrable (fun z ↦ (-rhoBall n z) ^ a * g z) (omegaVolume n) ↔
      IntegrableOn (fun z ↦ (-rhoBall n z) ^ (a - 1) * g z) (dom (rhoBall n)) := by
  rw [omegaVolume, integrable_withDensity_iff_integrable_smul' (measurable_density n)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn,
    ← integrable_const_mul_iff (c := (2 : ℝ) ^ n) (isUnit_iff_ne_zero.2 (by positivity))
      fun z ↦ (-rhoBall n z) ^ (a - 1) * g z]
  refine integrable_congr ((ae_restrict_mem measurableSet_domBall).mono fun z hz ↦ ?_)
  have h : 0 < -rhoBall n z := neg_pos.2 hz
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) h.le), density_mul_rpow hz]

end CH.Kernel

namespace CH

open Kernel

variable {n p : ℕ} {α ℓ : ℝ}

/-- **(6.6)** for the integral operator with kernel (5.3), which is defined for every measurable
form. For `p = 0` the hypothesis `ℓ + 1 < α` is not needed. If the right side is infinite nothing is
claimed. Where the integral does not converge `opKInt` is `0`; if the right side is finite it
converges absolutely for almost every `z` (not part of the statement). The paper has `q ≥ 1`; for
`q = 0` the left side is `0`. -/
theorem estimate66_kernel (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), IsBidegree p q f →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ ℓ * pqNrm (fun I ↦ opKInt α (f I)) z)
          ∂omegaVolume n ≤
        ENNReal.ofReal C *
          ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z) ∂omegaVolume n := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_delta hα hp
  obtain ⟨κ, hκ, hκ0, hκα⟩ := exists_kappa α δ p
  obtain ⟨C, hC, H⟩ := estimate66_kernel_uniform (α := α) (κ := κ) hn hκ hδ
  refine ⟨C / ℓ, div_nonneg hC hℓ.le, fun q f hpq hfm ↦ ?_⟩
  have hf0 : κ = 0 → ∀ I, I ≠ ∅ → f I = 0 := fun h I hI ↦ funext fun J ↦
    hpq I J (.inl (by rw [hκ0 h]; exact mt Finset.card_eq_zero.1 hI))
  have h := H ℓ hℓ (hκα ℓ h1 h2) f hf0 hfm
  rw [lintegral_omegaVolume, lintegral_omegaVolume,
    show ℓ + 1 / 2 - 1 = ℓ - 1 / 2 by ring, mul_left_comm (ENNReal.ofReal (C / ℓ))]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hℓ).ne' ENNReal.ofReal_ne_top,
    ← mul_assoc, ← ENNReal.ofReal_mul hℓ.le, mul_div_cancel₀ _ hℓ.ne']
  exact h

/-- **(6.6)**: `∫ (1-|z|²)^ℓ |K_α f| dV ≤ C ∫ (1-|z|²)^{ℓ+1/2} |f| dV` for `(p,q)`-forms smooth up
to the boundary. The exponent `ℓ - 1/2` of the paper is a misprint, or a weaker statement
(`estimate66_printed`; NOTEBOOK N-108). Both integrands are integrable
(`CH.Kernel.integrable_omegaVolume_iff`, `CH.Kernel.integrableOn_rpow_mul_pqNrm`). The paper has
`q ≥ 1`; for `q = 0` the left side is `0`. -/
theorem estimate66 (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α) (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z ∂omegaVolume n := by
  obtain ⟨C, hC, h⟩ := estimate66_volume (p := p) (α := α) hn hℓ hα hp
  refine ⟨C, hC, fun q f hf hpq ↦ ?_⟩
  rw [integral_omegaVolume, integral_omegaVolume, show ℓ + 1 / 2 - 1 = ℓ - 1 / 2 by ring,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h q f hf hpq) (by positivity)

/-- **(6.6)** as printed. The integral on the right may diverge for `ℓ ≤ 1/2`; then nothing is
claimed. The paper has `q ≥ 1`; for `q = 0` the left side is `0`. -/
theorem estimate66_printed (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      Integrable (fun z ↦ (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z) (omegaVolume n) →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z ∂omegaVolume n := by
  obtain ⟨C, hC, h⟩ := estimate66 (p := p) (α := α) hn hℓ hα hp
  refine ⟨C, hC, fun q f hf hpq hi ↦ (h q f hf hpq).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have i : Integrable (fun z ↦ (-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z) (omegaVolume n) :=
    (integrable_omegaVolume_iff _ _).2 (integrableOn_rpow_mul_pqNrm (by linarith) hf)
  have hd : ∀ᵐ z ∂omegaVolume n, z ∈ dom (rhoBall n) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_domBall)
  refine integral_mono_ae i hi (hd.mono fun z hz ↦ ?_)
  have hz0 : 0 < -rhoBall n z := neg_pos.2 hz
  have hz1 : -rhoBall n z ≤ 1 := (le_max_left _ _).trans (rp_le_one z)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith)) (pqNrm_nonneg f z)

/-- **(6.7)**: `∫_{∂𝔹} |K_α f| dσ ≤ C ∫_𝔹 (1-|z|²)^{-1/2} |f| dm`, `dm` Lebesgue measure, for
`(p,q)`-forms smooth up to the boundary. The two measures are interchanged in the paper (NOTEBOOK
N-109). `K_α f` is smooth on the closed ball (`pqSmooth_opK`), so its boundary values are literal;
both integrands are integrable (`CH.Kernel.integrable_sphereMeasure`,
`CH.Kernel.integrableOn_rpow_mul_pqNrm`). The paper has `q ≥ 1`; for `q = 0` the left side is `0`.
-/
theorem estimate67 (hn : 0 < n) (hα : 1 / 2 < α) (hp : p = 0 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, pqNrm (opK α f) z ∂sphereMeasure n ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm f z := by
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + 1 / 2 + δ ≤ α ∧ (p = 0 ∨ δ + 1 + δ ≤ α) := by
    by_cases h : p = 0
    · exact ⟨(α - 1 / 2) / 2, by linarith, by linarith, .inl h⟩
    · have := hp.resolve_left h
      exact ⟨(α - 1) / 2, by linarith, by linarith, .inr (by linarith)⟩
  obtain ⟨C, hC, h⟩ := estimate66_uniform (α := α) hn hδ p
  refine ⟨2 * C, by positivity, fun q f hf hpq ↦ ?_⟩
  refine le_of_tendsto (tendsto_integral_sphereMeasure
    (continuousOn_pqNrm (pqSmooth_opK α f))) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ℓ hℓ
  have h3 := h ℓ hℓ.1 (by linarith [hℓ.2]) (h2.imp id fun h ↦ by linarith [hℓ.2]) q f hf hpq
  have h4 : ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z ≤
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm f z := by
    refine setIntegral_mono_on (integrableOn_rpow_mul_pqNrm (by linarith [hℓ.1]) hf)
      (integrableOn_rpow_mul_pqNrm (by norm_num) hf) measurableSet_domBall fun z hz ↦ ?_
    have hz0 : 0 < -rhoBall n z := neg_pos.2 hz
    have hz1 : -rhoBall n z ≤ 1 := (le_max_left _ _).trans (rp_le_one z)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith [hℓ.1])) (pqNrm_nonneg f z)
  simp_rw [← neg_rhoBall]
  linarith [mul_le_mul_of_nonneg_left h4 hC]

end CH
