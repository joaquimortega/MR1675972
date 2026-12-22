/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# The fibration of `{ρ(z) + |w|² < 0}` over `{ρ < 0}`

The map `(z, τ) ↦ (z, √(-ρ(z)) τ)` from `D × 𝔻` onto `D̃ = {ρ(z) + |w|² < 0}` has Jacobian `-ρ(z)`.
The statement is a `MeasurePreserving` measurable equivalence, so that measurability, integrability
and integrals on `D̃` are all read on `D × 𝔻`; see `blueprint/M09_UpDown.md`, section 1.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ComplexConjugate ENNReal Pointwise

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-- `√(-ρ)` on `{ρ < 0}`, extended by `1`. -/
def fibreScale (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ := if ρ z < 0 then √(-ρ z) else 1

theorem fibreScale_of_neg {z : Fin n → ℂ} (hz : ρ z < 0) : fibreScale ρ z = √(-ρ z) :=
  ite_eq_left hz

theorem fibreScale_pos (z : Fin n → ℂ) : 0 < fibreScale ρ z := by
  unfold fibreScale
  split_ifs with h
  · exact Real.sqrt_pos.2 (by linarith)
  · exact one_pos

theorem measurable_fibreScale (hρ : Measurable ρ) : Measurable (fibreScale ρ) :=
  Measurable.ite (measurableSet_lt hρ measurable_const) (hρ.neg.sqrt) measurable_const

/-- The change of variables `(z, τ) ↦ (z, √(-ρ(z)) τ)`, as a measurable equivalence. -/
def upEquiv (hρ : Measurable ρ) : ((Fin n → ℂ) × ℂ) ≃ᵐ (Fin (n + 1) → ℂ) where
  toFun p := Fin.snoc p.1 ((fibreScale ρ p.1 : ℂ) * p.2)
  invFun x := (Fin.init x, x (Fin.last n) / (fibreScale ρ (Fin.init x) : ℂ))
  left_inv p := by
    have h : (fibreScale ρ p.1 : ℂ) ≠ 0 := by exact_mod_cast (fibreScale_pos p.1).ne'
    simp [Fin.init_snoc, h]
  right_inv x := by
    have h : (fibreScale ρ (Fin.init x) : ℂ) ≠ 0 := by
      exact_mod_cast (fibreScale_pos (Fin.init x)).ne'
    simp [mul_div_cancel₀, h, Fin.snoc_init_self]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h : Measurable fun p : (Fin n → ℂ) × ℂ ↦ (fibreScale ρ p.1 : ℂ) * p.2 :=
        (Complex.measurable_ofReal.comp
          ((measurable_fibreScale hρ).comp measurable_fst)).mul measurable_snd
      simpa using h
    · have h : Measurable fun p : (Fin n → ℂ) × ℂ ↦ p.1 j :=
        (measurable_pi_apply j).comp measurable_fst
      simpa using h
  measurable_invFun := by
    have h : Measurable fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ) :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc
    exact h.prodMk ((measurable_pi_apply _).div
      (Complex.measurable_ofReal.comp ((measurable_fibreScale hρ).comp h)))

theorem upEquiv_apply (hρ : Measurable ρ) (p : (Fin n → ℂ) × ℂ) :
    upEquiv hρ p = Fin.snoc p.1 ((fibreScale ρ p.1 : ℂ) * p.2) := rfl

theorem upEquiv_of_neg (hρ : Measurable ρ) {z : Fin n → ℂ} (hz : ρ z < 0) (τ : ℂ) :
    upEquiv hρ (z, τ) = Fin.snoc z ((√(-ρ z) : ℂ) * τ) := by
  simp [upEquiv_apply, fibreScale_of_neg hz]

/-- `ρ̃(z, √(-ρ(z)) τ) = ρ(z) (1 - |τ|²)`. -/
theorem rhoUp_snoc_sqrt {z : Fin n → ℂ} (hz : ρ z < 0) (τ : ℂ) :
    rhoUp ρ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = ρ z * (1 - ‖τ‖ ^ 2) := by
  have h : √(-ρ z) ^ 2 = -ρ z := Real.sq_sqrt (by linarith)
  simp only [rhoUp, Fin.init_snoc, Fin.snoc_last, norm_mul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs, h]
  ring

/-- `(z, √(-ρ(z)) τ)` lies in `D̃` for `z` in `D` and `|τ| < 1`. -/
theorem rhoUp_snoc_sqrt_neg {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    rhoUp ρ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) < 0 := by
  rw [rhoUp_snoc_sqrt hz τ]
  exact mul_neg_of_neg_of_pos hz (by nlinarith [norm_nonneg τ])

/-- Lebesgue measure on `ℂⁿ⁺¹` as a product, the last coordinate being the second factor. -/
theorem volume_preserving_snoc (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℂ) × ℂ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℂ)) := by
  have h := ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).symm).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℂ)))
      (ν := (volume : Measure ℂ)))
  convert h using 1
  · ext p i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [MeasurableEquiv.piFinSuccAbove]
    · simp [MeasurableEquiv.piFinSuccAbove]

/-- The source measure of the change of variables. -/
def upMeasure (ρ : (Fin n → ℂ) → ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  ((volume.restrict (dom ρ)).withDensity fun z ↦ ENNReal.ofReal (-ρ z)).prod
    (volume.restrict (ball (0 : ℂ) 1))

/-- The section of `D̃` over `z`, scaled. -/
theorem volume_fibre (hρ : Measurable ρ) {s : Set (Fin (n + 1) → ℂ)} (z : Fin n → ℂ)
    (hz : ρ z < 0) :
    volume {w : ℂ | (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ s ∩ dom (rhoUp ρ)} =
      ENNReal.ofReal (-ρ z) *
        volume ({τ : ℂ | upEquiv hρ (z, τ) ∈ s} ∩ ball 0 1) := by
  have hr : 0 < √(-ρ z) := Real.sqrt_pos.2 (by linarith)
  have hr' : (√(-ρ z) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hset : {w : ℂ | (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ s ∩ dom (rhoUp ρ)} =
      √(-ρ z) • ({τ : ℂ | upEquiv hρ (z, τ) ∈ s} ∩ ball 0 1) := by
    ext w
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    have hw : w = (√(-ρ z) : ℂ) * ((√(-ρ z))⁻¹ • w) := by
      rw [Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hr']
    generalize (√(-ρ z))⁻¹ • w = τ at hw
    subst hw
    have h1 : (Fin.snoc z ((√(-ρ z) : ℂ) * τ) ∈ dom (rhoUp ρ)) ↔ ‖τ‖ < 1 := by
      change rhoUp ρ _ < 0 ↔ _
      rw [rhoUp_snoc_sqrt hz, ← sq_lt_one_iff₀ (norm_nonneg _)]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    simp only [mem_ofPred_eq, mem_inter_iff, upEquiv_of_neg hρ hz, mem_ball_zero_iff]
    exact and_congr_right fun _ ↦ h1
  rw [hset, Measure.addHaar_smul]
  congr 2
  rw [Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (by linarith)]

/-- **The change of variables** `w = √(-ρ(z)) τ`. -/
theorem measurePreserving_upEquiv (hρ : Measurable ρ) :
    MeasurePreserving (upEquiv hρ) (upMeasure ρ) (volume.restrict (dom (rhoUp ρ))) := by
  have hD : MeasurableSet (dom ρ) := measurableSet_lt hρ measurable_const
  have hinit : Measurable fun x : Fin (n + 1) → ℂ ↦ (Fin.init x : Fin n → ℂ) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc
  have hD' : MeasurableSet (dom (rhoUp ρ)) :=
    measurableSet_lt ((hρ.comp hinit).add ((measurable_pi_apply _).norm.pow_const 2))
      measurable_const
  refine ⟨(upEquiv hρ).measurable, Measure.ext fun s hs ↦ ?_⟩
  have hs' := (upEquiv hρ).measurable hs
  rw [Measure.map_apply (upEquiv hρ).measurable hs, upMeasure, Measure.prod_apply hs',
    lintegral_withDensity_eq_lintegral_mul _ (f := fun z ↦ ENNReal.ofReal (-ρ z))
      hρ.neg.ennreal_ofReal
      (measurable_measure_prodMk_left hs'), Measure.restrict_apply hs,
    ← (volume_preserving_snoc n).measure_preimage (hs.inter hD').nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply ((volume_preserving_snoc n).measurable
      (hs.inter hD')), ← lintegral_indicator hD]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : ρ z < 0
  · rw [indicator_of_mem (show z ∈ dom ρ from hz), Pi.mul_apply,
      Measure.restrict_apply (measurable_prodMk_left hs')]
    exact (volume_fibre hρ z hz).symm
  · rw [indicator_of_notMem (show z ∉ dom ρ from hz), eq_comm]
    refine measure_mono_null (t := ∅) (fun w hw ↦ hz ?_) measure_empty
    have h : rhoUp ρ (Fin.snoc z w) < 0 := hw.2
    simp only [rhoUp, Fin.init_snoc, Fin.snoc_last] at h
    nlinarith [sq_nonneg ‖w‖]

/-! ## The weight on the disc -/

/-- One-variable integral behind `integral_disk`. -/
theorem integral_disk_aux {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun y : ℝ ↦ y * (1 - y ^ 2) ^ (β - 1)) (Ioo 0 1) ∧
      ∫ y in Ioo (0 : ℝ) 1, y * (1 - y ^ 2) ^ (β - 1) = 1 / (2 * β) := by
  have hc : ContinuousOn (fun y : ℝ ↦ -(1 - y ^ 2) ^ β / (2 * β)) (Icc 0 1) := by
    refine ((ContinuousOn.rpow_const (by fun_prop) fun y _ ↦ Or.inr hβ.le).neg).div_const _
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -(1 - y ^ 2) ^ β / (2 * β)) (y * (1 - y ^ 2) ^ (β - 1)) y := by
    intro y hy
    have h0 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 1
    refine ((h1.rpow_const (p := β) (Or.inl h0.ne')).neg.div_const (2 * β)).congr_deriv ?_
    field_simp
  have hpos : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ y * (1 - y ^ 2) ^ (β - 1) := fun y hy ↦
    mul_nonneg hy.1.le (Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hpos
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi)]
  simp only [one_pow, sub_self, Real.zero_rpow hβ.ne', neg_zero, zero_div, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.one_rpow, zero_sub]
  ring

/-- `∫_{|τ| < 1} (1 - |τ|²)^{β-1} dτ = π/β`, with integrability. -/
theorem integral_disk {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun τ : ℂ ↦ (1 - ‖τ‖ ^ 2) ^ (β - 1)) (ball 0 1) ∧
      ∫ τ in ball (0 : ℂ) 1, (1 - ‖τ‖ ^ 2) ^ (β - 1) = Real.pi / β := by
  obtain ⟨h1, h2⟩ := integral_disk_aux hβ
  set F : ℝ → ℝ := (Iio 1).indicator fun y ↦ (1 - y ^ 2) ^ (β - 1)
  have hF : (ball (0 : ℂ) 1).indicator (fun τ : ℂ ↦ (1 - ‖τ‖ ^ 2) ^ (β - 1)) = fun τ ↦ F ‖τ‖ := by
    ext τ
    by_cases h : ‖τ‖ < 1 <;> simp [F, indicator, h]
  have hG : ∀ y : ℝ, y ^ (Module.finrank ℝ ℂ - 1) • F y =
      (Iio 1).indicator (fun y ↦ y * (1 - y ^ 2) ^ (β - 1)) y := by
    intro y
    by_cases h : y < 1 <;> simp [F, indicator, h]
  have hI : Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 := rfl
  constructor
  · refine (integrableOn_fun_norm_addHaar volume (f := fun y ↦ (1 - y ^ 2) ^ (β - 1))).2 ?_
    simpa using h1
  · rw [← integral_indicator measurableSet_ball, hF, integral_fun_norm_addHaar]
    simp_rw [hG]
    rw [setIntegral_indicator measurableSet_Iio, hI, h2, Measure.real, Complex.volume_ball]
    simp
    field_simp

/-- The probability measure `(α-1)/π (1 - |τ|²)^{α-2} dτ` on the unit disc, for `α > 1`. -/
def diskMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity fun τ ↦
    ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2))

theorem measurable_diskWeight (α : ℝ) :
    Measurable fun τ : ℂ ↦ (α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2) := by
  fun_prop

theorem isProbabilityMeasure_diskMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (diskMeasure α) := by
  obtain ⟨h1, h2⟩ := integral_disk (β := α - 1) (by linarith)
  rw [show α - 1 - 1 = α - 2 by ring] at h1 h2
  have h0 : 0 < α - 1 := by linarith
  constructor
  rw [diskMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h1.const_mul _), integral_const_mul, h2]
  · rw [div_mul_div_cancel₀ Real.pi_ne_zero, div_self h0.ne', ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_ball] with τ hτ
    have : ‖τ‖ < 1 := by simpa using hτ
    exact mul_nonneg (div_nonneg h0.le Real.pi_pos.le)
      (Real.rpow_nonneg (by nlinarith [norm_nonneg τ]) _)

/-- Integrals against `diskMeasure`. No integrability is needed. -/
theorem integral_diskMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (hα : 1 < α) (F : ℂ → E) : ∫ τ, F τ ∂diskMeasure α =
      ∫ τ in ball (0 : ℂ) 1, ((α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • F τ := by
  rw [diskMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_diskWeight α).ennreal_ofReal (by simp)]
  refine setIntegral_congr_fun measurableSet_ball fun τ hτ ↦ ?_
  have : ‖τ‖ < 1 := by simpa using hτ
  rw [ENNReal.toReal_ofReal]
  exact mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le)
    (Real.rpow_nonneg (by nlinarith [norm_nonneg τ]) _)

/-! ## Transfer of integrals from `D̃` to `D × 𝔻` -/

/-- The product measure `dz ⊗ (α-1)/π (1 - |τ|²)^{α-2} dτ` on `D × 𝔻`. -/
def upProd (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  (volume.restrict (dom ρ)).prod (diskMeasure α)

/-- `D × 𝔻` carries both `upMeasure` and `upProd`. -/
theorem upMeasure_eq (hρ : Measurable ρ) : upMeasure ρ =
    ((volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))).withDensity
      fun p ↦ ENNReal.ofReal (-ρ p.1) := by
  rw [upMeasure, prod_withDensity_left (f := fun z ↦ ENNReal.ofReal (-ρ z))
    hρ.neg.ennreal_ofReal]

theorem upProd_eq (α : ℝ) : upProd ρ α =
    ((volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))).withDensity
      fun p ↦ ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2)) := by
  rw [upProd, diskMeasure, prod_withDensity_right (measurable_diskWeight α).ennreal_ofReal]

/-- Almost every point of `D × 𝔻` is in `D × 𝔻`. -/
theorem ae_mem_upBase (hρ : Measurable ρ) :
    ∀ᵐ p ∂(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1)),
      ρ p.1 < 0 ∧ ‖p.2‖ < 1 := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((measurableSet_lt hρ measurable_const).prod
    measurableSet_ball)] with p hp
  exact ⟨hp.1, by simpa using hp.2⟩

/-- The weight of `upProd` is positive on `D × 𝔻`. -/
theorem diskWeight_pos {α : ℝ} (hα : 1 < α) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    0 < (α - 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2) :=
  mul_pos (div_pos (by linarith) Real.pi_pos)
    (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg τ]) _)

/-- `upEquiv` is the explicit map almost everywhere. -/
theorem comp_upEquiv_ae {E : Type*} (hρ : Measurable ρ) (F : (Fin (n + 1) → ℂ) → E) :
    F ∘ upEquiv hρ =ᵐ[(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))]
      fun p ↦ F (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2)) := by
  filter_upwards [ae_mem_upBase hρ] with p hp
  exact congrArg F (upEquiv_of_neg hρ hp.1 p.2)

/-- Measurability on `D̃` is read on `D × 𝔻`. -/
theorem aestronglyMeasurable_domUp {E : Type*} [NormedAddCommGroup E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) (F : (Fin (n + 1) → ℂ) → E) :
    AEStronglyMeasurable F (volume.restrict (dom (rhoUp ρ))) ↔
      AEStronglyMeasurable (fun p ↦ F (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))) (upProd ρ α) := by
  have key : ∀ (w : (Fin n → ℂ) × ℂ → ℝ), Measurable w →
      (∀ p : (Fin n → ℂ) × ℂ, ρ p.1 < 0 → ‖p.2‖ < 1 → 0 < w p) →
      ∀ G : (Fin n → ℂ) × ℂ → E,
      (AEStronglyMeasurable G (((volume.restrict (dom ρ)).prod
        (volume.restrict (ball (0 : ℂ) 1))).withDensity fun p ↦ ENNReal.ofReal (w p)) ↔
      AEStronglyMeasurable G ((volume.restrict (dom ρ)).prod
        (volume.restrict (ball (0 : ℂ) 1)))) := by
    intro w hw hpos G
    refine ⟨fun h ↦ h.mono_ac (withDensity_absolutelyContinuous' hw.ennreal_ofReal.aemeasurable ?_),
      fun h ↦ h.mono_ac (withDensity_absolutelyContinuous _ _)⟩
    filter_upwards [ae_mem_upBase hρ] with p hp
    simpa using hpos p hp.1 hp.2
  rw [← (measurePreserving_upEquiv hρ).aestronglyMeasurable_comp_iff
    (upEquiv hρ).measurableEmbedding, upMeasure_eq hρ, upProd_eq,
    key (fun p ↦ -ρ p.1) (hρ.neg.comp measurable_fst) (fun p h _ ↦ by linarith),
    key (fun p ↦ (α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2))
      ((measurable_diskWeight α).comp measurable_snd) (fun p _ h ↦ diskWeight_pos hα h)]
  exact aestronglyMeasurable_congr (comp_upEquiv_ae hρ F)

/-- The densities agree almost everywhere, up to the constant `2π/(α-1)`. -/
theorem upDensity_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    (fun p ↦ (ENNReal.ofReal (-ρ p.1)).toReal • (F ∘ upEquiv hρ) p)
      =ᵐ[(volume.restrict (dom ρ)).prod (volume.restrict (ball (0 : ℂ) 1))]
    fun p ↦ (2 * Real.pi / (α - 1)) •
      (ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2))).toReal • H p := by
  filter_upwards [ae_mem_upBase hρ, comp_upEquiv_ae hρ F] with p hp hF
  have h0 : α - 1 ≠ 0 := by linarith
  rw [hF, ENNReal.toReal_ofReal (by linarith [hp.1]),
    ENNReal.toReal_ofReal (diskWeight_pos hα hp.2).le, h p.1 p.2 hp.1 hp.2, smul_smul]
  congr 1
  field_simp

/-- Integrability on `D̃` is read on `D × 𝔻`; `H` is the integrand there. -/
theorem integrableOn_domUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    IntegrableOn F (dom (rhoUp ρ)) ↔ Integrable H (upProd ρ α) := by
  have hm1 : Measurable fun p : (Fin n → ℂ) × ℂ ↦ ENNReal.ofReal (-ρ p.1) :=
    (hρ.neg.comp measurable_fst).ennreal_ofReal
  have hm2 : Measurable fun p : (Fin n → ℂ) × ℂ ↦
      ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2)) :=
    ((measurable_diskWeight α).comp measurable_snd).ennreal_ofReal
  have hc : 2 * Real.pi / (α - 1) ≠ 0 :=
    div_ne_zero (by positivity) (by linarith)
  rw [IntegrableOn, ← (measurePreserving_upEquiv hρ).integrable_comp_emb
    (upEquiv hρ).measurableEmbedding, upMeasure_eq hρ, upProd_eq,
    integrable_withDensity_iff_integrable_smul' hm1 (by simp),
    integrable_congr (upDensity_ae hρ hα h), integrable_fun_smul_iff hc,
    integrable_withDensity_iff_integrable_smul' hm2 (by simp)]

/-- Integrals on `D̃` are read on `D × 𝔻`; no integrability is needed. -/
theorem integral_domUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : Measurable ρ) {α : ℝ} (hα : 1 < α) {F : (Fin (n + 1) → ℂ) → E}
    {H : (Fin n → ℂ) × ℂ → E} (h : ∀ z τ, ρ z < 0 → ‖τ‖ < 1 →
      (-ρ z) • F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) = (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) • H (z, τ)) :
    ∫ x in dom (rhoUp ρ), F x = (2 * Real.pi / (α - 1)) • ∫ p, H p ∂upProd ρ α := by
  have hm1 : Measurable fun p : (Fin n → ℂ) × ℂ ↦ ENNReal.ofReal (-ρ p.1) :=
    (hρ.neg.comp measurable_fst).ennreal_ofReal
  have hm2 : Measurable fun p : (Fin n → ℂ) × ℂ ↦
      ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖p.2‖ ^ 2) ^ (α - 2)) :=
    ((measurable_diskWeight α).comp measurable_snd).ennreal_ofReal
  rw [← (measurePreserving_upEquiv hρ).integral_comp (upEquiv hρ).measurableEmbedding,
    upMeasure_eq hρ, upProd_eq,
    integral_withDensity_eq_integral_toReal_smul hm1 (by simp),
    integral_withDensity_eq_integral_toReal_smul hm2 (by simp),
    ← integral_smul]
  exact integral_congr_ae (upDensity_ae hρ hα h)

end CH
