/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

/-!
# The surface measure of the sphere (task T4)

The total mass, and `2ℓ ∫ (1-|z|²)^{ℓ-1} F dm → ∫ F dσ` as `ℓ → 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

open scoped Pointwise

namespace CH.Kernel

variable {n : ℕ}

/-- `z ↦ z/|z|`, Euclidean length; `0 ↦ 0`. -/
noncomputable def proj (z : Fin n → ℂ) : Fin n → ℂ := ((√(nsq z))⁻¹ : ℝ) • z

theorem sphereMeasure_eq (n : ℕ) : sphereMeasure n =
    (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map proj := rfl

private theorem nsq_proj_le (z : Fin n → ℂ) : nsq (proj z) ≤ 1 := by
  have h : nsq (proj z) = (√(nsq z))⁻¹ ^ 2 * nsq z := CH.nsq_smul _ z
  rw [h, inv_pow, Real.sq_sqrt (nsq_nonneg z)]
  exact inv_mul_le_one

theorem measurable_proj : Measurable (proj (n := n)) := by
  have h : Measurable (nsq (n := n)) := continuous_nsq.measurable
  exact h.sqrt.inv.smul measurable_id

theorem nsq_proj {z : Fin n → ℂ} (hz : z ≠ 0) : nsq (proj z) = 1 := by
  have h : 0 < nsq z := nsq_pos hz
  have e : nsq (proj z) = (√(nsq z))⁻¹ ^ 2 * nsq z := CH.nsq_smul _ z
  rw [e, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem proj_smul {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) : proj (t • z) = proj z := by
  have h : √(nsq (t • z)) = t * √(nsq z) := by
    rw [show nsq (t • z) = t ^ 2 * nsq z from CH.nsq_smul t z, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le]
  rw [proj, proj, h, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private theorem ae_ne_zero (hn : 0 < n) :
    ∀ᵐ z ∂volume.restrict (dom (rhoBall n)), z ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ae_restrict_of_ae (Measure.ae_ne volume 0)

private theorem integrableOn_weight {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntegrableOn (fun z ↦ (1 - nsq z) ^ (ℓ - 1)) (dom (rhoBall n)) := by
  refine (integrableOn_rpow (isDefining_rhoBall n) hℓ).congr (.of_forall fun z ↦ ?_)
  simp [rhoBall_eq]

private theorem integrableOn_weight_mul {ℓ M : ℝ} (hℓ : 0 < ℓ) {G : (Fin n → ℂ) → ℝ}
    (hG : Measurable G) (hM : ∀ z, |G z| ≤ M) :
    IntegrableOn (fun z ↦ (1 - nsq z) ^ (ℓ - 1) * G z) (dom (rhoBall n)) :=
  (integrableOn_weight hℓ).mul_bdd hG.aestronglyMeasurable (.of_forall hM)

private theorem integral_weight {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) =
      Real.pi ^ n * Real.Gamma ℓ / Real.Gamma (n + ℓ) := by
  have h := integral_ball_monomial (n := n) hℓ 0 0
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, map_one, mul_one, ite_true,
    Nat.factorial_zero, Nat.cast_one, Finset.sum_const_zero, ascPochhammer_zero,
    Polynomial.eval_one, div_one, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  have h' : ∫ z in dom (rhoBall n), ballW n ℓ z = 1 := by exact_mod_cast h
  unfold ballW at h'
  rw [integral_const_mul] at h'
  have h1 : Real.Gamma ℓ ≠ 0 := (Real.Gamma_pos_of_pos hℓ).ne'
  have h2 : Real.Gamma (n + ℓ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : Real.pi ^ n ≠ 0 := by positivity
  field_simp at h' ⊢
  linear_combination h'

theorem volume_real_ball (n : ℕ) :
    volume.real (dom (rhoBall n)) = Real.pi ^ n / n.factorial := by
  have h := integral_weight (n := n) one_pos
  simp only [sub_self, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one,
    Real.Gamma_one] at h
  rw [h, Real.Gamma_nat_eq_factorial]

theorem ae_sphereMeasure : ∀ᵐ z ∂sphereMeasure n, nsq z = 1 := by
  rw [sphereMeasure_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine Measure.ae_smul_measure ?_ _
  have hs : MeasurableSet {z : Fin n → ℂ | nsq z = 1} :=
    (isClosed_eq continuous_nsq continuous_const).measurableSet
  rw [ae_map_iff measurable_proj.aemeasurable hs]
  exact (ae_ne_zero hn).mono fun z hz ↦ nsq_proj hz

private theorem measurable_indicator_ball {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) : Measurable ({z | nsq z ≤ 1}.indicator F) := by
  classical
  exact hF.measurable_piecewise (g := fun _ ↦ (0 : ℝ)) continuousOn_const
    (isClosed_le continuous_nsq continuous_const).measurableSet

private theorem measurable_comp_proj {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) : Measurable fun z ↦ F (proj z) := by
  have h : (fun z ↦ F (proj z)) = {z | nsq z ≤ 1}.indicator F ∘ proj := funext fun z ↦
    (indicator_of_mem (show proj z ∈ {z | nsq z ≤ 1} from nsq_proj_le z) F).symm
  rw [h]
  exact (measurable_indicator_ball hF).comp measurable_proj

private theorem exists_abs_le_ball {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    ∃ M, 1 ≤ M ∧ ∀ z, nsq z ≤ 1 → |F z| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn hF
  exact ⟨max M 1, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩

private theorem ae_nsq_le_one (n : ℕ) : ∀ᵐ z ∂sphereMeasure n, nsq z ≤ 1 := by
  rw [sphereMeasure_eq]
  refine Measure.ae_smul_measure ?_ _
  have hS : MeasurableSet {z : Fin n → ℂ | nsq z ≤ 1} :=
    (isClosed_le continuous_nsq continuous_const).measurableSet
  rw [ae_map_iff measurable_proj.aemeasurable (by exact hS)]
  exact .of_forall nsq_proj_le

theorem integral_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    ∫ z, F z ∂sphereMeasure n = 2 * n * ∫ z in dom (rhoBall n), F (proj z) := by
  have hG := measurable_indicator_ball hF
  have hae : ({z | nsq z ≤ 1}.indicator F) =ᵐ[sphereMeasure n] F :=
    (ae_nsq_le_one n).mono fun z hz ↦ indicator_of_mem (show z ∈ {z | nsq z ≤ 1} from hz) F
  rw [← integral_congr_ae hae, sphereMeasure_eq, integral_smul_measure,
    integral_map measurable_proj.aemeasurable hG.aestronglyMeasurable]
  have h1 : ∀ z : Fin n → ℂ, {z | nsq z ≤ 1}.indicator F (proj z) = F (proj z) :=
    fun z ↦ indicator_of_mem (show proj z ∈ {z | nsq z ≤ 1} from nsq_proj_le z) F
  simp only [h1, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, smul_eq_mul]

theorem integrable_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Integrable F (sphereMeasure n) := by
  have hfin : IsFiniteMeasure (sphereMeasure n) := by
    have : IsFiniteMeasure (volume.restrict (dom (rhoBall n))) :=
      isFiniteMeasure_restrict.2 volume_dom_rhoBall_ne_top
    rw [sphereMeasure_eq]
    exact Measure.smul_finite _ (ENNReal.mul_ne_top (by simp) (by simp))
  obtain ⟨M, -, hM⟩ := exists_abs_le_ball hF
  have hae := ae_nsq_le_one n
  have hG : AEStronglyMeasurable F (sphereMeasure n) := by
    refine (measurable_indicator_ball hF).aestronglyMeasurable.congr ?_
    exact hae.mono fun z hz ↦ indicator_of_mem (show z ∈ {z | nsq z ≤ 1} from hz) F
  exact Integrable.of_bound hG M (hae.mono fun z hz ↦ hM z hz)

/-- Scaling: the integral of a homogeneous function of degree `0` over a smaller ball. -/
private theorem setIntegral_lt_comp_proj (hn : 0 < n) (F : (Fin n → ℂ) → ℝ) (t : ℝ) :
    ∫ z in {z | nsq z < t}, F (proj z) =
      (max t 0) ^ n * ∫ z in dom (rhoBall n), F (proj z) := by
  rcases le_or_gt t 0 with h0 | h0
  · have h : {z : Fin n → ℂ | nsq z < t} = ∅ :=
      eq_empty_of_forall_notMem fun z (hz : nsq z < t) ↦ by linarith [nsq_nonneg z]
    rw [h, max_eq_right h0, zero_pow hn.ne', zero_mul, setIntegral_empty]
  have hR : 0 < √t := Real.sqrt_pos.2 h0
  have hset : √t • dom (rhoBall n) = {z | nsq z < t} := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne', mem_dom_iff,
      show nsq ((√t)⁻¹ • z) = (√t)⁻¹ ^ 2 * nsq z from CH.nsq_smul _ z, inv_pow,
      Real.sq_sqrt h0.le, inv_mul_lt_iff₀ h0, mul_one, mem_ofPred_eq]
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun z ↦ F (proj z))
    (dom (rhoBall n)) hR
  have hd : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  simp only [proj_smul hR] at h
  rw [hset, hd, pow_mul, Real.sq_sqrt h0.le, smul_eq_mul] at h
  rw [max_eq_left h0.le, h, mul_inv_cancel_left₀ (pow_ne_zero _ h0.ne')]

/-- The law of `|z|²` for the density `F (z / |z|)` is a multiple of its law for the volume. -/
private theorem map_nsq_withDensity_comp_proj (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) (hF0 : ∀ z, nsq z ≤ 1 → 0 ≤ F z) :
    ((volume.restrict (dom (rhoBall n))).withDensity
        fun z ↦ ENNReal.ofReal (F (proj z))).map nsq =
      ENNReal.ofReal ((∫ z in dom (rhoBall n), F (proj z)) * n.factorial / Real.pi ^ n) •
        (volume.restrict (dom (rhoBall n))).map nsq := by
  have hfin : IsFiniteMeasure (volume.restrict (dom (rhoBall n))) :=
    isFiniteMeasure_restrict.2 volume_dom_rhoBall_ne_top
  obtain ⟨M, -, hM⟩ := exists_abs_le_ball hF
  set G : (Fin n → ℂ) → ℝ := fun z ↦ F (proj z) with hGdef
  have hGm : Measurable G := measurable_comp_proj hF
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ hF0 _ (nsq_proj_le z)
  have hGi : Integrable G (volume.restrict (dom (rhoBall n))) :=
    Integrable.of_bound hGm.aestronglyMeasurable M (.of_forall fun z ↦ hM _ (nsq_proj_le z))
  set I := ∫ z in dom (rhoBall n), G z with hI
  have hI0 : 0 ≤ I := integral_nonneg hG0
  have hnsq : Measurable (nsq (n := n)) := continuous_nsq.measurable
  set D : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (G z)
  set μ : Measure ℝ := ((volume.restrict (dom (rhoBall n))).withDensity D).map nsq with hμ
  set c : ℝ := I * n.factorial / Real.pi ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set ν : Measure ℝ := ENNReal.ofReal c • (volume.restrict (dom (rhoBall n))).map nsq with hν
  have hmin : ∀ t : ℝ, nsq ⁻¹' Iio t ∩ dom (rhoBall n) = {z | nsq z < min t 1} := fun t ↦ by
    ext z
    simp [mem_dom_iff, lt_min_iff]
  have hμs : ∀ s : Set ℝ, MeasurableSet s → μ s =
      ENNReal.ofReal (∫ z in nsq ⁻¹' s ∩ dom (rhoBall n), G z) := fun s hs ↦ by
    rw [hμ, Measure.map_apply hnsq hs, withDensity_apply _ (hnsq hs),
      Measure.restrict_restrict (hnsq hs), ofReal_integral_eq_lintegral_ofReal
        (hGi.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
        (.of_forall hG0)]
  have hνs : ∀ s : Set ℝ, MeasurableSet s → ν s =
      ENNReal.ofReal (c * volume.real (nsq ⁻¹' s ∩ dom (rhoBall n))) := fun s hs ↦ by
    rw [hν, smul_apply, Measure.map_apply hnsq hs, Measure.restrict_apply (hnsq hs),
      smul_eq_mul, ENNReal.ofReal_mul hc0, Measure.real, ENNReal.ofReal_toReal]
    refine ne_top_of_le_ne_top ?_ (measure_mono (μ := volume) inter_subset_right)
    simpa using measure_ne_top (volume.restrict (dom (rhoBall n))) univ
  have hvol : ∀ t : ℝ, volume.real {z : Fin n → ℂ | nsq z < t} =
      (max t 0) ^ n * (Real.pi ^ n / n.factorial) := fun t ↦ by
    have h := setIntegral_lt_comp_proj hn (fun _ ↦ (1 : ℝ)) t
    simpa only [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball] using h
  have hkey : ∀ t : ℝ,
      ∫ z in {z : Fin n → ℂ | nsq z < t}, G z = c * volume.real {z : Fin n → ℂ | nsq z < t} := by
    intro t
    rw [hvol t, hGdef, setIntegral_lt_comp_proj hn F t, ← hGdef, ← hI, hc]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : Real.pi ^ n ≠ 0 := by positivity
    field_simp
  have hμfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμs _ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hμν : μ = ν := by
    refine ext_of_generate_finite (range Iio)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [hμs _ measurableSet_Iio, hνs _ measurableSet_Iio, hmin, hkey]
    · have h : nsq ⁻¹' univ ∩ dom (rhoBall n) = {z | nsq z < 1} := by
        ext z
        simp [mem_dom_iff]
      rw [hμs _ MeasurableSet.univ, hνs _ MeasurableSet.univ, h, hkey]
  exact hμν

private theorem integral_radial_mul_of_nonneg (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) (hF0 : ∀ z, nsq z ≤ 1 → 0 ≤ F z) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z) =
      n.factorial * Real.Gamma ℓ / Real.Gamma (n + ℓ) * ∫ z in dom (rhoBall n), F (proj z) := by
  set G : (Fin n → ℂ) → ℝ := fun z ↦ F (proj z) 
  have hGm : Measurable G := measurable_comp_proj hF
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ hF0 _ (nsq_proj_le z)
  set I := ∫ z in dom (rhoBall n), G z
  have hI0 : 0 ≤ I := integral_nonneg hG0
  have hnsq : Measurable (nsq (n := n)) := continuous_nsq.measurable
  set D : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (G z) with hD
  have hDm : Measurable D := hGm.ennreal_ofReal
  set μ : Measure ℝ := ((volume.restrict (dom (rhoBall n))).withDensity D).map nsq with hμ
  set c : ℝ := I * n.factorial / Real.pi ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  set ν : Measure ℝ := ENNReal.ofReal c • (volume.restrict (dom (rhoBall n))).map nsq with hν
  have hμν : μ = ν := map_nsq_withDensity_comp_proj hn hF hF0
  have hwm : Measurable fun x : ℝ ↦ (1 - x) ^ (ℓ - 1) :=
    (measurable_const.sub measurable_id).pow_const _
  have h1 : ∫ x, (1 - x) ^ (ℓ - 1) ∂μ =
      ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * G z := by
    rw [hμ, integral_map hnsq.aemeasurable hwm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hDm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hD, ENNReal.toReal_ofReal (hG0 z), smul_eq_mul, mul_comm]
  have h2 : ∫ x, (1 - x) ^ (ℓ - 1) ∂ν =
      c * ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) := by
    rw [hν, integral_smul_measure, integral_map hnsq.aemeasurable hwm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]
  rw [← h1, hμν, h2, integral_weight hℓ, hc]
  have h3 : Real.pi ^ n ≠ 0 := by positivity
  field_simp

/-- Radial and angular variables are independent. -/
theorem integral_radial_mul {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z) =
      n.factorial * Real.Gamma ℓ / Real.Gamma (n + ℓ) * ∫ z in dom (rhoBall n), F (proj z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nsq, (Real.Gamma_pos_of_pos hℓ).ne']
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball hF
  have hG : ContinuousOn (fun z ↦ F z + M) {z : Fin n → ℂ | nsq z ≤ 1} :=
    hF.add continuousOn_const
  have h1 := integral_radial_mul_of_nonneg hn hG
    (fun z hz ↦ by linarith [(abs_le.1 (hM z hz)).1]) hℓ
  have hw := integrableOn_weight (n := n) hℓ
  have hFw := integrableOn_weight_mul hℓ (measurable_comp_proj hF)
    (fun z ↦ hM _ (nsq_proj_le z))
  have hfin : IsFiniteMeasure (volume.restrict (dom (rhoBall n))) :=
    isFiniteMeasure_restrict.2 volume_dom_rhoBall_ne_top
  have hFi : IntegrableOn (fun z ↦ F (proj z)) (dom (rhoBall n)) :=
    Integrable.of_bound (measurable_comp_proj hF).aestronglyMeasurable M
      (.of_forall fun z ↦ hM _ (nsq_proj_le z))
  have h2 : ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * (F (proj z) + M) =
      (∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z)) +
        (∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1)) * M := by
    simp only [mul_add]
    rw [integral_add hFw (hw.mul_const M), integral_mul_const]
  have h3 : ∫ z in dom (rhoBall n), (F (proj z) + M) =
      (∫ z in dom (rhoBall n), F (proj z)) + volume.real (dom (rhoBall n)) * M := by
    rw [integral_add hFi (integrable_const M), setIntegral_const, smul_eq_mul]
  rw [h2, h3, integral_weight hℓ, volume_real_ball] at h1
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hg : Real.Gamma (n + ℓ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4 : (n.factorial : ℝ) * Real.Gamma ℓ / Real.Gamma (n + ℓ) *
      (Real.pi ^ n / n.factorial * M) = Real.pi ^ n * Real.Gamma ℓ / Real.Gamma (n + ℓ) * M := by
    field_simp
  rw [mul_add, h4] at h1
  exact add_right_cancel h1

/-- Near the sphere, `F` is close to its radial projection. -/
private theorem exists_near_proj {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1})
    {η : ℝ} (hη : 0 < η) : ∃ δ, 0 < δ ∧
      ∀ z, z ≠ 0 → nsq z < 1 → 1 - nsq z < δ → |F z - F (proj z)| ≤ η := by
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_closedBall.uniformContinuousOn_of_continuous hF) η hη
  refine ⟨δ, hδ0, fun z hz hz1 hc ↦ ?_⟩
  have hpos := nsq_pos hz
  set r := √(nsq z) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = nsq z := Real.sq_sqrt hpos.le
  have hr1 : r ≤ 1 := by nlinarith
  have hdist : ‖z - proj z‖ ≤ 1 - r := by
    have h1 : z - proj z = (1 - r⁻¹) • z := by rw [proj, ← hr, sub_smul, one_smul]
    have h2 : nsq (z - proj z) = (1 - r) ^ 2 := by
      rw [h1, show nsq ((1 - r⁻¹) • z) = (1 - r⁻¹) ^ 2 * nsq z from CH.nsq_smul _ z, ← hr2]
      field_simp
      ring
    have h3 := norm_sq_le_nsq (z - proj z)
    rw [h2] at h3
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 h3
  have h4 : 1 - r ≤ 1 - nsq z := by nlinarith
  have h5 : dist z (proj z) < δ := by
    rw [dist_eq_norm]
    exact (hdist.trans h4).trans_lt hc
  exact (hδ z hz1.le (proj z) (nsq_proj_le z) h5).le

private theorem tendsto_Gamma_ratio_zero (hn : 0 < n) :
    Tendsto (fun ℓ : ℝ ↦ Real.Gamma (ℓ + 1) / Real.Gamma (n + ℓ)) (𝓝[>] 0)
      (𝓝 ((n - 1).factorial : ℝ)⁻¹) := by
  have hc : ∀ x : ℝ, 0 < x → ContinuousAt Real.Gamma x := fun x hx ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith).continuousAt
  have h1 : ContinuousAt (fun ℓ : ℝ ↦ Real.Gamma (ℓ + 1)) 0 :=
    ContinuousAt.comp (g := Real.Gamma) (by simpa using hc 1 one_pos)
      (continuousAt_id.add continuousAt_const)
  have h2 : ContinuousAt (fun ℓ : ℝ ↦ Real.Gamma (n + ℓ)) 0 :=
    ContinuousAt.comp (g := Real.Gamma) (by simpa using hc n (by exact_mod_cast hn))
      (continuousAt_const.add continuousAt_id)
  have h3 : Real.Gamma (n + 0) = (n - 1).factorial := by
    have h : (n : ℝ) + 0 = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [add_zero, Nat.cast_pred hn, sub_add_cancel]
    rw [h, Real.Gamma_nat_eq_factorial]
  have h4 := h1.div h2 (by rw [h3]; positivity)
  have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [Pi.div_apply, h3, zero_add, Real.Gamma_one, one_div] at h5
  exact h5

/-- The integrand of `tendsto_integral_radial_sub`: small near the sphere, bounded away from it. -/
private theorem norm_weight_mul_sub_le {F : (Fin n → ℂ) → ℝ} {M η δ ℓ : ℝ}
    (hM : ∀ z, nsq z ≤ 1 → |F z| ≤ M) (hM0 : 0 ≤ M) (hη : 0 ≤ η) (hδ0 : 0 < δ)
    (hδ : ∀ z, z ≠ 0 → nsq z < 1 → 1 - nsq z < δ → |F z - F (proj z)| ≤ η) (hℓ : 0 < ℓ)
    {z : Fin n → ℂ} (hz1 : nsq z < 1) (hz0 : z ≠ 0) :
    ‖(1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z))‖ ≤
      η * (1 - nsq z) ^ (ℓ - 1) + 2 * M / δ := by
  have hs : 0 < 1 - nsq z := by linarith
  have hwz : 0 ≤ (1 - nsq z) ^ (ℓ - 1) := Real.rpow_nonneg hs.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwz]
  by_cases hc : 1 - nsq z < δ
  · have := hδ z hz0 hz1 hc
    have h2 : 0 ≤ 2 * M / δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hwz]
  · have hwd : (1 - nsq z) ^ (ℓ - 1) ≤ δ⁻¹ := by
      have hle : 1 - nsq z ≤ 1 := by linarith [nsq_nonneg z]
      calc (1 - nsq z) ^ (ℓ - 1) ≤ (1 - nsq z) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hs hle (by linarith)
        _ = (1 - nsq z)⁻¹ := Real.rpow_neg_one _
        _ ≤ δ⁻¹ := inv_anti₀ hδ0 (not_lt.1 hc)
    have hd : |F z - F (proj z)| ≤ 2 * M := by
      have h1 := abs_sub (F z) (F (proj z))
      have h2 := hM z hz1.le
      have h3 := hM _ (nsq_proj_le z)
      linarith
    calc (1 - nsq z) ^ (ℓ - 1) * |F z - F (proj z)|
        ≤ δ⁻¹ * (2 * M) := mul_le_mul hwd hd (abs_nonneg _) (inv_nonneg.2 hδ0.le)
      _ = 2 * M / δ := by ring
      _ ≤ η * (1 - nsq z) ^ (ℓ - 1) + 2 * M / δ :=
        le_add_of_nonneg_left (mul_nonneg hη hwz)

theorem tendsto_integral_radial_sub {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n),
      (1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z))) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h (z : Fin 0 → ℂ) : proj z = z := Subsingleton.elim _ _
    simp [h]
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_ball hF
  set C : ℝ := 2 * Real.pi ^ n / (n - 1).factorial with hC
  have hC0 : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := exists_near_proj hF hη0
  have hg := (tendsto_Gamma_ratio_zero hn).const_mul (2 * Real.pi ^ n * η)
  have hl : Tendsto (fun ℓ : ℝ ↦ ℓ * (4 * M / δ * (Real.pi ^ n / n.factorial)))
      (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (4 * M / δ * (Real.pi ^ n / n.factorial))
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := hg.add hl
  have hlt : 2 * Real.pi ^ n * η * ((n - 1).factorial : ℝ)⁻¹ + 0 < ε := by
    have h1 : 2 * Real.pi ^ n * η * ((n - 1).factorial : ℝ)⁻¹ = C * η := by
      rw [hC]; ring
    have h2 : (C + 1) * η = ε / 2 := by
      rw [hη]; field_simp
    rw [h1, add_zero]
    nlinarith
  filter_upwards [hlim.eventually_lt_const hlt, self_mem_nhdsWithin] with ℓ h hℓ0
  have hℓ : 0 < ℓ := hℓ0
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ h
  have hfin : IsFiniteMeasure (volume.restrict (dom (rhoBall n))) :=
    isFiniteMeasure_restrict.2 volume_dom_rhoBall_ne_top
  have hw := integrableOn_weight (n := n) hℓ
  have hbound : ∀ᵐ z ∂volume.restrict (dom (rhoBall n)),
      ‖(1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z))‖ ≤
        η * (1 - nsq z) ^ (ℓ - 1) + 2 * M / δ := by
    filter_upwards [ae_restrict_mem measurableSet_domBall, ae_ne_zero hn] with z hz hz0
    exact norm_weight_mul_sub_le hM (zero_le_one.trans hM0) hη0.le hδ0 hδ hℓ (mem_dom_iff.1 hz) hz0
  have hi := norm_integral_le_of_norm_le
    ((hw.const_mul η).add (integrable_const (2 * M / δ))) hbound
  simp only [Pi.add_apply] at hi
  rw [integral_add (hw.const_mul η) (integrable_const (2 * M / δ)), integral_const_mul,
    setIntegral_const, smul_eq_mul, integral_weight hℓ, volume_real_ball] at hi
  rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ℓ)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  rw [Real.Gamma_add_one hℓ.ne']
  ring

/-- The measures `2ℓ (1 - |z|²)^{ℓ-1} dm` tend to the surface measure. -/
theorem tendsto_integral_sphereMeasure {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F z)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂sphereMeasure n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : sphereMeasure 0 = 0 := by simp [sphereMeasure_eq]
    have h : Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall 0), F z) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2).mul_const
        (∫ z in dom (rhoBall 0), F z)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [h0, nsq] using h
  obtain ⟨M, -, hM⟩ := exists_abs_le_ball hF
  set I := ∫ z in dom (rhoBall n), F (proj z) with hI
  have h1 := (tendsto_Gamma_ratio_zero hn).const_mul (2 * n.factorial * I)
  have h2 := h1.add (tendsto_integral_radial_sub hF)
  have hlim : 2 * n.factorial * I * ((n - 1).factorial : ℝ)⁻¹ + 0 =
      ∫ z, F z ∂sphereMeasure n := by
    have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [integral_sphereMeasure hF, ← hI, add_zero, ← Nat.mul_factorial_pred hn.ne']
    push_cast
    field_simp
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ0
  have hℓ : 0 < ℓ := hℓ0
  have hFw : IntegrableOn (fun z ↦ (1 - nsq z) ^ (ℓ - 1) * F z) (dom (rhoBall n)) := by
    refine (integrableOn_weight_mul hℓ (measurable_indicator_ball hF) (M := M) fun z ↦ ?_).congr_fun
      (fun z hz ↦ ?_) measurableSet_domBall
    · by_cases hz : z ∈ {z : Fin n → ℂ | nsq z ≤ 1}
      · rw [indicator_of_mem hz]; exact hM z hz
      · rw [indicator_of_notMem hz, abs_zero]
        exact (abs_nonneg _).trans (hM 0 (by simp [nsq]))
    · simp only [indicator_of_mem (dom_subset hz)]
  have hPw := integrableOn_weight_mul hℓ (measurable_comp_proj hF)
    (fun z ↦ hM _ (nsq_proj_le z))
  have h3 : ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z)) =
      (∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F z) -
        ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z) := by
    simp only [mul_sub]
    exact integral_sub hFw hPw
  rw [h3, integral_radial_mul hF hℓ, ← hI, Real.Gamma_add_one hℓ.ne']
  ring

end CH.Kernel

namespace CH

/-- The area of the unit sphere of `ℂⁿ`. -/
theorem sphereMeasure_univ {n : ℕ} (hn : 0 < n) :
    sphereMeasure n Set.univ = ENNReal.ofReal (2 * Real.pi ^ n / (n - 1).factorial) := by
  have : IsFiniteMeasure (volume.restrict (dom (rhoBall n))) :=
    isFiniteMeasure_restrict.2 volume_dom_rhoBall_ne_top
  have h : volume (dom (rhoBall n)) = ENNReal.ofReal (Real.pi ^ n / n.factorial) := by
    rw [← Kernel.volume_real_ball, Measure.real, ENNReal.ofReal_toReal]
    simpa using measure_ne_top (volume.restrict (dom (rhoBall n))) univ
  rw [Kernel.sphereMeasure_eq, smul_apply,
    Measure.map_apply Kernel.measurable_proj MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, h, smul_eq_mul]
  have h2 : (2 * n : ℝ≥0∞) = ENNReal.ofReal (2 * n) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← Nat.mul_factorial_pred hn.ne']
  push_cast
  field_simp

end CH
