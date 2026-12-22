/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
public import CanonicalHomotopy.UpDown.Domain

/-!
# The measure `σ₀` on `∂D`

Uniqueness, and the measure on `∂D̃` through the fibration `w = √(-ρ) τ`, `|τ| = 1`; see
`blueprint/M12_Boundary.md`, section 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-! ## Symmetric second derivatives -/

/-- `∑ dz̄_j ∧ dz̄_k ∧ V_{jk} = 0` for symmetric `V`: the algebra behind `∂̄² = 0`. -/
theorem sum_wedge_wedge_eq_zero {V : Fin n → Fin n → Finset (Fin n) → ℂ}
    (hV : ∀ j k, V j k = V k j) :
    ∑ j, ∑ k, wedge (Pi.single j 1) (wedge (Pi.single k 1) (V j k)) = 0 := by
  refine self_eq_neg.1 ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wedge_wedge, hV k j]

/-! ## The defining function -/

/-- The coefficients of `∂̄ρ` are smooth. -/
theorem contDiff_dbarRho (hρ : IsDefining ρ) (j : Fin n) :
    ContDiff ℝ ∞ fun z ↦ dbarRho ρ z j :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j

/-- Lebesgue measure on `D` is finite. -/
theorem isFiniteMeasure_restrict_dom (hρ : IsDefining ρ) :
    IsFiniteMeasure (volume.restrict (dom ρ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩

/-- The radius `√(-ρ(z))` of the disc over a point `z` of `D` is non-zero. -/
theorem ofReal_sqrt_neg_rho_ne_zero {z : Fin n → ℂ} (hz : ρ z < 0) : (√(-ρ z) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (neg_pos.2 hz)).ne'

/-- The point `(0, c)` of `ℂⁿ × ℂ` is `c` times the last basis vector. -/
theorem snoc_zero_eq_single (c : ℂ) :
    (Fin.snoc (0 : Fin n → ℂ) c : Fin (n + 1) → ℂ) = Pi.single (Fin.last n) c := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

/-! ## The circle -/

theorem measurable_exp_mul_I : Measurable fun θ : ℝ ↦ Complex.exp (θ * Complex.I) := by
  fun_prop

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  constructor
  rw [circleMeasure, smul_apply, Measure.map_apply measurable_exp_mul_I .univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * Real.pi) * (Real.pi - -Real.pi) = 1 by field_simp; ring, ENNReal.ofReal_one]

theorem ae_norm_circleMeasure : ∀ᵐ τ ∂circleMeasure, ‖τ‖ = 1 := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_exp_mul_I.aemeasurable (measurableSet_eq_fun measurable_norm
    measurable_const)]
  exact Eventually.of_forall fun θ ↦ Complex.norm_exp_ofReal_mul_I θ

/-- Integrals over the circle. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
    (hF : AEStronglyMeasurable F circleMeasure) :
    ∫ τ, F τ ∂circleMeasure = (1 / (2 * Real.pi)) •
      ∫ θ in Ioc (-Real.pi) Real.pi, F (Complex.exp (θ * Complex.I)) := by
  have h0 : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by
    simp [Real.pi_pos]
  have hF' : AEStronglyMeasurable F ((volume.restrict (Ioc (-Real.pi) Real.pi)).map
      fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) :=
    hF.mono_ac (Measure.absolutelyContinuous_smul h0)
  rw [circleMeasure, integral_smul_measure, integral_map measurable_exp_mul_I.aemeasurable hF',
    ENNReal.toReal_ofReal (by positivity)]

theorem measurePreserving_mul_circleMeasure {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun τ ↦ c * τ) circleMeasure circleMeasure := by
  have hm : Measurable fun τ : ℂ ↦ c * τ := measurable_const_mul c
  have := Measure.isFiniteMeasure_map circleMeasure fun τ : ℂ ↦ c * τ
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  have hf := f.continuous
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_circleMeasure (F := fun τ ↦ f (c * τ))
      (hf.comp (continuous_const_mul c)).aestronglyMeasurable,
    integral_circleMeasure hf.aestronglyMeasurable]
  congr 1
  set γ := Complex.arg c
  have hγ : Complex.exp (γ * Complex.I) = c := by
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  set P : ℝ → ℝ := fun θ ↦ f (Complex.exp (θ * Complex.I)) with hP
  have hper : Function.Periodic P (2 * Real.pi) := fun θ ↦ by
    simp only [hP]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_periodic]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  have h1 (θ : ℝ) : f (c * Complex.exp (θ * Complex.I)) = P (γ + θ) := by
    simp only [hP]
    rw [← hγ, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_left (fun θ ↦ P θ)]
  have h2 := hper.intervalIntegral_add_eq (γ + -Real.pi) (-Real.pi)
  rw [show γ + Real.pi = γ + -Real.pi + 2 * Real.pi by ring, h2]
  congr 1
  ring

/-- Integrals over circles depend continuously on parameters. -/
theorem continuous_integral_circleMeasure {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → ℂ → E}
    (hF : Continuous (Function.uncurry F)) : Continuous fun x ↦ ∫ τ, F x τ ∂circleMeasure := by
  have h (x) : ∫ τ, F x τ ∂circleMeasure = (1 / (2 * Real.pi)) •
      ∫ θ in (-Real.pi)..Real.pi, F x (Complex.exp (θ * Complex.I)) := by
    rw [integral_circleMeasure, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable
  simp_rw [h]
  refine Continuous.const_smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x (θ : ℝ) ↦ F x (Complex.exp (θ * Complex.I))) ?_ _ _) _
  exact hF.comp (by fun_prop : Continuous fun p : X × ℝ ↦ (p.1, Complex.exp (p.2 * Complex.I)))

/-- Polar coordinates with the variable `s = |w|²`. -/
theorem integral_eq_integral_Ioi_circleMeasure {F : ℂ → ℝ} (hF : Integrable F)
    (hFm : Measurable F) :
    ∫ w, F w = Real.pi * ∫ s in Ioi (0 : ℝ), ∫ τ, F ((√s : ℂ) * τ) ∂circleMeasure := by
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hs : Measurable fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    refine ⟨(measurable_fst.smul (hFm.comp hs)).aestronglyMeasurable, ?_⟩
    have h := Complex.lintegral_comp_polarCoord_symm fun w ↦ ‖F w‖ₑ
    rw [ht] at h
    refine lt_of_eq_of_lt ?_ (h.trans_lt hF.2)
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    change ‖p.1 • F _‖ₑ = _
    rw [eNorm_smul, Real.eNorm_of_nonneg (le_of_lt hp.1)]
    rfl
  rw [← Complex.integral_comp_polarCoord_symm, ht,
    Measure.volume_eq_prod, setIntegral_prod _ hint, ← integral_const_mul,
    ← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)
      (g := fun s ↦ Real.pi * ∫ τ, F ((√s : ℂ) * τ) ∂circleMeasure)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have h2 : √(x ^ (2 : ℝ)) = x := by rw [Real.rpow_two, Real.sqrt_sq hx.le]
  dsimp only
  rw [h2, integral_circleMeasure (F := fun τ ↦ F ((x : ℂ) * τ))
    (hFm.comp (measurable_const_mul _)).aestronglyMeasurable,
    integral_Ioc_eq_integral_Ioo, integral_smul]
  simp only [Complex.polarCoord_symm_apply, Complex.exp_mul_I, smul_eq_mul]
  norm_num
  field_simp
  simp only [mul_comm]

/-- A continuous function is integrable on the circle. -/
theorem integrable_circleMeasure {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) : Integrable g circleMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have hm : AEStronglyMeasurable g circleMeasure := by
    have h : AEStronglyMeasurable g (circleMeasure.restrict (Metric.sphere (0 : ℂ) 1)) :=
      hg.continuousOn.aestronglyMeasurable_of_isCompact (isCompact_sphere _ _)
        Metric.isClosed_sphere.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem
      (ae_norm_circleMeasure.mono fun τ hτ ↦ by simpa using hτ)] at h
  exact Integrable.of_bound hm C (ae_norm_circleMeasure.mono fun τ hτ ↦ hC τ (by simpa using hτ))

/-- The moments of the circle. -/
theorem integral_zpow_circleMeasure (k : ℤ) :
    ∫ τ, τ ^ k ∂circleMeasure = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · set c : ℂ := Complex.exp ((Real.pi / k : ℝ) * Complex.I) with hc
    have hck : c ^ k = -1 := by
      rw [hc, ← Complex.exp_intCast_mul]
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      rw [show (k : ℂ) * (((Real.pi / k : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I by
        push_cast; field_simp, Complex.exp_pi_mul_I]
    have hinj : MeasurableEmbedding fun τ : ℂ ↦ c * τ :=
      (measurableEmbedding_mulLeft₀ (Complex.exp_ne_zero _))
    have h := (measurePreserving_mul_circleMeasure (c := c)
      (Complex.norm_exp_ofReal_mul_I _)).integral_comp hinj fun τ ↦ τ ^ k
    simp_rw [mul_zpow, hck, neg_one_mul, integral_neg] at h
    exact self_eq_neg.1 h.symm

/-! ## Generalities on `bdryMeasure` -/

theorem IsLevelMeasure.unique {σ σ' : Measure (Fin n → ℂ)} (h : IsLevelMeasure ρ σ)
    (h' : IsLevelMeasure ρ σ') : σ = σ' := by
  have := h.isFiniteMeasure
  have := h'.isFiniteMeasure
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    tendsto_nhds_unique (h.tendsto f f.continuous) (h'.tendsto f f.continuous)

theorem IsLevelMeasure.bdryMeasure_eq {σ : Measure (Fin n → ℂ)} (h : IsLevelMeasure ρ σ) :
    bdryMeasure ρ = σ := by
  have hex : ∃ σ, IsLevelMeasure ρ σ := ⟨σ, h⟩
  rw [bdryMeasure, dite_eq_left hex]
  exact hex.choose_spec.unique h

instance isFiniteMeasure_bdryMeasure (ρ : (Fin n → ℂ) → ℝ) :
    IsFiniteMeasure (bdryMeasure ρ) := by
  by_cases h : ∃ σ, IsLevelMeasure ρ σ
  · obtain ⟨σ, h⟩ := h
    rw [h.bdryMeasure_eq]
    exact h.isFiniteMeasure
  · rw [bdryMeasure, dite_eq_right h]
    infer_instance

theorem ae_mem_frontier (ρ : (Fin n → ℂ) → ℝ) :
    ∀ᵐ x ∂bdryMeasure ρ, x ∈ frontier (dom ρ) := by
  by_cases h : ∃ σ, IsLevelMeasure ρ σ
  · obtain ⟨σ, h⟩ := h
    rw [h.bdryMeasure_eq]
    exact h.ae_mem
  · rw [bdryMeasure, dite_eq_right h]
    exact ae_zero.symm ▸ trivial

/-! ## The measure on `∂D̃` -/

/-- The product `dz ⊗ dθ/2π` on `D × S¹`. -/
def fibProd (ρ : (Fin n → ℂ) → ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  (volume.restrict (dom ρ)).prod circleMeasure

theorem isFiniteMeasure_fibProd (hρ : IsDefining ρ) : IsFiniteMeasure (fibProd ρ) := by
  have : IsFiniteMeasure (volume.restrict (dom ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩
  unfold fibProd
  infer_instance

theorem ae_mem_fibProd (hρ : IsDefining ρ) : ∀ᵐ q ∂fibProd ρ, ρ q.1 < 0 ∧ ‖q.2‖ = 1 := by
  have h1 : ∀ᵐ z ∂volume.restrict (dom ρ), ρ z < 0 := ae_restrict_mem (measurableSet_dom hρ)
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and
    (Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure)

/-- The integral over a shell of `D̃`, in the coordinates `(z, s = |w|², τ = w/|w|)`. -/
theorem setIntegral_shell_rhoUp (hρ : IsDefining ρ) {φ : (Fin (n + 1) → ℂ) → ℝ}
    (hφ : Continuous φ) (ε : ℝ) :
    ∫ x in {x | -ε < rhoUp ρ x ∧ rhoUp ρ x < 0}, φ x =
      Real.pi * ∫ z in dom ρ, ∫ s in Ioo (max 0 (-ρ z - ε)) (-ρ z),
        ∫ τ, φ (Fin.snoc z ((√s : ℂ) * τ)) ∂circleMeasure := by
  have hcu := hρ.rhoUp.contDiff.continuous
  set S := {x | -ε < rhoUp ρ x ∧ rhoUp ρ x < 0} with hS
  have hSm : MeasurableSet S :=
    ((isOpen_lt continuous_const hcu).inter (isOpen_lt hcu continuous_const)).measurableSet
  have hint : Integrable (S.indicator φ) := by
    rw [integrable_indicator_iff hSm]
    exact (hφ.continuousOn.integrableOn_compact (isCompact_closure_dom hρ.rhoUp)).mono_set
      fun x hx ↦ subset_closure hx.2
  have hsn : Continuous fun p : (Fin n → ℂ) × ℂ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℂ) := by
    fun_prop
  have hme : MeasurableEmbedding
      fun p : (Fin n → ℂ) × ℂ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℂ) := by
    refine Continuous.measurableEmbedding hsn fun p q h ↦ ?_
    exact Prod.ext (by simpa using congrArg Fin.init h) (by simpa using congrFun h (Fin.last n))
  have hint' := (volume_preserving_snoc n).integrable_comp_of_integrable hint
  rw [← integral_indicator hSm, ← (volume_preserving_snoc n).integral_comp hme,
    Measure.volume_eq_prod,
    integral_prod (fun p : (Fin n → ℂ) × ℂ ↦ S.indicator φ (Fin.snoc p.1 p.2)) hint',
    ← integral_const_mul, ← integral_indicator (measurableSet_dom hρ)]
  refine integral_congr_ae ?_
  filter_upwards [Integrable.prod_right_ae hint'] with z hz
  have hmem (w : ℂ) : (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ S ↔
      -ε < ρ z + ‖w‖ ^ 2 ∧ ρ z + ‖w‖ ^ 2 < 0 := by
    simp [hS, rhoUp]
  by_cases hzD : z ∈ dom ρ
  · rw [indicator_of_mem hzD]
    have hm : Measurable fun w : ℂ ↦ S.indicator φ (Fin.snoc z w) :=
      (hφ.measurable.indicator hSm).comp (hsn.comp (Continuous.prodMk_right z)).measurable
    have h0 := integral_eq_integral_Ioi_circleMeasure hz hm
    refine h0.trans ?_
    congr 1
    have hsub : Ioo (max 0 (-ρ z - ε)) (-ρ z) ⊆ Ioi 0 := fun s hs ↦
      (le_max_left _ _).trans_lt hs.1
    rw [← inter_eq_self_of_subset_right hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hn {τ : ℂ} (hτ : ‖τ‖ = 1) : ‖(√s : ℂ) * τ‖ ^ 2 = s := by
      rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg s),
        Real.sq_sqrt hs.le]
    by_cases hs' : s ∈ Ioo (max 0 (-ρ z - ε)) (-ρ z)
    · rw [indicator_of_mem hs']
      refine integral_congr_ae ?_
      filter_upwards [ae_norm_circleMeasure] with τ hτ
      refine indicator_of_mem ((hmem _).2 ?_) _
      rw [hn hτ]
      constructor <;> linarith [(le_max_right _ _).trans_lt hs'.1, hs'.2]
    · rw [indicator_of_notMem hs']
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_norm_circleMeasure] with τ hτ
      refine indicator_of_notMem (fun h ↦ hs' ?_) _
      have h' := (hmem _).1 h
      rw [hn hτ] at h'
      exact ⟨max_lt hs (by linarith), by linarith⟩
  · rw [indicator_of_notMem hzD]
    refine integral_eq_zero_of_ae
      (Eventually.of_forall fun w ↦ indicator_of_notMem (fun h ↦ hzD ?_) _)
    exact show ρ z < 0 by nlinarith [((hmem w).1 h).2, sq_nonneg ‖w‖]

/-- The mean of a continuous function over `(t - ε, t)`. -/
theorem tendsto_mean_Ioo {A : ℝ → ℝ} (hA : Continuous A) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ s in Ioo (max 0 (t - ε)) t, A s) (𝓝[>] 0) (𝓝 (A t)) := by
  have hc : Continuous fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, A (t - ε * x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ε x ↦ A (t - ε * x)) (hA.comp (by fun_prop)) _ _
  have h0 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, A (t - ε * x)) (𝓝[>] 0) (𝓝 (A t)) := by
    have := hc.tendsto 0
    simp only [zero_mul, sub_zero, intervalIntegral.integral_const, one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
  have hε0 : ε ≠ 0 := hε.1.ne'
  rw [max_eq_right (by linarith [hε.2]), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [hε.1]),
    intervalIntegral.integral_comp_sub_mul _ hε0]
  simp

/-- The limit of the integrals over the shells of `D̃`. -/
theorem tendsto_shell_rhoUp (hρ : IsDefining ρ) {φ : (Fin (n + 1) → ℂ) → ℝ}
    (hφ : Continuous φ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ x in {x | -ε < rhoUp ρ x ∧ rhoUp ρ x < 0}, φ x) (𝓝[>] 0)
      (𝓝 (Real.pi * ∫ z in dom ρ,
        ∫ τ, φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure)) := by
  have hc := hρ.contDiff.continuous
  set A : (Fin n → ℂ) → ℝ → ℝ := fun z s ↦
    ∫ τ, φ (Fin.snoc z ((√s : ℂ) * τ)) ∂circleMeasure
  have hA : Continuous (Function.uncurry A) :=
    continuous_integral_circleMeasure (X := (Fin n → ℂ) × ℝ)
      (F := fun p τ ↦ φ (Fin.snoc p.1 ((√p.2 : ℂ) * τ))) (hφ.comp (by fun_prop))
  have hD := measurableSet_dom hρ
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn hφ.continuousOn
  have hCA {z : Fin n → ℂ} {s : ℝ} (hs : 0 < s) (hsz : s < -ρ z) : ‖A z s‖ ≤ C := by
    have : ∀ᵐ τ ∂circleMeasure, ‖φ (Fin.snoc z ((√s : ℂ) * τ))‖ ≤ C := by
      filter_upwards [ae_norm_circleMeasure] with τ hτ
      refine hC _ (subset_closure ?_)
      change rhoUp ρ _ < 0
      simp only [rhoUp, Fin.init_snoc, Fin.snoc_last, norm_mul, hτ, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg s), Real.sq_sqrt hs.le]
      linarith
    simpa using norm_integral_le_of_norm_le_const this
  have hfin : IsFiniteMeasure (volume.restrict (dom ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩
  have key : Tendsto (fun ε : ℝ ↦ ∫ z in dom ρ, ε⁻¹ * ∫ s in Ioo (max 0 (-ρ z - ε)) (-ρ z), A z s)
      (𝓝[>] 0) (𝓝 (∫ z in dom ρ, A z (-ρ z))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
      (integrable_const C) ?_
    · refine Eventually.of_forall fun ε ↦ (Measurable.const_mul ?_ _).aestronglyMeasurable
      have hT : MeasurableSet {p : (Fin n → ℂ) × ℝ | max 0 (-ρ p.1 - ε) < p.2 ∧ p.2 < -ρ p.1} :=
        ((isOpen_lt (by fun_prop) continuous_snd).inter
          (isOpen_lt continuous_snd (by fun_prop))).measurableSet
      have h := (hA.stronglyMeasurable.indicator hT).integral_prod_right' (ν := volume)
      convert h.measurable using 2 with z
      rw [← integral_indicator measurableSet_Ioo]
      rfl
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem hD] with z hz
      have hle : volume.real (Ioo (max 0 (-ρ z - ε)) (-ρ z)) ≤ ε := by
        rw [Real.volume_real_Ioo]
        exact max_le (by linarith [le_max_right 0 (-ρ z - ε)]) hε.le
      have hC0 : 0 ≤ C := by
        have hz' : 0 < -ρ z := neg_pos.2 hz
        exact (norm_nonneg _).trans (hCA (z := z) (s := -ρ z / 2) (by linarith) (by linarith))
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := A z) (C := C)
        (s := Ioo (max 0 (-ρ z - ε)) (-ρ z)) (by simp)
        fun s hs ↦ hCA ((le_max_left _ _).trans_lt hs.1) hs.2
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε]
      nlinarith [mul_le_mul_of_nonneg_left hle hC0]
    · filter_upwards [ae_restrict_mem hD] with z hz
      exact tendsto_mean_Ioo (hA.comp (Continuous.prodMk_right z)) (neg_pos.2 hz)
  refine (key.const_mul Real.pi).congr fun ε ↦ ?_
  rw [setIntegral_shell_rhoUp hρ hφ, integral_const_mul]
  ring

/-- The discs `{(z, w) : |w|² ≤ -ρ(z)}` over the closure of `D` are in the closure of `D̃`. -/
theorem snoc_mem_closure_dom (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    {w : ℂ} (hw : ‖w‖ ^ 2 ≤ -ρ z) :
    (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
  rcases (rho_nonpos hρ hz).lt_or_eq with h | h
  · have hc : Continuous fun r : ℝ ↦ (Fin.snoc z ((r : ℂ) * w) : Fin (n + 1) → ℂ) := by fun_prop
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; simp
    have h2 := hc.continuousWithinAt.mem_closure h1 (t := dom (rhoUp ρ)) fun r hr ↦ ?_
    · simpa using h2
    · change rhoUp ρ _ < 0
      simp only [rhoUp, Fin.init_snoc, Fin.snoc_last, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, mul_pow]
      have h3 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg r), hr.1]
  · have hw0 : w = 0 := by
      rw [h, neg_zero] at hw
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hw (sq_nonneg _)))
    have hc : Continuous fun y : Fin n → ℂ ↦ (Fin.snoc y (0 : ℂ) : Fin (n + 1) → ℂ) := by fun_prop
    rw [hw0]
    refine hc.continuousWithinAt.mem_closure hz fun y hy ↦ ?_
    change rhoUp ρ _ < 0
    simpa [rhoUp] using (show ρ y < 0 from hy)

/-- The points `(z, √(-ρ(z)) τ)`, `z ∈ D`, `|τ| = 1`, are in `∂D̃`. -/
theorem snoc_mem_frontier_dom (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ}
    (hτ : ‖τ‖ = 1) :
    (Fin.snoc z ((√(-ρ z) : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ frontier (dom (rhoUp ρ)) := by
  rw [(isOpen_dom hρ.rhoUp).frontier_eq]
  refine ⟨snoc_mem_closure_dom hρ (subset_closure hz) ?_, ?_⟩
  · rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (neg_nonneg.2 hz.le)]
  · change ¬ rhoUp ρ _ < 0
    rw [rhoUp_snoc_sqrt hz, hτ]
    simp

theorem upEquiv_ae (hρ : IsDefining ρ) : ∀ᵐ q ∂fibProd ρ,
    upEquiv hρ.contDiff.continuous.measurable q = Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) := by
  filter_upwards [ae_mem_fibProd hρ] with q hq
  exact upEquiv_of_neg _ hq.1 q.2

/-- The measure `σ₀` of `∂D̃` is the image of `π dz ⊗ dθ/2π`. -/
theorem isLevelMeasure_rhoUp (hρ : IsDefining ρ) :
    IsLevelMeasure (rhoUp ρ) (ENNReal.ofReal Real.pi •
      (fibProd ρ).map (upEquiv hρ.contDiff.continuous.measurable)) := by
  have hc := hρ.contDiff.continuous
  have := isFiniteMeasure_fibProd hρ
  have hfin : IsFiniteMeasure ((fibProd ρ).map (upEquiv hc.measurable)) :=
    Measure.isFiniteMeasure_map _ _
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top, ?_, fun φ hφ ↦ ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    rw [(upEquiv hc.measurable).measurableEmbedding.ae_map_iff]
    filter_upwards [ae_mem_fibProd hρ, upEquiv_ae hρ] with q hq h
    rw [h]
    exact snoc_mem_frontier_dom hρ hq.1 hq.2
  · convert tendsto_shell_rhoUp hρ hφ using 2
    rw [integral_smul_measure, (upEquiv hc.measurable).measurableEmbedding.integral_map,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, integral_congr_ae
        ((upEquiv_ae hρ).mono fun q h ↦ congrArg φ h)]
    congr 1
    have : IsFiniteMeasure ((volume.restrict (dom ρ)).prod circleMeasure) := this
    refine integral_prod _ (Integrable.congr ?_ ((upEquiv_ae hρ).mono fun q h ↦ congrArg φ h))
    obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn
      hφ.continuousOn
    refine Integrable.of_bound (hφ.measurable.comp
      (upEquiv hc.measurable).measurable).aestronglyMeasurable C ?_
    filter_upwards [ae_mem_fibProd hρ, upEquiv_ae hρ] with q hq h
    change ‖φ (upEquiv hc.measurable q)‖ ≤ C
    rw [h]
    exact hC _ (snoc_mem_frontier_dom hρ hq.1 hq.2).1

theorem bdryMeasure_rhoUp (hρ : IsDefining ρ) :
    bdryMeasure (rhoUp ρ) = ENNReal.ofReal Real.pi •
      (fibProd ρ).map (upEquiv hρ.contDiff.continuous.measurable) :=
  (isLevelMeasure_rhoUp hρ).bdryMeasure_eq

theorem integral_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    ∫ x, F x ∂bdryMeasure (rhoUp ρ) =
      Real.pi • ∫ q, F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ := by
  rw [bdryMeasure_rhoUp hρ, integral_smul_measure,
    (upEquiv hρ.contDiff.continuous.measurable).measurableEmbedding.integral_map,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  congr 1
  exact integral_congr_ae ((upEquiv_ae hρ).mono fun q h ↦ congrArg F h)

theorem integrable_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E]
    (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    Integrable F (bdryMeasure (rhoUp ρ)) ↔
      Integrable (fun q ↦ F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ) := by
  rw [bdryMeasure_rhoUp hρ, integrable_smul_measure (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,
    (upEquiv hρ.contDiff.continuous.measurable).measurableEmbedding.integrable_map_iff]
  exact integrable_congr ((upEquiv_ae hρ).mono fun q h ↦ congrArg F h)

theorem aestronglyMeasurable_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E]
    (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    AEStronglyMeasurable F (bdryMeasure (rhoUp ρ)) ↔
      AEStronglyMeasurable (fun q ↦ F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ) := by
  have h0 : ENNReal.ofReal Real.pi ≠ 0 := by simp [Real.pi_pos]
  have h1 (μ : Measure (Fin (n + 1) → ℂ)) : AEStronglyMeasurable F (ENNReal.ofReal Real.pi • μ) ↔
      AEStronglyMeasurable F μ :=
    ⟨fun h ↦ h.mono_ac (Measure.absolutelyContinuous_smul h0), fun h ↦ h.smul_measure _⟩
  rw [bdryMeasure_rhoUp hρ, h1,
    (upEquiv hρ.contDiff.continuous.measurable).measurableEmbedding.aestronglyMeasurable_map_iff]
  exact aestronglyMeasurable_congr ((upEquiv_ae hρ).mono fun q h ↦ congrArg F h)

theorem ae_bdryMeasure_rhoUp (hρ : IsDefining ρ) (P : (Fin (n + 1) → ℂ) → Prop) :
    (∀ᵐ x ∂bdryMeasure (rhoUp ρ), P x) ↔
      ∀ᵐ q ∂fibProd ρ, P (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) := by
  rw [bdryMeasure_rhoUp hρ, Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos]),
    (upEquiv hρ.contDiff.continuous.measurable).measurableEmbedding.ae_map_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> filter_upwards [h, upEquiv_ae hρ] with q h1 h2
  · rwa [h2] at h1
  · rwa [h2]

end CH
