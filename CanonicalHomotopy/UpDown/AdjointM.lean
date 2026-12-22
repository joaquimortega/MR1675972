/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.UpDown.Isometry

/-!
# The adjoint `M` of `~`

Proposition 5.4; see `blueprint/M09_UpDown.md`, section 5.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f : Form n} {g : Form (n + 1)}

/-! ## Averages in a finite-dimensional Hilbert space of covectors -/

/-- `formInner G · (m τ)` can be integrated coefficient by coefficient. -/
theorem formInner_integral_right {G : Matrix (Fin n) (Fin n) ℂ} {ν : Measure ℂ}
    {m : ℂ → Finset (Fin n) → ℂ} (hm : ∀ J, Integrable (fun τ ↦ m τ J) ν)
    (v : Finset (Fin n) → ℂ) : Integrable (fun τ ↦ formInner G v (m τ)) ν ∧
      ∫ τ, formInner G v (m τ) ∂ν = formInner G v (fun J ↦ ∫ τ, m τ J ∂ν) := by
  have hc : ∀ J, Integrable (fun τ ↦ conj (m τ J)) ν := fun J ↦
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hm J)
  have hi : ∀ I J, Integrable (fun τ ↦ gramMatrix G I J * v I * conj (m τ J)) ν :=
    fun I J ↦ (hc J).const_mul _
  simp only [formInner_eq_sum]
  refine ⟨integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hi I J, ?_⟩
  rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ hi I J]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_finsetSum _ fun J _ ↦ hi I J]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, integral_conj]

/-- Every coordinate functional is `formInner G · e`. -/
theorem exists_formInner_eq_apply {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (J : Finset (Fin n)) : ∃ e, ∀ v, formInner G v e = v J := by
  have hu : IsUnit (gramMatrix G).det := (posDef_gramMatrix hG).det_pos.ne'.isUnit
  refine ⟨star ((gramMatrix G)⁻¹ *ᵥ Pi.single J 1), fun v ↦ ?_⟩
  rw [formInner_eq_dotProduct, star_star, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, dotProduct_single, mul_one]

/-- `2 Re ⟨v, w⟩ ≤ |v|² + |w|²`. -/
theorem two_re_formInner_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (v w : Finset (Fin n) → ℂ) :
    2 * (formInner G v w).re ≤ (formInner G v v).re + (formInner G w w).re := by
  have h := (Complex.le_def.1 (formInner_self_nonneg hG.posSemidef (v - w))).1
  rw [formInner_sub_left, formInner_sub_right, formInner_sub_right,
    ← formInner_conj_symm hG.isHermitian v w] at h
  simp only [Complex.zero_re, Complex.sub_re, Complex.conj_re] at h
  linarith

/-- The coordinates are bounded by the norm. -/
theorem exists_norm_apply_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (J : Finset (Fin n)) : ∃ C, ∀ v, ‖v J‖ ≤ (formInner G v v).re + C := by
  obtain ⟨e, he⟩ := exists_formInner_eq_apply hG J
  refine ⟨(formInner G e e).re, fun v ↦ ?_⟩
  have h0 := (Complex.le_def.1 (formInner_self_nonneg hG.posSemidef v)).1
  have h0' := (Complex.le_def.1 (formInner_self_nonneg hG.posSemidef e)).1
  rw [Complex.zero_re] at h0 h0'
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℂ, u * conj u = 1 ∧ u * v J = ‖v J‖ := by
    rcases eq_or_ne (v J) 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · have hn : (‖v J‖ : ℂ) ≠ 0 := by simpa using h
      have h1 : conj (v J) * v J = (‖v J‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      refine ⟨conj (v J) / ‖v J‖, ?_, ?_⟩
      · simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        field_simp
        exact h1
      · field_simp
        exact h1
  have h := two_re_formInner_le hG (u • v) e
  rw [he, formInner_smul_left, formInner_smul_right, ← mul_assoc, hu, one_mul, Pi.smul_apply,
    smul_eq_mul, hu', Complex.ofReal_re] at h
  linarith [norm_nonneg (v J)]

/-- Jensen's inequality for the mean of a function with values in the covectors. -/
theorem formInner_mean_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) {ν : Measure ℂ}
    [IsProbabilityMeasure ν] {m : ℂ → Finset (Fin n) → ℂ}
    (hm : ∀ J, AEStronglyMeasurable (fun τ ↦ m τ J) ν)
    (hi : Integrable (fun τ ↦ formInner G (m τ) (m τ)) ν) :
    (∀ J, Integrable (fun τ ↦ m τ J) ν) ∧
      (formInner G (fun J ↦ ∫ τ, m τ J ∂ν) (fun J ↦ ∫ τ, m τ J ∂ν)).re ≤
        ∫ τ, (formInner G (m τ) (m τ)).re ∂ν := by
  have h1 : ∀ J, Integrable (fun τ ↦ m τ J) ν := by
    intro J
    obtain ⟨C, hC⟩ := exists_norm_apply_le hG J
    exact (hi.re.add (integrable_const C)).mono' (hm J) (Filter.Eventually.of_forall
      fun τ ↦ hC (m τ))
  refine ⟨h1, ?_⟩
  set V : Finset (Fin n) → ℂ := fun J ↦ ∫ τ, m τ J ∂ν with hV
  obtain ⟨h2, h3⟩ := formInner_integral_right (G := G) h1 V
  have h4 : ∫ τ, 2 * (formInner G V (m τ)).re ∂ν ≤
      ∫ τ, ((formInner G V V).re + (formInner G (m τ) (m τ)).re) ∂ν :=
    integral_mono (h2.re.const_mul 2) ((integrable_const _).add hi.re)
      fun τ ↦ two_re_formInner_le hG V (m τ)
  have h5 : ∫ τ, (formInner G V (m τ)).re ∂ν = (formInner G V V).re := by
    rw [← hV] at h3
    rw [← h3]
    exact integral_re h2
  have h6 : ∫ τ, ((formInner G V V).re + (formInner G (m τ) (m τ)).re) ∂ν =
      (formInner G V V).re + ∫ τ, (formInner G (m τ) (m τ)).re ∂ν := by
    have h := integral_add (integrable_const (formInner G V V).re) hi.re
    rwa [integral_const, probReal_univ, one_smul] at h
  rw [integral_const_mul, h5, h6] at h4
  linarith

/-! ## The norm of the fibre form -/

/-- `Ω⁻¹` is positive definite in `D`. -/
theorem posDef_omegaMatrix_inv (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    ((omegaMatrix ρ z)⁻¹).PosDef :=
  (posDef_omegaMatrix hρ hz).inv

/-- The square of the norm of `fibreForm` is at most that of `g`. -/
theorem formInner_fibreForm_le (hρ : IsDefining ρ) (g : Form (n + 1)) {z : Fin n → ℂ}
    (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    (formInner (omegaMatrix ρ z)⁻¹ (fibreForm ρ g z τ) (fibreForm ρ g z τ)).re ≤
      (formInner (omegaMatrix (rhoUp ρ) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))⁻¹
        (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))).re := by
  set m : Form n := fun J _ ↦ fibreForm ρ g z τ J with hm
  have hx : rhoUp ρ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) < 0 := by
    rw [rhoUp_snoc_sqrt hz τ]
    exact mul_neg_of_neg_of_pos hz (by nlinarith [norm_nonneg τ])
  have h1 := formInner_lift_eq hρ m g hz hτ
  have h2 := formInner_lift_eq hρ m (lift m) hz hτ
  have h3 := two_re_formInner_le (posDef_omegaMatrix_inv hρ.rhoUp hx)
    (lift m · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))
  rw [h1, h2, fibreForm_lift] at h3
  simp only [hm] at h3
  linarith

theorem aestronglyMeasurable_fibreForm (hρ : IsDefining ρ) (hα : 1 < α)
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom (rhoUp ρ))))
    (J : Finset (Fin n)) :
    AEStronglyMeasurable (fun p ↦ fibreForm ρ g p.1 p.2 J) (upProd ρ α) := by
  have hm := hρ.contDiff.continuous.measurable
  have h1 : ∀ K, AEStronglyMeasurable
      (fun p : (Fin n → ℂ) × ℂ ↦ g K (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))) (upProd ρ α) :=
    fun K ↦ (aestronglyMeasurable_domUp hm hα (g K)).1 (hg K)
  have h2 : AEStronglyMeasurable (fun p : (Fin n → ℂ) × ℂ ↦ conj p.2 / (√(-ρ p.1) : ℂ))
      (upProd ρ α) := by
    have h : Measurable fun p : (Fin n → ℂ) × ℂ ↦ conj p.2 / (√(-ρ p.1) : ℂ) :=
      (Complex.continuous_conj.measurable.comp measurable_snd).div
        (Complex.measurable_ofReal.comp (hm.neg.sqrt.comp measurable_fst))
    exact h.aestronglyMeasurable
  have h3 : ∀ j, AEStronglyMeasurable (fun p : (Fin n → ℂ) × ℂ ↦ dbarRho ρ p.1 j)
      (upProd ρ α) := by
    intro j
    have hc : Continuous fun z ↦ dbarRho ρ z j := by
      have hd : Continuous (fderiv ℝ ρ) := hρ.contDiff.continuous_fderiv (by simp)
      have he : (fun z ↦ dbarRho ρ z j) = fun z ↦ ((fderiv ℝ ρ z (Pi.single j 1) : ℂ) +
          Complex.I * (fderiv ℝ ρ z (Pi.single j Complex.I) : ℂ)) / 2 :=
        funext fun z ↦ dzbar_ofReal (hρ.contDiff.differentiable (by simp)) j z
      rw [he]
      fun_prop
    exact (hc.comp continuous_fst).aestronglyMeasurable
  refine (h1 _).sub (h2.mul ?_)
  simp only [wedge]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    ((h3 j).const_mul _).mul ((h1 _).const_mul _)

/-- The density of two families of covectors on `D × 𝔻` is measurable. -/
theorem aestronglyMeasurable_density_prod (hρ : IsDefining ρ) {ν : Measure ℂ} [SFinite ν]
    {v w : (Fin n → ℂ) × ℂ → Finset (Fin n) → ℂ}
    (hv : ∀ J, AEStronglyMeasurable (fun p ↦ v p J) ((volume.restrict (dom ρ)).prod ν))
    (hw : ∀ J, AEStronglyMeasurable (fun p ↦ w p J) ((volume.restrict (dom ρ)).prod ν)) :
    AEStronglyMeasurable (fun p ↦ density ρ α (fun J _ ↦ v p J) (fun J _ ↦ w p J) p.1)
      ((volume.restrict (dom ρ)).prod ν) := by
  have hD : MeasurableSet (dom ρ) :=
    measurableSet_lt hρ.contDiff.continuous.measurable measurable_const
  have hb : ∀ {a : (Fin n → ℂ) → ℂ}, ContinuousOn a (dom ρ) →
      AEStronglyMeasurable (fun p : (Fin n → ℂ) × ℂ ↦ a p.1) ((volume.restrict (dom ρ)).prod ν) :=
    fun ha ↦ (ha.aestronglyMeasurable hD).comp_fst
  have h : ∀ p : (Fin n → ℂ) × ℂ, density ρ α (fun J _ ↦ v p J) (fun J _ ↦ w p J) p.1 =
      (((-ρ p.1) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ p.1).det) *
        ∑ I, ∑ J, gramMatrix (omegaMatrix ρ p.1)⁻¹ I J * v p I * conj (w p J) := by
    intro p
    rw [density, formInner_eq_sum]
    ring
  simp only [h]
  refine (hb (contDiffOn_weight hρ α).continuousOn).mul ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun I _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦ ?_
  exact ((hb (contDiffOn_gramMatrix_omegaMatrix_inv hρ I J).continuousOn).mul (hv I)).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (hw J))

/-- In `D` the weight of the density is a positive number. -/
theorem exists_weight_eq (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℂ,
      (((-ρ z) ^ α : ℝ) : ℂ) * X * (2 ^ n * (omegaMatrix ρ z).det) = (c : ℂ) * X := by
  obtain ⟨h1, h2⟩ := Complex.pos_iff.1 (posDef_omegaMatrix hρ hz).det_pos
  obtain ⟨d, h3⟩ : ∃ d : ℝ, (omegaMatrix ρ z).det = d :=
    ⟨_, Complex.ext rfl (by simpa using h2.symm)⟩
  rw [h3, Complex.ofReal_re] at h1
  refine ⟨(-ρ z) ^ α * (2 ^ n * d),
    mul_pos (Real.rpow_pos_of_pos (neg_pos.2 hz) _) (by positivity), fun X ↦ ?_⟩
  rw [h3]
  push_cast
  ring

/-- `|v|²_Ω` is a nonnegative real number. -/
theorem norm_formInner_self (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0)
    (v : Finset (Fin n) → ℂ) :
    ‖formInner (omegaMatrix ρ z)⁻¹ v v‖ = (formInner (omegaMatrix ρ z)⁻¹ v v).re := by
  have h0 := formInner_self_nonneg (posDef_omegaMatrix_inv hρ hz).posSemidef v
  simpa using congrArg Complex.re (Complex.norm_of_nonneg' h0)

/-- Almost every point of `upProd` is in `D × 𝔻`. -/
theorem ae_mem_upProd (hρ : IsDefining ρ) (α : ℝ) :
    ∀ᵐ p ∂upProd ρ α, ρ p.1 < 0 ∧ ‖p.2‖ < 1 := by
  rw [upProd_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_mem_upBase hρ.contDiff.continuous.measurable)

/-- `∫∫ |fibreForm|² < ∞`. -/
theorem integrable_density_fibreForm (hρ : IsDefining ρ) (hα : 1 < α)
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    Integrable (fun p ↦ density ρ α (fun J _ ↦ fibreForm ρ g p.1 p.2 J)
      (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1) (upProd ρ α) := by
  have hm := hρ.contDiff.continuous.measurable
  have := isProbabilityMeasure_diskMeasure hα
  have hs : ∀ τ : ℂ, ‖τ‖ < 1 → 2 * (1 - ‖τ‖ ^ 2) ^ (α - 2) ≠ 0 := fun τ hτ ↦
    (mul_pos two_pos (Real.rpow_pos_of_pos (by nlinarith [norm_nonneg τ]) _)).ne'
  have hK := (integrableOn_domUp hm hα (F := density (rhoUp ρ) (α - 1) g g)
    (H := fun p ↦ (2 * (1 - ‖p.2‖ ^ 2) ^ (α - 2))⁻¹ • ((-ρ p.1) •
      density (rhoUp ρ) (α - 1) g g (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))))
    fun z τ _ hτ ↦ (smul_inv_smul₀ (hs τ hτ) _).symm).1 hg.integrable
  have hF := aestronglyMeasurable_fibreForm hρ hα hg.aestronglyMeasurable
  refine hK.norm.mono' (aestronglyMeasurable_density_prod hρ hF hF) ?_
  filter_upwards [ae_mem_upProd hρ α] with p hp
  obtain ⟨c, -, h⟩ := exists_weight_eq hρ α hp.1
  rw [density, density, weight_rhoUp hρ α hp.1 hp.2 rfl, inv_smul_smul₀ (hs _ hp.2), h, h,
    norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_formInner_self hρ hp.1]
  exact (formInner_fibreForm_le hρ g hp.1 hp.2).trans (Complex.re_le_norm _)

/-! ## Proposition 5.4 -/

/-- Almost every fibre: the mean exists, and its norm is at most the mean of the norms. -/
theorem opM_ae (hρ : IsDefining ρ) (hα : 1 < α) (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (∀ J, Integrable (fun τ ↦ fibreForm ρ g z τ J)
      (diskMeasure α)) ∧ ‖density ρ α (opM ρ α g) (opM ρ α g) z‖ ≤
        ∫ τ, ‖density ρ α (fun J _ ↦ fibreForm ρ g z τ J)
          (fun J _ ↦ fibreForm ρ g z τ J) z‖ ∂diskMeasure α := by
  have := isProbabilityMeasure_diskMeasure hα
  have hD : MeasurableSet (dom ρ) :=
    measurableSet_lt hρ.contDiff.continuous.measurable measurable_const
  have h1 := (integrable_density_fibreForm hρ hα hg).prod_right_ae
  have h2 : ∀ᵐ z ∂volume.restrict (dom ρ), ∀ J,
      AEStronglyMeasurable (fun τ ↦ fibreForm ρ g z τ J) (diskMeasure α) :=
    ae_all_iff.2 fun J ↦
      (aestronglyMeasurable_fibreForm hρ hα hg.aestronglyMeasurable J).prodMk_left
  filter_upwards [h1, h2, ae_restrict_mem hD] with z h1 h2 (hz : ρ z < 0)
  obtain ⟨c, hc, h⟩ := exists_weight_eq hρ α hz
  simp only [density, h] at h1 ⊢
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨h3, h4⟩ := formInner_mean_le (posDef_omegaMatrix_inv hρ hz) h2
    ((integrable_const_mul_iff hc'.isUnit _).1 h1)
  refine ⟨h3, ?_⟩
  have h5 : (opM ρ α g · z) = fun J ↦ ∫ τ, fibreForm ρ g z τ J ∂diskMeasure α :=
    funext fun J ↦ opM_eq_integral hα g J z
  simp only [norm_mul, integral_const_mul, norm_formInner_self hρ hz, h5]
  exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

theorem memL2_opM (hρ : IsDefining ρ) (hα : 1 < α) (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    MemL2 ρ α (opM ρ α g) := by
  have := isProbabilityMeasure_diskMeasure hα
  have h1 : ∀ J, AEStronglyMeasurable (opM ρ α g J) (volume.restrict (dom ρ)) := by
    intro J
    have h : opM ρ α g J = fun z ↦ ∫ τ, fibreForm ρ g z τ J ∂diskMeasure α :=
      funext fun z ↦ opM_eq_integral hα g J z
    rw [h]
    exact (aestronglyMeasurable_fibreForm hρ hα hg.aestronglyMeasurable J).integral_prod_right'
  exact ⟨h1, (integrable_density_fibreForm hρ hα hg).norm.integral_prod_left.mono'
    (aestronglyMeasurable_density hρ α h1 h1) ((opM_ae hρ hα hg).mono fun _ h ↦ h.2)⟩

theorem ip_lift_eq_ip_opM (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f)
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g) := by
  have := isProbabilityMeasure_diskMeasure hα
  have hD : MeasurableSet (dom ρ) :=
    measurableSet_lt hρ.contDiff.continuous.measurable measurable_const
  have hi := (integrableOn_domUp hρ.contDiff.continuous.measurable hα
    (H := fun p ↦ density ρ α f (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1)
    fun z τ hz hτ ↦ density_rhoUp_lift hρ f g hz hτ).1
      (MemL2.integrableOn_density hρ.rhoUp ((prop41_i_mem hρ hα).2 hf) hg)
  rw [ip_rhoUp_lift hρ hα, ip, upProd, integral_prod _ hi]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [opM_ae hρ hα hg, ae_restrict_mem hD] with z h1 (hz : ρ z < 0)
  obtain ⟨c, -, h⟩ := exists_weight_eq hρ α hz
  simp only [density, h, integral_const_mul]
  rw [(formInner_integral_right h1.1 _).2]
  congr 2
  exact funext fun J ↦ (opM_eq_integral hα g J z).symm

/-- **Proposition 5.4**: `M` is the adjoint of `~`. -/
theorem prop54 (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f) {g : Form (n + 1)}
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    MemL2 ρ α (opM ρ α g) ∧ ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g) :=
  ⟨memL2_opM hρ hα hg, ip_lift_eq_ip_opM hρ hα hf hg⟩

end CH
