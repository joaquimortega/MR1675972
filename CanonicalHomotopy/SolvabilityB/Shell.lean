/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
-/
module

public import CanonicalHomotopy.SolvabilityB.TwistedThreeWeight
import CanonicalHomotopy.Solvability.ThreeWeight
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace

/-!
# The estimate of a solution of `∂̄` on a shell

From the twisted estimate to a solution (module M15, part A, section 4; see
`blueprint/M15_Twisted.md`): the duality argument for a level of the exhaustion, the limit of the
levels, and `exists_isWeakDbar_shell`: if `∂∂̄r ≥ c` on `U = {r < 0}`, every closed `f ∈ L²(U)` of
degree `q + 1 ≥ 1` has a solution `u` with `∫_{-ε < r} |u|² ≤ (50 / c) ε ∫ |f|²`.

The duality argument is adapted from `CanonicalHomotopy/Solvability/ThreeWeight.lean` and the
passage to the limit from `Hormander.lean` in the same folder. The former adapts
`exists_weak_dbar_three_weight_two_region` of the repository google-deepmind/formal-papers (The
Formal Papers Authors, Apache 2.0 license; commit da9b15a), file
`PaperLib/Analysis/SeveralComplexVariables/DbarNeumannCompactness/WeightedDbarSolvability.lean`.
-/

@[expose] public noncomputable section

open Complex Finset Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Topology

namespace CH.Twisted

variable {n q : ℕ} {U : Set (Fin n → ℂ)} {τ A χ ψ Ψ φ φ₁ : (Fin n → ℂ) → ℝ} {c e M B : ℝ}
  {z : Fin n → ℂ} {v g : Finset (Fin n) → (Fin n → ℂ) → ℂ} {f : Form n}

/-! ### Duality -/

/-- The pairing with `v` in `L²(e^{-φ})` as a linear map on test forms. -/
theorem exists_pairing_map (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hv : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (v I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    ∃ L : c2CompactFormsOn U (q + 1) →ₗ[ℂ] ℂ, ∀ α, L α =
      ∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
        ∫ z in U, conj (v I z) * α.val I z * Real.exp (-φ z) ∂(piMeasure n) := by
  have hUm := hU.measurableSet
  have hψ (α : c2CompactFormsOn U (q + 1)) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (univ : Finset (Fin n))) :=
    memLp_two_open_of_continuous_compact hU hφ.continuousOn (α.property I hI).1.continuous
      (α.property I hI).2.1 (α.property I hI).2.2
  refine ⟨{ toFun := fun α ↦ ∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
              ∫ z in U, conj (v I z) * α.val I z * Real.exp (-φ z) ∂(piMeasure n)
            map_add' := fun α₁ α₂ ↦ ?_, map_smul' := fun s α ↦ ?_ }, fun α ↦ rfl⟩
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun I hI ↦ ?_
    have hi (α : c2CompactFormsOn U (q + 1)) :=
      ThreeWeight.integrableOn_conj_mul hU hφ.continuousOn (hv I hI) (hψ α I hI)
    rw [← integral_add (hi α₁) (hi α₂)]
    exact setIntegral_congr_fun hUm fun z _ ↦ by
      change conj (v I z) * (α₁.val I z + α₂.val I z) * _ = _
      ring
  · rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hUm fun z _ ↦ by
      change conj (v I z) * (s * α.val I z) * _ = _
      ring

/-- `α ↦ e^{-(φ - φ₁)} ϑ_φ α` as a linear map on test forms. -/
theorem exists_adjMap (φ φ₁ : (Fin n → ℂ) → ℝ) :
    ∃ Θ : c2CompactFormsOn U (q + 1) →ₗ[ℂ]
        ({K // K ∈ powersetCard q (univ : Finset (Fin n))} → (Fin n → ℂ) → ℂ),
      ∀ α K z, Θ α K z =
        (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K.val z := by
  refine ⟨{ toFun := fun α K z ↦
              (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K.val z
            map_add' := fun α₁ α₂ ↦ ?_, map_smul' := fun s α ↦ ?_ }, fun _ _ _ ↦ rfl⟩
  · funext K z
    simp only [Pi.add_apply]
    rw [← mul_add, ← ThreeWeight.weightedDelBarAdj_add φ α₁ α₂ K.property]
  · funext K z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul]
    rw [ThreeWeight.weightedDelBarAdj_smul]
    ring

theorem memLp_exp_mul_adj (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hφ₁ : ContinuousOn φ₁ U)
    (α : c2CompactFormsOn U (q + 1)) {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
    MemLp (fun z ↦ (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K z) 2
      (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₁)) := by
  obtain ⟨hc, hs, ht⟩ := weightedDelBarAdj_properties hU hφ α hK
  have hts : tsupport (fun z ↦ (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K z) ⊆
      tsupport (weightedDelBarAdj φ α.val K) := tsupport_mul_subset_right
  have hcont : Continuous
      (fun z ↦ (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K z) := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport (weightedDelBarAdj φ α.val K)
    · have hca : ContinuousOn
          (fun z ↦ (Real.exp (-(φ z - φ₁ z)) : ℂ) * weightedDelBarAdj φ α.val K z) U :=
        (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
          (hφ.continuousOn.sub hφ₁).neg)).mul hc.continuousOn
      exact hca.continuousAt (hU.mem_nhds (ht hz))
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hts h)] with y hy
      exact hy.symm
  exact memLp_two_open_of_continuous_compact hU hφ₁ hcont
    (IsCompact.of_isClosed_subset hs (isClosed_tsupport _) hts) (hts.trans ht)

/-- The Riesz representative of the pairing, in `L²(e^{-φ₁})`. -/
theorem exists_representative (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hφ₁ : ContinuousOn φ₁ U)
    (hv : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (v I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ α : c2CompactFormsOn U (q + 1),
      ‖∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
          ∫ z in U, conj (v I z) * α.val I z * Real.exp (-φ z) ∂(piMeasure n)‖ ≤
        C * √(∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖weightedDelBarAdj φ α.val K z‖ ^ 2 * Real.exp (-(2 * φ z - φ₁ z))
            ∂(piMeasure n))) :
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      (∀ K ∈ powersetCard q (univ : Finset (Fin n)),
        MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₁))) ∧
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤ C ^ 2 ∧
      ∀ α : c2CompactFormsOn U (q + 1),
        ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj φ α.val K z * Real.exp (-φ z)
            ∂(piMeasure n) =
        ∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
          ∫ z in U, conj (v I z) * α.val I z * Real.exp (-φ z) ∂(piMeasure n) := by
  have hUm := hU.measurableSet
  have hm : Measurable (U.indicator φ₁) := measurable_indicator_of_continuousOn_open hU hφ₁
  obtain ⟨L, hL⟩ := exists_pairing_map hU hφ hv
  obtain ⟨Θ, hΘ⟩ := exists_adjMap (U := U) (q := q) φ φ₁
  have hΘ' (α K) : Θ α K = fun z ↦ (Real.exp (-(φ z - φ₁ z)) : ℂ) *
      weightedDelBarAdj φ α.val K.val z := funext (hΘ α K)
  have hΘm (α) (K : {K // K ∈ powersetCard q (univ : Finset (Fin n))}) :
      MemLp (Θ α K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₁)) := by
    rw [hΘ']; exact memLp_exp_mul_adj hU hφ hφ₁ α K.property
  have hnorm (α : c2CompactFormsOn U (q + 1)) : ∑ K, ‖(hΘm α K).toLp (Θ α K)‖ ^ 2 =
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖weightedDelBarAdj φ α.val K z‖ ^ 2 * Real.exp (-(2 * φ z - φ₁ z))
            ∂(piMeasure n) := by
    rw [← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [norm_toLp_expWeightMeasure_sq hm (hΘm α K)]
    refine setIntegral_congr_fun hUm fun z hz ↦ ?_
    rw [Set.indicator_of_mem hz, hΘ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), sq (Real.exp _),
      show -(2 * φ z - φ₁ z) = -(φ z - φ₁ z) + -(φ z - φ₁ z) + -φ₁ z by ring, Real.exp_add,
      Real.exp_add]
    ring
  obtain ⟨x, hx, hxθ⟩ := ThreeWeight.exists_riesz_pi _ Θ hΘm L hC fun α ↦ by
    rw [hL, hnorm]; exact hbound α
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun K ↦
    if h : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (x ⟨K, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hux (K : {K // K ∈ powersetCard q (univ : Finset (Fin n))}) : u K.val = x K :=
    dite_eq_left K.property
  have humem (K : {K // K ∈ powersetCard q (univ : Finset (Fin n))}) : MemLp (u K.val) 2
      (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₁)) := hux K ▸ Lp.memLp (x K)
  have hxu (K : {K // K ∈ powersetCard q (univ : Finset (Fin n))}) :
      x K = (humem K).toLp (u K.val) := by
    refine Lp.ext ?_
    filter_upwards [(humem K).coeFn_toLp] with z hz
    rw [hz, hux]
  refine ⟨u, fun K hK ↦ humem ⟨K, hK⟩, ?_, fun α ↦ ?_⟩
  · rw [← Finset.sum_attach (powersetCard q Finset.univ)]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun K _ ↦ ?_) hx
    rw [hxu K, norm_toLp_expWeightMeasure_sq hm (humem K)]
    exact setIntegral_congr_fun hUm fun z hz ↦ by simp [Set.indicator_of_mem hz]
  · rw [← hL, ← hxθ α, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hxu K, inner_toLp_expWeightMeasure hm]
    refine setIntegral_congr_fun hUm fun z hz ↦ ?_
    simp only [Set.indicator_of_mem hz, hΘ]
    have he : (Real.exp (-(φ z - φ₁ z)) : ℂ) * (Real.exp (-φ₁ z) : ℂ) =
        (Real.exp (-φ z) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    linear_combination -(conj (u K.val z) * weightedDelBarAdj φ α.val K.val z * he)

/-- **Hörmander's duality argument**: a bound of the pairing of `v` with the test forms by the norm
of `ϑ_φ α` in `L²(e^{-(2φ - φ₁)})` gives a solution of `∂̄u = v` in `L²(e^{-φ₁})`. -/
theorem exists_hasWeakDelBarFormOn_of_norm_le (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hφ₁ : ContinuousOn φ₁ U)
    (hv : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (v I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ α : c2CompactFormsOn U (q + 1),
      ‖∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
          ∫ z in U, conj (v I z) * α.val I z * Real.exp (-φ z) ∂(piMeasure n)‖ ≤
        C * √(∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖weightedDelBarAdj φ α.val K z‖ ^ 2 * Real.exp (-(2 * φ z - φ₁ z))
            ∂(piMeasure n))) :
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ, HasWeakDelBarFormOn (piMeasure n) U q u v ∧
      (∀ K ∈ powersetCard q (univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤ C ^ 2 := by
  obtain ⟨u, humem, hub, hpair⟩ := exists_representative hU hφ hφ₁ hv hC hbound
  have key {ϕ : (Fin n → ℂ) → ℝ} (hϕ : ContinuousOn ϕ U) {a : (Fin n → ℂ) → ℂ}
      (ha : MemLp a 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator ϕ))) :
      IntegrableOn (fun z ↦ ‖a z‖ ^ 2 * Real.exp (-ϕ z)) U (piMeasure n) ∧
        LocallyIntegrableOn a U (piMeasure n) := by
    have h := (memLp_two_expWeightMeasure_iff (measurable_indicator_of_continuousOn_open hU hϕ)).1
      ha
    have h2 := (integrableOn_exp_neg_iff_indicator_open hU).2 h.2
    exact ⟨h2, locallyIntegrableOn_of_weighted_l2_open hU hϕ h.1 h2⟩
  exact ⟨u, ThreeWeight.hasWeakDelBarFormOn_of_pairing hU hφ (fun K hK ↦ (key hφ₁ (humem K hK)).2)
    (fun I hI ↦ (key hφ.continuousOn (hv I hI)).2) hpair, fun K hK ↦ (key hφ₁ (humem K hK)).1, hub⟩

/-! ### The solution for a fixed level -/

theorem memLp_weighted_of_nonneg (hU : IsOpen U) (hχ : ContinuousOn χ U) (hχ0 : ∀ z ∈ U, 0 ≤ χ z)
    {a : (Fin n → ℂ) → ℂ} (ha : MemLp a 2 ((piMeasure n).restrict U)) :
    MemLp a 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator χ)) := by
  have hUm := hU.measurableSet
  have hm : Measurable (U.indicator χ) := measurable_indicator_of_continuousOn_open hU hχ
  rw [memLp_two_expWeightMeasure_iff hm, ← integrableOn_exp_neg_iff_indicator_open hU]
  refine ⟨ha.aestronglyMeasurable, ?_⟩
  refine ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).1 ha).mono'
    ((ha.aestronglyMeasurable.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hχ.neg).aestronglyMeasurable hUm)) ?_
  refine (ae_restrict_iff' hUm).2 (.of_forall fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hχ0 z hz]))

/-- Cauchy–Schwarz for the pairing, with the weights `0` and `χ + ψ ≤ 2χ`. -/
theorem norm_sum_pairing_le (hU : IsOpen U) (hχ : ContinuousOn χ U) (hψ : ContinuousOn ψ U)
    (hψ0 : ∀ z ∈ U, 0 ≤ ψ z) (hψχ : ∀ z ∈ U, ψ z ≤ χ z) {p : ℕ}
    (hv : ∀ I ∈ powersetCard p (univ : Finset (Fin n)), MemLp (v I) 2 ((piMeasure n).restrict U))
    (hg : ∀ I ∈ powersetCard p (univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator χ))) :
    ‖∑ I ∈ powersetCard p (univ : Finset (Fin n)),
        ∫ z in U, conj (v I z) * g I z * Real.exp (-χ z) ∂(piMeasure n)‖ ≤
      √(∫ z in U, degSq p v z ∂(piMeasure n)) *
        √(∫ z in U, degSq p g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n)) := by
  have hχ0 : ∀ z ∈ U, 0 ≤ χ z := fun z hz ↦ (hψ0 z hz).trans (hψχ z hz)
  have hi (I) (hI : I ∈ powersetCard p (univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ conj (v I z) * g I z * Real.exp (-χ z)) U (piMeasure n) :=
    ThreeWeight.integrableOn_conj_mul hU hχ
      (memLp_weighted_of_nonneg hU hχ hχ0 (hv I hI)) (hg I hI)
  rw [← integral_finsetSum _ hi]
  have hV : IntegrableOn (degSq p v) U (piMeasure n) :=
    integrable_finsetSum _ fun I hI ↦
      (memLp_two_iff_integrable_sq_norm (hv I hI).aestronglyMeasurable).1 (hv I hI)
  have hG := integrableOn_degSq_add hU hχ hψ hψ0 hg
  have h2 := integral_sqrt_mul_sqrt_le (μ := (piMeasure n).restrict U) (degSq_nonneg p v)
    (fun z ↦ mul_nonneg (degSq_nonneg p g z) (Real.exp_nonneg (-(χ z + ψ z)))) hV hG
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) h2.1
    ((ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_))).trans h2.2)
  dsimp only
  rw [← sum_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← Real.sqrt_mul (degSq_nonneg _ _ _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : ‖∑ I ∈ powersetCard p (univ : Finset (Fin n)), conj (v I z) * g I z‖ ^ 2 ≤
      degSq p v z * degSq p g z := by
    have h4 : ‖∑ I ∈ powersetCard p (univ : Finset (Fin n)), conj (v I z) * g I z‖ ≤
        ∑ I ∈ powersetCard p (univ : Finset (Fin n)), ‖v I z‖ * ‖g I z‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun I _ ↦ by rw [norm_mul, RCLike.norm_conj])
    exact (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have h5 : Real.exp (-χ z) ^ 2 ≤ Real.exp (-(χ z + ψ z)) := by
    rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hψχ z hz])
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul h3 h5 (sq_nonneg _) (mul_nonneg (degSq_nonneg _ _ _) (degSq_nonneg _ _ _))

/-- The bound of the pairing of the data with a test form. -/
theorem norm_pairing_data_le (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hv : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (v I) 2 ((piMeasure n).restrict U))
    (hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) v 0) (α : c2CompactFormsOn U (q + 1)) :
    ‖∑ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
        ∫ z in U, conj (v I z) * α.val I z * Real.exp (-χ z) ∂(piMeasure n)‖ ≤
      √(2 / c * ∫ z in U, degSq (q + 1) v z ∂(piMeasure n)) *
        √(∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
            Real.exp (-(2 * χ z - (χ z - ψ z + Real.log (τ z + A z)))) ∂(piMeasure n)) := by
  have hχc := hW.contDiffOn.continuousOn
  have hψc := hW.contDiffOn_right.continuousOn
  have hvw (I) (hI : I ∈ powersetCard (q + 1) (univ : Finset (Fin n))) :=
    memLp_weighted_of_nonneg hU hχc (fun z hz ↦ (hW.nonneg z hz).trans (hW.le z hz)) (hv I hI)
  obtain ⟨g, hg, hpair, hgcl, hgadj⟩ := exists_projected_closed_form hU hW.contDiffOn hvw hcl α
  rw [hpair]
  have h1 := norm_sum_pairing_le hU hχc hψc hW.nonneg hW.le hv hg
  have h2 := twisted_apriori hU hT hW α hg hgcl hgadj
  have e1 : ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ∫ z in U, ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
        Real.exp (-(2 * χ z - (χ z - ψ z + Real.log (τ z + A z)))) ∂(piMeasure n) =
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z in U, (τ z + A z) * ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
          Real.exp (-(χ z + ψ z)) ∂(piMeasure n) := by
    refine Finset.sum_congr rfl fun K _ ↦ setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
    rw [show -(2 * χ z - (χ z - ψ z + Real.log (τ z + A z))) =
      Real.log (τ z + A z) + -(χ z + ψ z) by ring, Real.exp_add,
      Real.exp_log (add_pos (hT.pos z hz) (hT.pos_right z hz))]
    ring
  rw [e1]
  refine h1.trans ?_
  have hc := hT.c_pos
  have hV0 : 0 ≤ ∫ z in U, degSq (q + 1) v z ∂(piMeasure n) :=
    integral_nonneg fun z ↦ degSq_nonneg _ _ _
  rw [mul_comm (2 / c), Real.sqrt_mul hV0, mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2 / c)]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact h2

/-- The solution for the level `k` of the exhaustion; its weight is `1 / (τ + A)` on `{Ψ ≤ k}`. -/
theorem exists_solution_level (hU : IsPshExhaustion U Ψ) (hT : IsTwist U τ A c e M B)
    (hv : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (v I) 2 ((piMeasure n).restrict U))
    (hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) v 0) (k : ℕ) :
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      (∀ z ∈ U, Ψ z ≤ k → φ₁ z = Real.log (τ z + A z)) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u v ∧
      (∀ K ∈ powersetCard q (univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤
        2 / c * ∫ z in U, degSq (q + 1) v z ∂(piMeasure n) := by
  obtain ⟨χ, ψ, η, hW, h0⟩ := exists_isCutoffWeights hU.isOpen hU.contDiffOn
    (fun z hz w ↦ by
      rw [leviForm_self_eq_sum ((hU.contDiffOn.contDiffAt (hU.isOpen.mem_nhds hz)).of_le
        (by simp))]
      exact hU.le_levi z hz w)
    (fun m ↦ hU.isCompact m) hT.M_nonneg k
  have hχc := hW.contDiffOn.continuousOn
  have hφ₁ : ContinuousOn (fun z ↦ χ z - ψ z + Real.log (τ z + A z)) U :=
    (hχc.sub hW.contDiffOn_right.continuousOn).add
      ((hT.contDiffOn.continuousOn.add hT.continuousOn).log
        fun z hz ↦ (add_pos (hT.pos z hz) (hT.pos_right z hz)).ne')
  have hvw (I) (hI : I ∈ powersetCard (q + 1) (univ : Finset (Fin n))) :=
    memLp_weighted_of_nonneg hU.isOpen hχc (fun z hz ↦ (hW.nonneg z hz).trans (hW.le z hz))
      (hv I hI)
  obtain ⟨u, h1, h2, h3⟩ := exists_hasWeakDelBarFormOn_of_norm_le hU.isOpen hW.contDiffOn hφ₁ hvw
    (Real.sqrt_nonneg _) (norm_pairing_data_le hU.isOpen hT hW hv hcl)
  have hc := hT.c_pos
  have hV0 : 0 ≤ ∫ z in U, degSq (q + 1) v z ∂(piMeasure n) :=
    integral_nonneg fun z ↦ degSq_nonneg _ _ _
  refine ⟨_, u, fun z hz hk ↦ ?_, h1, h2, h3.trans_eq (Real.sq_sqrt (by positivity))⟩
  rw [(h0 z hz hk).1, (h0 z hz hk).2]; ring

/-! ### The translation to the notation of this project -/

theorem normSum_degPart (p : ℕ) (v : Form n) (z : Fin n → ℂ) :
    normSum (degPart p v · z) = degSq p v z := by
  rw [normSum, degSq, powersetCard_eq_filter, sum_filter, Finset.powerset_univ]
  refine sum_congr rfl fun J _ ↦ ?_
  unfold degPart
  split_ifs <;> simp

theorem isWeakDbar_degPart (hfq : IsDegree (q + 1) f)
    (h : HasWeakDelBarFormOn (piMeasure n) U q v f) : IsWeakDbar U (degPart q v) f := by
  obtain ⟨c, hc0, hc⟩ := exists_piMeasure_eq_smul n
  refine isWeakDbar_iff_integral.2 fun η h1 h2 h3 J ↦ ?_
  by_cases hJ : #J = q + 1
  · have h := h.2.2 η h1 h2 h3 J (mem_powersetCard.2 ⟨subset_univ _, hJ⟩)
    simp only [hc, integral_smul_nnreal_measure, mul_smul_comm, ← smul_sum] at h
    rw [← smul_neg] at h
    refine (smul_right_injective ℂ hc0 h).trans (congrArg _ (sum_congr rfl fun j hj ↦ ?_))
    rw [degPart, ite_eq_left (by rw [card_erase_of_mem hj, hJ]; rfl)]
  · rw [hfq J hJ, eq_comm, neg_eq_iff_eq_neg]
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [degPart, ite_eq_right (by
      rw [card_erase_of_mem hj]; have := card_pos.2 ⟨j, hj⟩; omega)]
    simp

/-- The solution for the level `k`, with `volume` and the forms of all degrees. -/
theorem exists_isWeakDbar_level (hU : IsPshExhaustion U Ψ) (hT : IsTwist U τ A c e M B)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) (k : ℕ) :
    ∃ u : Form n, IsDegree q u ∧
      (∀ J, AEStronglyMeasurable (u J) (volume.restrict {z ∈ U | Ψ z < k})) ∧
      IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-Real.log (τ z + A z)))
        {z ∈ U | Ψ z < k} ∧
      ∫ z in {z ∈ U | Ψ z < k}, normSum (u · z) * Real.exp (-Real.log (τ z + A z)) ≤
        2 / c * ∫ z in U, normSum (f · z) ∧
      IsWeakDbar {z ∈ U | Ψ z < k} u f := by
  obtain ⟨c', hc0, hc'⟩ := exists_piMeasure_eq_smul n
  have hmem (J : Finset (Fin n)) : MemLp (f J) 2 ((piMeasure n).restrict U) := by
    rw [hc', Measure.restrict_smul]
    exact (hf J).smul_measure ENNReal.coe_ne_top
  have hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) f 0 := by
    have hl (J : Finset (Fin n)) : LocallyIntegrableOn (f J) U (piMeasure n) :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hmem J).locallyIntegrable (by norm_num))
    rw [hc'] at hl ⊢
    exact hasWeakDelBarFormOn_closed hfc c' _ hl
  obtain ⟨φ₁, v, heq, hweak, hint, hsum⟩ := exists_solution_level hU hT (fun J _ ↦ hmem J) hcl k
  have hVU : {z ∈ U | Ψ z < k} ⊆ U := fun z hz ↦ hz.1
  have hVo : IsOpen {z ∈ U | Ψ z < k} :=
    hU.contDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hint' (J : Finset (Fin n)) (hJ : J ∈ powersetCard q (univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖v J z‖ ^ 2 * Real.exp (-φ₁ z)) U := by
    have h := hint J hJ
    rw [hc', IntegrableOn, Measure.restrict_smul] at h
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top).1 h
  have hff : degPart (q + 1) f = f := by
    funext J; by_cases h : #J = q + 1
    · simp [degPart, h]
    · simp [degPart, h, hfq J h]
  have hsum' : ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ∫ z in U, ‖v K z‖ ^ 2 * Real.exp (-φ₁ z) ≤ 2 / c * ∫ z in U, normSum (f · z) := by
    simp only [hc', Measure.restrict_smul, integral_smul_nnreal_measure, ← smul_sum] at hsum
    rw [mul_smul_comm] at hsum
    refine (le_of_smul_le_smul_of_pos_left hsum (pos_iff_ne_zero.2 hc0)).trans_eq ?_
    simp only [← normSum_degPart, hff]
  have hpt : EqOn (fun z ↦ normSum (degPart q v · z) * Real.exp (-Real.log (τ z + A z)))
      (fun z ↦ ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) {z ∈ U | Ψ z < k} := fun z hz ↦ by
    simp only [normSum_degPart, degSq, sum_mul, heq z hz.1 hz.2.le]
  have hsi : IntegrableOn (fun z ↦ ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) U := integrable_finsetSum _ hint'
  refine ⟨degPart q v, fun J hJ ↦ by simp [degPart, hJ], fun J ↦ ?_,
    (hsi.mono_set hVU).congr_fun hpt.symm hVo.measurableSet, ?_,
    (isWeakDbar_degPart hfq hweak).mono hVU⟩
  · by_cases hJ : #J = q
    · rw [degPart, ite_eq_left hJ]
      have h := (hweak.1 J (mem_powersetCard.2 ⟨subset_univ _, hJ⟩)).aestronglyMeasurable
      rw [hc', Measure.restrict_smul] at h
      exact (h.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 hc0))).mono_set hVU
    · rw [degPart, ite_eq_right hJ]; exact aestronglyMeasurable_const
  · rw [setIntegral_congr_fun hVo.measurableSet hpt]
    refine (setIntegral_mono_set hsi (.of_forall fun z ↦ sum_nonneg fun _ _ ↦ by positivity)
        (Eventually.of_forall hVU)).trans ?_
    rw [integral_finsetSum _ hint']
    exact hsum'

/-! ### The twisted theorem -/

/-- **The twisted Morrey–Kohn estimate for solutions**: for a twist `τ`, `A` the equation `∂̄u = f`
has a solution with `∫ |u|² / (τ + A) ≤ (2 / c) ∫ |f|²`, in all degrees `q + 1 ≥ 1` of
`f`. -/
theorem exists_isWeakDbar_twisted (hU : IsPshExhaustion U Ψ) (hT : IsTwist U τ A c e M B)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict U)) ∧ IsWeakDbar U u f ∧
      IntegrableOn (fun z ↦ normSum (u · z) * (τ z + A z)⁻¹) U ∧
      ∫ z in U, normSum (u · z) * (τ z + A z)⁻¹ ≤
        2 / c * ∫ z in U, normSum (f · z) := by
  choose v hvq hvm hvi hvB hvd using exists_isWeakDbar_level hU hT hfq hf hfc
  have hVo (k : ℕ) : IsOpen {z ∈ U | Ψ z < k} :=
    hU.contDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hVm : Monotone fun k : ℕ ↦ {z ∈ U | Ψ z < k} := fun a b hab z hz ↦
    ⟨hz.1, hz.2.trans_le (Nat.cast_le.2 hab)⟩
  have hVU : ⋃ k : ℕ, {z ∈ U | Ψ z < k} = U :=
    Subset.antisymm (iUnion_subset fun _ _ hz ↦ hz.1) fun z hz ↦
      let ⟨k, hk⟩ := exists_nat_gt (Ψ z)
      mem_iUnion.2 ⟨k, hz, hk⟩
  have hfl (J : Finset (Fin n)) : LocallyIntegrableOn (f J) U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hf J).locallyIntegrable (by norm_num))
  have hσ (z) (hz : z ∈ U) : 0 < τ z + A z := add_pos (hT.pos z hz) (hT.pos_right z hz)
  obtain ⟨u, huq, hum, hud, hui, huB⟩ :=
    exists_isWeakDbar_of_forall_nat (φ := fun z ↦ Real.log (τ z + A z)) hVo hVm hVU
      ((hT.contDiffOn.continuousOn.add hT.continuousOn).log fun z hz ↦ (hσ z hz).ne')
      hfl hvm hvi hvB hvq hvd
  have he : EqOn (fun z ↦ normSum (u · z) * Real.exp (-Real.log (τ z + A z)))
      (fun z ↦ normSum (u · z) * (τ z + A z)⁻¹) U := fun z hz ↦ by
    simp only [Real.exp_neg, Real.exp_log (hσ z hz)]
  refine ⟨u, huq, fun J ↦ memLp_of_weighted_open (C := M * B) hU.isOpen (fun z hz ↦ ?_)
    (hum J) hui, hud, hui.congr_fun he hU.isOpen.measurableSet, ?_⟩
  · exact (Real.log_le_self (hσ z hz).le).trans ((hT.add_le z hz).trans
      (mul_le_mul_of_nonneg_left (hT.le z hz) hT.M_nonneg))
  · rwa [← setIntegral_congr_fun hU.isOpen.measurableSet he]

end CH.Twisted

namespace CH

/-- **The estimate on the shell** `{-ε < r < 0}`. -/
theorem exists_isWeakDbar_shell {n q : ℕ} {U : Set (Fin n → ℂ)} {Ψ r : (Fin n → ℂ) → ℝ}
    {f : Form n} (hU : IsPshExhaustion U Ψ) (hr : ContDiffOn ℝ ∞ r U) {c T : ℝ} (hc : 0 < c)
    (hcr : ∀ z ∈ U, ∀ v, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi r z v)
    (hr0 : ∀ z ∈ U, r z < 0) (hrT : ∀ z ∈ U, -r z ≤ T)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict U)) ∧ IsWeakDbar U u f ∧
      ∫ z in {z ∈ U | -ε < r z}, normSum (u · z) ≤
        50 / c * ε * ∫ z in U, normSum (f · z) := by
  have hT := Twisted.isTwist_shell hU.isOpen hr hc hcr hr0
    (fun z hz ↦ (hrT z hz).trans (le_max_left T 0)) (le_max_right _ _) hε
  obtain ⟨u, huq, huL, hud, hui, huB⟩ := Twisted.exists_isWeakDbar_twisted hU hT hfq hf hfc
  refine ⟨u, huq, huL, hud, ?_⟩
  have hSo : IsOpen {z ∈ U | -ε < r z} :=
    hr.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Ioi
  have h1 : ∫ z in {z ∈ U | -ε < r z}, normSum (u · z) ≤
      ∫ z in {z ∈ U | -ε < r z}, 25 * ε * (normSum (u · z) *
        (Twisted.twTau ε (r z) + Twisted.twA ε (r z))⁻¹) := by
    refine integral_mono_of_nonneg (.of_forall fun z ↦ normSum_nonneg _)
      ((hui.mono_set fun z (hz : z ∈ {z ∈ U | -ε < r z}) ↦ hz.1).const_mul _) ?_
    filter_upwards [ae_restrict_mem hSo.measurableSet] with z hz
    have h0 := add_pos (hT.pos z hz.1) (hT.pos_right z hz.1)
    have h2 := Twisted.twTau_add_twA_le_shell hε hz.2.le
    rw [mul_left_comm]
    refine le_mul_of_one_le_right (normSum_nonneg _) ?_
    rw [← div_eq_mul_inv]
    exact (one_le_div h0).2 h2
  rw [integral_const_mul] at h1
  have h2 := setIntegral_mono_set hui ((ae_restrict_iff' hU.isOpen.measurableSet).2
    (.of_forall fun z hz ↦ mul_nonneg (normSum_nonneg _)
      (inv_nonneg.2 (add_pos (hT.pos z hz) (hT.pos_right z hz)).le)))
    (Eventually.of_forall fun z (hz : z ∈ {z ∈ U | -ε < r z}) ↦ hz.1)
  exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans huB) (by positivity))).trans_eq (by ring)

end CH
