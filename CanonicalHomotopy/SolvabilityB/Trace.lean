/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Existence

/-!
# Regularizations near the boundary

The convolution `moll b V` of `V` with a bump function `b` of radius `δ`, centred at `0`, is smooth
on `ℂⁿ`. This file proves the bound of its trace on `∂D`, `∫_{∂D} |moll b V|² dσ₀ ≤ (C/δ) ∫_S |V|²
dm`, where `S` contains the points at distance at most `δ` from `∂D`, that `∂̄` commutes with the
convolution at the points of an open set `U` whose `δ`-ball is contained in `U`, and the uniform
convergence `moll b g → g` (module M15, part B; see `blueprint/M15_SolvabilityB.md`, section 2).

The bound of the trace is a consequence of `σ₀(B(w, δ)) ≤ (C/δ) |B(w, δ)|`, which follows from the
divergence theorem `integral_bdryMeasure_mul_dbarRho`. No surface measure is needed.

## Main statements

* `exists_measureReal_closedBall_le`: the measure of a ball for `σ₀`.
* `exists_integral_sq_moll_le`: the bound of the trace.
* `dbar_moll_indicator`: `∂̄(moll b u) = moll b (∂̄u)`.
* `exists_norm_moll_indicator_sub_le`: uniform convergence.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Metric
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {U S : Set (Fin n → ℂ)} {u v : Form n}
  {V V' g : (Fin n → ℂ) → ℂ}

/-! ## The measure of a ball for `σ₀` -/

/-- Cutoff functions for the balls of `ℂⁿ`, with a derivative of the order of the inverse of the
radius. -/
theorem exists_cutoff_closedBall (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Fin n → ℂ) (δ : ℝ), 0 < δ →
    ∃ ζ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) ∧
      (∀ z ∈ closedBall w δ, ζ z = 1) ∧ (∀ z ∉ closedBall w (2 * δ), ζ z = 0) ∧
      (∀ z ∉ closedBall w (2 * δ), ∀ j, dzbar j (fun y ↦ (ζ y : ℂ)) z = 0) ∧
      ∀ z j, ‖dzbar j (fun y ↦ (ζ y : ℂ)) z‖ ≤ M / δ := by
  let β : ContDiffBump (0 : Fin n → ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  set g : (Fin n → ℂ) → ℂ := fun y ↦ (β y : ℂ)
  have hgs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hgc : HasCompactSupport g := β.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb (j : Fin n) : ∃ M, ∀ y, ‖dzbar j g y‖ ≤ M := by
    refine HasCompactSupport.exists_bound_of_continuous ?_
      (contDiff_dzbar (m := 0) (m' := ∞) hgs (by exact WithTop.coe_le_coe.2 le_top)).continuous
    exact hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_dzbar_subset g j)
  choose M hM using hb
  refine ⟨∑ j, |M j|, sum_nonneg fun _ _ ↦ abs_nonneg _, fun w δ hδ ↦ ?_⟩
  set ζ : (Fin n → ℂ) → ℝ := fun z ↦ β (δ⁻¹ • (z - w))
  have hnorm (z : Fin n → ℂ) : ‖δ⁻¹ • (z - w)‖ = δ⁻¹ * dist z w := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), dist_eq_norm]
  have hout (z : Fin n → ℂ) (hz : z ∉ closedBall w (2 * δ)) : ζ z = 0 := by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, hnorm, inv_mul_eq_div]
    exact (le_div_iff₀ hδ).2 (not_le.1 hz).le
  have hzero (z : Fin n → ℂ) (hz : z ∉ closedBall w (2 * δ)) (j : Fin n) :
      dzbar j (fun y ↦ (ζ y : ℂ)) z = 0 := by
    have : (fun y ↦ (ζ y : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hz)
        fun y hy ↦ by simp [hout y hy]
    rw [dzbar_congr this, dzbar_const]
  refine ⟨ζ, β.contDiff.comp (by fun_prop), fun z ↦ ⟨β.nonneg, β.le_one⟩, fun z hz ↦ ?_, hout,
    hzero, fun z j ↦ ?_⟩
  · refine β.one_of_mem_closedBall ?_
    change δ⁻¹ • (z - w) ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff, hnorm, inv_mul_eq_div]
    exact (div_le_one hδ).2 hz
  have hA : HasFDerivAt (fun y : Fin n → ℂ ↦ δ⁻¹ • (y - w))
      (δ⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ)) z :=
    ((hasFDerivAt_id z).sub_const w).const_smul δ⁻¹
  have hD : HasFDerivAt (fun y ↦ (ζ y : ℂ))
      ((fderiv ℝ g (δ⁻¹ • (z - w))).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℂ))) z :=
    ((hgs.differentiable (by simp)) _).hasFDerivAt.comp z hA
  have h1 : dzbar j (fun y ↦ (ζ y : ℂ)) z = (δ⁻¹ : ℝ) * dzbar j g (δ⁻¹ • (z - w)) := by
    simp only [dzbar, hD.fderiv, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
    ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hδ.le), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((hM j _).trans ?_) (inv_nonneg.2 hδ.le)
  exact (le_abs_self _).trans (single_le_sum (f := fun i ↦ |M i|) (fun _ _ ↦ abs_nonneg _)
    (mem_univ j))

/-- The divergence theorem for the field `ζ ∂ρ`. -/
theorem integral_bdryMeasure_mul_normSq_dbarRho (hρ : IsDefining ρ) {ζ : (Fin n → ℂ) → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) :
    ((∫ x, ζ x * ∑ j, ‖dbarRho ρ x j‖ ^ 2 ∂bdryMeasure ρ : ℝ) : ℂ) =
      ∫ z in dom ρ, ∑ j, (dzbar j (fun y ↦ (ζ y : ℂ)) z * conj (dbarRho ρ z j) +
        ζ z * dzbar j (fun y ↦ conj (dbarRho ρ y j)) z) := by
  have hζc : ContDiff ℝ ∞ fun y ↦ (ζ y : ℂ) := Complex.ofRealCLM.contDiff.comp hζ
  have hθc (j : Fin n) : ContDiff ℝ ∞ fun y ↦ conj (dbarRho ρ y j) :=
    Complex.conjCLE.contDiff.comp (contDiff_dbarRho hρ.contDiff j)
  have h := integral_bdryMeasure_mul_dbarRho hρ
    (ψ := fun j y ↦ (ζ y : ℂ) * conj (dbarRho ρ y j)) fun j ↦ hζc.mul (hθc j)
  rw [← integral_complex_ofReal]
  refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) (h.trans
    (integral_congr_ae (.of_forall fun z ↦ sum_congr rfl fun j _ ↦ ?_)))
  · simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [mul_assoc, Complex.conj_mul']
  · exact dzbar_mul (hζc.differentiable (by simp) z) ((hθc j).differentiable (by simp) z)

/-- `σ₀(B(w, δ)) ≤ (C/δ) |B(w, δ)|` for the closed balls of radius `δ ≤ 1`. -/
theorem exists_measureReal_closedBall_le (hρ : IsDefining ρ) : ∃ C, 0 ≤ C ∧
    ∀ (w : Fin n → ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (bdryMeasure ρ).real (closedBall w δ) ≤ C / δ * volume.real (closedBall w δ) := by
  obtain ⟨c, hc, hcle⟩ := exists_le_normSq_dbarRho hρ
  obtain ⟨K, hK0, hK⟩ := exists_norm_dbarRho_le hρ
  obtain ⟨M, hM0, hM⟩ := exists_cutoff_closedBall n
  have hθc (j : Fin n) : ContDiff ℝ ∞ fun y ↦ conj (dbarRho ρ y j) :=
    Complex.conjCLE.contDiff.comp (contDiff_dbarRho hρ.contDiff j)
  have hcont : Continuous fun z ↦ ∑ j, ‖dzbar j (fun y ↦ conj (dbarRho ρ y j)) z‖ :=
    continuous_finsetSum _ fun j _ ↦ (contDiff_dzbar (m := 0) (m' := ∞) (hθc j)
      (by exact WithTop.coe_le_coe.2 le_top)).continuous.norm
  obtain ⟨K₁, hK₁⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hcont.continuousOn
  set K' := max K₁ 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set d := Module.finrank ℝ (Fin n → ℂ)
  refine ⟨(n * M * K + K') * 2 ^ d / c, by positivity, fun w δ hδ hδ1 ↦ ?_⟩
  obtain ⟨ζ, hζ, h01, h1, h0, hd0, hd⟩ := hM w δ hδ
  have hint : Integrable (fun x ↦ ζ x * ∑ j, ‖dbarRho ρ x j‖ ^ 2) (bdryMeasure ρ) :=
    integrable_bdryMeasure_of_continuous hρ (hζ.continuous.mul (continuous_finsetSum _
      fun j _ ↦ (contDiff_dbarRho hρ.contDiff j).continuous.norm.pow 2))
  have := isFiniteMeasure_bdryMeasure ρ
  have hlow : c * (bdryMeasure ρ).real (closedBall w δ) ≤
      ∫ x, ζ x * ∑ j, ‖dbarRho ρ x j‖ ^ 2 ∂bdryMeasure ρ := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const c measurableSet_closedBall]
    refine integral_mono_ae ((integrable_const c).indicator measurableSet_closedBall) hint ?_
    filter_upwards [ae_mem_frontier ρ] with x hx
    by_cases hxb : x ∈ closedBall w δ
    · have h2 := hcle x (frontier_subset_closure hx)
      have h3 : ρ x = 0 := frontier_lt_subset_eq hρ.contDiff.continuous continuous_const hx
      rw [h3, neg_zero, add_zero] at h2
      rwa [indicator_of_mem hxb, h1 x hxb, one_mul]
    · rw [indicator_of_notMem hxb]
      exact mul_nonneg (h01 x).1 (sum_nonneg fun _ _ ↦ sq_nonneg _)
  set G : (Fin n → ℂ) → ℂ := fun z ↦ ∑ j, (dzbar j (fun y ↦ (ζ y : ℂ)) z * conj (dbarRho ρ z j) +
    ζ z * dzbar j (fun y ↦ conj (dbarRho ρ y j)) z) with hG
  have hGb : ∀ z ∈ dom ρ ∩ closedBall w (2 * δ), ‖G z‖ ≤ (n * M * K + K') / δ := by
    intro z hz
    have hzc : z ∈ closure (dom ρ) := subset_closure hz.1
    have h2 : ‖G z‖ ≤ ∑ j : Fin n, (M / δ * K +
        ‖dzbar j (fun y ↦ conj (dbarRho ρ y j)) z‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ (norm_add_le _ _).trans
        (add_le_add ?_ ?_))
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hd z j) (hK z hzc j) (norm_nonneg _) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h01 z).2
    have h3 : ∑ j, ‖dzbar j (fun y ↦ conj (dbarRho ρ y j)) z‖ ≤ K' :=
      (le_abs_self _).trans ((hK₁ z hzc).trans (le_max_left _ _))
    have h4 : K' ≤ K' / δ := le_div_self hK'0 hδ hδ1
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine h2.trans (le_of_le_of_eq (add_le_add le_rfl (h3.trans h4)) ?_)
    ring
  have hGs : ∫ z in dom ρ, G z = ∫ z in dom ρ ∩ closedBall w (2 * δ), G z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_dom hρ)
      inter_subset_left fun z hz ↦ ?_
    have hz' : z ∉ closedBall w (2 * δ) := fun h ↦ hz.2 ⟨hz.1, h⟩
    exact sum_eq_zero fun j _ ↦ by rw [hd0 z hz' j, h0 z hz']; simp
  have hup : ∫ x, ζ x * ∑ j, ‖dbarRho ρ x j‖ ^ 2 ∂bdryMeasure ρ ≤
      (n * M * K + K') / δ * volume.real (closedBall w (2 * δ)) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real,
      integral_bdryMeasure_mul_normSq_dbarRho hρ hζ, ← hG, hGs]
    refine (norm_setIntegral_le_of_norm_le_const ((measure_mono inter_subset_right).trans_lt
      measure_closedBall_lt_top) hGb).trans ?_
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right
      measure_closedBall_lt_top.ne) (by positivity)
  have hvol : volume.real (closedBall w (2 * δ)) = 2 ^ d * volume.real (closedBall w δ) := by
    rw [Measure.addHaar_real_closedBall volume w (by positivity : (0 : ℝ) ≤ 2 * δ),
      Measure.addHaar_real_closedBall volume w hδ.le, mul_pow]
    ring
  have h5 := hlow.trans hup
  rw [hvol] at h5
  rw [show (n * M * K + K') * 2 ^ d / c / δ * volume.real (closedBall w δ) =
    (n * M * K + K') / δ * (2 ^ d * volume.real (closedBall w δ)) / c by ring, le_div_iff₀ hc,
    mul_comm]
  exact h5

/-- The convolution of `σ₀` with a bump function of radius `δ` is at most `C/δ`. -/
theorem exists_integral_normed_le (hρ : IsDefining ρ) : ∃ C, 0 ≤ C ∧
    ∀ b : ContDiffBump (0 : Fin n → ℂ), b.rOut ≤ 1 → b.rOut ≤ 2 * b.rIn → ∀ w,
      ∫ x, b.normed volume (x - w) ∂bdryMeasure ρ ≤ C / b.rOut := by
  obtain ⟨C, hC0, hC⟩ := exists_measureReal_closedBall_le hρ
  set d := Module.finrank ℝ (Fin n → ℂ)
  refine ⟨2 ^ d * C, by positivity, fun b hb1 hb2 w ↦ ?_⟩
  set δ := b.rOut with hδ
  have hδ0 : 0 < δ := b.rOut_pos
  set v := volume.real (closedBall w δ) with hv
  have hv0 : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume w hδ0).ne'
    measure_closedBall_lt_top.ne
  have hv' : volume.real (closedBall (0 : Fin n → ℂ) δ) = v := by
    rw [hv, Measure.addHaar_real_closedBall volume (0 : Fin n → ℂ) hδ0.le,
      Measure.addHaar_real_closedBall volume w hδ0.le]
  have := isFiniteMeasure_bdryMeasure ρ
  have hle (x : Fin n → ℂ) : b.normed volume (x - w) ≤
      (closedBall w δ).indicator (fun _ ↦ 2 ^ d / v) x := by
    by_cases hx : x ∈ closedBall w δ
    · rw [indicator_of_mem hx, ← hv']
      exact ContDiffBump.normed_le_div_measure_closedBall_rOut b volume 2 hb2 _
    · have h1 : x - w ∉ closedBall (0 : Fin n → ℂ) b.rOut := by
        rwa [mem_closedBall_zero_iff, ← dist_eq_norm, ← hδ]
      have h2 : b.normed volume (x - w) = 0 := by exact_mod_cast bump_eq_zero b h1
      rw [indicator_of_notMem hx, h2]
  have hi : Integrable (fun x ↦ b.normed volume (x - w)) (bdryMeasure ρ) :=
    integrable_bdryMeasure_of_continuous hρ
      (b.continuous_normed.comp (continuous_id.sub continuous_const))
  refine (integral_mono hi ((integrable_const _).indicator measurableSet_closedBall) hle).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hC w δ hδ0 hb1) (by positivity)).trans_eq ?_
  rw [← hv]
  field_simp

/-! ## The bound of the trace -/

/-- Jensen's inequality for `moll b V`, where only the values of `V` on `S` matter. -/
theorem sq_norm_moll_le (hV : MemLp V 2) (b : ContDiffBump (0 : Fin n → ℂ))
    {x : Fin n → ℂ} (hx : closedBall x b.rOut ⊆ S) :
    ‖moll b V x‖ ^ 2 ≤ ∫ w in S, b.normed volume (x - w) * ‖V w‖ ^ 2 := by
  have hΦc : Continuous fun w ↦ b.normed volume (x - w) :=
    b.continuous_normed.comp (continuous_const.sub continuous_id)
  have hΦ1 : ∫ w, b.normed volume (x - w) = 1 := by
    rw [integral_sub_left_eq_self (fun y ↦ b.normed volume y) volume x, b.integral_normed]
  obtain ⟨B, hB⟩ := b.hasCompactSupport_normed (μ := volume) |>.exists_bound_of_continuous
    b.continuous_normed
  have hX2 : Integrable fun w ↦ b.normed volume (x - w) * ‖V w‖ ^ 2 :=
    ((memLp_two_iff_integrable_sq_norm
      hV.aestronglyMeasurable).1 hV).bdd_mul hΦc.aestronglyMeasurable
      (.of_forall fun w ↦ hB _)
  have hm : moll b V x = ∫ w, b.normed volume (x - w) • V w :=
    integral_congr_ae (.of_forall fun w ↦ by
      simp only [Complex.real_smul, mul_comm])
  rw [hm, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact norm_integral_smul_sq_le (fun w ↦ b.nonneg_normed _) hΦ1 hX2
  intro w hw
  have h1 : x - w ∉ closedBall (0 : Fin n → ℂ) b.rOut := fun h ↦ hw <| hx <| by
    rwa [mem_closedBall, dist_comm, dist_eq_norm, ← mem_closedBall_zero_iff]
  have h2 : b.normed volume (x - w) = 0 := by exact_mod_cast bump_eq_zero b h1
  rw [h2, zero_mul]

/-- The bound of the trace: `∫_{∂D} |moll b V|² dσ₀ ≤ (C/δ) ∫_S |V|² dm`, where `δ` is the radius of
`b` and `S` contains the `δ`-balls with centre on `∂D`. -/
theorem exists_integral_sq_moll_le (hρ : IsDefining ρ) : ∃ C, 0 ≤ C ∧
    ∀ b : ContDiffBump (0 : Fin n → ℂ), b.rOut ≤ 1 → b.rOut ≤ 2 * b.rIn →
      ∀ V : (Fin n → ℂ) → ℂ, MemLp V 2 → ∀ S,
        (∀ x ∈ frontier (dom ρ), closedBall x b.rOut ⊆ S) →
          ∫ x, ‖moll b V x‖ ^ 2 ∂bdryMeasure ρ ≤ C / b.rOut * ∫ w in S, ‖V w‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_normed_le hρ
  refine ⟨C, hC0, fun b hb1 hb2 V hV S hS ↦ ?_⟩
  have := isFiniteMeasure_bdryMeasure ρ
  have hV2 : Integrable fun w ↦ ‖V w‖ ^ 2 := (memLp_two_iff_integrable_sq_norm
      hV.aestronglyMeasurable).1 hV
  have hΦc : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ b.normed volume (p.1 - p.2) :=
    b.continuous_normed.comp (continuous_fst.sub continuous_snd)
  obtain ⟨B, hB⟩ := b.hasCompactSupport_normed (μ := volume) |>.exists_bound_of_continuous
    b.continuous_normed
  have hH : Integrable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
      b.normed volume (p.1 - p.2) * ‖V p.2‖ ^ 2)
      ((bdryMeasure ρ).prod (volume.restrict S)) :=
    (Integrable.comp_snd (hV2.restrict (s := S)) (bdryMeasure ρ)).bdd_mul
      hΦc.aestronglyMeasurable (.of_forall fun p ↦ hB _)
  have hm : Integrable (fun x ↦ ‖moll b V x‖ ^ 2) (bdryMeasure ρ) :=
    integrable_bdryMeasure_of_continuous hρ
      ((contDiff_moll b (hV.locallyIntegrable one_le_two)).continuous.norm.pow 2)
  refine (integral_mono_ae hm hH.integral_prod_left ?_).trans ?_
  · filter_upwards [ae_mem_frontier ρ] with x hx using sq_norm_moll_le hV b (hS x hx)
  rw [integral_integral_swap hH, ← integral_const_mul]
  refine integral_mono hH.integral_prod_right ((hV2.restrict (s := S)).const_mul _) fun w ↦ ?_
  dsimp only
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hC b hb1 hb2 w) (sq_nonneg _)

/-! ## Convolution and `∂̄` -/

theorem moll_sub (b : ContDiffBump (0 : Fin n → ℂ)) (hV : LocallyIntegrable V)
    (hV' : LocallyIntegrable V') (z : Fin n → ℂ) :
    moll b (fun w ↦ V w - V' w) z = moll b V z - moll b V' z := by
  have hi (W : (Fin n → ℂ) → ℂ) (hW : LocallyIntegrable W) :
      Integrable fun w ↦ W w * ((b.normed volume (z - w) : ℝ) : ℂ) :=
    (hasCompactSupport_bump b).convolutionExists_right (μ := volume)
      (ContinuousLinearMap.mul ℝ ℂ) hW (contDiff_bump b).continuous z
  simp only [moll, sub_mul]
  exact integral_sub (hi V hV) (hi V' hV')

/-- `∂̄` commutes with the regularization, at the points whose ball is contained in `U`. -/
theorem dbar_moll_indicator (hU : IsOpen U) (h : IsWeakDbar U u v)
    (hu : ∀ J, IntegrableOn (u J) U) (b : ContDiffBump (0 : Fin n → ℂ)) {z : Fin n → ℂ}
    (hz : closedBall z b.rOut ⊆ U) (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (U.indicator (u K))) J z = moll b (U.indicator (v J)) z := by
  refine dbar_moll_indicator_of_mem h
    (fun K ↦ (integrable_indicator_iff hU.measurableSet).2 (hu K)) b
    (fun w hw ↦ and_self_iff.2 (hz ?_)) J
  rwa [mem_closedBall, dist_comm, dist_eq_norm, ← mem_closedBall_zero_iff]

/-- The regularizations of a continuous function converge uniformly on compact sets. -/
theorem exists_norm_moll_indicator_sub_le (hg : Continuous g) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) : ∃ δ, 0 < δ ∧
      ∀ (b : ContDiffBump (0 : Fin n → ℂ)) (U : Set (Fin n → ℂ)), b.rOut ≤ δ →
        ∀ x ∈ K, closedBall x b.rOut ⊆ U → ‖moll b (U.indicator g) x - g x‖ ≤ η := by
  have hK₁ : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨δ₁, hδ₁, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK₁.uniformContinuousOn_of_continuous hg.continuousOn) η hη
  refine ⟨min 1 δ₁, lt_min one_pos hδ₁, fun b U hb x hx hxU ↦ ?_⟩
  have h1 : moll b (U.indicator g) x = ∫ y, ((b.normed volume y : ℝ) : ℂ) * g (x - y) := by
    have h2 : moll b (U.indicator g) x = ∫ w, ((b.normed volume (x - w) : ℝ) : ℂ) *
        g (x - (x - w)) := by
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [sub_sub_cancel]
      by_cases hw : w ∈ U
      · rw [indicator_of_mem hw, mul_comm]
      · have h3 : x - w ∉ closedBall (0 : Fin n → ℂ) b.rOut := fun h ↦ hw <| hxU <| by
          rwa [mem_closedBall, dist_comm, dist_eq_norm, ← mem_closedBall_zero_iff]
        rw [bump_eq_zero b h3, mul_zero, zero_mul]
    exact h2.trans (integral_sub_left_eq_self
      (fun y ↦ ((b.normed volume y : ℝ) : ℂ) * g (x - y)) volume x)
  rw [h1, mean_sub_const b (q := fun y ↦ g (x - y))
    (hg.comp (continuous_const.sub continuous_id)) (g x)]
  refine norm_mean_le b fun y hy ↦ ?_
  have hy' : ‖y‖ ≤ min 1 δ₁ := (mem_closedBall_zero_iff.1 hy).trans hb
  have hd : dist (x - y) x = ‖y‖ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  rw [← dist_eq_norm]
  refine h (x - y) ?_ x (self_subset_cthickening K hx) (hd.le.trans (hy'.trans (min_le_right _ _)))
  exact mem_cthickening_of_dist_le _ x 1 K hx (hd.le.trans (hy'.trans (min_le_left _ _)))

end CH
