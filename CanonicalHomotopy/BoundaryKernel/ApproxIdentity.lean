/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.BallIntegrals

/-!
# The approximate identity `e_z` and the boundary integrals

The scalar factor of `e_z`, `z = sω`, `|ω| = 1`, is an approximate identity for the weight
`c (1 - |ζ|²)^{α-1}` as `s → 1`; and `(1 - |ζ|²)^{α-1} |1 - ζ̄·ω|^{-(n+α-1/2)}` is integrable.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {z ω ζ : Fin n → ℂ}

/-! ### An abstract approximate identity -/

/-- Complex-valued approximate identities. -/
theorem tendsto_integral_mul_of_peak {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} {K : ι → X → ℂ} {F : X → ℂ} {a : ℂ} {C M : ℝ}
    (hK : ∀ᶠ i in l, Integrable (K i) μ) (hC : ∀ᶠ i in l, ∫ x, ‖K i x‖ ∂μ ≤ C)
    (h1 : Tendsto (fun i ↦ ∫ x, K i x ∂μ) l (𝓝 1)) (hF : AEStronglyMeasurable F μ)
    (hM : ∀ᵐ x ∂μ, ‖F x‖ ≤ M)
    (hN : ∀ ε > 0, ∃ N, MeasurableSet N ∧ (∀ᵐ x ∂μ, x ∈ N → ‖F x - a‖ ≤ ε) ∧
      ∀ᶠ i in l, ∫ x in Nᶜ, ‖K i x‖ ∂μ ≤ ε) :
    Tendsto (fun i ↦ ∫ x, K i x * F x ∂μ) l (𝓝 a) := by
  have h2 : Tendsto (fun i ↦ ∫ x, K i x * (F x - a) ∂μ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ := ε / (2 * (|C| + (|M| + ‖a‖) + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨N, hNm, hN1, hN2⟩ := hN δ hδ0
    filter_upwards [hK, hC, hN2] with i hi hCi hNi
    have hb : ∀ᵐ x ∂μ, ‖K i x * (F x - a)‖ ≤
        δ * ‖K i x‖ + (|M| + ‖a‖) * Nᶜ.indicator (fun x ↦ ‖K i x‖) x := by
      filter_upwards [hM, hN1] with x hx hxN
      rw [norm_mul, mul_comm]
      by_cases hxm : x ∈ N
      · simp only [mem_compl_iff, hxm, not_true_eq_false, not_false_eq_true, indicator_of_notMem,
          mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (hxN hxm) (norm_nonneg _)
      · rw [indicator_of_mem (show x ∈ Nᶜ from hxm)]
        have h3 : ‖F x - a‖ ≤ |M| + ‖a‖ :=
          (norm_sub_le _ _).trans (by linarith [le_abs_self M])
        have h4 : 0 ≤ δ * ‖K i x‖ := by positivity
        linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (K i x))]
    have hint : Integrable (fun x ↦ Nᶜ.indicator (fun x ↦ ‖K i x‖) x) μ :=
      hi.norm.indicator hNm.compl
    have h5 : ‖∫ x, K i x * (F x - a) ∂μ‖ ≤ δ * |C| + (|M| + ‖a‖) * δ := by
      refine (norm_integral_le_of_norm_le ((hi.norm.const_mul δ).add (hint.const_mul _))
        hb).trans ?_
      rw [integral_add' (hi.norm.const_mul δ) (hint.const_mul _), integral_const_mul,
        integral_const_mul, integral_indicator hNm.compl]
      gcongr
      exact hCi.trans (le_abs_self C)
    rw [dist_zero_right]
    refine h5.trans_lt ?_
    have h6 : δ * (2 * (|C| + (|M| + ‖a‖) + 1)) = ε := by rw [hδ]; field_simp
    nlinarith
  have h3 : Tendsto (fun i ↦ ∫ x, K i x * (F x - a) ∂μ + (∫ x, K i x ∂μ) * a) l
      (𝓝 (0 + 1 * a)) := h2.add (h1.mul_const a)
  rw [zero_add, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hK] with i hi
  have h4 : Integrable (fun x ↦ K i x * (F x - a)) μ := by
    refine hi.mul_bdd (c := |M| + ‖a‖) (hF.sub aestronglyMeasurable_const) ?_
    filter_upwards [hM] with x hx
    exact (norm_sub_le _ _).trans (by linarith [le_abs_self M])
  rw [← integral_mul_const, ← integral_add h4 (hi.mul_const a)]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-! ### Powers of `|1 - ζ̄·z|` -/

/-- `∫ |1 - ζ̄·z|^{-2a} = ₂F₁(a, a; n + α; |z|²)`. -/
theorem integral_ball_norm_rpow (hα : 0 < α) (hz : nsq z < 1) (a : ℝ) :
    ((∫ ζ in dom (rhoBall n), ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a)) : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) a ((n + α : ℝ) : ℂ) (nsq z : ℂ) := by
  rw [← integral_complex_ofReal]
  push_cast
  rw [← integral_ball_cpow hα hz a a]
  refine setIntegral_congr_fun measurableSet_domBall fun ζ hζ ↦ ?_
  have hre := re_pos (mem_dom_iff.1 hζ).le hz
  have h0 : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hre
  have h1 := conj_scalarG a 0 z ζ hre
  simp only [scalarG, pow_zero, inv_one, mul_one] at h1
  rw [← h1, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_neg, Complex.norm_cpow_real, ← conj_bdot ζ z, ← map_one conj, ← map_sub,
    Complex.norm_conj, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  congr 3
  · rw [map_one]
  · push_cast
    ring

theorem continuousOn_norm_rpow (hz : nsq z < 1) (p : ℝ) :
    ContinuousOn (fun ζ ↦ ‖1 - bdot ζ z‖ ^ p) {ζ | nsq ζ ≤ 1} := by
  have h1 := continuous_bdot_left z
  refine ContinuousOn.rpow_const (by fun_prop) fun ζ hζ ↦ Or.inl ?_
  exact (norm_pos_iff.2 fun h ↦ by
    have := re_pos (show nsq ζ ≤ 1 from hζ) hz
    simp [h] at this).ne'

/-- `s → 1⁻` implies `s² → 1⁻`. -/
theorem tendsto_sq_nhdsWithin : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun s : ℝ ↦ s ^ 2 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact show s ^ 2 < 1 by nlinarith [hs.1, hs.2]

theorem nsq_smul_unit (s : ℝ) (hω : nsq ω = 1) : nsq ((s : ℂ) • ω) = s ^ 2 := by
  rw [nsq_smul, hω, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]

/-- The integral of `|1 - ζ̄·z|^{-2a}` against the weight, for `|z| < 1`. -/
theorem lintegral_ball_norm_rpow (hα : 0 < α) (hz : nsq z < 1) (a : ℝ) :
    IntegrableOn (fun ζ ↦ ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a))) (dom (rhoBall n)) ∧
    ∫⁻ ζ in dom (rhoBall n), ‖ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a))‖ₑ = ENNReal.ofReal
      ‖ordinaryHypergeometric (a : ℂ) a ((n + α : ℝ) : ℂ) (nsq z : ℂ)‖ := by
  have hi : IntegrableOn (fun ζ ↦ ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a)))
      (dom (rhoBall n)) := by
    obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn
      (continuousOn_norm_rpow hz (-(2 * a)))
    exact (integrableOn_ballW hα).mul_bdd
      (((continuousOn_norm_rpow hz _).mono dom_subset).aestronglyMeasurable
        measurableSet_domBall)
      ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦ hM ζ (dom_subset hζ))
  have h0 : 0 ≤ᵐ[volume.restrict (dom (rhoBall n))]
      fun ζ ↦ ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(2 * a)) :=
    (ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦
      mul_nonneg (ballW_nonneg hα hζ) (by positivity)
  refine ⟨hi, ?_⟩
  rw [← integral_ball_norm_rpow hα hz a, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg_of_ae h0), ofReal_integral_eq_lintegral_ofReal hi h0]
  exact lintegral_congr_ae (h0.mono fun ζ hζ ↦ Real.eNorm_eq_ofReal hζ)

/-- **Integrability at the boundary**: the exponent `n + α - 1/2` is admissible. -/
theorem integrableOn_boundary (hα : 0 < α) (hω : nsq ω = 1) :
    IntegrableOn (fun ζ ↦ ballW n α ζ * ‖1 - bdot ζ ω‖ ^ (-(n + α - 1 / 2)))
      (dom (rhoBall n)) := by
  set a : ℝ := (n + α - 1 / 2) / 2 with ha
  have hc : (0 : ℝ) < n + α := by positivity
  have h1 := (tendsto_hyp (a := a) (b := a) hc (by rw [ha]; linarith)).comp
    tendsto_sq_nhdsWithin
  set s : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2) with hs
  have hs1 : ∀ k, 0 < s k ∧ s k < 1 := fun k ↦ by
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one h2]; linarith
    have h4 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by simp only [hs]; linarith, by simp only [hs]; linarith⟩
  have hs2 : Tendsto s atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ (hs1 k).2⟩
    have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [hs] using h2.const_sub 1
  have h2 := (h1.comp hs2).norm
  set G : ℕ → (Fin n → ℂ) → ℝ := fun k ζ ↦
    ballW n α ζ * ‖1 - bdot ζ ((s k : ℂ) • ω)‖ ^ (-(2 * a)) with hGdef
  have hlt : ∀ k, nsq ((s k : ℂ) • ω) < 1 := fun k ↦ by
    rw [nsq_smul_unit _ hω]; nlinarith [(hs1 k).1, (hs1 k).2]
  have hG := fun k ↦ lintegral_ball_norm_rpow hα (hlt k) a
  have hlim : ∀ᵐ ζ ∂(volume.restrict (dom (rhoBall n))), Tendsto (fun k ↦ G k ζ) atTop
      (𝓝 (ballW n α ζ * ‖1 - bdot ζ ω‖ ^ (-(n + α - 1 / 2)))) := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
    have h3 := re_pos' (mem_dom_iff.1 hζ) hω.le
    have h4 : 0 < ‖1 - bdot ζ ω‖ := norm_pos_iff.2 fun h ↦ by simp [h] at h3
    have h5 : -(2 * a) = -(n + α - 1 / 2) := by rw [ha]; ring
    simp only [hGdef, h5, bdot_smul]
    refine ((Tendsto.norm ?_).rpow_const (Or.inl h4.ne')).const_mul _
    have h6 := (Complex.continuous_ofReal.tendsto 1).comp
      (hs2.mono_right nhdsWithin_le_nhds)
    simpa using (h6.mul_const (bdot ζ ω)).const_sub 1
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun k ↦ (hG k).1.1) hlim, ?_⟩
  have hF : ∫⁻ ζ in dom (rhoBall n), ‖ballW n α ζ * ‖1 - bdot ζ ω‖ ^ (-(n + α - 1 / 2))‖ₑ ≤
      liminf (fun k ↦ ∫⁻ ζ in dom (rhoBall n), ‖G k ζ‖ₑ) atTop := by
    refine (lintegral_congr_ae (hlim.mono fun ζ hζ ↦ ?_)).trans_le
      (lintegral_liminf_le' fun k ↦ (hG k).1.1.aemeasurable.eNorm)
    exact (((continuous_eNorm.tendsto _).comp hζ).liminf_eq).symm
  refine hF.trans_lt ?_
  have hGl : ∀ k, ∫⁻ ζ in dom (rhoBall n), ‖G k ζ‖ₑ = ENNReal.ofReal
      ‖ordinaryHypergeometric (a : ℂ) a ((n + α : ℝ) : ℂ) ((s k ^ 2 : ℝ) : ℂ)‖ := fun k ↦ by
    rw [← nsq_smul_unit _ hω]
    exact (hG k).2
  simp_rw [hGl]
  have h7 := (ENNReal.continuous_ofReal.tendsto _).comp h2
  simp only [Function.comp_def] at h7
  rw [h7.liminf_eq]
  exact ENNReal.ofReal_lt_top

/-! ### The approximate identity -/

/-- The scalar factor of `e_z`. -/
noncomputable def eScalar (n : ℕ) (α : ℝ) (q : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  cst n α q * expM n α q * (1 - nsq z : ℝ) * scalarG (expM n α q + 1) (q + 1) z ζ

theorem eForm_eq (T : Finset (Fin n) → ℂ) (J : Finset (Fin n)) (ζ : Fin n → ℂ) :
    eForm α q z T J ζ = eScalar n α q z ζ * T J := rfl

theorem expM_pos (hα : 0 < α) (hq : q < n) : 0 < expM n α q := by
  have : (q : ℝ) + 1 ≤ n := by exact_mod_cast hq
  unfold expM
  linarith

theorem cst_mul_expM (hα : 0 < α) (hq : q < n) :
    cst n α q * expM n α q = q ! * Real.Gamma (expM n α q + 1) / Real.Gamma (n + α) := by
  rw [Real.Gamma_add_one (expM_pos hα hq).ne', cst]
  unfold expM
  ring

theorem continuousOn_scalarG (m : ℝ) (p : ℕ) (hz : nsq z < 1) :
    ContinuousOn (scalarG m p z) {ζ | nsq ζ ≤ 1} := fun _ hζ ↦
  (hasFDerivAt_scalarG m p z (re_pos hζ hz)).continuousAt.continuousWithinAt

theorem continuousOn_eScalar (hz : nsq z < 1) :
    ContinuousOn (eScalar n α q z) {ζ | nsq ζ ≤ 1} :=
  continuousOn_const.mul (continuousOn_scalarG _ _ hz)

/-- The mass of the approximate identity tends to one. -/
theorem tendsto_integral_eScalar (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) :
    Tendsto (fun s : ℝ ↦ ∫ ζ in dom (rhoBall n),
      (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)) (𝓝[<] 1) (𝓝 1) := by
  have hc : (0 : ℝ) < n + α := by positivity
  have hm := expM_pos hα hq
  have h1 := ((tendsto_one_sub_mul_hyp (a := expM n α q + 1) (b := (q : ℝ) + 1) hc
    (by unfold expM; ring)).comp tendsto_sq_nhdsWithin).const_mul
      ((cst n α q * expM n α q : ℝ) : ℂ)
  have h2 : ((cst n α q * expM n α q : ℝ) : ℂ) * (Complex.Gamma ((n + α : ℝ) : ℂ) /
      (Complex.Gamma ((expM n α q + 1 : ℝ) : ℂ) * Complex.Gamma (((q : ℝ) + 1 : ℝ) : ℂ))) = 1 := by
    rw [cst_mul_expM hα hq, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Real.Gamma_nat_eq_factorial]
    have h3 := (Real.Gamma_pos_of_pos hc).ne'
    have h4 := (Real.Gamma_pos_of_pos (show 0 < expM n α q + 1 by linarith)).ne'
    have h5 : (q ! : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
    norm_cast
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have hlt : nsq ((s : ℂ) • ω) < 1 := mem_dom_iff.1 (smul_mem_dom hs.1.le hs.2 hω.le)
  have h3 := integral_ball_cpow hα hlt ((expM n α q + 1 : ℝ) : ℂ) (((q : ℝ) + 1 : ℝ) : ℂ)
  simp only [Function.comp_apply]
  rw [← nsq_smul_unit s hω, show ((n + α : ℝ) : ℂ) = (n : ℂ) + α by push_cast; rfl, ← h3,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_domBall fun ζ hζ ↦ ?_
  have hre := re_pos (mem_dom_iff.1 hζ).le hlt
  have h4 : (1 - bdot ((s : ℂ) • ω) ζ) ^ (-(((q : ℝ) + 1 : ℝ) : ℂ)) =
      ((1 - bdot ((s : ℂ) • ω) ζ) ^ (q + 1))⁻¹ := by
    rw [Complex.cpow_neg, ← Complex.cpow_natCast]
    push_cast
    rfl
  simp only [eScalar, map_mul, Complex.conj_ofReal, conj_scalarG _ _ _ _ hre, h4]
  push_cast
  ring

theorem cst_mul_expM_pos (hα : 0 < α) (hq : q < n) : 0 < cst n α q * expM n α q := by
  rw [cst_mul_expM hα hq]
  have h4 : 0 < expM n α q + 1 := by linarith [expM_pos hα hq]
  exact div_pos (mul_pos (by exact_mod_cast q.factorial_pos) (Real.Gamma_pos_of_pos h4))
    (Real.Gamma_pos_of_pos (by positivity))

theorem norm_eScalar (hα : 0 < α) (hq : q < n) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    ‖eScalar n α q z ζ‖ = cst n α q * expM n α q * ((1 - nsq z) *
      ‖1 - bdot ζ z‖ ^ (-(n + α + 1))) := by
  have h1 := cst_mul_expM_pos hα hq
  have h2 : 1 - bdot ζ z ≠ 0 := fun h ↦ by
    have := re_pos hζ hz
    simp [h] at this
  have h3 : -(expM n α q + 1 + ((q + 1 : ℕ) : ℝ)) = -(n + α + 1) := by
    unfold expM; push_cast; ring
  rw [eScalar, norm_mul, norm_mul, norm_scalarG _ _ _ _ h2, h3, ← Complex.ofReal_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.le,
    Real.norm_of_nonneg (by linarith)]
  ring

/-- The approximate identity is bounded in `L¹`. -/
theorem exists_integral_norm_eScalar_le (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) :
    ∃ C, ∀ᶠ s : ℝ in 𝓝[<] 1, ∫ ζ in dom (rhoBall n),
      ‖(ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)‖ ≤ C := by
  have hc : (0 : ℝ) < n + α := by positivity
  set a : ℝ := (n + α + 1) / 2 with ha
  have h1 := ((tendsto_one_sub_mul_hyp (a := a) (b := a) hc (by rw [ha]; ring)).comp
    tendsto_sq_nhdsWithin).norm
  set L := ‖Complex.Gamma ((n + α : ℝ) : ℂ) / (Complex.Gamma a * Complex.Gamma a)‖
  set κ := cst n α q * expM n α q
  refine ⟨|κ| * (L + 1), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h1.eventually_lt_const (lt_add_one L)] with s hs h2
  have hlt : nsq ((s : ℂ) • ω) < 1 := mem_dom_iff.1 (smul_mem_dom hs.1.le hs.2 hω.le)
  have h3 : ∫ ζ in dom (rhoBall n), ‖(ballW n α ζ : ℂ) *
      conj (eScalar n α q ((s : ℂ) • ω) ζ)‖ = κ * ((1 - s ^ 2) * ∫ ζ in dom (rhoBall n),
        ballW n α ζ * ‖1 - bdot ζ ((s : ℂ) • ω)‖ ^ (-(2 * a))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_domBall fun ζ hζ ↦ ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (ballW_nonneg hα hζ), norm_eScalar hα hq hlt (dom_subset hζ),
      nsq_smul_unit _ hω, show -(2 * a) = -(n + α + 1) by rw [ha]; ring]
    ring
  have h4 := integral_ball_norm_rpow hα hlt a
  rw [nsq_smul_unit _ hω] at h4
  simp only [Function.comp_apply] at h2
  rw [← h4, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.norm_real] at h2
  rw [h3]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)

/-- Away from `ω` the approximate identity tends to zero uniformly. -/
theorem norm_eScalar_le_of_far (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1) {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs : 0 < s ∧ s < 1) (hζ : nsq ζ ≤ 1) (hf : δ ≤ nsq (ζ - ω)) :
    ‖eScalar n α q ((s : ℂ) • ω) ζ‖ ≤
      cst n α q * expM n α q * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1))) := by
  have hlt : nsq ((s : ℂ) • ω) < 1 := mem_dom_iff.1 (smul_mem_dom hs.1.le hs.2 hω.le)
  have h0 := (cst_mul_expM_pos hα hq).le
  have h1 : δ / 4 ≤ ‖1 - bdot ζ ((s : ℂ) • ω)‖ := by
    have h2 := nsq_sub_le hζ hω.le
    have h3 := norm_one_sub_le_two_mul (norm_bdot_le_one hζ hω.le) hs.1.le hs.2.le
    rw [bdot_smul]
    linarith
  rw [norm_eScalar hα hq hlt hζ, nsq_smul_unit _ hω]
  have h2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h2) h0
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith)

/-- Continuity at `ω` in terms of `|ζ - ω|²`. -/
theorem exists_norm_sub_le_of_nsq_lt (hω : nsq ω = 1) {F : (Fin n → ℂ) → ℂ}
    (hF : ContinuousOn F {ζ | nsq ζ ≤ 1}) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ζ, nsq ζ ≤ 1 → nsq (ζ - ω) < δ → ‖F ζ - F ω‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hF ω hω.le ε hε
  refine ⟨δ ^ 2, by positivity, fun ζ hζ h1 ↦ ?_⟩
  rw [← dist_eq_norm]
  refine (h ζ hζ ?_).le
  rw [dist_eq_norm, pi_norm_lt_iff hδ]
  intro j
  have h2 : ‖(ζ - ω) j‖ ^ 2 ≤ nsq (ζ - ω) :=
    single_le_sum (f := fun j ↦ ‖(ζ - ω) j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (h2.trans_lt h1)

/-- The mass of the approximate identity away from `ω` tends to zero. -/
theorem eventually_setIntegral_compl_norm_eScalar_le (hα : 0 < α) (hq : q < n)
    (hω : nsq ω = 1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[<] 1, ∫ ζ in {ζ | nsq (ζ - ω) < δ}ᶜ,
      ‖(ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)‖
        ∂(volume.restrict (dom (rhoBall n))) ≤ ε := by
  have hNm : MeasurableSet {ζ : Fin n → ℂ | nsq (ζ - ω) < δ} :=
    (isOpen_lt (continuous_nsq.comp (by fun_prop)) continuous_const).measurableSet
  have hi : ∀ s : ℝ, 0 < s ∧ s < 1 →
      IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ))
        (dom (rhoBall n)) := fun s hs ↦
    integrableOn_ballW_mul hα (Complex.continuous_conj.comp_continuousOn
      (continuousOn_eScalar (mem_dom_iff.1 (smul_mem_dom hs.1.le hs.2 hω.le))))
  set κ := cst n α q * expM n α q
  set A := ∫ ζ in dom (rhoBall n), ballW n α ζ
  have hlim : Tendsto (fun s : ℝ ↦ A * (κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1)))))
      (𝓝[<] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ A * (κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1)))) := by
      fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hlim.eventually_lt_const hε] with s hs h1
  refine le_trans ?_ h1.le
  have h0 : ∀ᵐ ζ ∂(volume.restrict (dom (rhoBall n))).restrict {ζ | nsq (ζ - ω) < δ}ᶜ,
      ‖(ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ)‖ ≤
        ballW n α ζ * (κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1)))) := by
    filter_upwards [ae_restrict_mem hNm.compl, ae_restrict_of_ae
      (ae_restrict_mem measurableSet_domBall)] with ζ hζ hζd
    rw [norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (ballW_nonneg hα hζd)]
    exact mul_le_mul_of_nonneg_left (norm_eScalar_le_of_far hα hq hω hδ hs (dom_subset hζd)
      (by simpa using hζ)) (ballW_nonneg hα hζd)
  have hκ : 0 ≤ κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1))) :=
    mul_nonneg (cst_mul_expM_pos hα hq).le (mul_nonneg (by nlinarith [hs.1, hs.2])
      (by positivity))
  calc _ ≤ ∫ ζ in {ζ | nsq (ζ - ω) < δ}ᶜ,
        ballW n α ζ * (κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1))))
          ∂(volume.restrict (dom (rhoBall n))) :=
        integral_mono_ae (hi s hs).norm.restrict
          ((integrableOn_ballW hα).mul_const _).restrict h0
    _ ≤ ∫ ζ in dom (rhoBall n),
        ballW n α ζ * (κ * ((1 - s ^ 2) * (δ / 4) ^ (-(n + α + 1)))) :=
        setIntegral_le_integral ((integrableOn_ballW hα).mul_const _)
          ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦
            mul_nonneg (ballW_nonneg hα hζ) hκ)
    _ = _ := integral_mul_const _ _

/-- **The approximate identity**: `∫ w F ē_{sω} → F(ω)` as `s → 1`. -/
theorem tendsto_integral_eScalar_mul (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1)
    {F : (Fin n → ℂ) → ℂ} (hF : ContinuousOn F {ζ | nsq ζ ≤ 1}) :
    Tendsto (fun s : ℝ ↦ ∫ ζ in dom (rhoBall n),
      (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ) * F ζ) (𝓝[<] 1)
      (𝓝 (F ω)) := by
  obtain ⟨C, hC⟩ := exists_integral_norm_eScalar_le hα hq hω
  obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn hF
  have hlt : ∀ s : ℝ, 0 < s ∧ s < 1 → nsq ((s : ℂ) • ω) < 1 := fun s hs ↦
    mem_dom_iff.1 (smul_mem_dom hs.1.le hs.2 hω.le)
  have hcont : ∀ s : ℝ, 0 < s ∧ s < 1 →
      IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * conj (eScalar n α q ((s : ℂ) • ω) ζ))
        (dom (rhoBall n)) := fun s hs ↦
    integrableOn_ballW_mul hα (Complex.continuous_conj.comp_continuousOn
      (continuousOn_eScalar (hlt s hs)))
  refine tendsto_integral_mul_of_peak (C := C) (M := M)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hcont)
    hC (tendsto_integral_eScalar hα hq hω)
    ((hF.mono dom_subset).aestronglyMeasurable measurableSet_domBall)
    ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦ hM ζ (dom_subset hζ)) fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδF⟩ := exists_norm_sub_le_of_nsq_lt hω hF hε
  have hNm : MeasurableSet {ζ | nsq (ζ - ω) < δ} :=
    (isOpen_lt (continuous_nsq.comp (by fun_prop)) continuous_const).measurableSet
  refine ⟨{ζ | nsq (ζ - ω) < δ}, hNm, (ae_restrict_mem measurableSet_domBall).mono
    fun ζ hζ h ↦ hδF ζ (dom_subset hζ) h, ?_⟩
  exact eventually_setIntegral_compl_norm_eScalar_le hα hq hω hδ hε

end CH.Kernel
