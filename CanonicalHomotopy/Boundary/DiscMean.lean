/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Level
public import CanonicalHomotopy.UpDown.FibreIntegral

/-!
# Means over the circles `|w|² = -λρ(z)`

They are smooth up to the boundary in `z`: Whitney's theorem on even functions, in the form needed
for Proposition 4.2; see `blueprint/M12_Boundary.md`, section 11.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-! ## Moments of the circle -/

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

/-- A continuous function on `[0,1] × S¹` is integrable. -/
theorem integrable_prod_circle {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {F : ℝ × ℂ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)) :
    Integrable F (κ.prod circleMeasure) := by
  have hae : ∀ᵐ q ∂κ.prod circleMeasure, q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ,
      Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure] with q h1 h2
    exact ⟨h1, by simpa using h2⟩
  have h := hF.integrableOn_compact (μ := κ.prod circleMeasure)
    (isCompact_Icc.prod (isCompact_sphere _ _))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h

/-! ## The discs in the closure of `D̃` -/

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

theorem snoc_sqrt_mem_closure_dom (hρ : IsDefining ρ) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    (Fin.snoc z ((√(l * -ρ z) : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
  have hz' : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hz)
  refine snoc_mem_closure_dom hρ hz ?_
  rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg hl.1 hz')]
  exact mul_le_of_le_one_left hz' hl.2

/-! ## The means -/

/-- The means `∫∫ τ^m c(z, √(λ(-ρ(z))) τ) dθ/2π dκ(λ)`, `m ∈ ℤ`; for `m < 0`, `τ^m = τ̄^{-m}` on the
circle. -/
def discMean (ρ : (Fin n → ℂ) → ℝ) (κ : Measure ℝ) (m : ℤ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ q : ℝ × ℂ, q.2 ^ m * c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) ∂κ.prod circleMeasure

/-- The measure that appears in the derivative with respect to `-ρ`: the image of
`(λ/2) dκ(λ) ⊗ ds` under `(λ, s) ↦ s² λ`. -/
def nextMeasure (κ : Measure ℝ) : Measure ℝ :=
  ((κ.withDensity fun l ↦ ENNReal.ofReal (l / 2)).prod (volume.restrict (Ioc (0 : ℝ) 1))).map
    fun q ↦ q.2 ^ 2 * q.1

theorem nextMeasure_univ {κ : Measure ℝ} :
    nextMeasure κ univ = ∫⁻ l, ENNReal.ofReal (l / 2) ∂κ := by
  rw [nextMeasure, Measure.map_apply (by fun_prop) .univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, withDensity_apply _ .univ]
  simp

theorem isFiniteMeasure_nextMeasure {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) :
    IsFiniteMeasure (nextMeasure κ) ∧ ∀ᵐ l ∂nextMeasure κ, l ∈ Icc (0 : ℝ) 1 := by
  constructor
  · refine ⟨?_⟩
    rw [nextMeasure_univ]
    refine (lintegral_mono_ae (g := fun _ ↦ 1) (hκ.mono fun l hl ↦ ?_)).trans_lt (by simp)
    exact ENNReal.ofReal_le_one.2 (by linarith [hl.2])
  · have hm : Measurable fun q : ℝ × ℝ ↦ q.2 ^ 2 * q.1 := by fun_prop
    refine (ae_map_iff hm.aemeasurable (p := (· ∈ Icc (0 : ℝ) 1)) measurableSet_Icc).2 ?_
    have h1 : ∀ᵐ l ∂κ.withDensity fun l ↦ ENNReal.ofReal (l / 2), l ∈ Icc (0 : ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le hκ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with q hq hs
    have h2 : q.2 ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    exact ⟨mul_nonneg (sq_nonneg _) hq.1, by nlinarith [hq.1, hq.2, sq_nonneg q.2]⟩

theorem nextMeasure_real_univ {κ : Measure ℝ} (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) :
    (nextMeasure κ).real univ = ∫ l, l / 2 ∂κ := by
  rw [Measure.real, nextMeasure_univ, integral_eq_lintegral_of_nonneg_ae
    (hκ.mono fun l hl ↦ div_nonneg hl.1 zero_le_two) (by fun_prop)]

/-- The mean at a point of `∂D`. -/
theorem discMean_of_rho_eq_zero {κ : Measure ℝ} [IsFiniteMeasure κ] (m : ℤ)
    (g : (Fin (n + 1) → ℂ) → ℂ) {z : Fin n → ℂ} (hz : ρ z = 0) :
    discMean ρ κ m g z = κ.real univ * (if m = 0 then 1 else 0) * g (Fin.snoc z 0) := by
  have h : ∀ q : ℝ × ℂ, q.2 ^ m * g (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) =
      1 * (q.2 ^ m * g (Fin.snoc z 0)) := fun q ↦ by simp [hz]
  rw [discMean, integral_congr_ae (Eventually.of_forall h),
    integral_prod_mul (μ := κ) (ν := circleMeasure) (fun _ ↦ (1 : ℂ))
      fun τ ↦ τ ^ m * g (Fin.snoc z 0), integral_mul_const, integral_zpow_circleMeasure]
  simp

/-- The integrand of `discMean` is continuous. -/
theorem integrable_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) (m : ℤ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContinuousOn c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) :
    Integrable (fun q : ℝ × ℂ ↦ q.2 ^ m * c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)))
      (κ.prod circleMeasure) := by
  refine integrable_prod_circle hκ (ContinuousOn.mul ?_ (hc.comp (by fun_prop) fun q hq ↦
    snoc_sqrt_mem_closure_dom hρ hz hq.1 (by simpa using hq.2)))
  refine continuousOn_snd.zpow₀ m fun q hq ↦ Or.inl ?_
  have : ‖q.2‖ = 1 := by simpa using hq.2
  exact norm_ne_zero_iff.1 (by simp [this])

theorem continuousOn_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) (m : ℤ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContinuousOn c (closure (dom (rhoUp ρ)))) :
    ContinuousOn (discMean ρ κ m c) (closure (dom ρ)) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn hc
  have hae : ∀ᵐ q ∂κ.prod circleMeasure, q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hκ).and
      (Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure)
  refine continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun z hz ↦ (integrable_discMean hρ hκ m hc hz).aestronglyMeasurable) (fun z hz ↦ ?_)
    (integrable_const C) ?_
  · filter_upwards [hae] with q hq
    rw [norm_mul, norm_zpow, hq.2, _root_.one_zpow, one_mul]
    exact hC _ (snoc_sqrt_mem_closure_dom hρ hz hq.1 hq.2)
  · filter_upwards [hae] with q hq
    have h := hρ.contDiff.continuous
    exact continuousOn_const.mul (hc.comp (Continuous.continuousOn (by fun_prop))
      fun z hz ↦ snoc_sqrt_mem_closure_dom hρ hz hq.1 hq.2)

/-- The derivative within the closure of `D̃` in the direction `v`. -/
def dirWithin (ρ : (Fin n → ℂ) → ℝ) (v : Fin (n + 1) → ℂ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (x : Fin (n + 1) → ℂ) : ℂ :=
  fderivWithin ℝ c (closure (dom (rhoUp ρ))) x v

/-- `∂/∂w` and `∂/∂w̄` within the closure of `D̃`. -/
def dwWithin (ρ : (Fin n → ℂ) → ℝ) (c : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  (dirWithin ρ (Pi.single (Fin.last n) 1) c x -
    Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c x) / 2

@[inherit_doc dwWithin]
def dwbarWithin (ρ : (Fin n → ℂ) → ℝ) (c : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  (dirWithin ρ (Pi.single (Fin.last n) 1) c x +
    Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c x) / 2

/-- The coefficient of `d(-ρ)` in the derivative of `discMean`. -/
def rhoDeriv (ρ : (Fin n → ℂ) → ℝ) (κ : Measure ℝ) (m : ℤ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  discMean ρ (nextMeasure κ) (m + 2) (dwWithin ρ (dwWithin ρ c)) z +
    2 * discMean ρ (nextMeasure κ) m (dwWithin ρ (dwbarWithin ρ c)) z +
    discMean ρ (nextMeasure κ) (m - 2) (dwbarWithin ρ (dwbarWithin ρ c)) z

/-! ## Derivatives along the discs -/

variable {c : (Fin (n + 1) → ℂ) → ℂ}

theorem contDiffOn_dirWithin (hρ : IsDefining ρ) (v : Fin (n + 1) → ℂ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ContDiffOn ℝ ∞ (dirWithin ρ v c) (closure (dom (rhoUp ρ))) :=
  (hc.fderivWithin (uniqueDiffOn_closure_dom hρ.rhoUp) (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_dwWithin (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ContDiffOn ℝ ∞ (dwWithin ρ c) (closure (dom (rhoUp ρ))) :=
  ((contDiffOn_dirWithin hρ _ hc).sub
    (contDiffOn_const.mul (contDiffOn_dirWithin hρ _ hc))).div_const 2

theorem contDiffOn_dwbarWithin (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ContDiffOn ℝ ∞ (dwbarWithin ρ c) (closure (dom (rhoUp ρ))) :=
  ((contDiffOn_dirWithin hρ _ hc).add
    (contDiffOn_const.mul (contDiffOn_dirWithin hρ _ hc))).div_const 2

/-- `∂/∂w` and `∂/∂w̄` commute. -/
theorem dwbarWithin_dwWithin (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {x : Fin (n + 1) → ℂ}
    (hx : x ∈ closure (dom (rhoUp ρ))) :
    dwbarWithin ρ (dwWithin ρ c) x = dwWithin ρ (dwbarWithin ρ c) x := by
  have hu := uniqueDiffOn_closure_dom hρ.rhoUp
  have hsub : dom (rhoUp ρ) ⊆ interior (closure (dom (rhoUp ρ))) :=
    interior_maximal subset_closure (isOpen_dom hρ.rhoUp)
  have hsym := (hc x hx).isSymmSndFDerivWithinAt (by simp) hu (closure_mono hsub hx) hx
  have hd (v : Fin (n + 1) → ℂ) : DifferentiableWithinAt ℝ (dirWithin ρ v c)
      (closure (dom (rhoUp ρ))) x := (contDiffOn_dirWithin hρ v hc).differentiableOn (by simp) x hx
  have hd2 : DifferentiableWithinAt ℝ (fderivWithin ℝ c (closure (dom (rhoUp ρ))))
      (closure (dom (rhoUp ρ))) x :=
    (hc.fderivWithin (m := ∞) hu (by simp)).differentiableOn (by simp) x hx
  have h2 (v w : Fin (n + 1) → ℂ) : dirWithin ρ w (dirWithin ρ v c) x =
      fderivWithin ℝ (fderivWithin ℝ c (closure (dom (rhoUp ρ))))
        (closure (dom (rhoUp ρ))) x w v := by
    unfold dirWithin
    rw [fderivWithin_clm_apply (hu x hx) hd2 (differentiableWithinAt_const v)]
    simp
  have hs (v w : Fin (n + 1) → ℂ) : dirWithin ρ w (dirWithin ρ v c) x =
      dirWithin ρ v (dirWithin ρ w c) x := by rw [h2, h2, hsym]
  have hl (u v w : Fin (n + 1) → ℂ) (b : ℂ) :
      dirWithin ρ u (fun y ↦ (dirWithin ρ v c y + b * dirWithin ρ w c y) / 2) x =
        (dirWithin ρ u (dirWithin ρ v c) x + b * dirWithin ρ u (dirWithin ρ w c) x) / 2 := by
    have h := (((hd v).hasFDerivWithinAt.add
      ((hd w).hasFDerivWithinAt.const_mul b)).mul_const (2 : ℂ)⁻¹).fderivWithin (hu x hx)
    simp only [div_eq_mul_inv]
    rw [dirWithin, show (fun y ↦ (dirWithin ρ v c y + b * dirWithin ρ w c y) * (2 : ℂ)⁻¹) =
      fun y ↦ (dirWithin ρ v c + fun y ↦ b * dirWithin ρ w c y) y * (2 : ℂ)⁻¹ from rfl, h]
    simp [dirWithin]
    ring
  have e1 : dwWithin ρ c = fun y ↦ (dirWithin ρ (Pi.single (Fin.last n) 1) c y +
      -Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c y) / 2 := by
    funext y; simp only [dwWithin]; ring
  have e2 : dwbarWithin ρ c = fun y ↦ (dirWithin ρ (Pi.single (Fin.last n) 1) c y +
      Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c y) / 2 := rfl
  rw [dwbarWithin, dwWithin, e1, e2, hl, hl, hl, hl,
    hs (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) Complex.I)]
  ring

/-- The derivative along the radii of the discs. -/
theorem hasDerivWithinAt_radius (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 √(-ρ z)) :
    HasDerivWithinAt (fun x : ℝ ↦ c (Fin.snoc z ((x : ℂ) * τ)))
      (τ * dwWithin ρ c (Fin.snoc z ((x : ℂ) * τ)) +
        conj τ * dwbarWithin ρ c (Fin.snoc z ((x : ℂ) * τ))) (Icc 0 √(-ρ z)) x := by
  have hz' : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hz)
  have hmaps : MapsTo (fun x : ℝ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ))
      (Icc 0 √(-ρ z)) (closure (dom (rhoUp ρ))) := fun y hy ↦ by
    refine snoc_mem_closure_dom hρ hz ?_
    rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.1]
    exact (pow_le_pow_left₀ hy.1 hy.2 2).trans_eq (Real.sq_sqrt hz')
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ))
      (Pi.single (Fin.last n) τ) (Icc 0 √(-ρ z)) x := by
    refine hasDerivWithinAt_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const τ).hasDerivWithinAt
    · simpa using hasDerivWithinAt_const x (Icc 0 √(-ρ z)) (z j)
  have h2 := ((hc.differentiableOn (by simp) _ (hmaps hx)).hasFDerivWithinAt).comp_hasDerivWithinAt
    x h1 hmaps
  refine h2.congr_deriv ?_
  have h3 : (Pi.single (Fin.last n) τ : Fin (n + 1) → ℂ) =
      τ.re • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℂ) +
        τ.im • (Pi.single (Fin.last n) Complex.I : Fin (n + 1) → ℂ) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Complex.re_add_im]
    · simp [Fin.castSucc_ne_last]
  rw [h3, map_add, map_smul, map_smul]
  simp only [dwWithin, dwbarWithin, dirWithin, Complex.real_smul]
  have h4 : τ = τ.re + τ.im * Complex.I := (Complex.re_add_im τ).symm
  have h5 : conj τ = τ.re - τ.im * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp
  generalize fderivWithin ℝ c (closure (dom (rhoUp ρ))) (Fin.snoc z ((x : ℂ) * τ))
    (Pi.single (Fin.last n) 1) = A
  generalize fderivWithin ℝ c (closure (dom (rhoUp ρ))) (Fin.snoc z ((x : ℂ) * τ))
    (Pi.single (Fin.last n) Complex.I) = B
  linear_combination (-(A - Complex.I * B) / 2) * h4 - (A + Complex.I * B) / 2 * h5 +
    (τ.im : ℂ) * B * Complex.I_sq

/-- The second derivative along the radii of the discs. -/
def radial2 (ρ : (Fin n → ℂ) → ℝ) (c : (Fin (n + 1) → ℂ) → ℂ) (τ : ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  τ ^ 2 * dwWithin ρ (dwWithin ρ c) x + 2 * dwWithin ρ (dwbarWithin ρ c) x +
    conj τ ^ 2 * dwbarWithin ρ (dwbarWithin ρ c) x

theorem hasDerivWithinAt_radius2 (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 √(-ρ z)) :
    HasDerivWithinAt (fun x : ℝ ↦ τ * dwWithin ρ c (Fin.snoc z ((x : ℂ) * τ)) +
        conj τ * dwbarWithin ρ c (Fin.snoc z ((x : ℂ) * τ)))
      (radial2 ρ c τ (Fin.snoc z ((x : ℂ) * τ))) (Icc 0 √(-ρ z)) x := by
  have hz' : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hz)
  have hmem : (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
    refine snoc_mem_closure_dom hρ hz ?_
    rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (Real.sq_sqrt hz')
  have h := ((hasDerivWithinAt_radius hρ (contDiffOn_dwWithin hρ hc) hz hτ hx).const_mul τ).add
    ((hasDerivWithinAt_radius hρ (contDiffOn_dwbarWithin hρ hc) hz hτ hx).const_mul (conj τ))
  convert h using 1
  have h1 : τ * conj τ = 1 := by rw [Complex.mul_conj']; simp [hτ]
  rw [radial2, dwbarWithin_dwWithin hρ hc hmem]
  linear_combination (-2 * dwWithin ρ (dwbarWithin ρ c) (Fin.snoc z ((x : ℂ) * τ))) * h1

/-- Taylor's formula along the radii. -/
theorem norm_radius_taylor_le (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {Q : ℂ} {ε : ℝ}
    (hQ : ∀ x ∈ Icc 0 √(-ρ z), ‖radial2 ρ c τ (Fin.snoc z ((x : ℂ) * τ)) - Q‖ ≤ ε)
    {x : ℝ} (hx : x ∈ Icc 0 √(-ρ z)) :
    ‖c (Fin.snoc z ((x : ℂ) * τ)) - (c (Fin.snoc z 0) + (x : ℂ) *
      (τ * dwWithin ρ c (Fin.snoc z 0) + conj τ * dwbarWithin ρ c (Fin.snoc z 0)) +
        (x : ℂ) ^ 2 / 2 * Q)‖ ≤ ε * x ^ 2 := by
  set R := τ * dwWithin ρ c (Fin.snoc z 0) + conj τ * dwbarWithin ρ c (Fin.snoc z 0) with hR
  have h0 : (0 : ℝ) ∈ Icc 0 √(-ρ z) := ⟨le_rfl, hx.1.trans hx.2⟩
  have hid (y : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ)) 1 s y :=
    (HasDerivAt.ofReal_comp (hasDerivAt_id y)).hasDerivWithinAt.congr_deriv (by simp)
  have h1 : ∀ y ∈ Icc 0 √(-ρ z), ‖τ * dwWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) +
      conj τ * dwbarWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) - (R + y * Q)‖ ≤ ε * y := by
    intro y hy
    have h := (convex_Icc 0 √(-ρ z)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hasDerivWithinAt_radius2 hρ hc hz hτ hx).sub ((hid x _).mul_const Q))
      (fun x hx ↦ by simpa using hQ x hx) h0 hy
    simp only [Pi.sub_apply, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_of_nonneg hy.1] at h
    convert h using 2
    rw [hR]; ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hQ 0 h0)
  have hsub : Icc 0 x ⊆ Icc 0 √(-ρ z) := Icc_subset_Icc_right hx.2
  have h := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (C := ε * x) (f' := fun y : ℝ ↦ τ * dwWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) +
      conj τ * dwbarWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) - (R + y * Q))
    (f := fun y : ℝ ↦ c (Fin.snoc z ((y : ℂ) * τ)) - ((y : ℂ) * R + (y : ℂ) ^ 2 / 2 * Q))
    (fun y hy ↦ ?_) (fun y hy ↦ (h1 y (hsub hy)).trans (mul_le_mul_of_nonneg_left hy.2 hε))
    (x := 0) (y := x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
  · simp only [Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_of_nonneg hx.1] at h
    convert h using 1
    · congr 1; ring
    · ring
  · refine ((hasDerivWithinAt_radius hρ hc hz hτ (hsub hy)).mono hsub).sub ?_
    convert ((hid y _).mul_const R).add ((((hid y _).pow 2).div_const 2).mul_const Q) using 1
    simp

theorem integrable_zpow_circleMeasure (k : ℤ) : Integrable (fun τ : ℂ ↦ τ ^ k) circleMeasure := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_norm_circleMeasure] with τ hτ
  simp [norm_zpow, hτ]

/-- The integral of the Taylor polynomial. -/
theorem integral_taylor {κ : Measure ℝ} [IsFiniteMeasure κ] (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1)
    {m : ℤ} (hm : Even m) {t : ℝ} (ht : 0 ≤ t) (C A B Q₁ Q₂ Q₃ : ℂ) :
    ∫ q : ℝ × ℂ, q.2 ^ m * (C + (√(q.1 * t) : ℂ) * (q.2 * A + conj q.2 * B) +
      (√(q.1 * t) : ℂ) ^ 2 / 2 * (q.2 ^ 2 * Q₁ + 2 * Q₂ + conj q.2 ^ 2 * Q₃))
        ∂κ.prod circleMeasure =
      κ.real univ * (if m = 0 then 1 else 0) * C + t * ((nextMeasure κ).real univ *
        ((if m + 2 = 0 then 1 else 0) * Q₁ + 2 * ((if m = 0 then 1 else 0) * Q₂) +
          (if m - 2 = 0 then 1 else 0) * Q₃)) := by
  have hI := integrable_zpow_circleMeasure
  have hl : Integrable (fun l : ℝ ↦ ((√(l * t) : ℝ) : ℂ)) κ := by
    refine Integrable.of_bound (by fun_prop) √t (hκ.mono fun l hl ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_left ht hl.2)
  have hl2 : Integrable (fun l : ℝ ↦ ((l / 2 : ℝ) : ℂ)) κ := by
    refine Integrable.of_bound (by fun_prop) 1 (hκ.mono fun l hl ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hl.1])]
    linarith [hl.2]
  set g₀ : ℂ → ℂ := fun τ ↦ τ ^ m * C
  set g₁ : ℂ → ℂ := fun τ ↦ τ ^ (m + 1) * A + τ ^ (m - 1) * B
  set g₂ : ℂ → ℂ := fun τ ↦ (τ ^ (m + 2) * Q₁ + τ ^ m * (2 * Q₂) + τ ^ (m - 2) * Q₃) * t
  have h0 : Integrable g₀ circleMeasure := (hI _).mul_const _
  have h1 : Integrable g₁ circleMeasure := ((hI _).mul_const _).add ((hI _).mul_const _)
  have h2 : Integrable g₂ circleMeasure :=
    ((((hI _).mul_const _).add ((hI _).mul_const _)).add ((hI _).mul_const _)).mul_const _
  have key : (fun q : ℝ × ℂ ↦ q.2 ^ m * (C + (√(q.1 * t) : ℂ) * (q.2 * A + conj q.2 * B) +
      (√(q.1 * t) : ℂ) ^ 2 / 2 * (q.2 ^ 2 * Q₁ + 2 * Q₂ + conj q.2 ^ 2 * Q₃)))
        =ᵐ[κ.prod circleMeasure] fun q ↦ (1 * g₀ q.2 + ((√(q.1 * t) : ℝ) : ℂ) * g₁ q.2) +
          ((q.1 / 2 : ℝ) : ℂ) * g₂ q.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ,
      Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure] with q hq hτ
    have hτ0 : q.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ])
    have hconj : conj q.2 = q.2⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm, Complex.mul_conj', hτ]; simp
    have hs : (√(q.1 * t) : ℂ) ^ 2 = q.1 * t := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hq.1 ht), Complex.ofReal_mul]
    simp only [g₀, g₁, g₂, hs, hconj, zpow_add₀ hτ0, zpow_sub₀ hτ0, zpow_ofNat]
    push_cast
    field_simp
  have hm1 : m + 1 ≠ 0 := fun h ↦ by obtain ⟨k, hk⟩ := hm; omega
  have hm2 : m - 1 ≠ 0 := fun h ↦ by obtain ⟨k, hk⟩ := hm; omega
  have i1 : ∫ τ, g₁ τ ∂circleMeasure = 0 := by
    rw [integral_add ((hI _).mul_const _) ((hI _).mul_const _), integral_mul_const,
      integral_mul_const, integral_zpow_circleMeasure, integral_zpow_circleMeasure]
    simp [hm1, hm2]
  have i2 : ∫ τ, g₂ τ ∂circleMeasure = ((if m + 2 = 0 then 1 else 0) * Q₁ +
      (if m = 0 then 1 else 0) * (2 * Q₂) + (if m - 2 = 0 then 1 else 0) * Q₃) * t := by
    have h3 : Integrable (fun τ : ℂ ↦ τ ^ (m + 2) * Q₁ + τ ^ m * (2 * Q₂)) circleMeasure :=
      ((hI _).mul_const _).add ((hI _).mul_const _)
    rw [integral_mul_const, integral_add h3 ((hI _).mul_const _),
      integral_add ((hI _).mul_const _) ((hI _).mul_const _),
      integral_mul_const, integral_mul_const, integral_mul_const]
    simp only [integral_zpow_circleMeasure]
  have h4 : Integrable (fun q : ℝ × ℂ ↦ 1 * g₀ q.2 + ((√(q.1 * t) : ℝ) : ℂ) * g₁ q.2)
      (κ.prod circleMeasure) := ((integrable_const (1 : ℂ)).mul_prod h0).add (hl.mul_prod h1)
  have i3 : ∫ l, ((l / 2 : ℝ) : ℂ) ∂κ = ((nextMeasure κ).real univ : ℂ) := by
    rw [nextMeasure_real_univ hκ]
    exact integral_complex_ofReal
  rw [integral_congr_ae key, integral_add h4 (hl2.mul_prod h2),
    integral_add ((integrable_const (1 : ℂ)).mul_prod h0)
    (hl.mul_prod h1), integral_prod_mul (fun _ : ℝ ↦ (1 : ℂ)) g₀,
    integral_prod_mul (fun l : ℝ ↦ ((√(l * t) : ℝ) : ℂ)) g₁,
    integral_prod_mul (fun l : ℝ ↦ ((l / 2 : ℝ) : ℂ)) g₂, i1, i2, i3, integral_mul_const,
    integral_zpow_circleMeasure]
  simp only [integral_const, Complex.real_smul, mul_one, mul_zero, add_zero]
  ring

/-- Near a point of `∂D` the mean is `const · c(z, 0) - ρ(z) · const` up to `o(-ρ)`. -/
theorem eventually_norm_discMean_sub_le (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (hz0 : ρ z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[closure (dom ρ)] z, ‖discMean ρ κ m c y -
      (κ.real univ * (if m = 0 then 1 else 0) * c (Fin.snoc y 0) +
        ((-ρ y : ℝ) : ℂ) * rhoDeriv ρ κ m c z)‖ ≤ ε * κ.real univ * -ρ y := by
  set K := closure (dom (rhoUp ρ))
  set P : Fin (n + 1) → ℂ := Fin.snoc z 0 with hPdef
  have hP : P ∈ K := snoc_mem_closure_dom hρ hz (by simp [hz0])
  have h11 := (contDiffOn_dwWithin hρ (contDiffOn_dwWithin hρ hc)).continuousOn P hP
  have h12 := (contDiffOn_dwWithin hρ (contDiffOn_dwbarWithin hρ hc)).continuousOn P hP
  have h22 := (contDiffOn_dwbarWithin hρ (contDiffOn_dwbarWithin hρ hc)).continuousOn P hP
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhdsWithin_iff.1
    (((Metric.tendsto_nhds.1 h11 _ hε4).and (Metric.tendsto_nhds.1 h12 _ hε4)).and
      (Metric.tendsto_nhds.1 h22 _ hε4))
  have hcont : Tendsto (fun y ↦ √(-ρ y)) (𝓝[closure (dom ρ)] z) (𝓝 0) := by
    have h : Continuous fun y ↦ √(-ρ y) := hρ.contDiff.continuous.neg.sqrt
    have := h.tendsto z
    simp only [hz0, neg_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ),
    hcont.eventually (gt_mem_nhds hδ)] with y hy hyz hyδ
  have ht : 0 ≤ -ρ y := neg_nonneg.2 (rho_nonpos hρ hy)
  have hmem {τ : ℂ} (hτ : ‖τ‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 √(-ρ y)) :
      (Fin.snoc y ((x : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ K := by
    refine snoc_mem_closure_dom hρ hy ?_
    rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq (Real.sq_sqrt ht)
  have hQ {τ : ℂ} (hτ : ‖τ‖ = 1) : ∀ x ∈ Icc 0 √(-ρ y),
      ‖radial2 ρ c τ (Fin.snoc y ((x : ℂ) * τ)) - radial2 ρ c τ P‖ ≤ ε := by
    intro x hx
    have hd : dist (Fin.snoc y ((x : ℂ) * τ) : Fin (n + 1) → ℂ) P < δ := by
      refine (dist_pi_lt_iff hδ).2 fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [hPdef, Fin.snoc_last, dist_zero_right, norm_mul, hτ, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hx.1]
        exact hx.2.trans_lt hyδ
      · simp only [hPdef, Fin.snoc_castSucc]
        exact (dist_le_pi_dist y z j).trans_lt hyz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hδK ⟨hd, hmem hτ hx⟩
    rw [dist_eq_norm] at h1 h2 h3
    set X := (Fin.snoc y ((x : ℂ) * τ) : Fin (n + 1) → ℂ)
    have he : radial2 ρ c τ X - radial2 ρ c τ P =
        τ ^ 2 * (dwWithin ρ (dwWithin ρ c) X - dwWithin ρ (dwWithin ρ c) P) +
        2 * (dwWithin ρ (dwbarWithin ρ c) X - dwWithin ρ (dwbarWithin ρ c) P) +
        conj τ ^ 2 * (dwbarWithin ρ (dwbarWithin ρ c) X - dwbarWithin ρ (dwbarWithin ρ c) P) := by
      simp only [radial2]; ring
    rw [he]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, hτ, RCLike.norm_conj, one_pow, one_mul, Complex.norm_ofNat]
    linarith
  set A := dwWithin ρ c (Fin.snoc y 0)
  set B := dwbarWithin ρ c (Fin.snoc y 0)
  set T : ℝ × ℂ → ℂ := fun q ↦ q.2 ^ m * (c (Fin.snoc y 0) +
    (√(q.1 * -ρ y) : ℂ) * (q.2 * A + conj q.2 * B) + (√(q.1 * -ρ y) : ℂ) ^ 2 / 2 *
      (q.2 ^ 2 * dwWithin ρ (dwWithin ρ c) P + 2 * dwWithin ρ (dwbarWithin ρ c) P +
        conj q.2 ^ 2 * dwbarWithin ρ (dwbarWithin ρ c) P)) with hT
  have hTi : Integrable T (κ.prod circleMeasure) := by
    refine integrable_prod_circle hκ (ContinuousOn.mul ?_ (by fun_prop))
    refine continuousOn_snd.zpow₀ m fun q hq ↦ Or.inl ?_
    have : ‖q.2‖ = 1 := by simpa using hq.2
    exact norm_ne_zero_iff.1 (by simp [this])
  have hint : κ.real univ * (if m = 0 then 1 else 0) * c (Fin.snoc y 0) +
      ((-ρ y : ℝ) : ℂ) * rhoDeriv ρ κ m c z = ∫ q, T q ∂κ.prod circleMeasure := by
    have := (isFiniteMeasure_nextMeasure hκ).1
    rw [hT, integral_taylor hκ hm ht, rhoDeriv, discMean_of_rho_eq_zero _ _ hz0,
      discMean_of_rho_eq_zero _ _ hz0, discMean_of_rho_eq_zero _ _ hz0]
    ring
  rw [hint, discMean, ← integral_sub (integrable_discMean hρ hκ m hc.continuousOn hy) hTi]
  have hb : ∀ᵐ q ∂κ.prod circleMeasure, ‖q.2 ^ m * c (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2)) -
      T q‖ ≤ ε * -ρ y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ,
      Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure] with q hq hτ
    have hx : √(q.1 * -ρ y) ∈ Icc 0 √(-ρ y) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (mul_le_of_le_one_left ht hq.2)⟩
    have h := norm_radius_taylor_le hρ hc hy hτ (hQ hτ) hx
    rw [Real.sq_sqrt (mul_nonneg hq.1 ht)] at h
    rw [hT, ← mul_sub, norm_mul, norm_zpow, hτ, _root_.one_zpow, one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hq.2) hε.le)
  refine (norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [← univ_prod_univ, measureReal_prod_prod]
  simp
  ring

/-- For even `m` the mean of a smooth function is differentiable at the points of `∂D`. -/
theorem hasFDerivWithinAt_discMean_frontier (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (hz0 : ρ z = 0) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivWithinAt (discMean ρ κ m c) L (closure (dom ρ)) z ∧
      ∀ v, L v = discMean ρ κ m (dirWithin ρ (Fin.snoc v 0) c) z -
        (fderiv ℝ ρ z v : ℂ) * rhoDeriv ρ κ m c z := by
  have hz' {y : Fin n → ℂ} (hy : y ∈ closure (dom ρ)) : 0 ≤ -ρ y :=
    neg_nonneg.2 (rho_nonpos hρ hy)
  have hP : (Fin.snoc z (0 : ℂ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) :=
    snoc_mem_closure_dom hρ hz (by simp [hz0])
  set K := closure (dom (rhoUp ρ)) with hK
  set M : ℂ := κ.real univ * (if m = 0 then 1 else 0) with hM
  set G := rhoDeriv ρ κ m c z with hG
  have hincl : HasFDerivWithinAt (fun y : Fin n → ℂ ↦ c (Fin.snoc y 0))
      ((fderivWithin ℝ c K (Fin.snoc z 0)).comp ((snocL n).comp (ContinuousLinearMap.inl ℝ _ _)))
      (closure (dom ρ)) z := by
    have h1 : HasFDerivWithinAt (fun y : Fin n → ℂ ↦ (Fin.snoc y (0 : ℂ) : Fin (n + 1) → ℂ))
        ((snocL n).comp (ContinuousLinearMap.inl ℝ _ _)) (closure (dom ρ)) z := by
      refine ((snocL n).comp (ContinuousLinearMap.inl ℝ _ _)).hasFDerivWithinAt.congr'
        (fun y _ ↦ ?_) hz
      simp [snocL_apply]
    exact (hc.differentiableOn (by simp) _ hP).hasFDerivWithinAt.comp z h1
      fun y hy ↦ snoc_mem_closure_dom hρ hy (by simpa using hz' hy)
  have hrho : HasFDerivAt ρ (fderiv ℝ ρ z) z :=
    (hρ.contDiff.differentiable (by simp) z).hasFDerivAt
  have hneg : HasFDerivWithinAt (fun y ↦ ((-ρ y : ℝ) : ℂ) * G)
      ((Complex.ofRealCLM.comp (-fderiv ℝ ρ z)).smulRight G) (closure (dom ρ)) z := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z hrho.neg).hasFDerivWithinAt
      (s := closure (dom ρ))
    refine (h.mul_const G).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have herr : HasFDerivWithinAt (fun y ↦ discMean ρ κ m c y -
      (M * c (Fin.snoc y 0) + ((-ρ y : ℝ) : ℂ) * G)) (0 : (Fin n → ℂ) →L[ℝ] ℂ)
      (closure (dom ρ)) z := by
    have h0 : discMean ρ κ m c z - (M * c (Fin.snoc z 0) + ((-ρ z : ℝ) : ℂ) * G) = 0 := by
      rw [discMean_of_rho_eq_zero m c hz0, hz0]
      simp [hM]
    rw [hasFDerivWithinAt_iff_isLittleO, h0]
    simp only [sub_zero, zero_apply]
    have hO : (fun y ↦ ρ y) =O[𝓝[closure (dom ρ)] z] fun y ↦ y - z := by
      simpa [hz0] using hrho.hasFDerivWithinAt.isBigO_sub (s := closure (dom ρ))
    refine Asymptotics.IsLittleO.trans_isBigO (Asymptotics.isLittleO_iff.2 fun δ hδ ↦ ?_) hO
    have hpos : 0 < κ.real univ + 1 := by positivity
    filter_upwards [eventually_norm_discMean_sub_le hρ hκ hm hc hz hz0
      (div_pos hδ hpos), self_mem_nhdsWithin] with y hy hyD
    refine hy.trans ?_
    rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg (hz' hyD)]
    have h1 : δ / (κ.real univ + 1) * κ.real univ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [measureReal_nonneg (μ := κ) (s := univ)]
    exact mul_le_mul_of_nonneg_right h1 (hz' hyD)
  refine ⟨_, ((herr.add ((hincl.const_mul M).add hneg)).congr' (fun y _ ↦ ?_) hz),
    fun v ↦ ?_⟩
  · simp
  · have hv : (snocL n) (v, 0) = Fin.snoc v 0 := snocL_apply _
    rw [discMean_of_rho_eq_zero m _ hz0, ← hM]
    clear_value M
    simp [hv, dirWithin, ← hK]
    ring

/-- For even `m` the mean of a smooth function is differentiable in `D`. -/
theorem hasFDerivWithinAt_discMean_interior (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivWithinAt (discMean ρ κ m c) L (closure (dom ρ)) z ∧
      ∀ v, L v = discMean ρ κ m (dirWithin ρ (Fin.snoc v 0) c) z -
        (fderiv ℝ ρ z v : ℂ) * rhoDeriv ρ κ m c z := by
  sorry

/-- For even `m` the mean of a smooth function is differentiable up to the boundary, and its
derivative is a combination of means of the same kind. -/
theorem hasFDerivWithinAt_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivWithinAt (discMean ρ κ m c) L (closure (dom ρ)) z ∧
      ∀ v, L v = discMean ρ κ m (dirWithin ρ (Fin.snoc v 0) c) z -
        (fderiv ℝ ρ z v : ℂ) * rhoDeriv ρ κ m c z := by
  rcases (rho_nonpos hρ hz).lt_or_eq with h | h
  · exact hasFDerivWithinAt_discMean_interior hρ hκ hm hc h
  · exact hasFDerivWithinAt_discMean_frontier hρ hκ hm hc hz h

/-- Whitney's theorem on even functions, in the form needed here. -/
theorem contDiffOn_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ContDiffOn ℝ ∞ (discMean ρ κ m c) (closure (dom ρ)) := by
  sorry

end CH
