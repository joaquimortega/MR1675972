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

/-! ## Integrability on `[0,1] × S¹` -/

private theorem discMean_ae_mem {κ : Measure ℝ}
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ q ∂κ.prod circleMeasure, q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ,
    Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure] with q h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- A continuous function on `[0,1] × S¹` is integrable. -/
theorem integrable_prod_circle {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {F : ℝ × ℂ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)) :
    Integrable F (κ.prod circleMeasure) := by
  have hae := discMean_ae_mem hκ
  have h := hF.integrableOn_compact (μ := κ.prod circleMeasure)
    (isCompact_Icc.prod (isCompact_sphere _ _))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae] at h

/-! ## The discs in the closure of `D̃` -/

theorem snoc_sqrt_mem_closure_dom (hρ : IsDefining ρ) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    (Fin.snoc z ((√(l * -ρ z) : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
  have hz' : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hz)
  refine snoc_mem_closure_dom hρ hz ?_
  rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg hl.1 hz')]
  exact mul_le_of_le_one_left hz' hl.2

/-- The point `(z, xτ)` with `0 ≤ x ≤ √(-ρ(z))` and `|τ| = 1` lies in `D̃‾`. -/
theorem snoc_ofReal_mul_mem_closure_dom (hρ : IsDefining ρ) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 √(-ρ z)) :
    (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
  refine snoc_mem_closure_dom hρ hz ?_
  rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]
  exact (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq
    (Real.sq_sqrt (neg_nonneg.2 (rho_nonpos hρ hz)))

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

private theorem discMean_fderivWithin_single (c : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ)
    (τ : ℂ) : fderivWithin ℝ c (closure (dom (rhoUp ρ))) x (Pi.single (Fin.last n) τ) =
      τ * dwWithin ρ c x + conj τ * dwbarWithin ρ c x := by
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
  generalize fderivWithin ℝ c (closure (dom (rhoUp ρ))) x (Pi.single (Fin.last n) 1) = A
  generalize fderivWithin ℝ c (closure (dom (rhoUp ρ))) x (Pi.single (Fin.last n) Complex.I) = B
  linear_combination (-(A - Complex.I * B) / 2) * h4 - (A + Complex.I * B) / 2 * h5 +
    (τ.im : ℂ) * B * Complex.I_sq

/-- The derivative along the radii of the discs. -/
theorem hasDerivWithinAt_radius (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {x : ℝ} (hx : x ∈ Icc 0 √(-ρ z)) :
    HasDerivWithinAt (fun x : ℝ ↦ c (Fin.snoc z ((x : ℂ) * τ)))
      (τ * dwWithin ρ c (Fin.snoc z ((x : ℂ) * τ)) +
        conj τ * dwbarWithin ρ c (Fin.snoc z ((x : ℂ) * τ))) (Icc 0 √(-ρ z)) x := by
  have hmaps : MapsTo (fun x : ℝ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ))
      (Icc 0 √(-ρ z)) (closure (dom (rhoUp ρ))) :=
    fun _ hy ↦ snoc_ofReal_mul_mem_closure_dom hρ hz hτ hy
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ))
      (Pi.single (Fin.last n) τ) (Icc 0 √(-ρ z)) x := by
    refine hasDerivWithinAt_pi.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const τ).hasDerivWithinAt
    · simpa using hasDerivWithinAt_const x (Icc 0 √(-ρ z)) (z j)
  have h2 := ((hc.differentiableOn (by simp) _ (hmaps hx)).hasFDerivWithinAt).comp_hasDerivWithinAt
    x h1 hmaps
  exact h2.congr_deriv (discMean_fderivWithin_single c _ τ)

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
  have hmem := snoc_ofReal_mul_mem_closure_dom hρ hz hτ hx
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

/-- Odd moments of the circle vanish. -/
private theorem discMean_integral_odd {m : ℤ} (hm : Even m) (a b : ℂ) :
    ∫ τ, (τ ^ (m + 1) * a + τ ^ (m - 1) * b) ∂circleMeasure = 0 := by
  have hm1 : m + 1 ≠ 0 := fun h ↦ by obtain ⟨k, hk⟩ := hm; omega
  have hm2 : m - 1 ≠ 0 := fun h ↦ by obtain ⟨k, hk⟩ := hm; omega
  rw [integral_add ((integrable_zpow_circleMeasure _).mul_const _)
    ((integrable_zpow_circleMeasure _).mul_const _), integral_mul_const, integral_mul_const,
    integral_zpow_circleMeasure, integral_zpow_circleMeasure]
  simp [hm1, hm2]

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
    have hconj : conj q.2 = q.2⁻¹ := (Complex.inv_eq_conj hτ).symm
    have hs : (√(q.1 * t) : ℂ) ^ 2 = q.1 * t := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hq.1 ht), Complex.ofReal_mul]
    simp only [g₀, g₁, g₂, hs, hconj, zpow_add₀ hτ0, zpow_sub₀ hτ0, zpow_ofNat]
    push_cast
    field_simp
  have i1 : ∫ τ, g₁ τ ∂circleMeasure = 0 := discMean_integral_odd hm A B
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

/-- Near a point of `∂D` the second radial derivative is close to its value at that point. -/
private theorem discMean_eventually_radial2 (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (hz0 : ρ z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[closure (dom ρ)] z, ∀ τ : ℂ, ‖τ‖ = 1 → ∀ x ∈ Icc 0 √(-ρ y),
      ‖radial2 ρ c τ (Fin.snoc y ((x : ℂ) * τ)) - radial2 ρ c τ (Fin.snoc z 0)‖ ≤ ε := by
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
  intro τ hτ x hx
  have hd : dist (Fin.snoc y ((x : ℂ) * τ) : Fin (n + 1) → ℂ) P < δ := by
    refine (dist_pi_lt_iff hδ).2 fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [hPdef, Fin.snoc_last, dist_zero_right, norm_mul, hτ, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact hx.2.trans_lt hyδ
    · simp only [hPdef, Fin.snoc_castSucc]
      exact (dist_le_pi_dist y z j).trans_lt hyz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hδK ⟨hd, snoc_ofReal_mul_mem_closure_dom hρ hy hτ hx⟩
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

/-- Near a point of `∂D` the mean is `const · c(z, 0) - ρ(z) · const` up to `o(-ρ)`. -/
theorem eventually_norm_discMean_sub_le (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (hz0 : ρ z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[closure (dom ρ)] z, ‖discMean ρ κ m c y -
      (κ.real univ * (if m = 0 then 1 else 0) * c (Fin.snoc y 0) +
        ((-ρ y : ℝ) : ℂ) * rhoDeriv ρ κ m c z)‖ ≤ ε * κ.real univ * -ρ y := by
  set K := closure (dom (rhoUp ρ))
  set P : Fin (n + 1) → ℂ := Fin.snoc z 0
  filter_upwards [self_mem_nhdsWithin,
    discMean_eventually_radial2 hρ hc hz hz0 hε] with y hy hQ
  have ht : 0 ≤ -ρ y := neg_nonneg.2 (rho_nonpos hρ hy)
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
    have h := norm_radius_taylor_le hρ hc hy hτ (hQ q.2 hτ) hx
    rw [Real.sq_sqrt (mul_nonneg hq.1 ht)] at h
    rw [hT, ← mul_sub, norm_mul, norm_zpow, hτ, _root_.one_zpow, one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hq.2) hε.le)
  refine (norm_integral_le_of_norm_le_const hb).trans_eq ?_
  rw [← univ_prod_univ, measureReal_prod_prod]
  simp
  ring

/-- The error in Taylor's formula at a point of `∂D` has derivative zero. -/
private theorem discMean_hasFDerivWithinAt_error (hρ : IsDefining ρ) {κ : Measure ℝ}
    [IsFiniteMeasure κ] (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (hz0 : ρ z = 0) :
    HasFDerivWithinAt (fun y ↦ discMean ρ κ m c y -
      (κ.real univ * (if m = 0 then 1 else 0) * c (Fin.snoc y 0) +
        ((-ρ y : ℝ) : ℂ) * rhoDeriv ρ κ m c z)) (0 : (Fin n → ℂ) →L[ℝ] ℂ)
      (closure (dom ρ)) z := by
  have hz' {y : Fin n → ℂ} (hy : y ∈ closure (dom ρ)) : 0 ≤ -ρ y :=
    neg_nonneg.2 (rho_nonpos hρ hy)
  have hrho : HasFDerivAt ρ (fderiv ℝ ρ z) z :=
    (hρ.contDiff.differentiable (by simp) z).hasFDerivAt
  set M : ℂ := κ.real univ * (if m = 0 then 1 else 0) with hM
  set G := rhoDeriv ρ κ m c z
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
  set G := rhoDeriv ρ κ m c z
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
    exact discMean_hasFDerivWithinAt_error hρ hκ hm hc hz hz0
  refine ⟨_, ((herr.add ((hincl.const_mul M).add hneg)).congr' (fun y _ ↦ ?_) hz),
    fun v ↦ ?_⟩
  · simp
  · have hv : (snocL n) (v, 0) = Fin.snoc v 0 := snocL_apply _
    rw [discMean_of_rho_eq_zero m _ hz0, ← hM]
    clear_value M
    simp [hv, dirWithin, ← hK]
    ring

/-- A function that is continuous up to the boundary, along the discs over `z`. -/
private theorem discMean_continuousOn_disc (hρ : IsDefining ρ) {d : (Fin (n + 1) → ℂ) → ℂ}
    (hd : ContinuousOn d (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {X : Type*} [TopologicalSpace X] {l : X → ℝ} {τ : X → ℂ}
    {s : Set X} (hl : ContinuousOn l s) (hτ : ContinuousOn τ s)
    (h : ∀ x ∈ s, l x ∈ Icc (0 : ℝ) 1 ∧ ‖τ x‖ = 1) :
    ContinuousOn (fun x ↦ d (Fin.snoc z ((√(l x * -ρ z) : ℂ) * τ x))) s := by
  have h1 : Continuous fun p : ℝ × ℂ ↦
      (Fin.snoc z ((√(p.1 * -ρ z) : ℂ) * p.2) : Fin (n + 1) → ℂ) := by fun_prop
  exact hd.comp (h1.comp_continuousOn (hl.prodMk hτ)) fun x hx ↦
    snoc_sqrt_mem_closure_dom hρ hz (h x hx).1 (h x hx).2

/-- The integrand of the coefficient of `d(-ρ)`, along the discs. -/
private theorem discMean_continuousOn_radial (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (m : ℤ) {X : Type*} [TopologicalSpace X] {l : X → ℝ} {τ : X → ℂ}
    {s : Set X} (hl : ContinuousOn l s) (hτ : ContinuousOn τ s)
    (h : ∀ x ∈ s, l x ∈ Icc (0 : ℝ) 1 ∧ ‖τ x‖ = 1) :
    ContinuousOn (fun x ↦ τ x ^ m *
      radial2 ρ c (τ x) (Fin.snoc z ((√(l x * -ρ z) : ℂ) * τ x))) s := by
  have hd {d : (Fin (n + 1) → ℂ) → ℂ} (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ)))) :=
    discMean_continuousOn_disc hρ hd.continuousOn hz hl hτ h
  have h0 (x) (hx : x ∈ s) : τ x ≠ 0 := norm_ne_zero_iff.1 (by simp [(h x hx).2])
  refine (hτ.zpow₀ m fun x hx ↦ Or.inl (h0 x hx)).mul ?_
  unfold radial2
  exact (((hτ.pow 2).mul (hd (contDiffOn_dwWithin hρ (contDiffOn_dwWithin hρ hc)))).add
    (continuousOn_const.mul (hd (contDiffOn_dwWithin hρ (contDiffOn_dwbarWithin hρ hc))))).add
    (((Complex.continuous_conj.comp_continuousOn hτ).pow 2).mul
      (hd (contDiffOn_dwbarWithin hρ (contDiffOn_dwbarWithin hρ hc))))

private theorem discMean_rhoDeriv_eq (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) (m : ℤ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) :
    rhoDeriv ρ κ m c z = ∫ q : ℝ × ℂ, q.2 ^ m *
      radial2 ρ c q.2 (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2))
        ∂(nextMeasure κ).prod circleMeasure := by
  have := (isFiniteMeasure_nextMeasure hκ).1
  have hn := (isFiniteMeasure_nextMeasure hκ).2
  have hi (k : ℤ) {d : (Fin (n + 1) → ℂ) → ℂ}
      (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ)))) :=
    integrable_discMean hρ hn k hd.continuousOn hz
  have h1 := hi (m + 2) (contDiffOn_dwWithin hρ (contDiffOn_dwWithin hρ hc))
  have h2 := (hi m (contDiffOn_dwWithin hρ (contDiffOn_dwbarWithin hρ hc))).const_mul 2
  have h3 := hi (m - 2) (contDiffOn_dwbarWithin hρ (contDiffOn_dwbarWithin hρ hc))
  have h12 := h1.add h2
  simp only [Pi.add_def] at h12
  rw [rhoDeriv, discMean, discMean, discMean, ← integral_const_mul, ← integral_add h1 h2,
    ← integral_add h12 h3]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_norm_circleMeasure] with q hτ
  have hτ0 : q.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ])
  have hconj : conj q.2 = q.2⁻¹ := (Complex.inv_eq_conj hτ).symm
  simp only [radial2, hconj, zpow_add₀ hτ0, zpow_sub₀ hτ0, zpow_ofNat]
  field_simp

private theorem discMean_sq_mul_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : s ^ 2 * l ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sq_nonneg _) hl.1,
    (mul_le_mul (pow_le_one₀ hs.1 hs.2) hl.2 hl.1 zero_le_one).trans_eq (one_mul 1)⟩

private theorem discMean_continuousOn_integral_sq {H : ℝ × ℂ → ℂ}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)) :
    ContinuousOn (fun q : ℝ × ℂ ↦ ∫ s in Ioc (0 : ℝ) 1, H (s ^ 2 * q.1, q.2))
      (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := by
  set S := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hH
  have hmem {q : ℝ × ℂ} (hq : q ∈ S) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      (s ^ 2 * q.1, q.2) ∈ S := ⟨discMean_sq_mul_mem hq.1 (Ioc_subset_Icc_self hs), hq.2⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (integrable_const C) ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact hH.comp (f := fun s : ℝ ↦ (s ^ 2 * q.1, q.2)) (by fun_prop) fun s hs ↦ hmem hq hs
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC _ (hmem hq hs)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    exact hH.comp (f := fun q : ℝ × ℂ ↦ (s ^ 2 * q.1, q.2)) (by fun_prop) fun q hq ↦ hmem hq hs

/-- The integral against `nextMeasure κ ⊗ dθ/2π`, written out. -/
private theorem discMean_integral_nextMeasure {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {H : ℝ × ℂ → ℂ}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1)) :
    ∫ q, H q ∂(nextMeasure κ).prod circleMeasure =
      ∫ q : ℝ × ℂ, ((q.1 / 2 : ℝ) : ℂ) * (∫ s in Ioc (0 : ℝ) 1, H (s ^ 2 * q.1, q.2))
        ∂κ.prod circleMeasure := by
  have := (isFiniteMeasure_nextMeasure hκ).1
  have hn := (isFiniteMeasure_nextMeasure hκ).2
  have hHi := integrable_prod_circle hn hH
  have hG : Integrable (fun μ ↦ ∫ τ, H (μ, τ) ∂circleMeasure) (nextMeasure κ) :=
    hHi.integral_prod_left
  set w : ℝ → ENNReal := fun l ↦ ENNReal.ofReal (l / 2)
  have : IsFiniteMeasure (κ.withDensity w) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top κ univ) ?_)
    refine (lintegral_mono_ae (g := fun _ ↦ 1) (hκ.mono fun l hl ↦ ?_)).trans (by simp)
    exact ENNReal.ofReal_le_one.2 (by linarith [hl.2])
  have hsm : Measurable fun q : ℝ × ℝ ↦ q.2 ^ 2 * q.1 := by fun_prop
  have hG' : Integrable (fun q : ℝ × ℝ ↦ ∫ τ, H (q.2 ^ 2 * q.1, τ) ∂circleMeasure)
      ((κ.withDensity w).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_map_measure hG.aestronglyMeasurable hsm.aemeasurable).1 hG
  have hR : ∫ q, H q ∂(nextMeasure κ).prod circleMeasure =
      ∫ l, ((l / 2 : ℝ) : ℂ) *
        (∫ s in Ioc (0 : ℝ) 1, ∫ τ, H (s ^ 2 * l, τ) ∂circleMeasure) ∂κ := by
    have hm := integral_map (μ := (κ.withDensity w).prod (volume.restrict (Ioc (0 : ℝ) 1)))
      hsm.aemeasurable (f := fun μ ↦ ∫ τ, H (μ, τ) ∂circleMeasure) hG.aestronglyMeasurable
    rw [integral_prod _ hHi]
    refine hm.trans ?_
    rw [integral_prod _ hG', integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    dsimp only
    refine integral_congr_ae (hκ.mono fun l hl ↦ ?_)
    simp only [ENNReal.toReal_ofReal (div_nonneg hl.1 zero_le_two), Complex.real_smul]
  have hswap : ∀ l ∈ Icc (0 : ℝ) 1,
      ∫ τ, (∫ s in Ioc (0 : ℝ) 1, H (s ^ 2 * l, τ)) ∂circleMeasure =
        ∫ s in Ioc (0 : ℝ) 1, ∫ τ, H (s ^ 2 * l, τ) ∂circleMeasure := by
    intro l hl
    have hs : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ Ioc_subset_Icc_self hs
    refine (integral_integral_swap (f := fun s τ ↦ H (s ^ 2 * l, τ))
      (integrable_prod_circle hs ?_)).symm
    exact hH.comp (f := fun p : ℝ × ℂ ↦ (p.1 ^ 2 * l, p.2)) (by fun_prop)
      fun p hp ↦ ⟨discMean_sq_mul_mem hl hp.1, hp.2⟩
  have hcont := discMean_continuousOn_integral_sq hH
  have hL : Integrable (fun q : ℝ × ℂ ↦ ((q.1 / 2 : ℝ) : ℂ) *
      ∫ s in Ioc (0 : ℝ) 1, H (s ^ 2 * q.1, q.2)) (κ.prod circleMeasure) :=
    integrable_prod_circle hκ ((Continuous.continuousOn (by fun_prop)).mul hcont)
  rw [hR, integral_prod _ hL]
  refine integral_congr_ae (hκ.mono fun l hl ↦ ?_)
  simp only [integral_const_mul, hswap l hl]

/-- The fundamental theorem of calculus on `[0, x]`, rescaled to `(0, 1]`. -/
theorem sub_eq_mul_setIntegral_Ioc {g g' : ℝ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ y ∈ Icc 0 x, HasDerivWithinAt g (g' y) (Icc 0 x) y)
    (hc : ContinuousOn g' (Icc 0 x)) :
    g x - g 0 = (x : ℂ) * ∫ s in Ioc (0 : ℝ) 1, g' (s * x) := by
  have hftc : ∫ y in (0 : ℝ)..x, g' y = g x - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun y hy ↦ (hd y hy).continuousWithinAt) (fun y hy ↦ ?_) (hc.intervalIntegrable_of_Icc hx)
    exact (hd y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) g' x
  rw [zero_mul, one_mul, hftc, intervalIntegral.integral_of_le zero_le_one,
    Complex.real_smul] at h
  exact h.symm

/-- The first derivative along the radii, as the integral of the second one. -/
private theorem discMean_radius_eq (hρ : IsDefining ρ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    τ * dwWithin ρ c (Fin.snoc z ((√(l * -ρ z) : ℂ) * τ)) +
        conj τ * dwbarWithin ρ c (Fin.snoc z ((√(l * -ρ z) : ℂ) * τ)) =
      τ * dwWithin ρ c (Fin.snoc z 0) + conj τ * dwbarWithin ρ c (Fin.snoc z 0) +
        (√(l * -ρ z) : ℂ) * ∫ s in Ioc (0 : ℝ) 1,
          radial2 ρ c τ (Fin.snoc z ((√(s ^ 2 * l * -ρ z) : ℂ) * τ)) := by
  have ht : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hz)
  set x := √(l * -ρ z) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxt : x ≤ √(-ρ z) := Real.sqrt_le_sqrt (mul_le_of_le_one_left ht hl.2)
  have hsub : Icc 0 x ⊆ Icc 0 √(-ρ z) := Icc_subset_Icc_right hxt
  set g : ℝ → ℂ := fun y ↦ τ * dwWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) +
    conj τ * dwbarWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) with hg
  have hder (y : ℝ) (hy : y ∈ Icc 0 x) :
      HasDerivWithinAt g (radial2 ρ c τ (Fin.snoc z ((y : ℂ) * τ))) (Icc 0 x) y :=
    (hasDerivWithinAt_radius2 hρ hc hz hτ (hsub hy)).mono hsub
  have hcont : ContinuousOn (fun y : ℝ ↦ radial2 ρ c τ (Fin.snoc z ((y : ℂ) * τ))) (Icc 0 x) := by
    have hmaps : MapsTo (fun y : ℝ ↦ (Fin.snoc z ((y : ℂ) * τ) : Fin (n + 1) → ℂ))
        (Icc 0 x) (closure (dom (rhoUp ρ))) :=
      fun y hy ↦ snoc_ofReal_mul_mem_closure_dom hρ hz hτ (hsub hy)
    have hd {d : (Fin (n + 1) → ℂ) → ℂ} (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ)))) :
        ContinuousOn (fun y : ℝ ↦ d (Fin.snoc z ((y : ℂ) * τ))) (Icc 0 x) :=
      hd.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmaps
    unfold radial2
    exact ((continuousOn_const.mul (hd (contDiffOn_dwWithin hρ (contDiffOn_dwWithin hρ hc)))).add
      (continuousOn_const.mul (hd (contDiffOn_dwWithin hρ
        (contDiffOn_dwbarWithin hρ hc))))).add (continuousOn_const.mul
      (hd (contDiffOn_dwbarWithin hρ (contDiffOn_dwbarWithin hρ hc))))
  have hsc := sub_eq_mul_setIntegral_Ioc hx0 hder hcont
  have he : ∫ s in Ioc (0 : ℝ) 1, radial2 ρ c τ (Fin.snoc z ((√(s ^ 2 * l * -ρ z) : ℂ) * τ)) =
      ∫ s in Ioc (0 : ℝ) 1, radial2 ρ c τ (Fin.snoc z (((s * x : ℝ) : ℂ) * τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [hx]
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le]
  rw [he, ← hsc]
  simp [hg]

private theorem discMean_integral_conj_odd {m : ℤ} (hm : Even m) (a b : ℂ) :
    Integrable (fun τ ↦ τ ^ m * (τ * a + conj τ * b)) circleMeasure ∧
      ∫ τ, τ ^ m * (τ * a + conj τ * b) ∂circleMeasure = 0 := by
  have he : (fun τ ↦ τ ^ m * (τ * a + conj τ * b)) =ᵐ[circleMeasure]
      fun τ ↦ τ ^ (m + 1) * a + τ ^ (m - 1) * b := by
    filter_upwards [ae_norm_circleMeasure] with τ hτ
    have hτ0 : τ ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ])
    have hconj : conj τ = τ⁻¹ := (Complex.inv_eq_conj hτ).symm
    simp only [hconj, zpow_add₀ hτ0, zpow_sub₀ hτ0, zpow_one]
    ring
  have h1 := (integrable_zpow_circleMeasure (m + 1)).mul_const a
  have h2 := (integrable_zpow_circleMeasure (m - 1)).mul_const b
  exact ⟨(h1.add h2).congr he.symm,
    (integral_congr_ae he).trans (discMean_integral_odd hm a b)⟩

/-- The derivative of the integrand of `discMean` in the radius of the discs integrates to the
coefficient of `d(-ρ)`. -/
private theorem discMean_integral_dradius (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    Integrable (fun q : ℝ × ℂ ↦ ((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * (q.2 ^ m *
        (q.2 * dwWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) +
          conj q.2 * dwbarWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)))))
        (κ.prod circleMeasure) ∧
      ∫ q : ℝ × ℂ, ((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * (q.2 ^ m *
        (q.2 * dwWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) +
          conj q.2 * dwbarWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2))))
            ∂κ.prod circleMeasure = rhoDeriv ρ κ m c z := by
  set K := closure (dom (rhoUp ρ))
  set S := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hae : ∀ᵐ q ∂κ.prod circleMeasure, q ∈ S := discMean_ae_mem hκ
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have ht : 0 < -ρ z := neg_pos.2 hz
  set g₀ : ℂ → ℂ := fun τ ↦
    τ ^ m * (τ * dwWithin ρ c (Fin.snoc z 0) + conj τ * dwbarWithin ρ c (Fin.snoc z 0)) with hg₀
  set B : ℝ × ℂ → ℂ := fun q ↦ ((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * g₀ q.2 with hB
  set H : ℝ × ℂ → ℂ := fun q ↦ q.2 ^ m *
    radial2 ρ c q.2 (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) with hH
  set C : ℝ × ℂ → ℂ := fun q ↦ ((q.1 / 2 : ℝ) : ℂ) *
    ∫ s in Ioc (0 : ℝ) 1, H (s ^ 2 * q.1, q.2) with hC
  set E : ℝ × ℂ → ℂ := fun q ↦ ((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * (q.2 ^ m *
    (q.2 * dwWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) +
      conj q.2 * dwbarWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)))) with hE
  have hEBC : ∀ q ∈ S, E q = B q + C q := by
    intro q hq
    have hτ : ‖q.2‖ = 1 := by simpa using hq.2
    have h := discMean_radius_eq hρ hc hzc hτ hq.1
    have hcoef : ((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * (√(q.1 * -ρ z) : ℂ) =
        ((q.1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.sqrt_mul hq.1.1]
      congr 1
      have := (Real.sqrt_pos.2 ht).ne'
      field_simp
      rw [Real.sq_sqrt hq.1.1]
    simp only [hE, hB, hC, hH, hg₀, integral_const_mul]
    rw [h, ← hcoef]
    ring
  have hcS : ∀ q ∈ S, q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1 := fun q hq ↦
    ⟨hq.1, by simpa using hq.2⟩
  have hτS : ContinuousOn (fun q : ℝ × ℂ ↦ q.2 ^ m) S :=
    continuousOn_snd.zpow₀ m fun q hq ↦ Or.inl (norm_ne_zero_iff.1 (by simp [(hcS q hq).2]))
  have hEi : Integrable E (κ.prod circleMeasure) := by
    have hd {d : (Fin (n + 1) → ℂ) → ℂ} (hd : ContDiffOn ℝ ∞ d K) :=
      discMean_continuousOn_disc hρ hd.continuousOn hzc (s := S) continuousOn_fst
        continuousOn_snd hcS
    refine integrable_prod_circle hκ ((Continuous.continuousOn (by fun_prop)).mul (hτS.mul ?_))
    exact (continuousOn_snd.mul (hd (contDiffOn_dwWithin hρ hc))).add
      ((Complex.continuous_conj.comp_continuousOn continuousOn_snd).mul
        (hd (contDiffOn_dwbarWithin hρ hc)))
  have hg₀i : Integrable g₀ circleMeasure ∧ ∫ τ, g₀ τ ∂circleMeasure = 0 :=
    discMean_integral_conj_odd hm _ _
  have hsqi : Integrable (fun l : ℝ ↦ ((√l / (2 * √(-ρ z)) : ℝ) : ℂ)) κ := by
    refine Integrable.of_bound (by fun_prop) (1 / (2 * √(-ρ z))) (hκ.mono fun l hl ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_one.2 hl.2) (by positivity)
  have hBi : Integrable B (κ.prod circleMeasure) := hsqi.mul_prod hg₀i.1
  have hB0 : ∫ q, B q ∂κ.prod circleMeasure = 0 := by
    rw [hB, integral_prod_mul (fun l : ℝ ↦ ((√l / (2 * √(-ρ z)) : ℝ) : ℂ)) g₀, hg₀i.2, mul_zero]
  have hCi : Integrable C (κ.prod circleMeasure) :=
    (hEi.sub hBi).congr (hae.mono fun q hq ↦ by simp [hEBC q hq])
  have hEr : ∫ q, E q ∂κ.prod circleMeasure = rhoDeriv ρ κ m c z := by
    rw [integral_congr_ae (hae.mono hEBC), integral_add hBi hCi, hB0, zero_add,
      discMean_rhoDeriv_eq hρ hκ m hc hzc, discMean_integral_nextMeasure hκ]
    exact discMean_continuousOn_radial hρ hc hzc m continuousOn_fst continuousOn_snd hcS
  exact ⟨hEi, hEr⟩

/-- The derivative of the radius `√(λ(-ρ(y))) τ` of the discs with respect to `y`. -/
private def discMean_dradius (ρ : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) (q : ℝ × ℂ) :
    (Fin n → ℂ) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp ((√q.1 / (2 * √(-ρ y))) • -fderiv ℝ ρ y)).smulRight q.2

/-- The derivative of the integrand of `discMean` with respect to `y`. -/
private def discMean_deriv (ρ : (Fin n → ℂ) → ℝ) (m : ℤ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (y : Fin n → ℂ) (q : ℝ × ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  q.2 ^ m • (fderivWithin ℝ c (closure (dom (rhoUp ρ)))
      (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2))).comp
    ((snocL n).comp ((ContinuousLinearMap.id ℝ _).prod (discMean_dradius ρ y q)))

private theorem discMean_hasFDerivAt_integrand (hρ : IsDefining ρ) (m : ℤ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hUD : U ⊆ dom ρ) {q : ℝ × ℂ} (hq : q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1) {y : Fin n → ℂ}
    (hy : y ∈ U) :
    HasFDerivAt (fun y ↦ q.2 ^ m * c (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2)))
      (discMean_deriv ρ m c y q) y := by
  have hmem {w : Fin n → ℂ} (hw : w ∈ U) :
      (Fin.snoc w ((√(q.1 * -ρ w) : ℂ) * q.2) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) :=
    snoc_sqrt_mem_closure_dom hρ (subset_closure (hUD hw)) hq.1 hq.2
  set dS := fun y ↦ discMean_dradius ρ y q with hdS
  unfold discMean_dradius at hdS
  have ht : 0 < -ρ y := neg_pos.2 (hUD hy)
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ y) y :=
    (hρ.contDiff.differentiable (by simp) y).hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ (√(q.1 * -ρ y) : ℂ) * q.2) (dS y) y := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y
      ((hρd.fun_neg.sqrt ht.ne').const_mul (√q.1))).mul_const q.2
    have h2 : (fun y ↦ (√(q.1 * -ρ y) : ℂ) * q.2) =
        fun y ↦ (Complex.ofRealCLM ∘ fun y ↦ √q.1 * √(-ρ y)) y * q.2 := by
      funext y
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Real.sqrt_mul hq.1.1,
        Complex.ofReal_mul]
    rw [h2]
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hdS]
    ring
  have hx : HasFDerivAt (fun y ↦ (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2) : Fin (n + 1) → ℂ))
      ((snocL n).comp ((ContinuousLinearMap.id ℝ _).prod (dS y))) y := by
    have h := (snocL n).hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hs)
    simpa [Function.comp_def, snocL_apply] using h
  have h := ((hc.differentiableOn (by simp) _ (hmem hy)).hasFDerivWithinAt).comp y
    (hx.hasFDerivWithinAt (s := U)) fun w hw ↦ hmem hw
  exact (h.hasFDerivAt (hU.mem_nhds hy)).const_mul (q.2 ^ m)

private theorem discMean_norm_dradius_le {y : Fin n → ℂ} {q : ℝ × ℂ}
    (hq : q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1) {t₀ Cρ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ -ρ y)
    (hCρ : ‖fderiv ℝ ρ y‖ ≤ Cρ) :
    ‖discMean_dradius ρ y q‖ ≤ ‖Complex.ofRealCLM‖ * (1 / (2 * √t₀) * Cρ) := by
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans hCρ
  have hcoef : ‖√q.1 / (2 * √(-ρ y))‖ ≤ 1 / (2 * √t₀) := by
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_div₀ zero_le_one (Real.sqrt_le_one.2 hq.1.2) ?_ ?_
    · exact mul_pos two_pos (Real.sqrt_pos.2 ht₀)
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) zero_le_two
  have h1 : ‖(√q.1 / (2 * √(-ρ y))) • -fderiv ℝ ρ y‖ ≤ 1 / (2 * √t₀) * Cρ := by
    rw [norm_smul, norm_neg]
    exact mul_le_mul hcoef hCρ (norm_nonneg _) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [discMean_dradius, ContinuousLinearMap.smulRight_apply, smul_eq_mul, norm_mul, hq.2,
    mul_one]
  refine (ContinuousLinearMap.le_opNorm Complex.ofRealCLM _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ h1 v)
    (norm_nonneg Complex.ofRealCLM)

private theorem discMean_norm_deriv_le (m : ℤ) {y : Fin n → ℂ}
    {q : ℝ × ℂ} (hq : q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1) {t₀ Cρ Cc : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ -ρ y) (hCρ : ‖fderiv ℝ ρ y‖ ≤ Cρ)
    (hCc : ‖fderivWithin ℝ c (closure (dom (rhoUp ρ)))
      (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2))‖ ≤ Cc) :
    ‖discMean_deriv ρ m c y q‖ ≤
      Cc * (‖snocL n‖ * (1 + ‖Complex.ofRealCLM‖ * (1 / (2 * √t₀) * Cρ))) := by
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans hCρ
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans hCc
  have hd := discMean_norm_dradius_le hq ht₀ ht hCρ
  have hp : ‖(ContinuousLinearMap.id ℝ (Fin n → ℂ)).prod (discMean_dradius ρ y q)‖ ≤
      1 + ‖Complex.ofRealCLM‖ * (1 / (2 * √t₀) * Cρ) := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    refine max_le (ContinuousLinearMap.norm_id_le.trans ?_) (hd.trans ?_)
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left zero_le_one
  simp only [discMean_deriv, norm_smul, norm_zpow, hq.2, _root_.one_zpow, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hCc ?_ (norm_nonneg _) hCc0)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))

private theorem discMean_continuousOn_deriv (hρ : IsDefining ρ) (m : ℤ)
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) :
    ContinuousOn (discMean_deriv ρ m c z) (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := by
  set K := closure (dom (rhoUp ρ))
  set S := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hfd : ContinuousOn (fderivWithin ℝ c K) K :=
    hc.continuousOn_fderivWithin (uniqueDiffOn_closure_dom hρ.rhoUp) (by simp)
  have hτ : ∀ q ∈ S, q.2 ≠ 0 := fun q hq ↦
    norm_ne_zero_iff.1 (by simp [show ‖q.2‖ = 1 by simpa using hq.2])
  have h1 : ContinuousOn (fun q : ℝ × ℂ ↦
      fderivWithin ℝ c K (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2))) S :=
    hfd.comp (Continuous.continuousOn (by fun_prop)) fun q hq ↦
      snoc_sqrt_mem_closure_dom hρ hz hq.1 (by simpa using hq.2)
  have h2 : Continuous fun q : ℝ × ℂ ↦
      (snocL n).comp ((ContinuousLinearMap.id ℝ _).prod (discMean_dradius ρ z q)) := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    simp only [discMean_dradius, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply]
    fun_prop
  exact (continuousOn_snd.zpow₀ m fun q hq ↦ Or.inl (hτ q hq)).smul
    (h1.clm_comp h2.continuousOn)

/-- The derivative of the integrand in the direction `v`: the derivative of `c` in the
directions of `z`, and in the radius of the discs. -/
private theorem discMean_deriv_apply (m : ℤ) (z v : Fin n → ℂ) (q : ℝ × ℂ) :
    discMean_deriv ρ m c z q v =
      q.2 ^ m * dirWithin ρ (Fin.snoc v 0) c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) -
        (fderiv ℝ ρ z v : ℂ) * (((√q.1 / (2 * √(-ρ z)) : ℝ) : ℂ) * (q.2 ^ m *
          (q.2 * dwWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) +
            conj q.2 * dwbarWithin ρ c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2))))) := by
  set K := closure (dom (rhoUp ρ)) with hK
  set dS := discMean_dradius ρ z q with hdS
  unfold discMean_dradius at hdS
  have hsn : (snocL n) (v, dS v) = Fin.snoc v 0 + Pi.single (Fin.last n) (dS v) := by
    rw [snocL_apply]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]
  have hdv : dS v = ((√q.1 / (2 * √(-ρ z)) * -fderiv ℝ ρ z v : ℝ) : ℂ) * q.2 := by
    simp [hdS]
  have hsingle : (Pi.single (Fin.last n) (dS v) : Fin (n + 1) → ℂ) =
      (√q.1 / (2 * √(-ρ z)) * -fderiv ℝ ρ z v) • Pi.single (Fin.last n) q.2 := by
    rw [← Pi.single_smul, Complex.real_smul, hdv]
  have h1 : discMean_deriv ρ m c z q v = q.2 ^ m * fderivWithin ℝ c K
      (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) ((snocL n) (v, dS v)) := rfl
  rw [h1, hsn, map_add, hsingle, map_smul, hK, discMean_fderivWithin_single]
  simp only [dirWithin, Complex.real_smul]
  push_cast
  ring

/-- For even `m` the mean of a smooth function is differentiable in `D`. -/
theorem hasFDerivWithinAt_discMean_interior (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivWithinAt (discMean ρ κ m c) L (closure (dom ρ)) z ∧
      ∀ v, L v = discMean ρ κ m (dirWithin ρ (Fin.snoc v 0) c) z -
        (fderiv ℝ ρ z v : ℂ) * rhoDeriv ρ κ m c z := by
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_dom hρ).mem_nhds hz)
  have hball : Metric.ball z r ⊆ dom ρ := Metric.ball_subset_closedBall.trans hrD
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  -- bounds on the ball
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall z r).exists_isMinOn
    ⟨z, Metric.mem_closedBall_self hr.le⟩ (f := fun y ↦ -ρ y)
    hρ.contDiff.continuous.neg.continuousOn
  have hdρ : Continuous (fderiv ℝ ρ) := hρ.contDiff.continuous_fderiv (by simp)
  obtain ⟨Cρ, hCρ⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hdρ.continuousOn
  obtain ⟨Cc, hCc⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn
    (hc.continuousOn_fderivWithin (uniqueDiffOn_closure_dom hρ.rhoUp) (by simp))
  set F : (Fin n → ℂ) → ℝ × ℂ → ℂ := fun y q ↦
    q.2 ^ m * c (Fin.snoc y ((√(q.1 * -ρ y) : ℂ) * q.2))
  set B := Cc * (‖snocL n‖ * (1 + ‖Complex.ofRealCLM‖ * (1 / (2 * √(-ρ y₀)) * Cρ)))
  have hae : ∀ᵐ q ∂κ.prod circleMeasure, q.1 ∈ Icc (0 : ℝ) 1 ∧ ‖q.2‖ = 1 :=
    (discMean_ae_mem hκ).mono fun q hq ↦ ⟨hq.1, by simpa using hq.2⟩
  have hbound : ∀ᵐ q ∂κ.prod circleMeasure, ∀ y ∈ Metric.ball z r,
      ‖discMean_deriv ρ m c y q‖ ≤ B := by
    filter_upwards [hae] with q hq y hy
    have hyc := Metric.ball_subset_closedBall hy
    exact discMean_norm_deriv_le m hq (neg_pos.2 (hrD hy₀)) (hmin hyc) (hCρ y hyc)
      (hCc _ (snoc_sqrt_mem_closure_dom hρ (subset_closure (hball hy)) hq.1 hq.2))
  have hF'm : AEStronglyMeasurable (discMean_deriv ρ m c z) (κ.prod circleMeasure) := by
    have h := (discMean_continuousOn_deriv hρ m hc hzc).aestronglyMeasurable
      (μ := κ.prod circleMeasure) (measurableSet_Icc.prod Metric.isClosed_sphere.measurableSet)
    rwa [Measure.restrict_eq_self_of_ae_mem (discMean_ae_mem hκ)] at h
  have hF'i : Integrable (discMean_deriv ρ m c z) (κ.prod circleMeasure) :=
    Integrable.of_bound hF'm B (hbound.mono fun q hq ↦ hq z (Metric.mem_ball_self hr))
  have hD : HasFDerivAt (discMean ρ κ m c)
      (∫ q, discMean_deriv ρ m c z q ∂κ.prod circleMeasure) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
      (F' := discMean_deriv ρ m c) (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds z hr) ?_ ?_ hF'm hbound (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds z hr] with y hy
      exact (integrable_discMean hρ hκ m hc.continuousOn
        (subset_closure (hball hy))).aestronglyMeasurable
    · exact integrable_discMean hρ hκ m hc.continuousOn hzc
    · exact hae.mono fun q hq y hy ↦
        discMean_hasFDerivAt_integrand hρ m hc Metric.isOpen_ball hball hq hy
  refine ⟨_, hD.hasFDerivWithinAt, fun v ↦ ?_⟩
  rw [ContinuousLinearMap.integral_apply hF'i]
  have hAi := integrable_discMean hρ hκ m
    (contDiffOn_dirWithin hρ (Fin.snoc v 0) hc).continuousOn hzc
  obtain ⟨hEi, hEr⟩ := discMean_integral_dradius hρ hκ hm hc hz
  rw [integral_congr_ae (Eventually.of_forall (discMean_deriv_apply m z v)),
    integral_sub hAi (hEi.const_mul _), integral_const_mul, hEr]
  rfl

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
  have key : ∀ (k : ℕ) (κ : Measure ℝ) [IsFiniteMeasure κ], (∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) →
      ∀ m : ℤ, Even m → ∀ c : (Fin (n + 1) → ℂ) → ℂ,
      ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ))) →
      ContDiffOn ℝ k (discMean ρ κ m c) (closure (dom ρ)) := by
    intro k
    induction k with
    | zero =>
      intro κ _ hκ m _ c hc
      exact contDiffOn_zero.2 (continuousOn_discMean hρ hκ m hc.continuousOn)
    | succ k ih =>
      intro κ _ hκ m hm c hc
      have hu := uniqueDiffOn_closure_dom hρ
      have hD := fun z (hz : z ∈ closure (dom ρ)) ↦ hasFDerivWithinAt_discMean hρ hκ hm hc hz
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hu]
      refine ⟨fun z hz ↦ ?_, by simp, contDiffOn_clm_apply.2 fun v ↦ ?_⟩
      · obtain ⟨L, hL, -⟩ := hD z hz
        exact hL.differentiableWithinAt
      have := (isFiniteMeasure_nextMeasure hκ).1
      have hn := (isFiniteMeasure_nextMeasure hκ).2
      have h2 : Even (2 : ℤ) := even_two
      have hρv : ContDiffOn ℝ k (fun z ↦ (fderiv ℝ ρ z v : ℂ)) (closure (dom ρ)) := by
        refine (Complex.ofRealCLM.contDiff.comp ?_).contDiffOn
        exact (hρ.contDiff.fderiv_right (m := k) (WithTop.coe_le_coe.2 le_top)).clm_apply
          contDiff_const
      have hr : ContDiffOn ℝ k (rhoDeriv ρ κ m c) (closure (dom ρ)) := by
        unfold rhoDeriv
        exact ((ih _ hn _ (hm.add h2) _ (contDiffOn_dwWithin hρ (contDiffOn_dwWithin hρ hc))).add
          (contDiffOn_const.mul (ih _ hn _ hm _
            (contDiffOn_dwWithin hρ (contDiffOn_dwbarWithin hρ hc))))).add
          (ih _ hn _ (hm.sub h2) _ (contDiffOn_dwbarWithin hρ (contDiffOn_dwbarWithin hρ hc)))
      refine ((ih κ hκ m hm _ (contDiffOn_dirWithin hρ (Fin.snoc v 0) hc)).sub
        (hρv.mul hr)).congr fun z hz ↦ ?_
      obtain ⟨L, hL, hLv⟩ := hD z hz
      rw [hL.fderivWithin (hu z hz), hLv]
  exact contDiffOn_infty.2 fun k ↦ key k κ hκ m hm c hc

end CH
