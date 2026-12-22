/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Core
public import CanonicalHomotopy.InteriorKernel.Jacobi

/-!
# The integration over the fibres of the boundary kernel of `ℂⁿ⁺¹`

Proposition 5.4 for a kernel that is not in `L²`, and the computation of `M` of the contracted
boundary kernel of `ℂⁿ⁺¹`, which is the conjugate of the kernel (5.3).
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {f : Form n}

/-! ### Proposition 5.4 with integrable density -/

/-- `(f̃, g)_{α-1} = (f, M g)_α` when the integrand is integrable and `g` is integrable on almost
every fibre. -/
theorem ip_lift_eq_ip_opM_of_integrable {ρ : (Fin n → ℂ) → ℝ} (hρ : IsDefining ρ) (hα : 1 < α)
    {g : Form (n + 1)}
    (hi : IntegrableOn (density (rhoUp ρ) (α - 1) (lift f) g) (dom (rhoUp ρ)))
    (hg : ∀ᵐ z ∂volume.restrict (dom ρ), ∀ J,
      Integrable (fun τ ↦ fibreForm ρ g z τ J) (diskMeasure α)) :
    ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g) := by
  have := isProbabilityMeasure_diskMeasure hα
  have hi' := (integrableOn_domUp hρ.contDiff.continuous.measurable hα
    (H := fun p ↦ density ρ α f (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1)
    fun z τ hz hτ ↦ density_rhoUp_lift hρ f g hz hτ).1 hi
  rw [ip_rhoUp_lift hρ hα, ip, upProd, integral_prod _ hi']
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with z hz
  have h := (formInner_integral_right (G := (omegaMatrix ρ z)⁻¹) hz (f · z)).2
  simp only [density]
  rw [integral_mul_const, integral_const_mul, h]
  simp only [opM_eq_integral hα]

/-! ### The boundary kernel of `ℂⁿ⁺¹` -/

theorem lowPart_contract (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ)
    (I : Finset (Fin n)) : lowPart (contract a g) I =
      (-1) ^ #I * a (Fin.last n) * topPart g I + contract (Fin.init a) (lowPart g) I := by
  have h : (lowSet I)ᶜ = insert (Fin.last n) (lowSet Iᶜ) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]
  simp only [lowPart, contract, topPart]
  rw [h, Finset.sum_insert (last_notMem_lowSet _), sgn_last_lowSet]
  congr 1
  conv_lhs => rw [show lowSet Iᶜ = Iᶜ.map Fin.castSuccEmb from rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ _ (congrArg₂ _ (sgn_castSucc_lowSet j I) rfl) (congrArg g (lowSet_insert I j))

theorem topPart_contract (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ) :
    topPart (contract a g) = contract (Fin.init a) (topPart g) := by
  ext I
  have h : (insert (Fin.last n) (lowSet I))ᶜ = lowSet Iᶜ := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.castSucc_ne_last]
  simp only [contract, topPart]
  rw [h, show lowSet Iᶜ = Iᶜ.map Fin.castSuccEmb from rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ _ (congrArg₂ _ (sgn_castSucc_insert j I) rfl)
    (congrArg g (insert_last_insert I j))

/-- The point `(z, √(1 - |z|²))` of the sphere. -/
noncomputable def upPt (z : Fin n → ℂ) : Fin (n + 1) → ℂ := Fin.snoc z (√(1 - nsq z) : ℂ)

theorem nsq_snoc (z : Fin n → ℂ) (w : ℂ) :
    nsq (Fin.snoc z w : Fin (n + 1) → ℂ) = nsq z + ‖w‖ ^ 2 := by
  simp [nsq, Fin.sum_univ_castSucc]

theorem bdot_snoc (z ζ : Fin n → ℂ) (w v : ℂ) :
    bdot (Fin.snoc z w : Fin (n + 1) → ℂ) (Fin.snoc ζ v) = bdot z ζ + conj w * v := by
  simp [bdot, Fin.sum_univ_castSucc]

theorem nsq_upPt {z : Fin n → ℂ} (hz : nsq z ≤ 1) : nsq (upPt z) = 1 := by
  rw [upPt, nsq_snoc, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  ring

/-- The coefficients of the contracted form at `(z, √(1 - |z|²))`. -/
noncomputable def upT (z : Fin n → ℂ) (J : Finset (Fin n)) : Finset (Fin (n + 1)) → ℂ :=
  contract (fun j ↦ conj (upPt z j)) (basisForm (insert (Fin.last n) (lowSet J)))

theorem lowPart_basis (J : Finset (Fin n)) :
    lowPart (basisForm (insert (Fin.last n) (lowSet J))) = 0 := by
  ext I
  have h : lowSet I ≠ insert (Fin.last n) (lowSet J) := fun h ↦
    last_notMem_lowSet I (h ▸ Finset.mem_insert_self _ _)
  simp [lowPart, basisForm, h]

theorem topPart_basis (J : Finset (Fin n)) :
    topPart (basisForm (insert (Fin.last n) (lowSet J))) = basisForm J := by
  ext I
  by_cases h : I = J
  · subst h; simp [topPart, basisForm]
  · have h' : insert (Fin.last n) (lowSet I) ≠ insert (Fin.last n) (lowSet J) := fun h' ↦ h (by
      ext j
      have := congrArg (Fin.castSucc j ∈ ·) h'
      simpa [Fin.castSucc_ne_last] using this)
    simp [topPart, basisForm, h, h']

theorem init_upPt (z : Fin n → ℂ) : Fin.init (upPt z) = z := by simp [upPt]

theorem init_conj_upPt (z : Fin n → ℂ) :
    Fin.init (fun j ↦ conj (upPt z j)) = fun j ↦ conj (z j) := by
  ext j; simp [Fin.init, upPt]

theorem pow_card_basisForm (J I : Finset (Fin n)) :
    (-1 : ℂ) ^ #I * basisForm J I = (-1) ^ #J * basisForm J I := by
  by_cases h : I = J <;> simp [basisForm, h]

/-- `Z ∧ (Z̄ ⌟ e_{J'})`, the part without `dξ̄`. -/
theorem lowPart_wedge_upT (z : Fin n → ℂ) (J : Finset (Fin n)) :
    lowPart (wedge (upPt z) (upT z J)) =
      ((-1) ^ #J * (√(1 - nsq z) : ℂ)) • wedge z (basisForm J) := by
  have h : lowPart (upT z J) = ((-1) ^ #J * (√(1 - nsq z) : ℂ)) • basisForm J := by
    ext I
    have h0 : contract (fun j ↦ conj (z j)) (0 : Finset (Fin n) → ℂ) I = 0 := by simp [contract]
    rw [upT, lowPart_contract, topPart_basis, lowPart_basis, init_conj_upPt, h0, add_zero,
      Pi.smul_apply, smul_eq_mul, mul_right_comm, pow_card_basisForm]
    simp [upPt]
    ring
  rw [lowPart_wedge, init_upPt, h, wedge_smul_right]

/-- `Z ∧ (Z̄ ⌟ e_{J'})`, the part with `dξ̄`. -/
theorem topPart_wedge_upT {z : Fin n → ℂ} (hz : nsq z ≤ 1) (J : Finset (Fin n)) :
    (fun I ↦ (-1) ^ #I * topPart (wedge (upPt z) (upT z J)) I) =
      (-1 : ℂ) ^ #J • (((1 - nsq z : ℝ) : ℂ) • basisForm J +
        wedge z (contract (fun j ↦ conj (z j)) (basisForm J))) := by
  ext I
  have h1 : lowPart (upT z J) I = (-1) ^ #J * (√(1 - nsq z) : ℂ) * basisForm J I := by
    have h0 : contract (fun j ↦ conj (z j)) (0 : Finset (Fin n) → ℂ) I = 0 := by simp [contract]
    rw [upT, lowPart_contract, topPart_basis, lowPart_basis, init_conj_upPt, h0, add_zero,
      mul_right_comm, pow_card_basisForm]
    simp [upPt]
    ring
  have h2 : (√(1 - nsq z) : ℂ) * √(1 - nsq z) = ((1 - nsq z : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (show 0 ≤ 1 - nsq z by linarith)
  have h3 : (-1 : ℂ) ^ #I * (-1) ^ #I = 1 := by rw [← mul_pow]; simp
  have h4 : (-1 : ℂ) ^ #I * wedge z (contract (fun j ↦ conj (z j)) (basisForm J)) I =
      (-1) ^ #J * wedge z (contract (fun j ↦ conj (z j)) (basisForm J)) I := by
    by_cases h : #I = #J
    · rw [h]
    · rw [wedge_contract_eq_zero_of_card (q := #J) (fun K hK ↦ ?_) h, mul_zero, mul_zero]
      have : K ≠ J := fun h' ↦ hK (by rw [h'])
      simp [basisForm, this]
  have h5 : upPt z (Fin.last n) = (√(1 - nsq z) : ℂ) := by simp [upPt]
  rw [topPart_wedge, init_upPt, h1, h5, upT, topPart_contract, topPart_basis, init_conj_upPt,
    mul_add, h4]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination ((-1) ^ #J * basisForm J I * (√(1 - nsq z) : ℂ) * √(1 - nsq z)) * h3 +
    ((-1) ^ #J * basisForm J I) * h2

/-! ### The parameter `a` -/

variable {z ζ : Fin n → ℂ}

theorem nsq_add (z d : Fin n → ℂ) : nsq (z + d) = nsq z + 2 * (bdot d z).re + nsq d := by
  have h : ∀ j, ‖z j + d j‖ ^ 2 = ‖z j‖ ^ 2 + 2 * (conj (d j) * z j).re + ‖d j‖ ^ 2 := fun j ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, mul_comm (conj (d j))]
    ring
  simp only [nsq, Pi.add_apply, h, sum_add_distrib, ← mul_sum, bdot, Complex.re_sum]

/-- `|1 - ζ̄·z|² - (1 - |ζ|²)(1 - |z|²) = (1 - |z|²)|ζ - z|² + |(ζ - z)‾·z|²`. -/
theorem norm_sq_sub (ζ z : Fin n → ℂ) :
    ‖1 - bdot ζ z‖ ^ 2 - (1 - nsq ζ) * (1 - nsq z) =
      (1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, ζ = z + d := ⟨ζ - z, by simp⟩
  have h1 : 1 - bdot (z + d) z = ((1 - nsq z : ℝ) : ℂ) - bdot d z := by
    have : bdot (z + d) z = bdot z z + bdot d z := by
      simp only [bdot, Pi.add_apply, map_add, add_mul, sum_add_distrib]
    rw [this, bdot_self]
    push_cast
    ring
  rw [h1, nsq_add, add_sub_cancel_left, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
  ring

/-- The parameter `a = √(1 - |ζ|²) √(1 - |z|²)/(1 - ζ̄·z)`. -/
noncomputable def aPar (z ζ : Fin n → ℂ) : ℂ :=
  (√(1 - nsq ζ) : ℂ) * √(1 - nsq z) / (1 - bdot ζ z)

theorem norm_aPar_sq (hz : nsq z ≤ 1) (hζ : nsq ζ ≤ 1) :
    ‖aPar z ζ‖ ^ 2 = absASq ζ z := by
  rw [aPar, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, div_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith), absASq, rhoBall_eq, rhoBall_eq]
  ring

theorem one_sub_absASq (h : 1 - bdot ζ z ≠ 0) : 1 - absASq ζ z =
    ((1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2) / ‖1 - bdot ζ z‖ ^ 2 := by
  have _ : ‖1 - bdot ζ z‖ ^ 2 ≠ 0 := by positivity
  rw [← norm_sq_sub, absASq, rhoBall_eq, rhoBall_eq]
  field_simp
  ring

theorem nsq_pos (h : z ≠ 0) : 0 < nsq z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ ↦ by positivity) ⟨j, Finset.mem_univ j, by
    have : z j ≠ 0 := hj
    positivity⟩

theorem absASq_lt_one (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (h : ζ ≠ z) : absASq ζ z < 1 := by
  have h0 : 1 - bdot ζ z ≠ 0 := fun h' ↦ by
    have := re_pos hζ hz
    simp [h'] at this
  have h1 := nsq_pos (sub_ne_zero.2 h)
  have h2 : 0 < 1 - absASq ζ z := by
    rw [one_sub_absASq h0]
    have : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h0
    have _ : 0 < (1 - nsq z) * nsq (ζ - z) := mul_pos (by linarith) h1
    positivity
  linarith

theorem norm_aPar_lt_one (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (h : ζ ≠ z) : ‖aPar z ζ‖ < 1 := by
  have h1 := absASq_lt_one hz hζ h
  rw [← norm_aPar_sq hz.le hζ] at h1
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1

/-- Powers of products of numbers in the right half plane. -/
theorem mul_cpow_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (s : ℂ) :
    (x * y) ^ s = x ^ s * y ^ s := by
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  exact Complex.mul_cpow ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩ s

/-- The scalar kernel on the fibre. -/
theorem scalarG_upPt (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (m : ℝ) (p : ℕ) {τ : ℂ}
    (hτ : ‖τ‖ ≤ 1) :
    scalarG m p (upPt z) (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) = scalarG m p z ζ *
      conj ((1 - aPar z ζ * conj τ) ^ (-m : ℂ) * (1 - conj (aPar z ζ) * τ) ^ (-(p : ℂ))) := by
  have hA := re_pos hζ.le hz
  have hA' : 0 < (1 - bdot z ζ).re := by rw [← conj_bdot]; simpa using hA
  have hA0' : 1 - bdot z ζ ≠ 0 := fun h' ↦ by simp [h'] at hA'
  have ha := norm_aPar_lt_one hz hζ.le h
  have hn : ‖conj (aPar z ζ) * τ‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hτ).trans_lt ha
  have hB := re_pos_of_norm_lt hn
  have e1 : 1 - bdot (upPt z) (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) =
      (1 - bdot z ζ) * (1 - conj (aPar z ζ) * τ) := by
    rw [upPt, bdot_snoc, aPar]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, map_sub, map_one, conj_bdot]
    field_simp
    ring
  have e2 : 1 - bdot (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) (upPt z) =
      (1 - bdot ζ z) * (1 - aPar z ζ * conj τ) := by
    have := congrArg conj e1
    simpa only [map_sub, map_mul, map_one, conj_bdot, Complex.conj_conj] using this
  have e3 : conj ((1 - aPar z ζ * conj τ) ^ (-m : ℂ)) =
      (1 - conj (aPar z ζ) * τ) ^ (-m : ℂ) := by
    have h1 : (1 - conj (aPar z ζ) * τ).arg ≠ π := fun h' ↦ by
      have := Complex.arg_eq_pi_iff.1 h'
      linarith [this.1]
    have h2 := Complex.cpow_conj (1 - conj (aPar z ζ) * τ) (-m : ℂ) h1
    simpa only [map_sub, map_one, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_conj]
      using h2.symm
  rw [scalarG, e1, e2, mul_cpow_of_re_pos hA' hB, map_mul, e3, Complex.cpow_neg _ (p : ℂ),
    Complex.cpow_natCast, map_inv₀, map_pow, scalarG]
  simp only [map_sub, map_mul, map_one, Complex.conj_conj, mul_pow, mul_inv]
  ring

/-! ### `M` of the boundary kernel -/

/-- The integrand on the fibre, `(1 - a τ̄)^{-m} (1 - ā τ)^{-(q+1)}`. -/
noncomputable def fibH (a : ℂ) (m : ℝ) (p : ℕ) (τ : ℂ) : ℂ :=
  (1 - a * conj τ) ^ (-m : ℂ) * (1 - conj a * τ) ^ (-(p : ℂ))

theorem ae_diskMeasure (α : ℝ) : ∀ᵐ τ ∂diskMeasure α, τ ∈ Metric.ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

theorem continuousOn_fibH {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ContinuousOn (fibH a m p) (Metric.closedBall 0 1) := by
  have h : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ‖conj a * τ‖ < 1 := fun τ hτ ↦ by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hτ)).trans_lt ha
  refine ContinuousOn.mul (ContinuousOn.cpow_const (by fun_prop) fun τ hτ ↦ Or.inl ?_)
    (ContinuousOn.cpow_const (by fun_prop) fun τ hτ ↦ Or.inl (re_pos_of_norm_lt (h τ hτ)))
  refine re_pos_of_norm_lt ((le_of_eq ?_).trans_lt (h τ hτ))
  simp

/-- Functions that are continuous on the closed disc are integrable. -/
theorem integrable_diskMeasure (hα : 1 < α) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 1)) : Integrable F (diskMeasure α) := by
  have := isProbabilityMeasure_diskMeasure hα
  obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  refine Integrable.of_bound (C := M) ?_ ?_
  · exact ((hF.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)
  · filter_upwards [ae_diskMeasure α] with τ hτ
    exact hM τ (Metric.ball_subset_closedBall hτ)

theorem integral_fibH (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ∫ τ, fibH a m p τ ∂diskMeasure α =
      ordinaryHypergeometric (m : ℂ) (p : ℂ) (α : ℂ) ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_fibre (γ := α - 2) (by linarith) ha (m : ℂ) (p : ℂ)
  rw [show ((α - 2 : ℝ) : ℂ) + 2 = α by push_cast; ring, show α - 2 + 1 = α - 1 by ring] at h
  rw [integral_diskMeasure hα, ← h]
  exact setIntegral_congr_fun measurableSet_ball fun τ _ ↦ Complex.real_smul

theorem integral_mul_fibH (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) (m : ℝ) (p : ℕ) :
    ∫ τ, τ * fibH a m p τ ∂diskMeasure α =
      a * m / α * ordinaryHypergeometric (m + 1 : ℂ) (p : ℂ) (α + 1 : ℂ)
        ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_fibre_mul (γ := α - 2) (by linarith) ha (m : ℂ) (p : ℂ)
  rw [show ((α - 2 : ℝ) : ℂ) + 2 = α by push_cast; ring, show α - 2 + 1 = α - 1 by ring,
    show ((α - 2 : ℝ) : ℂ) + 3 = α + 1 by push_cast; ring] at h
  rw [integral_diskMeasure hα, ← h]
  exact setIntegral_congr_fun measurableSet_ball fun τ _ ↦ Complex.real_smul

/-- The contracted boundary kernel of `ℂⁿ⁺¹`, for the weight `α - 1`. -/
noncomputable def kUp (α : ℝ) (z : Fin n → ℂ) (J : Finset (Fin n)) : Form (n + 1) :=
  kappa (α - 1) #J (upPt z) (upT z J)

theorem expM_up (n : ℕ) (α : ℝ) (q : ℕ) : expM (n + 1) (α - 1) q = expM n α q := by
  unfold expM; push_cast; ring

theorem cst_up (n : ℕ) (α : ℝ) (q : ℕ) : cst (n + 1) (α - 1) q = cst n α q := by
  unfold cst
  rw [show α - 1 + ((n + 1 : ℕ) : ℝ) - q - 1 = α + n - q - 1 by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + (α - 1) = n + α by push_cast; ring]

/-- The part of the kernel with `dξ̄`. -/
noncomputable def topV (z : Fin n → ℂ) (J : Finset (Fin n)) : Finset (Fin n) → ℂ :=
  ((1 - nsq z : ℝ) : ℂ) • basisForm J + wedge z (contract (fun j ↦ conj (z j)) (basisForm J))

theorem fibreForm_kUp (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (J I : Finset (Fin n))
    {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    fibreForm (rhoBall n) (kUp α z J) ζ τ I =
      cst n α #J * scalarG (expM n α #J) (#J + 1) z ζ * (-1) ^ #J *
        ((√(1 - nsq z) : ℂ) * wedge z (basisForm J) I *
            conj (fibH (aPar z ζ) (expM n α #J) (#J + 1) τ) -
          (√(1 - nsq ζ) : ℂ)⁻¹ * wedge ζ (topV z J) I *
            conj (τ * fibH (aPar z ζ) (expM n α #J) (#J + 1) τ)) := by
  have hr : -rhoBall n ζ = 1 - nsq ζ := by rw [rhoBall_eq]; ring
  set G := cst n α #J * scalarG (expM n α #J) (#J + 1) z ζ *
    conj (fibH (aPar z ζ) (expM n α #J) (#J + 1) τ) with hG
  have hk : ∀ K, kUp α z J K (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ)) =
      G * wedge (upPt z) (upT z J) K := fun K ↦ by
    rw [kUp, kappa, expM_up, cst_up, scalarG_upPt hz hζ h _ _ hτ, hG, fibH]
    ring
  have h0 := congrFun (lowPart_wedge_upT z J) I
  have h1 := topPart_wedge_upT hz.le J
  have h2 : (fun K ↦ (-1 : ℂ) ^ #K * kUp α z J (insert (Fin.last n) (K.map Fin.castSuccEmb))
      (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * τ))) = (G * (-1) ^ #J) • topV z J := by
    ext K
    have h3 := congrFun h1 K
    simp only [Pi.smul_apply, smul_eq_mul, topPart, lowSet] at h3
    simp only [hk, Pi.smul_apply, smul_eq_mul, topV]
    linear_combination G * h3
  have h4 : dbarRho (rhoBall n) ζ = ζ := dbarRho_rhoBall ζ
  rw [fibreForm, hr, h2, h4, wedge_smul_right, hk]
  simp only [lowPart, Pi.smul_apply, smul_eq_mul] at h0
  rw [show I.map Fin.castSuccEmb = lowSet I from rfl, h0, hG]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem integrable_fibreForm_kUp (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (J I : Finset (Fin n)) :
    Integrable (fun τ ↦ fibreForm (rhoBall n) (kUp α z J) ζ τ I) (diskMeasure α) := by
  have ha := norm_aPar_lt_one hz hζ.le h
  have hc := continuousOn_fibH ha (expM n α #J) (#J + 1)
  have hi := integrable_diskMeasure hα (F := fun τ ↦
      cst n α #J * scalarG (expM n α #J) (#J + 1) z ζ * (-1) ^ #J *
        ((√(1 - nsq z) : ℂ) * wedge z (basisForm J) I *
            conj (fibH (aPar z ζ) (expM n α #J) (#J + 1) τ) -
          (√(1 - nsq ζ) : ℂ)⁻¹ * wedge ζ (topV z J) I *
            conj (τ * fibH (aPar z ζ) (expM n α #J) (#J + 1) τ))) (by fun_prop)
  refine hi.congr ?_
  filter_upwards [ae_diskMeasure α] with τ hτ
  exact (fibreForm_kUp hz hζ h J I (mem_ball_zero_iff.1 hτ).le).symm

theorem conj_wedge (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (wedge a v I) = wedge (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I := by
  simp only [wedge, map_sum, map_mul, conj_sgn]

theorem conj_contract (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (contract a v I) = contract (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I := by
  simp only [contract, map_sum, map_mul, conj_sgn]

theorem conj_basisForm (J I : Finset (Fin n)) : conj (basisForm J I) = basisForm J I := by
  by_cases h : I = J <;> simp [basisForm, h]

/-- The constant `q! Γ(α) Γ(n - q)/Γ(n + α)` of (5.3). -/
noncomputable def cInt (n : ℕ) (α : ℝ) (q : ℕ) : ℝ :=
  q ! * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α)

/-- The conjugate of the kernel (5.3). -/
theorem conj_kernelInt (α : ℝ) (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    conj (kernelInt α J ζ z I) =
      cInt n α #J * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α #J) (#J + 1) z ζ *
        ((jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ) * wedge z (basisForm J) I -
          (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) * (1 - bdot z ζ)⁻¹ *
            wedge ζ (topV z J) I) := by
  have hA := re_pos hζ hz
  have hA' : 0 < (1 - bdot z ζ).re := by rw [← conj_bdot]; simpa using hA
  have hA0' : 1 - bdot z ζ ≠ 0 := fun h' ↦ by simp [h'] at hA'
  have e1 : conj ((1 - bdot ζ z) ^ ((n + α - #J : ℝ) : ℂ)) =
      (1 - bdot z ζ) ^ ((expM n α #J : ℝ) : ℂ) * (1 - bdot z ζ) := by
    have h1 : (1 - bdot ζ z).arg ≠ π := fun h' ↦ by
      have := Complex.arg_eq_pi_iff.1 h'
      linarith [this.1]
    have h2 := Complex.conj_cpow (1 - bdot ζ z) ((n + α - #J : ℝ) : ℂ) h1
    rw [Complex.conj_ofReal, map_sub, map_one, conj_bdot] at h2
    have h3 : ((n + α - #J : ℝ) : ℂ) = ((expM n α #J : ℝ) : ℂ) + 1 := by
      rw [expM]; push_cast; ring
    rw [← h2, h3, Complex.cpow_add _ _ hA0', Complex.cpow_one]
  have e2 : conj (wedge (fun j ↦ conj (z j)) (basisForm J) I) = wedge z (basisForm J) I := by
    simp only [conj_wedge, Complex.conj_conj, conj_basisForm]
  have e3 : conj (wedge (fun j ↦ conj (ζ j)) (basisForm J) I) = wedge ζ (basisForm J) I := by
    simp only [conj_wedge, Complex.conj_conj, conj_basisForm]
  have e4 : conj (wedge (fun j ↦ conj (z j)) (wedge (fun j ↦ conj (ζ j))
      (contract z (basisForm J))) I) =
      -wedge ζ (wedge z (contract (fun j ↦ conj (z j)) (basisForm J))) I := by
    simp only [conj_wedge, conj_contract, Complex.conj_conj, conj_basisForm]
    rw [wedge_wedge_comm]
    rfl
  simp only [kernelInt, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_add, e2, e3, e4,
    map_div₀, Complex.conj_ofReal, e1, map_pow, map_sub, map_one, conj_bdot, topV,
    wedge_add_right, wedge_smul_right, rhoBall_eq, scalarG, Complex.cpow_neg, cInt]
  push_cast
  field_simp
  ring

/-- The first constant. -/
theorem const_eq₁ {M q : ℕ} (hn : n = M + q + 1) (hα : 0 < α) :
    cst n α q * (M ! / (ascPochhammer ℝ M).eval α) = cInt n α q := by
  have h1 := Gamma_add_nat hα M
  have h2 := (ascPochhammer_pos' hα M).ne'
  have h3 : Real.Gamma ((n : ℝ) - q) = M ! := by
    rw [← Real.Gamma_nat_eq_factorial, hn]; congr 1; push_cast; ring
  have h4 : α + n - q - 1 = α + M := by rw [hn]; push_cast; ring
  rw [cst, cInt, h3, h4, h1]
  field_simp

/-- The second constant. -/
theorem const_eq₂ {M q : ℕ} (hn : n = M + q + 1) (hα : 0 < α) :
    cst n α q * (expM n α q / α) * (M ! / (ascPochhammer ℝ M).eval (α + 1)) = cInt n α q := by
  have h1 := Gamma_add_nat (show 0 < α + 1 by linarith) M
  have h2 := (ascPochhammer_pos' (show 0 < α + 1 by linarith) M).ne'
  have h3 : Real.Gamma ((n : ℝ) - q) = M ! := by
    rw [← Real.Gamma_nat_eq_factorial, hn]; congr 1; push_cast; ring
  have h4 : α + n - q - 1 = α + M := by rw [hn]; push_cast; ring
  have h5 : (α + M) * Real.Gamma (α + M) = Real.Gamma (α + 1 + M) := by
    rw [← Real.Gamma_add_one (by positivity)]; congr 1; ring
  rw [h1, Real.Gamma_add_one hα.ne'] at h5
  rw [cst, cInt, h3, expM, h4]
  calc _ = q ! * ((α + M) * Real.Gamma (α + M)) * M ! /
        (α * (ascPochhammer ℝ M).eval (α + 1) * Real.Gamma (n + α)) := by ring
    _ = _ := by rw [h5]; field_simp

/-- **`M` of the contracted boundary kernel is the conjugate of the kernel (5.3)**. -/
theorem opM_kUp (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    {J : Finset (Fin n)} (hJ : #J < n) (I : Finset (Fin n)) :
    opM (rhoBall n) α (kUp α z J) I ζ =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * conj (kernelInt α J ζ z I) := by
  have ha := norm_aPar_lt_one hz hζ.le h
  have hc := continuousOn_fibH ha (expM n α #J) (#J + 1)
  have hi1 : Integrable (fun τ ↦ conj (fibH (aPar z ζ) (expM n α #J) (#J + 1) τ))
      (diskMeasure α) := integrable_diskMeasure hα (by fun_prop)
  have hi2 : Integrable (fun τ ↦ conj (τ * fibH (aPar z ζ) (expM n α #J) (#J + 1) τ))
      (diskMeasure α) := integrable_diskMeasure hα (by fun_prop)
  rw [opM_eq_integral hα, integral_congr_ae ((ae_diskMeasure α).mono fun τ hτ ↦
    fibreForm_kUp hz hζ h J I (mem_ball_zero_iff.1 hτ).le), integral_const_mul,
    integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    integral_conj, integral_conj, integral_fibH hα ha, integral_mul_fibH hα ha,
    norm_aPar_sq hz.le hζ.le]
  have hα0 : 0 < α := by linarith
  have hn : n = (n - #J - 1) + #J + 1 := by omega
  have ht0 : 0 ≤ absASq ζ z := by rw [← norm_aPar_sq hz.le hζ.le]; positivity
  have ht1 := absASq_lt_one hz hζ.le h
  have hm : expM n α #J = α + ((n - #J - 1 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) = ((n - #J - 1 : ℕ) : ℝ) + #J + 1 := by exact_mod_cast hn
    rw [expM]
    linarith
  have F1 := hyp_eq_jacobiAt hn (a := α - 1) (by linarith) (m := expM n α #J)
    (by rw [hm]; ring) ht0 ht1
  have F2 := hyp_eq_jacobiAt hn (a := α) (by linarith) (m := expM n α #J + 1)
    (by rw [hm]; ring) ht0 ht1
  rw [sub_add_cancel] at F1
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_one] at F2
  have hr0 : (√(1 - nsq ζ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  rw [F1, F2, conj_kernelInt α hz hζ.le, ← const_eq₁ hn hα0]
  have hK : ((cst n α #J * ((n - #J - 1)! / (ascPochhammer ℝ (n - #J - 1)).eval α) : ℝ) : ℂ) =
      ((cst n α #J * (expM n α #J / α) *
        ((n - #J - 1)! / (ascPochhammer ℝ (n - #J - 1)).eval (α + 1)) : ℝ) : ℂ) := by
    rw [const_eq₁ hn hα0, const_eq₂ hn hα0]
  have hR := inv_mul_cancel₀ hr0
  simp only [aPar, map_mul, map_div₀, Complex.conj_ofReal, map_sub, map_one, conj_bdot]
  generalize wedge ζ (topV z J) I = V2
  generalize wedge z (basisForm J) I = V1
  generalize scalarG (expM n α #J) (#J + 1) z ζ = S
  generalize jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) = P1
  generalize jacobiAt (n - #J - 1) α (-n) (absASq ζ z) = P2
  generalize ((1 - absASq ζ z) ^ n)⁻¹ = D
  generalize ((n - #J - 1)! : ℝ) / (ascPochhammer ℝ (n - #J - 1)).eval α = E1 at hK ⊢
  generalize ((n - #J - 1)! : ℝ) / (ascPochhammer ℝ (n - #J - 1)).eval (α + 1) = E2 at hK ⊢
  push_cast at hK ⊢
  linear_combination ((-1) ^ #J * (√(1 - nsq z) : ℂ) * S * D * P2 * (1 - bdot z ζ)⁻¹ * V2) * hK -
    ((-1) ^ #J * (√(1 - nsq z) : ℂ) * S * D * P2 * (1 - bdot z ζ)⁻¹ * V2 *
      (cst n α #J * (expM n α #J / α) * E2)) * hR

end CH.Kernel
