/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Solvability
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection

/-!
# The twist of the Morrey–Kohn estimate

The two functions `τ`, `A` of the twisted estimate (module M15, part A, section 1; see
`blueprint/M15_Twisted.md`). `IsTwist` is the list of the properties that the estimate uses.
`isTwist_shell` shows that `τ = -r + ε(2 - exp(r/ε))` and `A = 8ε exp(-r/ε)` have them when
`∂∂̄r ≥ c`; for this choice `τ + A ≤ 25 ε` on the shell `{-ε < r < 0}`.

Twisted estimates of this type are due to T. Ohsawa and K. Takegoshi (*On the extension of L²
holomorphic functions*, Math. Z. 195 (1987), 197–204).
-/

@[expose] public noncomputable section

open Complex Finset MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Topology

namespace CH.Twisted

variable {n : ℕ} {U : Set (Fin n → ℂ)} {r : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}

/-- The properties of the two functions `τ`, `A` of the twisted Morrey–Kohn estimate, with the
constants `c` (curvature), `e` (loss), `M` (bound of `(τ + A) / τ`) and `B` (bound of `τ`). -/
structure IsTwist (U : Set (Fin n → ℂ)) (τ A : (Fin n → ℂ) → ℝ) (c e M B : ℝ) : Prop where
  c_pos : 0 < c
  e_pos : 0 < e
  e_le : e ≤ 1 / 3
  M_nonneg : 0 ≤ M
  B_nonneg : 0 ≤ B
  contDiffOn : ContDiffOn ℝ 2 τ U
  continuousOn : ContinuousOn A U
  pos : ∀ z ∈ U, 0 < τ z
  pos_right : ∀ z ∈ U, 0 < A z
  le : ∀ z ∈ U, τ z ≤ B
  add_le : ∀ z ∈ U, τ z + A z ≤ M * τ z
  curvature : ∀ z ∈ U, ∀ w : Fin n → ℂ,
    c * ∑ j, ‖w j‖ ^ 2 + ((1 + e) / A z + e / τ z) *
        ‖∑ j, wderivC (fun y ↦ (τ y : ℂ)) j z * w j‖ ^ 2 ≤ -(leviForm τ z w w).re

/-! ### The functions of one real variable -/

/-- `τ` as a function of `x = r`. -/
def twTau (ε x : ℝ) : ℝ := -x + ε * (2 - Real.exp (x / ε))

/-- `A` as a function of `x = r`. -/
def twA (ε x : ℝ) : ℝ := 8 * ε * Real.exp (-x / ε)

/-- The constant `e` of the twist, for `-T ≤ x ≤ 0`. -/
def twE (ε T : ℝ) : ℝ := Real.exp (-T / ε) / 9

/-- The constant `M` of the twist, for `-T ≤ x ≤ 0`. -/
def twM (ε T : ℝ) : ℝ := 1 + 8 * Real.exp (T / ε)

variable {ε x T : ℝ}

theorem le_twTau (hε : 0 < ε) (hx : x ≤ 0) : ε ≤ twTau ε x := by
  have h : Real.exp (x / ε) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hx hε.le)
  unfold twTau
  nlinarith [mul_le_mul_of_nonneg_left h hε.le]

theorem twTau_le (hε : 0 < ε) : twTau ε x ≤ -x + 2 * ε := by
  have h := mul_nonneg hε.le (Real.exp_nonneg (x / ε))
  unfold twTau
  nlinarith

theorem twA_pos (hε : 0 < ε) : 0 < twA ε x := by
  unfold twA
  positivity

theorem twE_pos : 0 < twE ε T := by
  unfold twE
  positivity

theorem twE_le (hε : 0 < ε) (hT : 0 ≤ T) : twE ε T ≤ 1 / 9 := by
  have h : Real.exp (-T / ε) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  unfold twE
  linarith

/-- The bound of `τ + A` by a multiple of `τ`. -/
theorem twTau_add_twA_le_mul (hε : 0 < ε) (hx : x ≤ 0) (hxT : -x ≤ T) :
    twTau ε x + twA ε x ≤ twM ε T * twTau ε x := by
  have h1 : Real.exp (-x / ε) ≤ Real.exp (T / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hxT hε.le)
  have h2 := le_twTau hε hx
  have h3 : twA ε x ≤ 8 * Real.exp (T / ε) * twTau ε x := by
    calc twA ε x = 8 * ε * Real.exp (-x / ε) := rfl
      _ ≤ 8 * ε * Real.exp (T / ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * Real.exp (T / ε) * ε := by ring
      _ ≤ 8 * Real.exp (T / ε) * twTau ε x := mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold twM
  linarith

/-- The bound of `τ + A` on the shell. -/
theorem twTau_add_twA_le_shell (hε : 0 < ε) (hx : -ε ≤ x) : twTau ε x + twA ε x ≤ 25 * ε := by
  have h1 : Real.exp (-x / ε) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 ((div_le_one hε).2 (by linarith))
  have h2 : Real.exp 1 ≤ 2.75 := by linarith [Real.exp_one_lt_d9]
  have h3 : twTau ε x ≤ 3 * ε := by linarith [twTau_le (x := x) hε]
  have h4 : twA ε x ≤ 22 * ε := by
    calc twA ε x = 8 * ε * Real.exp (-x / ε) := rfl
      _ ≤ 8 * ε * 2.75 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 22 * ε := by ring
  linarith

/-- The scalar inequality behind `IsTwist.curvature`: `κ'² ((1 + e)/A + e/τ) ≤ -κ''` for
`κ = twTau ε`. -/
theorem twist_scalar (hε : 0 < ε) (hx : x ≤ 0) (hxT : -x ≤ T) :
    (1 + Real.exp (x / ε)) ^ 2 * ((1 + twE ε T) / twA ε x + twE ε T / twTau ε x) ≤
      Real.exp (x / ε) / ε := by
  set X := Real.exp (x / ε)
  set e := twE ε T
  have hX0 : 0 < X := Real.exp_pos _
  have hX1 : X ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hx hε.le)
  have he0 : 0 < e := twE_pos
  have heX : e ≤ X / 9 := by
    have : Real.exp (-T / ε) ≤ X :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hε.le)
    exact div_le_div_of_nonneg_right this (by norm_num)
  have hA : (1 + e) / twA ε x = (1 + e) * X / (8 * ε) := by
    have : Real.exp (-x / ε) = X⁻¹ := by rw [neg_div, Real.exp_neg]
    unfold twA
    rw [this]
    field_simp
  have htau : 0 < twTau ε x := hε.trans_le (le_twTau hε hx)
  have h1 : (1 + e) / twA ε x ≤ 5 / 36 * (X / ε) := by
    rw [hA, show 5 / 36 * (X / ε) = 10 / 9 * X / (8 * ε) by ring]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hX0.le) (by positivity)
    linarith
  have h2 : e / twTau ε x ≤ 1 / 9 * (X / ε) := by
    refine (div_le_div_of_nonneg_left he0.le hε (le_twTau hε hx)).trans ?_
    rw [show 1 / 9 * (X / ε) = X / 9 / ε by ring]
    exact div_le_div_of_nonneg_right heX hε.le
  have h3 : (1 + X) ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ (1 + e) / twA ε x + e / twTau ε x :=
    add_nonneg (div_nonneg (by linarith) (twA_pos hε).le) (div_nonneg he0.le htau.le)
  have h5 : (1 + e) / twA ε x + e / twTau ε x ≤ 1 / 4 * (X / ε) := by linarith
  calc (1 + X) ^ 2 * ((1 + e) / twA ε x + e / twTau ε x)
      ≤ 4 * (1 / 4 * (X / ε)) := mul_le_mul h3 h5 h4 (by norm_num)
    _ = X / ε := by ring

theorem contDiff_twTau (ε : ℝ) : ContDiff ℝ ∞ (twTau ε) := by
  unfold twTau
  fun_prop

/-- The derivatives of `twTau ε`. -/
theorem deriv_twTau (hε : ε ≠ 0) (x : ℝ) : deriv (twTau ε) x = -(1 + Real.exp (x / ε)) ∧
    iteratedDeriv 2 (twTau ε) x = -(Real.exp (x / ε) / ε) := by
  have h0 (y : ℝ) : HasDerivAt (fun x ↦ Real.exp (x / ε)) (Real.exp (y / ε) * (1 / ε)) y :=
    ((hasDerivAt_id y).div_const ε).exp
  have h1 (y : ℝ) : HasDerivAt (twTau ε) (-(1 + Real.exp (y / ε))) y := by
    have h := (hasDerivAt_id y).neg.add (((hasDerivAt_const y (2 : ℝ)).sub (h0 y)).const_mul ε)
    refine h.congr_deriv ?_
    field_simp
    ring
  have h2 : deriv (twTau ε) = fun y ↦ -(1 + Real.exp (y / ε)) := funext fun y ↦ (h1 y).deriv
  refine ⟨(h1 x).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
  exact (((h0 x).const_add 1).neg.congr_deriv (by ring)).deriv

/-! ### The Levi form of a composition -/

/-- `∑_j ∂_j f(z) w_j` is the complex linear part of the derivative of `f`. -/
theorem sum_wderivC_mul (f : (Fin n → ℂ) → ℂ) (z w : Fin n → ℂ) :
    ∑ j, wderivC f j z * w j = wirtingerDeriv f z w := by
  conv_rhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have : Pi.single j (w j) = w j • Pi.single (M := fun _ : Fin n ↦ ℂ) j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, wderivC_def, smul_eq_mul, mul_comm]

/-- The Levi form of `κ ∘ Ψ` on the diagonal: `κ' L(Ψ) + κ'' |∂Ψ|²`. -/
theorem re_leviForm_comp {κ : ℝ → ℝ} {Ψ : (Fin n → ℂ) → ℝ} (hκ : ContDiffAt ℝ 2 κ (Ψ z))
    (hΨ : ContDiffAt ℝ 2 Ψ z) (w : Fin n → ℂ) :
    (leviForm (fun y ↦ κ (Ψ y)) z w w).re = deriv κ (Ψ z) * (leviForm Ψ z w w).re +
      iteratedDeriv 2 κ (Ψ z) * ‖∑ j, wderivC (fun y ↦ (Ψ y : ℂ)) j z * w j‖ ^ 2 := by
  have h2 : ‖∑ j, wderivC (fun y ↦ (Ψ y : ℂ)) j z * w j‖ ^ 2 =
      (fderiv ℝ Ψ z w ^ 2 + fderiv ℝ Ψ z (Complex.I • w) ^ 2) / 4 := by
    have h1 : HasFDerivAt (fun y ↦ (Ψ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ Ψ z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hΨ.differentiableAt (by norm_num)).hasFDerivAt
    rw [sum_wderivC_mul, TauCeti.wirtingerDeriv_apply, h1.fderiv, Complex.sq_norm,
      Complex.normSq_apply]
    simp
    ring
  rw [h2, show (fun y ↦ κ (Ψ y)) = κ ∘ Ψ from rfl, TauCeti.re_leviForm_apply,
    TauCeti.re_leviForm_apply, TauCeti.fderiv_fderiv_scalar_comp_apply hκ hΨ,
    TauCeti.fderiv_fderiv_scalar_comp_apply hκ hΨ]
  simp only [smul_eq_mul]
  ring

/-- The lower bound of the curvature on forms gives the one on vectors. -/
theorem le_re_leviForm_of_le_levi (hr : ContDiffAt ℝ 2 r z) {c : ℝ}
    (hcr : ∀ v, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi r z v) (w : Fin n → ℂ) :
    c * ∑ j, ‖w j‖ ^ 2 ≤ (leviForm r z w w).re := by
  have h := hcr (oneForm w)
  rw [levi_oneForm, ← leviForm_self_eq_sum hr w] at h
  have h1 : ∑ J, (#J : ℝ) * ‖oneForm w J‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 := by
    rw [← sum_normSq_slice, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp [slice_oneForm_empty]
    · intro K _ hK
      simp [slice_oneForm_of_ne w hK]
    · simp
  rwa [h1] at h

/-! ### The twist of a defining function -/

/-- The curvature inequality for `τ = twTau ε r`, `A = twA ε r`. -/
theorem curvature_twTau (hr : ContDiffAt ℝ 2 r z) {c : ℝ} (hc : 0 ≤ c)
    (hcr : ∀ w : Fin n → ℂ, c * ∑ j, ‖w j‖ ^ 2 ≤ (leviForm r z w w).re) (hε : 0 < ε)
    (hr0 : r z ≤ 0) (hrT : -r z ≤ T) (w : Fin n → ℂ) :
    c * ∑ j, ‖w j‖ ^ 2 + ((1 + twE ε T) / twA ε (r z) + twE ε T / twTau ε (r z)) *
          ‖∑ j, wderivC (fun y ↦ (twTau ε (r y) : ℂ)) j z * w j‖ ^ 2 ≤
      -(leviForm (fun y ↦ twTau ε (r y)) z w w).re := by
  set X := Real.exp (r z / ε) with hX
  have hκ := deriv_twTau hε.ne' (r z)
  have hκ2 : ContDiffAt ℝ 2 (twTau ε) (r z) :=
    (contDiff_twTau ε).contDiffAt.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hL := re_leviForm_comp hκ2 hr w
  rw [hκ.1, hκ.2] at hL
  have hd (j : Fin n) : wderivC (fun y ↦ (twTau ε (r y) : ℂ)) j z =
      ((-(1 + X) : ℝ) : ℂ) * wderivC (fun y ↦ (r y : ℂ)) j z := by
    rw [Complex.wderivC_ofReal_comp_real (hκ2.differentiableAt (by norm_num))
      (hr.differentiableAt (by norm_num)), hκ.1]
  set S := ∑ j, wderivC (fun y ↦ (r y : ℂ)) j z * w j with hS
  have hsum : ∑ j, wderivC (fun y ↦ (twTau ε (r y) : ℂ)) j z * w j =
      ((-(1 + X) : ℝ) : ℂ) * S := by
    rw [hS, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hd, mul_assoc]
  have hX0 : 0 < X := Real.exp_pos _
  have hnorm : ‖∑ j, wderivC (fun y ↦ (twTau ε (r y) : ℂ)) j z * w j‖ ^ 2 =
      (1 + X) ^ 2 * ‖S‖ ^ 2 := by
    rw [hsum, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [hnorm, hL]
  have h1 := mul_le_mul_of_nonneg_right (twist_scalar hε hr0 hrT) (sq_nonneg ‖S‖)
  rw [← hX] at h1
  have h2 := hcr w
  have h3 : 0 ≤ c * ∑ j, ‖w j‖ ^ 2 := mul_nonneg hc (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h4 := mul_nonneg hX0.le (h3.trans h2)
  nlinarith

/-- The functions `twTau ε r`, `twA ε r` are a twist when `∂∂̄r ≥ c` and `0 < -r ≤ T`. -/
theorem isTwist_shell (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ r U) {c : ℝ} (hc : 0 < c)
    (hcr : ∀ z ∈ U, ∀ v, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi r z v)
    (hr0 : ∀ z ∈ U, r z < 0) (hrT : ∀ z ∈ U, -r z ≤ T) (hT : 0 ≤ T) (hε : 0 < ε) :
    IsTwist U (fun z ↦ twTau ε (r z)) (fun z ↦ twA ε (r z)) c (twE ε T) (twM ε T)
      (T + 2 * ε) := by
  have hr2 : ContDiffOn ℝ 2 r U := hr.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hκ : ContDiff ℝ 2 (twTau ε) :=
    (contDiff_twTau ε).of_le (by exact WithTop.coe_le_coe.2 le_top)
  exact
    { c_pos := hc
      e_pos := twE_pos
      e_le := (twE_le hε hT).trans (by norm_num)
      M_nonneg := by unfold twM; positivity
      B_nonneg := by positivity
      contDiffOn := hκ.comp_contDiffOn hr2
      continuousOn := continuousOn_const.mul ((hr.continuousOn.neg.div_const ε).rexp)
      pos := fun z hz ↦ hε.trans_le (le_twTau hε (hr0 z hz).le)
      pos_right := fun _ _ ↦ twA_pos hε
      le := fun z hz ↦ (twTau_le hε).trans (by linarith [hrT z hz])
      add_le := fun z hz ↦ twTau_add_twA_le_mul hε (hr0 z hz).le (hrT z hz)
      curvature := fun z hz w ↦ by
        have h := hr2.contDiffAt (hU.mem_nhds hz)
        exact curvature_twTau h hc.le (le_re_leviForm_of_le_levi h (hcr z hz)) hε (hr0 z hz).le
          (hrT z hz) w }

end CH.Twisted
