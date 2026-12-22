/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint
public import CanonicalHomotopy.UpDown.Block
public import CanonicalHomotopy.UpDown.ChangeOfVariables

/-!
# The defining function `ρ(z) + |w|²`

`ρ̃` is a defining function, `β̃` is block diagonal, `B̃ = B`, and the metric of `D̃` at `(z,w)` is
expressed by the metric of `D` at `z`; see `blueprint/M09_UpDown.md`, section 3.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ}

/-! ## Derivatives of functions of the first variables -/

/-- The projection `(z, w) ↦ z`, real linear. -/
def initL (n : ℕ) : (Fin (n + 1) → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.castSucc j)

@[simp] theorem initL_apply (x : Fin (n + 1) → ℂ) : initL n x = Fin.init x := rfl

@[simp] theorem init_single_castSucc (j : Fin n) (c : ℂ) :
    (Fin.init (Pi.single (Fin.castSucc j) c : Fin (n + 1) → ℂ) : Fin n → ℂ) = Pi.single j c := by
  ext k
  by_cases h : k = j
  · subst h; simp [Fin.init]
  · simp [Fin.init, h]

@[simp] theorem init_single_last (c : ℂ) :
    (Fin.init (Pi.single (Fin.last n) c : Fin (n + 1) → ℂ) : Fin n → ℂ) = 0 := by
  ext k
  simp [Fin.init, Fin.castSucc_ne_last]

/-- No differentiability is needed: `g` is differentiable at `z` if and only if `g ∘ init` is
differentiable at `(z, w)`. -/
theorem fderiv_comp_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℂ) → E) (x v : Fin (n + 1) → ℂ) :
    fderiv ℝ (fun y : Fin (n + 1) → ℂ ↦ g (Fin.init y)) x v =
      fderiv ℝ g (Fin.init x) (Fin.init v) := by
  by_cases h : DifferentiableAt ℝ g (Fin.init x)
  · have h1 := (h.hasFDerivAt (x := Fin.init x)).comp x (initL n).hasFDerivAt
    exact congrArg (fun L ↦ L v) h1.fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun y : Fin (n + 1) → ℂ ↦ g (Fin.init y)) x := by
      intro hd
      apply h
      have hs : DifferentiableAt ℝ
          (fun z : Fin n → ℂ ↦ (Fin.snoc z (x (Fin.last n)) : Fin (n + 1) → ℂ)) (Fin.init x) := by
        refine differentiableAt_pi.2 fun i ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simpa using differentiableAt_apply j _
      have h2 : DifferentiableAt ℝ (fun y : Fin (n + 1) → ℂ ↦ g (Fin.init y))
          (Fin.snoc (Fin.init x) (x (Fin.last n))) := by rwa [Fin.snoc_init_self]
      simpa [Function.comp_def] using h2.comp (Fin.init x) hs
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
    rfl

theorem dz_comp_init (g : (Fin n → ℂ) → ℂ) (j : Fin n) (x : Fin (n + 1) → ℂ) :
    dz (Fin.castSucc j) (fun y ↦ g (Fin.init y)) x = dz j g (Fin.init x) := by
  simp only [dz, fderiv_comp_init, init_single_castSucc]

theorem dz_last_comp_init (g : (Fin n → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) :
    dz (Fin.last n) (fun y ↦ g (Fin.init y)) x = 0 := by
  simp [dz, fderiv_comp_init]

theorem dzbar_comp_init (g : (Fin n → ℂ) → ℂ) (j : Fin n) (x : Fin (n + 1) → ℂ) :
    dzbar (Fin.castSucc j) (fun y ↦ g (Fin.init y)) x = dzbar j g (Fin.init x) := by
  simp only [dzbar, fderiv_comp_init, init_single_castSucc]

theorem dzbar_last_comp_init (g : (Fin n → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) :
    dzbar (Fin.last n) (fun y ↦ g (Fin.init y)) x = 0 := by
  simp [dzbar, fderiv_comp_init]

/-- `∂w/∂z_j = 0` and `∂w/∂w = 1`. -/
theorem dz_coord_last (j : Fin (n + 1)) (x : Fin (n + 1) → ℂ) :
    dz j (fun y ↦ y (Fin.last n)) x = if j = Fin.last n then 1 else 0 := by
  have h : fderiv ℝ (fun y : Fin (n + 1) → ℂ ↦ y (Fin.last n)) x =
      ContinuousLinearMap.proj (Fin.last n) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).fderiv
  simp only [dz, h, ContinuousLinearMap.proj_apply]
  split_ifs with hj
  · subst hj
    simp only [Pi.single_eq_same, Complex.I_mul_I]
    norm_num
  · simp [Pi.single_eq_of_ne (Ne.symm hj)]

/-! ## The function `ρ̃` -/

theorem contDiff_rhoUp (hρ : IsDefining ρ) : ContDiff ℝ ∞ (rhoUp ρ) := by
  refine (hρ.contDiff.comp (initL n).contDiff).add ?_
  exact (contDiff_norm_sq ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff

theorem fderiv_rhoUp (hρ : IsDefining ρ) (x v : Fin (n + 1) → ℂ) :
    fderiv ℝ (rhoUp ρ) x v = fderiv ℝ ρ (Fin.init x) (Fin.init v) +
      2 * ((x (Fin.last n)).re * (v (Fin.last n)).re +
        (x (Fin.last n)).im * (v (Fin.last n)).im) := by
  have h1 : HasFDerivAt (fun y : Fin (n + 1) → ℂ ↦ ρ (Fin.init y))
      ((fderiv ℝ ρ (Fin.init x)).comp (initL n)) x :=
    ((hρ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp x (initL n).hasFDerivAt
  have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ)
    (Fin.last n)).hasFDerivAt (x := x)).norm_sq
  have h3 : HasFDerivAt (rhoUp ρ) _ x := h1.add h2
  rw [h3.fderiv]
  simp [Complex.inner]
  ring

/-- `∂̄` of a real function in terms of its real differential. -/
theorem dzbar_ofReal {m : ℕ} {r : (Fin m → ℂ) → ℝ} (hr : Differentiable ℝ r) (j : Fin m)
    (x : Fin m → ℂ) : dzbar j (fun w ↦ (r w : ℂ)) x =
      ((fderiv ℝ r x (Pi.single j 1) : ℂ) + Complex.I * (fderiv ℝ r x (Pi.single j Complex.I) : ℂ))
        / 2 := by
  have h : HasFDerivAt (fun w ↦ (r w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ r x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hr x).hasFDerivAt
  simp [dzbar, h.fderiv]

theorem dbarRho_rhoUp_castSucc (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) (j : Fin n) :
    dbarRho (rhoUp ρ) x (Fin.castSucc j) = dbarRho ρ (Fin.init x) j := by
  rw [dbarRho, dbarRho, dzbar_ofReal ((contDiff_rhoUp hρ).differentiable (by simp)),
    dzbar_ofReal (hρ.contDiff.differentiable (by simp))]
  simp [fderiv_rhoUp hρ]

theorem dbarRho_rhoUp_last (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    dbarRho (rhoUp ρ) x (Fin.last n) = x (Fin.last n) := by
  rw [dbarRho, dzbar_ofReal ((contDiff_rhoUp hρ).differentiable (by simp))]
  simp only [fderiv_rhoUp hρ, init_single_last, map_zero, Pi.single_eq_same, zero_add,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  apply Complex.ext <;> simp

theorem init_dbarRho_rhoUp (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    (Fin.init (dbarRho (rhoUp ρ) x) : Fin n → ℂ) = dbarRho ρ (Fin.init x) :=
  funext fun j ↦ dbarRho_rhoUp_castSucc hρ x j

/-- `β̃` is the block diagonal matrix with blocks `β` and `1`. -/
theorem betaMatrix_rhoUp (hρ : IsDefining ρ) (x : Fin (n + 1) → ℂ) :
    betaMatrix (rhoUp ρ) x = blockUp (betaMatrix ρ (Fin.init x)) := by
  have h1 (k : Fin n) : (dzbar (Fin.castSucc k) fun w ↦ (rhoUp ρ w : ℂ)) =
      fun y ↦ (dzbar k fun w ↦ (ρ w : ℂ)) (Fin.init y) :=
    funext fun y ↦ dbarRho_rhoUp_castSucc hρ y k
  have h2 : (dzbar (Fin.last n) fun w ↦ (rhoUp ρ w : ℂ)) = fun y ↦ y (Fin.last n) :=
    funext fun y ↦ dbarRho_rhoUp_last hρ y
  ext j k
  rw [betaMatrix, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · rw [h2, dz_coord_last]
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp [Fin.castSucc_ne_last]
  · rw [h1]
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [dz_last_comp_init, blockUp_last_castSucc]
    · rw [dz_comp_init, blockUp_castSucc, betaMatrix, Matrix.of_apply]

/-- The first coordinates of a point of the closure of `D̃` are in the closure of `D`. -/
theorem init_mem_closure_dom {x : Fin (n + 1) → ℂ} (hx : x ∈ closure (dom (rhoUp ρ))) :
    Fin.init x ∈ closure (dom ρ) := by
  refine map_mem_closure (initL n).continuous hx fun y hy ↦ ?_
  have h : ρ (Fin.init y) + ‖y (Fin.last n)‖ ^ 2 < 0 := hy
  exact show ρ (Fin.init y) < 0 by nlinarith [sq_nonneg ‖y (Fin.last n)‖]

theorem init_dom_of_mem {x : Fin (n + 1) → ℂ} (hx : x ∈ dom (rhoUp ρ)) :
    Fin.init x ∈ dom ρ := by
  have h : ρ (Fin.init x) + ‖x (Fin.last n)‖ ^ 2 < 0 := hx
  exact show ρ (Fin.init x) < 0 by nlinarith [sq_nonneg ‖x (Fin.last n)‖]

/-- `ρ̃` is a strictly plurisubharmonic defining function. -/
theorem IsDefining.rhoUp (hρ : IsDefining ρ) : IsDefining (rhoUp ρ) := by
  refine ⟨contDiff_rhoUp hρ, ?_, ?_, fun x hx ↦ ?_, fun x hx h0 ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hρ.nonempty
    refine ⟨Fin.snoc z 0, ?_⟩
    simpa [CH.rhoUp] using hz
  · obtain ⟨C, hC⟩ := hρ.isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := hρ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hρ.contDiff.continuous.continuousOn
    refine isBounded_iff_forall_norm_le.2 ⟨max C (M + 1), fun x hx ↦ ?_⟩
    have hx' : ρ (Fin.init x) + ‖x (Fin.last n)‖ ^ 2 < 0 := hx
    have hz : ρ (Fin.init x) < 0 := by nlinarith [sq_nonneg ‖x (Fin.last n)‖]
    have hM' := hM _ (subset_closure hz)
    rw [Real.norm_eq_abs] at hM'
    have hM0 := neg_abs_le (ρ (Fin.init x))
    have hC0 : 0 ≤ max C (M + 1) := le_max_of_le_right (by linarith [abs_nonneg (ρ (Fin.init x))])
    refine (pi_norm_le_iff_of_nonneg hC0).2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact le_max_of_le_right (by nlinarith [norm_nonneg (x (Fin.last n))])
    · exact le_max_of_le_left ((norm_le_pi_norm (Fin.init x : Fin n → ℂ) j).trans (hC _ hz))
  · rw [betaMatrix_rhoUp hρ]
    exact blockUp_posDef _ (hρ.posDef _ (init_mem_closure_dom hx))
  · have hopen : IsOpen (dom (CH.rhoUp ρ)) :=
      isOpen_lt (contDiff_rhoUp hρ).continuous continuous_const
    have hx0 : ¬ CH.rhoUp ρ x < 0 := fun h ↦ hx.2 (hopen.interior_eq.symm ▸ h)
    have hcl : closure (dom (CH.rhoUp ρ)) ⊆ {y | CH.rhoUp ρ y ≤ 0} :=
      closure_minimal (fun y (hy : CH.rhoUp ρ y < 0) ↦ (hy.le : CH.rhoUp ρ y ≤ 0))
        (isClosed_le (contDiff_rhoUp hρ).continuous continuous_const)
    have hx1 : CH.rhoUp ρ x ≤ 0 := hcl hx.1
    have hw : x (Fin.last n) = 0 := by
      have h := fderiv_rhoUp hρ x (Pi.single (Fin.last n) (x (Fin.last n)))
      rw [h0] at h
      simp only [init_single_last, map_zero, Pi.single_eq_same, zero_add, _root_.zero_apply] at h
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (x (Fin.last n)).re,
        sq_nonneg (x (Fin.last n)).im]
    have hρ0 : ρ (Fin.init x) = 0 := by
      have : CH.rhoUp ρ x = ρ (Fin.init x) := by simp [CH.rhoUp, hw]
      linarith
    have hopen' : IsOpen {z | ρ z < 0} := isOpen_lt hρ.contDiff.continuous continuous_const
    refine hρ.fderiv_ne_zero (Fin.init x) ⟨init_mem_closure_dom hx.1, ?_⟩ ?_
    · rw [hopen'.interior_eq]
      exact fun h ↦ (lt_irrefl _ (hρ0 ▸ h : (0 : ℝ) < 0)).elim
    · ext v
      have h := fderiv_rhoUp hρ x (Fin.snoc v 0)
      rw [h0] at h
      simpa using h.symm

theorem betaMatrix_rhoUp_inv (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) :
    (betaMatrix (rhoUp ρ) x)⁻¹ = blockUp (betaMatrix ρ (Fin.init x))⁻¹ := by
  rw [betaMatrix_rhoUp hρ, blockUp_inv _ (hρ.posDef _ hx).det_pos.ne'.isUnit]

/-- `B̃ = B`. -/
theorem bigB_rhoUp (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) : bigB (rhoUp ρ) x = bigB ρ (Fin.init x) := by
  simp only [bigB, betaMatrix_rhoUp_inv hρ hx, Fin.sum_univ_castSucc, blockUp_castSucc,
    blockUp_castSucc_last, blockUp_last_castSucc, blockUp_last, dbarRho_rhoUp_castSucc hρ,
    dbarRho_rhoUp_last hρ, zero_mul, add_zero, Finset.sum_const_zero, zero_add, one_mul,
    Complex.add_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, CH.rhoUp]
  ring

/-! ## The metric of `D̃` -/

/-- `(-ρ̃) det Ω̃ = (-ρ) det Ω`. -/
theorem omegaMatrix_rhoUp_det (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : rhoUp ρ x < 0) : -(rhoUp ρ x : ℂ) * (omegaMatrix (rhoUp ρ) x).det =
      -(ρ (Fin.init x) : ℂ) * (omegaMatrix ρ (Fin.init x)).det := by
  have hz : ρ (Fin.init x) < 0 := by
    have h : ρ (Fin.init x) + ‖x (Fin.last n)‖ ^ 2 < 0 := hx
    nlinarith [sq_nonneg ‖x (Fin.last n)‖]
  rw [lemma21_volume hρ.rhoUp hx, lemma21_volume hρ hz, bigB_rhoUp hρ (subset_closure hz),
    betaMatrix_rhoUp hρ, blockUp_det]

/-- The signs `(-1)^#I` cancel in `formInner`. -/
theorem formInner_sign (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ)
    (c d : ℂ) : formInner G (fun I ↦ (-1) ^ #I * c * v I) (fun I ↦ (-1) ^ #I * d * w I) =
      c * conj d * formInner G v w := by
  simp only [formInner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases h : #J = #I
  · have h1 : ((-1 : ℂ) ^ #I) * (-1) ^ #I = 1 := by rw [← mul_pow]; simp
    simp only [map_mul, map_pow, map_neg, map_one, h]
    linear_combination gramMatrix G I J * c * conj d * v I * conj (w J) * h1
  · simp [gramMatrix_eq_zero G h]

/-- Wedging and the sign `(-1)^#I` anticommute. -/
theorem wedge_sign (a : Fin n → ℂ) (g : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    wedge a (fun J ↦ (-1) ^ #J * g J) I = -((-1) ^ #I * wedge a g I) := by
  simp only [wedge, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h : (-1 : ℂ) ^ #I = (-1) ^ #(I.erase j) * (-1) := by
    rw [← pow_succ, Finset.card_erase_add_one hj]
  rw [h]
  ring

/-- The covector `b` of `g = a + dw̄ ∧ b`. -/
def topForm (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ := (-1) ^ #I * topPart g I

/-- **(4.1)**, extended: for `F = v` without `dw̄` and `g = a + dw̄ ∧ b`,
`⟨F, g⟩~ = ⟨v, a - (w̄/(-ρ)) ∂̄ρ ∧ b⟩`. -/
theorem formInner_omega_rhoUp (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : rhoUp ρ x < 0) {F : Finset (Fin (n + 1)) → ℂ} (hF : topPart F = 0)
    (g : Finset (Fin (n + 1)) → ℂ) :
    formInner (omegaMatrix (rhoUp ρ) x)⁻¹ F g =
      formInner (omegaMatrix ρ (Fin.init x))⁻¹ (lowPart F)
        (lowPart g - (conj (x (Fin.last n)) / (-ρ (Fin.init x) : ℂ)) •
          wedge (dbarRho ρ (Fin.init x)) (topForm g)) := by
  set z := Fin.init x with hzdef
  set w := x (Fin.last n) with hw
  have hxz : rhoUp ρ x = ρ z + ‖w‖ ^ 2 := rfl
  have hz : ρ z < 0 := by nlinarith [sq_nonneg ‖w‖]
  set d := dbarRho ρ z with hd
  set G := (betaMatrix ρ z)⁻¹ with hG
  have hT1 : topPart (wedge (dbarRho (rhoUp ρ) x) F) =
      fun I ↦ (-1) ^ #I * w * lowPart F I := by
    ext I
    rw [topPart_wedge, dbarRho_rhoUp_last hρ, hF]
    simp [wedge, hw]
  have hT2 : topPart (wedge (dbarRho (rhoUp ρ) x) g) =
      fun I ↦ (-1) ^ #I * 1 * ((w • lowPart g - (1 : ℂ) • wedge d (topForm g)) I) := by
    ext I
    have h1 : topPart g = fun J ↦ (-1) ^ #J * topForm g J := by
      ext J
      rw [topForm, ← mul_assoc, ← mul_pow]
      simp
    rw [topPart_wedge, dbarRho_rhoUp_last hρ, init_dbarRho_rhoUp hρ, h1, wedge_sign]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw, hd, hzdef]
    ring
  have hsub : wedge d (lowPart g - (conj w / (-ρ z : ℂ)) • wedge d (topForm g)) =
      wedge d (lowPart g) := by
    rw [sub_eq_add_neg, wedge_add, wedge_neg, wedge_smul, wedge_self, smul_zero, neg_zero,
      add_zero]
  rw [lemma21_inner hρ.rhoUp hx, lemma21_inner hρ hz, bigB_rhoUp hρ (subset_closure hz), hsub,
    betaMatrix_rhoUp_inv hρ (subset_closure hz), formInner_blockUp, formInner_blockUp,
    lowPart_wedge, lowPart_wedge, init_dbarRho_rhoUp hρ, hT1, hT2, formInner_sign,
    formInner_sub_right, formInner_sub_right, formInner_smul_right, formInner_smul_right,
    formInner_smul_right, hF, formInner_zero_left, hxz]
  congr 1
  have h1 : w * conj w = (‖w‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
  simp only [map_div₀, Complex.conj_conj, map_neg, Complex.conj_ofReal, map_one, ← hG, ← hd]
  have hz0 : (ρ z : ℂ) ≠ 0 := by exact_mod_cast hz.ne
  field_simp
  push_cast
  linear_combination formInner G (lowPart F) (lowPart g) * h1

end CH
