/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.UpDown.Domain

/-!
# `~` is an isometry and `M` is its adjoint

Propositions 4.1 (i) and 5.4; see `blueprint/M09_UpDown.md`, sections 4 and 5.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g : Form n}

/-- The integrand of `opM` at `(z, τ)`: `a - (τ̄/√(-ρ)) ∂̄ρ ∧ b` at the point
`(z, √(-ρ(z)) τ)`, for `g = a + dw̄ ∧ b`. -/
def fibreForm (ρ : (Fin n → ℂ) → ℝ) (g : Form (n + 1)) (z : Fin n → ℂ) (τ : ℂ) :
    Finset (Fin n) → ℂ := fun J ↦
  g (J.map Fin.castSuccEmb) (Fin.snoc z (√(-ρ z) * τ)) -
    conj τ / √(-ρ z) * wedge (dbarRho ρ z) (fun I ↦ (-1) ^ #I *
      g (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z (√(-ρ z) * τ))) J

theorem fibreForm_lift (z : Fin n → ℂ) (τ : ℂ) : fibreForm ρ (lift g) z τ = (g · z) := by
  have h0 : (fun I ↦ (-1) ^ #I * lift g (insert (Fin.last n) (I.map Fin.castSuccEmb))
      (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) = (0 : Finset (Fin n) → ℂ) := by
    ext I
    simp [lift]
  ext J
  rw [fibreForm, h0, wedge_zero]
  simp [lift]

/-- `M g` is the mean of `fibreForm` for the probability measure `diskMeasure`. -/
theorem opM_eq_integral (hα : 1 < α) (g : Form (n + 1)) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    opM ρ α g J z = ∫ τ, fibreForm ρ g z τ J ∂diskMeasure α := by
  rw [integral_diskMeasure hα, opM, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [Complex.real_smul, fibreForm]
  push_cast
  ring

/-- **(4.1)** and its extension in the coordinates `(z, τ)`. -/
theorem formInner_lift_eq (hρ : IsDefining ρ) (f : Form n) (g : Form (n + 1))
    {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    formInner (omegaMatrix (rhoUp ρ) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))⁻¹
        (lift f · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) (g · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) =
      formInner (omegaMatrix ρ z)⁻¹ (f · z) (fibreForm ρ g z τ) := by
  set x : Fin (n + 1) → ℂ := Fin.snoc z ((√(-ρ z) : ℂ) * τ) with hx
  have ht : 0 < -ρ z := by linarith
  have hr0 : (√(-ρ z) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  have hr2 : (√(-ρ z) : ℂ) * √(-ρ z) = (-ρ z : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht.le
  have hrx0 : rhoUp ρ x < 0 := by
    rw [hx, rhoUp_snoc_sqrt hz τ]
    exact mul_neg_of_neg_of_pos hz (by nlinarith [norm_nonneg τ])
  have hinit : (Fin.init x : Fin n → ℂ) = z := Fin.init_snoc _ _
  have hlast : x (Fin.last n) = (√(-ρ z) : ℂ) * τ := by simp [hx]
  rw [formInner_omega_rhoUp hρ hrx0 (topPart_lift f x), lowPart_lift, hinit]
  congr 1
  ext J
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fibreForm, hlast, map_mul,
    Complex.conj_ofReal]
  congr 2
  rw [← hr2]
  field_simp

/-- The weights of `(,)_{α-1}` at `(z, √(-ρ) τ)` and of `(,)_α` at `z`; `X` stands for the value
of `formInner`. -/
theorem weight_rhoUp (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ}
    (hτ : ‖τ‖ < 1) {x : Fin (n + 1) → ℂ} (hx : x = Fin.snoc z ((√(-ρ z) : ℂ) * τ)) (X : ℂ) :
    (-ρ z) • (((-rhoUp ρ x) ^ (α - 1) : ℝ) * X * (2 ^ (n + 1) * (omegaMatrix (rhoUp ρ) x).det)) =
      (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) •
        (((-ρ z) ^ α : ℝ) * X * (2 ^ n * (omegaMatrix ρ z).det)) := by
  set s := 1 - ‖τ‖ ^ 2
  have hs0 : 0 < s := by nlinarith [norm_nonneg τ]
  have ht : 0 < -ρ z := by linarith
  have hrx : rhoUp ρ x = ρ z * s := hx ▸ rhoUp_snoc_sqrt hz τ
  have hrx0 : rhoUp ρ x < 0 := by rw [hrx]; exact mul_neg_of_neg_of_pos hz hs0
  have hinit : (Fin.init x : Fin n → ℂ) = z := hx ▸ Fin.init_snoc _ _
  have hdet := omegaMatrix_rhoUp_det hρ hrx0
  rw [hinit, hrx] at hdet
  have hdet' : (s : ℂ) * (omegaMatrix (rhoUp ρ) x).det = (omegaMatrix ρ z).det := by
    have : (ρ z : ℂ) ≠ 0 := by exact_mod_cast hz.ne
    apply mul_left_cancel₀ this
    push_cast at hdet
    linear_combination -hdet
  have hpow : (-ρ z) * (-(ρ z * s)) ^ (α - 1) = (-ρ z) ^ α * (s ^ (α - 2) * s) := by
    rw [← neg_mul, Real.mul_rpow ht.le hs0.le, ← Real.rpow_add_one hs0.ne',
      show α - 2 + 1 = α - 1 by ring, ← mul_assoc]
    congr 1
    rw [mul_comm, ← Real.rpow_add_one ht.ne']
    ring_nf
  have hpow' : ((-ρ z : ℝ) : ℂ) * (((-(ρ z * s)) ^ (α - 1) : ℝ) : ℂ) =
      (((-ρ z) ^ α : ℝ) : ℂ) * (((s ^ (α - 2) : ℝ) : ℂ) * (s : ℂ)) := by exact_mod_cast hpow
  simp only [Complex.real_smul]
  rw [hrx, ← hdet']
  push_cast at hpow' ⊢
  linear_combination (X * (2 ^ (n + 1) * (omegaMatrix (rhoUp ρ) x).det)) * hpow'

/-- The density of `(f̃, g)_{α-1}` in the coordinates `(z, τ)`. -/
theorem density_rhoUp_lift (hρ : IsDefining ρ) (f : Form n) (g : Form (n + 1))
    {z : Fin n → ℂ} (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ < 1) :
    (-ρ z) • density (rhoUp ρ) (α - 1) (lift f) g (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      (2 * (1 - ‖τ‖ ^ 2) ^ (α - 2)) •
        density ρ α f (fun J _ ↦ fibreForm ρ g z τ J) z := by
  rw [density, weight_rhoUp hρ α hz hτ rfl, formInner_lift_eq hρ f g hz hτ]
  rfl

/-- `(f̃, g)_{α-1}` as an integral over `D × 𝔻`. -/
theorem ip_rhoUp_lift (hρ : IsDefining ρ) (hα : 1 < α) (f : Form n) (g : Form (n + 1)) :
    ip (rhoUp ρ) (α - 1) (lift f) g =
      (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
        ∫ p, density ρ α f (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1 ∂upProd ρ α := by
  rw [ip, integral_domUp hρ.contDiff.continuous.measurable hα
    (H := fun p ↦ density ρ α f (fun J _ ↦ fibreForm ρ g p.1 p.2 J) p.1)
    fun z τ hz hτ ↦ density_rhoUp_lift hρ f g hz hτ, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  have h1 : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    have := Real.Gamma_add_one (s := α - 1) (by linarith)
    rwa [sub_add_cancel] at this
  have h2 : Real.Gamma (α - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : α - 1 ≠ 0 := by linarith
  have h4 : ((n + 1 : ℕ) : ℝ) + (α - 1) = n + α := by push_cast; ring
  rw [h4, h1]
  field_simp
  ring

/-- **Proposition 4.1 (i)**. The hypotheses on `f` and `g` are not needed in the proof. -/
theorem ip_lift_lift (hρ : IsDefining ρ) (hα : 1 < α) (f g : Form n) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g := by
  have := isProbabilityMeasure_diskMeasure hα
  rw [ip_rhoUp_lift hρ hα, ip]
  congr 1
  simp only [fibreForm_lift]
  have h := integral_fun_fst (μ := volume.restrict (dom ρ)) (ν := diskMeasure α)
    (f := density ρ α f g)
  rw [probReal_univ, one_smul] at h
  exact h

/-- **Proposition 4.1 (i)**, for `α > 1`. The case `α = 1` of the paper concerns `∂̄_b`. -/
theorem prop41_i (hρ : IsDefining ρ) (hα : 1 < α) (f g : Form n) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g :=
  ip_lift_lift hρ hα f g

/-- **Proposition 4.1 (i)**, the membership. -/
theorem prop41_i_mem (hρ : IsDefining ρ) (hα : 1 < α) :
    MemL2 (rhoUp ρ) (α - 1) (lift f) ↔ MemL2 ρ α f := by
  have hm := hρ.contDiff.continuous.measurable
  have := isProbabilityMeasure_diskMeasure hα
  have hν : diskMeasure α ≠ 0 := IsProbabilityMeasure.ne_zero _
  have h1 : ∀ I : Finset (Fin n),
      AEStronglyMeasurable (lift f (lowSet I)) (volume.restrict (dom (rhoUp ρ))) ↔
        AEStronglyMeasurable (f I) (volume.restrict (dom ρ)) := by
    intro I
    have : (fun p : (Fin n → ℂ) × ℂ ↦
        lift f (lowSet I) (Fin.snoc p.1 ((√(-ρ p.1) : ℂ) * p.2))) = fun p ↦ f I p.1 := by
      ext p
      simp [lift]
    rw [aestronglyMeasurable_domUp hm hα, this, upProd]
    exact AEStronglyMeasurable.comp_fst_iff hν
  have h2 : IntegrableOn (density (rhoUp ρ) (α - 1) (lift f) (lift f)) (dom (rhoUp ρ)) ↔
      IntegrableOn (density ρ α f f) (dom ρ) := by
    refine (integrableOn_domUp hm hα (H := fun p ↦ density ρ α f f p.1)
      fun z τ hz hτ ↦ ?_).trans (Integrable.comp_fst_iff hν)
    rw [density_rhoUp_lift hρ f (lift f) hz hτ, fibreForm_lift]
    rfl
  refine ⟨fun h ↦ ⟨fun I ↦ (h1 I).1 (h.aestronglyMeasurable _), h2.1 h.integrable⟩,
    fun h ↦ ⟨fun J ↦ ?_, h2.2 h.integrable⟩⟩
  obtain ⟨I, rfl | rfl⟩ := finset_up_cases J
  · exact (h1 I).2 (h.aestronglyMeasurable I)
  · have : lift f (insert (Fin.last n) (lowSet I)) = 0 := by
      ext x
      simp [lift]
    rw [this]
    exact aestronglyMeasurable_const

end CH
