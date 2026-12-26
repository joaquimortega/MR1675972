/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
import CanonicalHomotopy.Solvability

/-!
# Remark 1

The spaces `L²_α` in terms of the Kähler metric `ω = i∂∂̄ log(1/(-ρ))`: formula (2.4) and the other
form of the estimate (2.3); see `blueprint/M16_Omitted.md`, part C.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate

namespace CH

variable {n p q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α ℓ : ℝ}

private theorem pqFormInner_ofForm (G : Matrix (Fin n) (Fin n) ℂ) (f g : Form n)
    (z : Fin n → ℂ) :
    pqFormInner G (ofForm f · · z) (ofForm g · · z) = formInner G (f · z) (g · z) := by
  have h0 (h : Form n) {I : Finset (Fin n)} (hI : I ≠ ∅) : (ofForm h I · z) = 0 := by
    funext J; simp [ofForm, hI]
  rw [pqFormInner, sum_eq_single ∅, sum_eq_single ∅]
  · have he (h : Form n) : (ofForm h ∅ · z) = (h · z) := by funext J; simp [ofForm]
    rw [dite_eq_left rfl, he, he,
      Matrix.det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin, Finset.card_empty]),
      map_one, one_mul]
  · intro I' _ hI'
    split
    · rw [h0 g hI', formInner_zero_right, mul_zero]
    · rfl
  · simp
  · intro I _ hI
    refine sum_eq_zero fun I' _ ↦ ?_
    split
    · rw [h0 f hI, formInner_zero_left, mul_zero]
    · rfl
  · simp

/-- Scaling of the Gram matrix by a real number, on `(p,q)`-forms. -/
private theorem pqFormInner_smul (c : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) {f : PQForm n}
    (hf : IsBidegree p q f) (w : Finset (Fin n) → Finset (Fin n) → ℂ) (z : Fin n → ℂ) :
    pqFormInner ((c : ℂ) • G) (f · · z) w = (c : ℂ) ^ (p + q) * pqFormInner G (f · · z) w := by
  rw [pqFormInner, pqFormInner, mul_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun I' _ ↦ ?_
  split
  case isFalse => rw [mul_zero]
  have hv (J) (hJ : #J ≠ q) : f I J z = 0 := by rw [hf I J (Or.inr hJ)]; rfl
  by_cases hI : #I = p
  · rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul, Fintype.card_fin,
      map_mul, map_pow, Complex.conj_ofReal, formInner_smul_metric _ _ hv, pow_add, ← hI]
    ring
  · have h0 : (f I · z) = 0 := by funext J; rw [hf I J (Or.inl hI)]; rfl
    simp only [h0, formInner_zero_left, mul_zero]

private theorem inv_kahlerMatrix {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    (kahlerMatrix ρ z)⁻¹ = ((-ρ z : ℝ) : ℂ) • (omegaMatrix ρ z)⁻¹ := by
  have h0 : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_pos.mpr hz).ne'
  rw [kahlerMatrix_eq hz]
  by_cases h : IsUnit (omegaMatrix ρ z).det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h0, one_smul,
      Matrix.mul_nonsing_inv _ h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h, smul_zero,
      Matrix.nonsing_inv_apply_not_isUnit]
    rw [Matrix.det_smul]
    exact fun h' ↦ h (isUnit_of_mul_isUnit_right h')

/-- On `(0,q)`-forms `pqDensity` is the integrand of (1.1). -/
theorem pqDensity_ofForm (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) :
    pqDensity ρ α (ofForm f) (ofForm g) = density ρ α f g := by
  funext z
  rw [pqDensity, density, pqFormInner_ofForm]

/-- **Remark 1**: `⟨f, g⟩_Ω dV = (-ρ)^{n-p-q} ⟨f, g⟩_ω ωⁿ/n!` for `(p,q)`-forms. Only
the bidegree of `f` matters, because forms of different bidegree are orthogonal. -/
theorem remark1_density {f g : PQForm n} (hf : IsBidegree p q f) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) :
    pqDensity ρ α f g z = kahlerDensity ρ ((n : ℝ) - p - q + α) f g z := by
  have hc : 0 < -ρ z := neg_pos.mpr hz
  have hpow : ((-ρ z) ^ ((n : ℝ) - p - q + α)) * (-ρ z) ^ (p + q) * ((-ρ z)⁻¹) ^ n =
      (-ρ z) ^ α := by
    rw [inv_pow, ← Real.rpow_natCast (-ρ z) (p + q), ← Real.rpow_natCast (-ρ z) n,
      ← Real.rpow_add hc, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
    congr 1
    push_cast
    ring
  rw [pqDensity, kahlerDensity, inv_kahlerMatrix hz, pqFormInner_smul _ _ hf, kahlerMatrix_eq hz,
    Matrix.det_smul, Fintype.card_fin, ← hpow]
  push_cast
  ring

/-- **Remark 1, (2.4)**. -/
theorem remark1_norm (hρ : IsDefining ρ) {f g : PQForm n} (hf : IsBidegree p q f) :
    pqIp ρ α f g = (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
      kahlerIp ρ ((n : ℝ) - p - q + α) f g := by
  rw [pqIp, kahlerIp, setIntegral_congr_fun (measurableSet_dom hρ)
    fun z hz ↦ remark1_density hf hz]

theorem isBidegree_ofForm {f : Form n} (hf : IsDegree q f) :
    IsBidegree 0 q (ofForm f) := by
  intro I J h
  by_cases hI : I = ∅
  · subst hI
    simpa [ofForm] using hf J (by simpa using h)
  · simp [ofForm, hI]

/-- For `(0,q)`-forms `kahlerDensity` with exponent `ℓ` is the integrand of (1.1) with
`α = ℓ - n + q`. -/
private theorem kahlerDensity_ofForm {f : Form n} (hf : IsDegree q f)
    (hα : α = ℓ - n + q) :
    EqOn (kahlerDensity ρ ℓ (ofForm f) (ofForm f)) (density ρ α f f) (dom ρ) := by
  intro z hz
  have h := remark1_density (α := α) (g := ofForm f) (isBidegree_ofForm hf) hz
  rw [pqDensity_ofForm, show (n : ℝ) - (0 : ℕ) - q + α = ℓ by rw [hα]; push_cast; ring] at h
  exact h.symm

/-- **Remark 1**, the other form of (2.3): `‖u‖_{ℓ,ω} ≤ C_ℓ ‖f‖_{ℓ,ω}` for `ℓ > n - q`; `C`
depends on `ρ`, `ℓ` and `q`. -/
theorem remark1_estimate (hρ : IsDefining ρ) (hℓ : (n : ℝ) - q < ℓ) :
    ∃ C : ℝ, ∀ f : Form n, IsDegree (q + 1) f →
      (∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) →
      IntegrableOn (kahlerDensity ρ ℓ (ofForm f) (ofForm f)) (dom ρ) → IsWeakDbar (dom ρ) f 0 →
      ∃ u : Form n, IsDegree q u ∧
        (∀ J, AEStronglyMeasurable (u J) (volume.restrict (dom ρ))) ∧
        IntegrableOn (kahlerDensity ρ ℓ (ofForm u) (ofForm u)) (dom ρ) ∧
        IsWeakDbar (dom ρ) u f ∧
        √(kahlerIp ρ ℓ (ofForm u) (ofForm u)).re ≤
          C * √(kahlerIp ρ ℓ (ofForm f) (ofForm f)).re := by
  set α := ℓ - n + q with hαdef
  have hα : 0 < α := by linarith
  obtain ⟨C, hC⟩ := theorem22 hρ hα
  set K := max C 0 * ipConst n (α + 1) / ipConst n α with hK
  have hc := ipConst_pos n hα
  have hc1 := ipConst_pos n (by linarith : 0 < α + 1)
  refine ⟨√K, fun f hfq hfm hfi hf ↦ ?_⟩
  have hf1 : α + 1 = ℓ - n + (q + 1 : ℕ) := by rw [hαdef]; push_cast; ring
  have hfe := kahlerDensity_ofForm (ρ := ρ) hfq hf1
  have hfL : MemL2 ρ (α + 1) f := ⟨hfm, hfi.congr_fun hfe (measurableSet_dom hρ)⟩
  obtain ⟨u, huq, huL, hud, hle⟩ := hC q f hfq ⟨hfL, hf⟩
  have hue := kahlerDensity_ofForm (ρ := ρ) huq hαdef
  refine ⟨u, huq, huL.aestronglyMeasurable,
    huL.integrable.congr_fun hue.symm (measurableSet_dom hρ), hud, ?_⟩
  have hIu : kahlerIp ρ ℓ (ofForm u) (ofForm u) = ∫ z in dom ρ, density ρ α u u z :=
    setIntegral_congr_fun (measurableSet_dom hρ) hue
  have hIf : kahlerIp ρ ℓ (ofForm f) (ofForm f) = ∫ z in dom ρ, density ρ (α + 1) f f z :=
    setIntegral_congr_fun (measurableSet_dom hρ) hfe
  rw [ip_eq, ip_eq, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hIu, ← hIf] at hle
  have hf0 : 0 ≤ (kahlerIp ρ ℓ (ofForm f) (ofForm f)).re := by
    have h := inner_self_nonneg (𝕜 := ℂ) (x := hfL.toL2 hρ)
    rw [inner_toL2 hρ (by linarith) hfL hfL, ip_eq, ← hIf, RCLike.re_to_complex,
      Complex.re_ofReal_mul] at h
    exact (mul_nonneg_iff_of_pos_left hc1).mp h
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [hK, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm, mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hc1.le hf0))

end CH
