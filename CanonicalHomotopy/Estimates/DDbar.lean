/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Bidegree
public import CanonicalHomotopy.Estimates.Main

/-!
# Proposition 6.4 (task T6)

The estimates (6.8) and (6.9) for the homotopy operator `M_α` of `i∂∂̄`, by composition of (6.6)
and (6.7).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n q : ℕ} {α ℓ : ℝ}

theorem pqNrm_opMdd_le {z : Fin n → ℂ} (hz : nsq z ≤ 1) (α : ℝ) (θ : PQForm n) :
    pqNrm (opMdd α θ) z ≤ pqNrm (opK α (pqConj (opK (α + 1) θ))) z +
      pqNrm (opK α (opKbar (α + 1) θ)) z := by
  rw [opMdd, pqNrm_smul]
  have h := pqNrm_sub_le hz (opKbar α (opK (α + 1) θ)) (opK α (opKbar (α + 1) θ))
  rw [show pqNrm (opKbar α (opK (α + 1) θ)) z = pqNrm (opK α (pqConj (opK (α + 1) θ))) z from
    pqNrm_pqConj _ _] at h
  have h1 := pqNrm_nonneg (opKbar α (opK (α + 1) θ) - opK α (opKbar (α + 1) θ)) z
  have h2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  rw [h2]
  linarith

/-- (6.8) with Lebesgue measure. -/
theorem estimate68_volume (hq : 1 ≤ q) (hqn : q ≤ n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hq' : q = 1 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opMdd α θ) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ ℓ * pqNrm θ z := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by lia⟩
  have hn : 0 < n := by lia
  have hp : m = 0 ∨ ℓ + 1 < α := hq'.imp (by lia) id
  obtain ⟨C₁, h1, H1⟩ := estimate66_volume (p := m) hn hℓ hα hp
  obtain ⟨C₂, h2, H2⟩ := estimate66_volume (p := m + 1) (ℓ := ℓ + 1 / 2) (α := α + 1) hn
    (by linarith) (by linarith) (.inr (by linarith))
  refine ⟨C₁ * C₂ + C₁ * C₂, by positivity, fun θ hθ hd ↦ ?_⟩
  have hα0 : 0 < α + 1 := by linarith
  have a1 := H1 (m + 1) _ (pqSmooth_opK (α + 1) θ).conjugate (hd.opK hα0 hθ).pqConj
  have a2 := H1 (m + 1) _ (pqSmooth_opKbar (α + 1) θ) (hd.opKbar hα0 hθ)
  have b1 := H2 (m + 1) θ hθ hd
  have b2 := H2 (m + 1) _ hθ.conjugate hd.pqConj
  rw [show ℓ + 1 / 2 - 1 = ℓ - 1 / 2 by ring, show ℓ + 1 / 2 - 1 / 2 = ℓ by ring] at b1 b2
  simp only [pqNrm_pqConj] at a1 b2
  have e : ∀ z, pqNrm (opKbar (α + 1) θ) z = pqNrm (opK (α + 1) (pqConj θ)) z :=
    fun z ↦ pqNrm_pqConj _ _
  simp only [e] at a2
  have i1 := integrableOn_rpow_mul_pqNrm (n := n) (a := ℓ - 1) (by linarith)
    (pqSmooth_opK α (pqConj (opK (α + 1) θ)))
  have i2 := integrableOn_rpow_mul_pqNrm (n := n) (a := ℓ - 1) (by linarith)
    (pqSmooth_opK α (opKbar (α + 1) θ))
  have i0 : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opMdd α θ) z)
      (dom (rhoBall n)) := integrableOn_rpow_mul_pqNrm (by linarith)
    (((pqSmooth_opKbar α _).sub (pqSmooth_opK α _)).smul _)
  have h3 := setIntegral_mono_on i0 (i1.add i2) measurableSet_domBall fun z hz ↦ by
    have h := mul_le_mul_of_nonneg_left (pqNrm_opMdd_le (mem_dom_iff.1 hz).le α θ)
      (Real.rpow_nonneg (neg_pos.2 hz).le (ℓ - 1))
    rwa [mul_add] at h
  have h4 := integral_add i1 i2
  simp only [Pi.add_apply] at h3 h4
  rw [h4] at h3
  linarith [mul_le_mul_of_nonneg_left b1 h1, mul_le_mul_of_nonneg_left b2 h1]

end CH.Kernel

namespace CH

open Kernel

variable {n q : ℕ} {α ℓ : ℝ}

/-- **Proposition 6.4, (6.8)**: `∫ (1-|z|²)^ℓ |M_α θ| dV ≤ C ∫ (1-|z|²)^{ℓ+1} |θ| dV` for
`(q,q)`-forms `θ` smooth up to the boundary, `ℓ > 0`; `α` large means `α > ℓ + 1/2` if `q = 1` and
`α > ℓ + 1` if `q ≥ 2`. If `dθ = 0`, `M_α θ` solves `i∂∂̄u = θ` (`theorem63_c2`). -/
theorem proposition64_ball (hq : 1 ≤ q) (hqn : q ≤ n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hq' : q = 1 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opMdd α θ) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ + 1) * pqNrm θ z ∂omegaVolume n := by
  obtain ⟨C, hC, h⟩ := estimate68_volume (α := α) hq hqn hℓ hα hq'
  refine ⟨C, hC, fun θ hθ hd ↦ ?_⟩
  rw [integral_omegaVolume, integral_omegaVolume, add_sub_cancel_right, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h θ hθ hd) (by positivity)

/-- **Proposition 6.4, (6.9)**: `∫_{∂𝔹} |M_α θ| dσ ≤ C ∫_𝔹 |θ| dm`, `dm` Lebesgue measure, which is
sharper than the printed statement `proposition64_boundary_printed`; `α > 1/2` if `q = 1` and
`α > 1` if `q ≥ 2`. -/
theorem proposition64_boundary (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z in dom (rhoBall n), pqNrm θ z := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by lia⟩
  have hn : 0 < n := by lia
  have hp : m = 0 ∨ 1 < α := hq'.imp (by lia) id
  obtain ⟨C₁, h1, H1⟩ := estimate67 (p := m) hn hα hp
  obtain ⟨C₂, h2, H2⟩ := estimate66_volume (p := m + 1) (ℓ := 1 / 2) (α := α + 1) hn
    (by norm_num) (by linarith) (.inr (by linarith))
  refine ⟨C₁ * C₂ + C₁ * C₂, by positivity, fun θ hθ hd ↦ ?_⟩
  have hα0 : 0 < α + 1 := by linarith
  have a1 := H1 (m + 1) _ (pqSmooth_opK (α + 1) θ).conjugate (hd.opK hα0 hθ).pqConj
  have a2 := H1 (m + 1) _ (pqSmooth_opKbar (α + 1) θ) (hd.opKbar hα0 hθ)
  have b1 := H2 (m + 1) θ hθ hd
  have b2 := H2 (m + 1) _ hθ.conjugate hd.pqConj
  simp only [pqNrm_pqConj] at a1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at b1 b2
  simp only [sub_self, Real.rpow_zero, one_mul, pqNrm_pqConj] at b1 b2
  have e : ∀ z, pqNrm (opKbar (α + 1) θ) z = pqNrm (opK (α + 1) (pqConj θ)) z :=
    fun z ↦ pqNrm_pqConj _ _
  simp only [e] at a2
  have i1 := integrable_sphereMeasure (n := n)
    (continuousOn_pqNrm (pqSmooth_opK α (pqConj (opK (α + 1) θ))))
  have i2 := integrable_sphereMeasure (n := n)
    (continuousOn_pqNrm (pqSmooth_opK α (opKbar (α + 1) θ)))
  have i0 : Integrable (pqNrm (opMdd α θ)) (sphereMeasure n) :=
    integrable_sphereMeasure (continuousOn_pqNrm
      (((pqSmooth_opKbar α _).sub (pqSmooth_opK α _)).smul _))
  have h3 := integral_mono_ae i0 (i1.add i2) ((ae_sphereMeasure hn).mono fun z hz ↦
    pqNrm_opMdd_le hz.le α θ)
  have h4 := integral_add i1 i2
  simp only [Pi.add_apply] at h3 h4
  rw [h4] at h3
  linarith [mul_le_mul_of_nonneg_left b1 h1, mul_le_mul_of_nonneg_left b2 h1]

/-- **(6.9)** as printed, with `dV = Ωⁿ/n!` on the right. That integral may diverge; then nothing is
claimed. -/
theorem proposition64_boundary_printed (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      Integrable (pqNrm θ) (omegaVolume n) →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z, pqNrm θ z ∂omegaVolume n := by
  obtain ⟨C, hC, h⟩ := proposition64_boundary (α := α) hq hqn hα hq'
  refine ⟨C, hC, fun θ hθ hd hi ↦ (h θ hθ hd).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have e : pqNrm θ = fun z ↦ (-rhoBall n z) ^ (0 : ℝ) * pqNrm θ z := by
    simp only [Real.rpow_zero, one_mul]
  have i1 : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (0 - 1 : ℝ) * pqNrm θ z)
      (dom (rhoBall n)) := (integrable_omegaVolume_iff _ _).1 (e ▸ hi)
  have i0 : IntegrableOn (pqNrm θ) (dom (rhoBall n)) := by
    rw [e]
    exact integrableOn_rpow_mul_pqNrm (by norm_num) hθ
  have e' : ∫ z, pqNrm θ z ∂omegaVolume n =
      2 ^ n * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (0 - 1 : ℝ) * pqNrm θ z := by
    rw [← integral_omegaVolume, ← e]
  rw [e', ← integral_const_mul]
  refine setIntegral_mono_on i0 (i1.const_mul _) measurableSet_domBall fun z hz ↦ ?_
  have hz0 : 0 < -rhoBall n z := neg_pos.2 hz
  have hz1 : -rhoBall n z ≤ 1 := by rw [neg_rhoBall]; linarith [Kernel.nsq_nonneg z]
  have h1 : (1 : ℝ) ≤ (-rhoBall n z) ^ (0 - 1 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (show (0 - 1 : ℝ) ≤ 0 by norm_num)
    rwa [Real.rpow_zero] at h
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (pqNrm_nonneg θ z) (one_le_mul_of_one_le_of_one_le h2 h1)

end CH
