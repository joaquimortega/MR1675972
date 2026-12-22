/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Integral
public import CanonicalHomotopy.Estimates.Kernel
public import CanonicalHomotopy.Estimates.Sphere

/-!
# The estimates (6.6) and (6.7) (task T5)

* `estimate66_kernel`: (6.6) for the integral operator with kernel (5.3) and measurable forms;
* `estimate66`, `estimate66_printed`: (6.6) for `K_α` on forms smooth up to the boundary, with the
  sharp exponent `ℓ + 1/2` and with the printed exponent `ℓ - 1/2`;
* `estimate67`: (6.7).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n p q : ℕ} {α κ ℓ δ : ℝ} {f : PQForm n}

theorem exists_mul_lintegral_kMaj_le (hn : 0 < n) (hδ : 0 < δ) (α κ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (ℓ - 1 / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_mul_lintegral_ball_le hn (α - 1 / 2 - κ) hδ
  refine ⟨C, hC, fun ℓ hℓ hα ζ hζ ↦ ?_⟩
  have hr : 0 < 1 - nsq ζ := by linarith
  have h1 := h ℓ (α - 1 / 2 - κ - ℓ) hℓ (by linarith) (by ring) ζ hζ
  have e : ∀ z : Fin n → ℂ, ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) =
      ENNReal.ofReal ((1 - nsq ζ) ^ (α - 1 - κ)) * ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (α - 1 / 2 - κ))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), kMaj,
      show -(n + (α - 1 / 2 - κ)) = 1 / 2 + κ - n - α by ring]
    congr 1
    ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← Real.rpow_add hr]
  congr 3
  ring

/-- (6.6) for the integral operator, uniformly for `ℓ → 0`. -/
theorem estimate66_kernel_uniform (hn : 0 < n) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2)
    (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ f : PQForm n,
      (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (fun I ↦ opKInt α (f I)) z) ≤
      ENNReal.ofReal C * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1 / 2) * pqNrm f z) := by
  sorry

/-- `K_α` is the integral operator with kernel (5.3), for all `α > 0`; `mask` removes the component
of degree `0`. -/
theorem opK_ae_eq_opKInt (hα : 0 < α) (hf : PQSmooth f) (I J : Finset (Fin n)) :
    opK α f I J =ᵐ[volume.restrict (dom (rhoBall n))] opKInt α (mask (f I)) J := by
  sorry

/-- (6.6) with Lebesgue measure, uniformly for `ℓ → 0`. -/
theorem estimate66_uniform (hn : 0 < n) (hα : 0 < α) (hδ : 0 < δ) (p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + δ ≤ α → (p = 0 ∨ ℓ + 1 + δ ≤ α) →
      ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ℓ * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z := by
  sorry

/-- (6.6) with Lebesgue measure. -/
theorem estimate66_volume (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z := by
  sorry

theorem integral_omegaVolume (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    ∫ z, (-rhoBall n z) ^ a * g z ∂omegaVolume n =
      2 ^ n * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (a - 1) * g z := by
  sorry

theorem integrable_omegaVolume_iff (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    Integrable (fun z ↦ (-rhoBall n z) ^ a * g z) (omegaVolume n) ↔
      IntegrableOn (fun z ↦ (-rhoBall n z) ^ (a - 1) * g z) (dom (rhoBall n)) := by
  sorry

end CH.Kernel

namespace CH

open Kernel

variable {n p : ℕ} {α ℓ : ℝ}

/-- **(6.6)** for the integral operator with kernel (5.3), which is defined for every measurable
form. For `p = 0` the hypothesis `ℓ + 1 < α` is not needed. If the right side is infinite nothing is
claimed. -/
theorem estimate66_kernel (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), IsBidegree p q f →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ ℓ * pqNrm (fun I ↦ opKInt α (f I)) z)
          ∂omegaVolume n ≤
        ENNReal.ofReal C *
          ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z) ∂omegaVolume n := by
  sorry

/-- **(6.6)**: `∫ (1-|z|²)^ℓ |K_α f| dV ≤ C ∫ (1-|z|²)^{ℓ+1/2} |f| dV` for `(p,q)`-forms smooth up
to the boundary. The exponent `ℓ - 1/2` of the paper is a misprint, or a weaker statement
(`estimate66_printed`; NOTEBOOK N-108). Both integrands are integrable
(`CH.Kernel.integrable_omegaVolume_iff`, `CH.Kernel.integrableOn_rpow_mul_pqNrm`). -/
theorem estimate66 (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α) (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z ∂omegaVolume n := by
  sorry

/-- **(6.6)** as printed. The integral on the right may diverge for `ℓ ≤ 1/2`; then nothing is
claimed. -/
theorem estimate66_printed (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      Integrable (fun z ↦ (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z) (omegaVolume n) →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z ∂omegaVolume n := by
  sorry

/-- **(6.7)**: `∫_{∂𝔹} |K_α f| dσ ≤ C ∫_𝔹 (1-|z|²)^{-1/2} |f| dm`, `dm` Lebesgue measure, for
`(p,q)`-forms smooth up to the boundary. The two measures are interchanged in the paper
(NOTEBOOK N-109). `K_α f` is smooth on the closed ball (`pqSmooth_opK`), so its boundary values are
literal; both integrands are integrable (`CH.Kernel.integrable_sphereMeasure`,
`CH.Kernel.integrableOn_rpow_mul_pqNrm`). -/
theorem estimate67 (hn : 0 < n) (hα : 1 / 2 < α) (hp : p = 0 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, pqNrm (opK α f) z ∂sphereMeasure n ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm f z := by
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + 1 / 2 + δ ≤ α ∧ (p = 0 ∨ δ + 1 + δ ≤ α) := by
    by_cases h : p = 0
    · exact ⟨(α - 1 / 2) / 2, by linarith, by linarith, .inl h⟩
    · have := hp.resolve_left h
      exact ⟨(α - 1) / 2, by linarith, by linarith, .inr (by linarith)⟩
  obtain ⟨C, hC, h⟩ := estimate66_uniform (α := α) hn (by linarith) hδ p
  refine ⟨2 * C, by positivity, fun q f hf hpq ↦ ?_⟩
  refine le_of_tendsto (tendsto_integral_sphereMeasure hn
    (continuousOn_pqNrm (pqSmooth_opK α f))) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ℓ hℓ
  have h3 := h ℓ hℓ.1 (by linarith [hℓ.2]) (h2.imp id fun h ↦ by linarith [hℓ.2]) q f hf hpq
  have h4 : ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z ≤
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm f z := by
    refine setIntegral_mono_on (integrableOn_rpow_mul_pqNrm (by linarith [hℓ.1]) hf)
      (integrableOn_rpow_mul_pqNrm (by norm_num) hf) Kernel.measurableSet_dom fun z hz ↦ ?_
    have hz0 : 0 < -rhoBall n z := neg_pos.2 hz
    have hz1 : -rhoBall n z ≤ 1 := by rw [neg_rhoBall]; linarith [Kernel.nsq_nonneg z]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith [hℓ.1])) (pqNrm_nonneg f z)
  simp_rw [← neg_rhoBall]
  linarith [mul_le_mul_of_nonneg_left h4 hC]

end CH
