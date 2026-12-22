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
  sorry

/-- (6.8) with Lebesgue measure. -/
theorem estimate68_volume (hq : 1 ≤ q) (hqn : q ≤ n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hq' : q = 1 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opMdd α θ) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ ℓ * pqNrm θ z := by
  sorry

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
  sorry

/-- **Proposition 6.4, (6.9)**: `∫_{∂𝔹} |M_α θ| dσ ≤ C ∫_𝔹 |θ| dm`, `dm` Lebesgue measure, which is
sharper than the printed statement `proposition64_boundary_printed`; `α > 1/2` if `q = 1` and
`α > 1` if `q ≥ 2`. -/
theorem proposition64_boundary (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z in dom (rhoBall n), pqNrm θ z := by
  sorry

/-- **(6.9)** as printed, with `dV = Ωⁿ/n!` on the right. That integral may diverge; then nothing is
claimed. -/
theorem proposition64_boundary_printed (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      Integrable (pqNrm θ) (omegaVolume n) →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z, pqNrm θ z ∂omegaVolume n := by
  sorry

end CH
