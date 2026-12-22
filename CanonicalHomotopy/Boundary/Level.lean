/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Defs
public import CanonicalHomotopy.UpDown.Isometry

/-!
# The measure `σ₀` on `∂D`

Uniqueness, and the measure on `∂D̃` through the fibration `w = √(-ρ) τ`, `|τ| = 1`; see
`blueprint/M12_Boundary.md`, section 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-! ## The circle -/

instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  sorry

theorem ae_norm_circleMeasure : ∀ᵐ τ ∂circleMeasure, ‖τ‖ = 1 := by
  sorry

/-- Integrals over the circle, with no integrability hypothesis. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    ∫ τ, F τ ∂circleMeasure = (1 / (2 * Real.pi)) •
      ∫ θ in Ioc (-Real.pi) Real.pi, F (Complex.exp (θ * Complex.I)) := by
  sorry

theorem measurePreserving_mul_circleMeasure {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun τ ↦ c * τ) circleMeasure circleMeasure := by
  sorry

/-- Polar coordinates with the variable `s = |w|²`. -/
theorem integral_eq_integral_Ioi_circleMeasure {F : ℂ → ℝ} (hF : Integrable F) :
    ∫ w, F w = Real.pi * ∫ s in Ioi (0 : ℝ), ∫ τ, F ((√s : ℂ) * τ) ∂circleMeasure := by
  sorry

/-! ## Generalities on `bdryMeasure` -/

theorem IsLevelMeasure.unique {σ σ' : Measure (Fin n → ℂ)} (h : IsLevelMeasure ρ σ)
    (h' : IsLevelMeasure ρ σ') : σ = σ' := by
  sorry

theorem IsLevelMeasure.bdryMeasure_eq {σ : Measure (Fin n → ℂ)} (h : IsLevelMeasure ρ σ) :
    bdryMeasure ρ = σ := by
  sorry

instance isFiniteMeasure_bdryMeasure (ρ : (Fin n → ℂ) → ℝ) :
    IsFiniteMeasure (bdryMeasure ρ) := by
  sorry

theorem ae_mem_frontier (ρ : (Fin n → ℂ) → ℝ) :
    ∀ᵐ x ∂bdryMeasure ρ, x ∈ frontier (dom ρ) := by
  sorry

/-! ## The measure on `∂D̃` -/

/-- The product `dz ⊗ dθ/2π` on `D × S¹`. -/
def fibProd (ρ : (Fin n → ℂ) → ℝ) : Measure ((Fin n → ℂ) × ℂ) :=
  (volume.restrict (dom ρ)).prod circleMeasure

theorem ae_mem_fibProd (hρ : IsDefining ρ) : ∀ᵐ q ∂fibProd ρ, ρ q.1 < 0 ∧ ‖q.2‖ = 1 := by
  sorry

/-- The integral over a shell of `D̃`, in the coordinates `(z, s = |w|², τ = w/|w|)`. -/
theorem setIntegral_shell_rhoUp (hρ : IsDefining ρ) {φ : (Fin (n + 1) → ℂ) → ℝ}
    (hφ : Continuous φ) (ε : ℝ) :
    ∫ x in {x | -ε < rhoUp ρ x ∧ rhoUp ρ x < 0}, φ x =
      Real.pi * ∫ z in dom ρ, ∫ s in Ioo (max 0 (-ρ z - ε)) (-ρ z),
        ∫ τ, φ (Fin.snoc z ((√s : ℂ) * τ)) ∂circleMeasure := by
  sorry

/-- The measure `σ₀` of `∂D̃` is the image of `π dz ⊗ dθ/2π`. -/
theorem isLevelMeasure_rhoUp (hρ : IsDefining ρ) :
    IsLevelMeasure (rhoUp ρ) (ENNReal.ofReal Real.pi •
      (fibProd ρ).map (upEquiv hρ.contDiff.continuous.measurable)) := by
  sorry

theorem bdryMeasure_rhoUp (hρ : IsDefining ρ) :
    bdryMeasure (rhoUp ρ) = ENNReal.ofReal Real.pi •
      (fibProd ρ).map (upEquiv hρ.contDiff.continuous.measurable) :=
  (isLevelMeasure_rhoUp hρ).bdryMeasure_eq

theorem integral_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    ∫ x, F x ∂bdryMeasure (rhoUp ρ) =
      Real.pi • ∫ q, F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ := by
  sorry

theorem integrable_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    Integrable F (bdryMeasure (rhoUp ρ)) ↔
      Integrable (fun q ↦ F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ) := by
  sorry

theorem aestronglyMeasurable_bdryMeasure_rhoUp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : IsDefining ρ) (F : (Fin (n + 1) → ℂ) → E) :
    AEStronglyMeasurable F (bdryMeasure (rhoUp ρ)) ↔
      AEStronglyMeasurable (fun q ↦ F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ) := by
  sorry

theorem ae_bdryMeasure_rhoUp (hρ : IsDefining ρ) (P : (Fin (n + 1) → ℂ) → Prop) :
    (∀ᵐ x ∂bdryMeasure (rhoUp ρ), P x) ↔
      ∀ᵐ q ∂fibProd ρ, P (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) := by
  sorry

end CH
