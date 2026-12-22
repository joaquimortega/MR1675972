/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Level
public import CanonicalHomotopy.Adjoint

/-!
# Existence of the measure `σ₀`

For every defining function the normalized Lebesgue measures of the shells `{0 < -ρ < ε}` converge;
see `blueprint/M12_Boundary.md`, section 3.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-- Integration by parts in the direction of `∂̄ρ`: for `h' = k`, `h = 0` near `(-∞, 0]`. -/
theorem integral_comp_rho_mul (hρ : IsDefining ρ) {h k : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (k t) t)
    (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t ≤ δ, h t = 0) (h1 : ∀ t ≤ δ, k t = 0)
    {ψ : Fin n → (Fin n → ℂ) → ℂ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    ∫ z in dom ρ, (k (-ρ z) : ℂ) * ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, (h (-ρ z) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  sorry

/-- The same formula for the shells: `h = min(t/ε, 1)`, `k = ε⁻¹ 1_{(0,ε)}`. -/
theorem integral_shell_mul (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ)⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, ∑ j, ψ j z * dbarRho ρ z j =
      ∫ z in dom ρ, ((min (-ρ z / ε) 1 : ℝ) : ℂ) * ∑ j, dzbar j (ψ j) z := by
  sorry

/-- The divergence theorem for shells: the limit exists. -/
theorem tendsto_shell_mul (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ *
      ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, ∑ j, ψ j z * dbarRho ρ z j) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, ∑ j, dzbar j (ψ j) z)) := by
  sorry

/-- A smooth function is `∑ ψ_j ∂ρ/∂z̄_j` near `∂D`. -/
theorem exists_eq_sum_mul_dbarRho (hρ : IsDefining ρ) {φ : (Fin n → ℂ) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) : ∃ ψ : Fin n → (Fin n → ℂ) → ℂ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
      ∃ δ, 0 < δ ∧ ∀ z, -δ < ρ z → ρ z < 0 → φ z = ∑ j, ψ j z * dbarRho ρ z j := by
  sorry

/-- The volume of the shells is `O(ε)`. -/
theorem exists_volume_shell_le (hρ : IsDefining ρ) :
    ∃ C, ∀ ε, 0 < ε → volume.real {z | -ε < ρ z ∧ ρ z < 0} ≤ C * ε := by
  sorry

theorem exists_tendsto_shell (hρ : IsDefining ρ) {φ : (Fin n → ℂ) → ℝ} (hφ : Continuous φ) :
    ∃ l, Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, φ z) (𝓝[>] 0) (𝓝 l) := by
  sorry

/-- The measure `σ₀` exists for every defining function. -/
theorem exists_isLevelMeasure (hρ : IsDefining ρ) : ∃ σ, IsLevelMeasure ρ σ := by
  sorry

theorem isLevelMeasure_bdryMeasure (hρ : IsDefining ρ) : IsLevelMeasure ρ (bdryMeasure ρ) := by
  obtain ⟨σ, h⟩ := exists_isLevelMeasure hρ
  rwa [h.bdryMeasure_eq]

/-- The divergence theorem on `D`: `∫_{∂D} ∑ ψ_j ∂ρ/∂z̄_j dσ₀ = ∫_D ∑ ∂ψ_j/∂z̄_j dm`. -/
theorem integral_bdryMeasure_mul_dbarRho (hρ : IsDefining ρ) {ψ : Fin n → (Fin n → ℂ) → ℂ}
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) :
    ∫ x, ∑ j, ψ j x * dbarRho ρ x j ∂bdryMeasure ρ = ∫ z in dom ρ, ∑ j, dzbar j (ψ j) z := by
  sorry

end CH
