/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Existence

/-!
# `(f, g)_b` as a limit, and `∂̄_b` on smooth forms

`(f, g)_α → (f, g)_b` as `α → 0`, and `∂̄_b(u|_b) = (∂̄u)|_b` for smooth `u`; see
`blueprint/M12_Boundary.md`, section 4.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-- `α ∫_D t^{α-1} H dm → ∫_{∂D} H dσ₀`, `t = -ρ`. -/
theorem tendsto_mul_integral_rpow (hρ : IsDefining ρ) {H : (Fin n → ℂ) → ℝ} (hH : Continuous H) :
    Tendsto (fun α : ℝ ↦ α * ∫ z in dom ρ, (-ρ z) ^ (α - 1) * H z) (𝓝[>] 0)
      (𝓝 (∫ x, H x ∂bdryMeasure ρ)) := by
  sorry

/-- The density of `(f, g)_α` is `t^{α-1}` times a function which is continuous on the closure of
`D` and equal to `densityB` on `∂D`. -/
theorem exists_density_eq (hρ : IsDefining ρ) (hf : ∀ J, ContinuousOn (f J) (closure (dom ρ)))
    (hg : ∀ J, ContinuousOn (g J) (closure (dom ρ))) :
    ∃ H : (Fin n → ℂ) → ℂ, Continuous H ∧ (∀ x ∈ frontier (dom ρ), H x = densityB ρ f g x) ∧
      ∀ α : ℝ, ∀ z ∈ dom ρ, density ρ α f g z = ((-ρ z) ^ (α - 1) : ℝ) * H z := by
  sorry

/-- The corrected formula of p. 250: `(f, g)_α → (f, g)_b` as `α → 0`. -/
theorem tendsto_ip_ipB (hρ : IsDefining ρ) (hn : n ≠ 0)
    (hf : ∀ J, ContinuousOn (f J) (closure (dom ρ)))
    (hg : ∀ J, ContinuousOn (g J) (closure (dom ρ))) :
    Tendsto (fun α : ℝ ↦ ip ρ α f g) (𝓝[>] 0) (𝓝 (ipB ρ f g)) := by
  sorry

/-- Stokes' formula on `∂D`: `∫ ∂̄ρ ∧ ∂̄V dσ₀ = 0`. -/
theorem integral_tang_dbar (hρ : IsDefining ρ) (hu : ∀ J, ContDiff ℝ ∞ (u J))
    (K : Finset (Fin n)) : ∫ x, tang ρ (dbar u) x K ∂bdryMeasure ρ = 0 := by
  sorry

/-- For smooth forms `∂̄_b(u|_b) = (∂̄u)|_b` in the sense of distributions. -/
theorem isWeakDbarB_dbar (hρ : IsDefining ρ) (hu : ∀ J, ContDiff ℝ ∞ (u J)) :
    IsWeakDbarB ρ u (dbar u) := by
  sorry

end CH
