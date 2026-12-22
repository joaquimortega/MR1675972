/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.DiscMean
public import CanonicalHomotopy.Boundary.Fibre

/-!
# Proposition 4.2: smoothness

`f` is smooth up to the boundary if and only if `f̃|_b` is smooth; see
`blueprint/M12_Boundary.md`, section 11.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-- The mean of `w̄ c` over `|w|² = -ρ(z)` is `-ρ(z)` times a function smooth up to the boundary. -/
theorem exists_smooth_mean_conj_mul (hρ : IsDefining ρ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ∃ F, ContDiffOn ℝ ∞ F (closure (dom ρ)) ∧ ∀ z ∈ dom ρ,
      ∫ τ, conj τ * c (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure = (√(-ρ z) : ℂ) * F z := by
  sorry

theorem isSmoothB_lift (hρ : IsDefining ρ) {f : Form n} (hf : SmoothUpTo ρ f) :
    IsSmoothB (rhoUp ρ) (lift f) := by
  sorry

/-- **Proposition 4.2**, smoothness, for every `D`: `f` is smooth on the closure of `D` if and only
if `f̃|_b` is smooth on `∂D̃` (both up to null sets). -/
theorem prop42_smooth (hρ : IsDefining ρ) (f : Form n) :
    (∃ F, SmoothUpTo ρ F ∧ ∀ J, F J =ᵐ[volume.restrict (dom ρ)] f J) ↔
      ∃ G, IsSmoothB (rhoUp ρ) G ∧ TangEq (rhoUp ρ) G (lift f) := by
  sorry

end CH
