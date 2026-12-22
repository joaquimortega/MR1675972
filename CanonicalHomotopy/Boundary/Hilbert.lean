/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Space

/-!
# Existence of `P_b`, `S_b` and `K_b`

The space `L²_b(∂D)` is complete; see `blueprint/M12_Boundary.md`, section 6.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-- `L²_b` is complete: a Cauchy sequence for `(,)_b` converges. -/
theorem exists_tendsto_ipB (hρ : IsDefining ρ) {F : ℕ → Form n} (hF : ∀ k, MemL2B ρ (F k))
    (hc : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, (ipB ρ (F k - F l) (F k - F l)).re < ε) :
    ∃ f, MemL2B ρ f ∧ Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0) := by
  sorry

/-- Orthogonal projection on a closed subspace of `L²_b`, given by a predicate. -/
theorem exists_projB (hρ : IsDefining ρ) {P : Form n → Prop} (hP : ∀ f, P f → MemL2B ρ f)
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g)) (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
    (hcl : ∀ (F : ℕ → Form n) f, (∀ k, P (F k)) → MemL2B ρ f →
      Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0) → P f)
    (hf : MemL2B ρ f) : ∃ p, P p ∧ ∀ g, P g → ipB ρ (f - p) g = 0 := by
  sorry

theorem exists_isProjB (hρ : IsDefining ρ) (hf : MemL2B ρ f) : ∃ p, IsProjB ρ f p := by
  sorry

theorem exists_isSzegoB (hρ : IsDefining ρ) (hf : MemL2B ρ f) : ∃ s, IsSzegoB ρ f s := by
  sorry

/-- The operator `K_b` is defined on `L²_b`, if the range of `∂̄_b` is `(Ker ∂̄*_b)^⊥`. -/
theorem exists_isCanonicalB (hρ : IsDefining ρ) (hs : SolvableB ρ) (hf : MemL2B ρ f) :
    ∃ u, IsCanonicalB ρ f u := by
  sorry

end CH
