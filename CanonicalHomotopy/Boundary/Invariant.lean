/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Fibre

/-!
# Proposition 4.2: invariant forms

The forms `f ∈ L²_1(D)` correspond to the invariant forms in `L²_b(∂D̃)`; see
`blueprint/M12_Boundary.md`, section 10.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F : Form (n + 1)}

theorem fibreForm_rotPull {c : ℂ} (hc : ‖c‖ = 1) (F : Form (n + 1)) (z : Fin n → ℂ) (τ : ℂ) :
    fibreForm ρ (rotPull c F) z τ = fibreForm ρ F z (c * τ) := by
  sorry

theorem isRotInvariant_lift (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : IsRotInvariant ρ (lift f) := by
  sorry

/-- An invariant form is `f̃|_b` with `f = MF`. -/
theorem IsRotInvariant.tangEq (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F)
    (h : IsRotInvariant ρ F) : TangEq (rhoUp ρ) F (lift (opMB ρ F)) := by
  sorry

/-- **Proposition 4.2**, the correspondence: `f ↦ f̃|_b` is a bijection of `L²_1(D)` onto the
invariant forms of `L²_b(∂D̃)`. Uniqueness of `f` is `tangEq_lift_iff`. -/
theorem prop42 (hρ : IsDefining ρ) :
    MemL2B (rhoUp ρ) F ∧ IsRotInvariant ρ F ↔
      ∃ f, MemL2 ρ 1 f ∧ TangEq (rhoUp ρ) F (lift f) := by
  sorry

end CH
