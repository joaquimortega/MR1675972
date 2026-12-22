/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Weak
public import CanonicalHomotopy.UpDown

/-!
# Proposition 4.1 (iii)–(v) and Theorem 4.3 for `α = 1`

See `blueprint/M12_Boundary.md`, section 9.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


theorem isClosedB_lift_iff (hρ : IsDefining ρ) :
    IsClosedB (rhoUp ρ) (lift f) ↔ IsClosedL2 ρ 1 f := by
  sorry

theorem isClosedL2_opMB (hρ : IsDefining ρ) {F : Form (n + 1)} (hF : IsClosedB (rhoUp ρ) F) :
    IsClosedL2 ρ 1 (opMB ρ F) := by
  sorry

/-- `f ∈ Dom ∂̄*_1`, `∂̄*_1 f = g` if and only if `f̃|_b ∈ Dom ∂̄*_b`, `∂̄*_b f̃|_b = g̃|_b`. -/
theorem isAdjointDbarB_lift_iff (hρ : IsDefining ρ) :
    IsAdjointDbarB (rhoUp ρ) (lift f) (lift g) ↔ IsAdjointDbar ρ 1 f g := by
  sorry

/-- **Proposition 4.1 (iii)** for `α = 1`: `(∂̄*_1 f)~|_b = ∂̄*_b f̃|_b` for `f ∈ 𝓔_*`. -/
theorem prop41_iii_one (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    IsAdjointDbarB (rhoUp ρ) (lift f) (lift (dbarStar ρ 1 f)) := by
  sorry

/-- **Proposition 4.1 (iv)** for `α = 1`. -/
theorem prop41_iv_one (hρ : IsDefining ρ) :
    IsCoclosedB (rhoUp ρ) (lift f) ↔ IsCoclosedL2 ρ 1 f := by
  sorry

/-- **Proposition 4.1 (v)** and **Theorem 4.3** for `P_1`, `α = 1`. -/
theorem theorem43_proj_one (hρ : IsDefining ρ) :
    IsProjB (rhoUp ρ) (lift f) (lift u) ↔ IsProj ρ 1 f u := by
  sorry

/-- `(K_1 f)~|_b = K_b f̃|_b`; no hypothesis of solvability is needed in this direction. -/
theorem isCanonicalB_lift (hρ : IsDefining ρ) (h : IsCanonical ρ 1 f u) :
    IsCanonicalB (rhoUp ρ) (lift f) (lift u) := by
  sorry

/-- **Theorem 4.3** for `α = 1`, formula (4.3): `(K_1 f)~|_b = K_b f̃|_b`. -/
theorem theorem43_canonical_one (hρ : IsDefining ρ) (hs : Solvable ρ 1) (h0 : f ∅ = 0) :
    IsCanonicalB (rhoUp ρ) (lift f) (lift u) ↔ IsCanonical ρ 1 f u := by
  sorry

end CH
