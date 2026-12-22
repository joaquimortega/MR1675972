/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Space
public import CanonicalHomotopy.UpDown.AdjointM

/-!
# `L²_b(∂D̃)` in the coordinates `(z, τ)`

Proposition 4.1 (i) for `α = 1`, and the adjoint `M` of `f ↦ f̃|_b`; see
`blueprint/M12_Boundary.md`, section 7.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F G : Form (n + 1)}

/-! ## At a point of `∂D̃` -/

theorem lowPart_tang_rhoUp (hρ : IsDefining ρ) (F : Form (n + 1)) {z : Fin n → ℂ} (hz : ρ z < 0)
    (τ : ℂ) : lowPart (tang (rhoUp ρ) F (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) =
      wedge (dbarRho ρ z) (fibreForm ρ F z τ) := by
  sorry

theorem topPart_tang_rhoUp (hρ : IsDefining ρ) (F : Form (n + 1)) {z : Fin n → ℂ} (hz : ρ z < 0)
    {τ : ℂ} (hτ : ‖τ‖ = 1) (I : Finset (Fin n)) :
    topPart (tang (rhoUp ρ) F (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) I =
      (-1) ^ #I * ((√(-ρ z) : ℂ) * τ) * fibreForm ρ F z τ I := by
  sorry

theorem densityB_rhoUp (hρ : IsDefining ρ) (F G : Form (n + 1)) {z : Fin n → ℂ} (hz : ρ z < 0)
    {τ : ℂ} (hτ : ‖τ‖ = 1) :
    densityB (rhoUp ρ) F G (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      2 * density ρ 1 (fun J _ ↦ fibreForm ρ F z τ J) (fun J _ ↦ fibreForm ρ G z τ J) z := by
  sorry

/-! ## The spaces -/

theorem tangEq_rhoUp_iff (hρ : IsDefining ρ) : TangEq (rhoUp ρ) F G ↔
    ∀ᵐ q ∂fibProd ρ, fibreForm ρ F q.1 q.2 = fibreForm ρ G q.1 q.2 := by
  sorry

theorem memL2B_rhoUp_iff (hρ : IsDefining ρ) : MemL2B (rhoUp ρ) F ↔
    (∀ J, AEStronglyMeasurable (fun q ↦ fibreForm ρ F q.1 q.2 J) (fibProd ρ)) ∧
      Integrable (fun q ↦ density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
        (fun J _ ↦ fibreForm ρ F q.1 q.2 J) q.1) (fibProd ρ) := by
  sorry

theorem ipB_rhoUp (hρ : IsDefining ρ) (F G : Form (n + 1)) : ipB (rhoUp ρ) F G =
    ipConst n 1 * ∫ q, density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
      (fun J _ ↦ fibreForm ρ G q.1 q.2 J) q.1 ∂fibProd ρ := by
  sorry

/-- `f̃|_b` determines `f` (p. 255). -/
theorem tangEq_lift_iff (hρ : IsDefining ρ) : TangEq (rhoUp ρ) (lift f) (lift g) ↔
    ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J := by
  sorry

/-- **Proposition 4.1 (i)** for `α = 1`, the membership. -/
theorem prop41_i_mem_one (hρ : IsDefining ρ) : MemL2B (rhoUp ρ) (lift f) ↔ MemL2 ρ 1 f := by
  sorry

/-- **Proposition 4.1 (i)** for `α = 1`: `(f, g)_1 = (f̃, g̃)_b`. -/
theorem prop41_i_one (hρ : IsDefining ρ) (f g : Form n) :
    ipB (rhoUp ρ) (lift f) (lift g) = ip ρ 1 f g := by
  sorry

/-! ## The adjoint of `f ↦ f̃|_b` -/

theorem opMB_eq (ρ : (Fin n → ℂ) → ℝ) (F : Form (n + 1)) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    opMB ρ F J z = ∫ τ, fibreForm ρ F z τ J ∂circleMeasure := rfl

theorem opMB_lift (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : opMB ρ (lift f) = f := by
  sorry

/-- Almost every fibre: the mean exists, and its norm is at most the mean of the norms. -/
theorem opMB_ae (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (∀ J, Integrable (fun τ ↦ fibreForm ρ F z τ J)
      circleMeasure) ∧ ‖density ρ 1 (opMB ρ F) (opMB ρ F) z‖ ≤
        ∫ τ, ‖density ρ 1 (fun J _ ↦ fibreForm ρ F z τ J)
          (fun J _ ↦ fibreForm ρ F z τ J) z‖ ∂circleMeasure := by
  sorry

theorem memL2_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) : MemL2 ρ 1 (opMB ρ F) := by
  sorry

/-- **Proposition 5.4** for `α = 1`. -/
theorem ipB_lift_eq_ip_opMB (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hF : MemL2B (rhoUp ρ) F) :
    ipB (rhoUp ρ) (lift f) F = ip ρ 1 f (opMB ρ F) := by
  sorry

end CH
