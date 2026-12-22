/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Fibre

/-!
# `∂̄` on `D` and `∂̄_b` on `∂D̃`

Proposition 4.1 (ii) for `α = 1`, and `∂̄M = M∂̄_b`; see `blueprint/M12_Boundary.md`, section 8.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F G : Form (n + 1)} {φ : (Fin (n + 1) → ℂ) → ℂ}

/-- `-ρ |f|² + |∂̄ρ ∧ f|²` is controlled by the integrand of the norm of `L²_1`. -/
theorem exists_sq_norm_le_density (hρ : IsDefining ρ) :
    ∃ C, ∀ z ∈ dom ρ, ∀ (f : Form n) (J : Finset (Fin n)),
      -ρ z * ‖f J z‖ ^ 2 + ‖tang ρ f z J‖ ^ 2 ≤ C * ‖density ρ 1 f f z‖ := by
  sorry

/-! ## Cutting off at the boundary -/

/-- `∂̄(∂̄ρ ∧ u) = -∂̄ρ ∧ ∂̄u`. -/
theorem isWeakDbar_wedge_dbarRho (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hv : ∀ J, LocallyIntegrableOn (v J) (dom ρ)) :
    IsWeakDbar (dom ρ) (fun J z ↦ tang ρ u z J) (fun J z ↦ -tang ρ v z J) := by
  sorry

/-- `∂̄u = v` can be tested with a function `Φ`, smooth in `D`, without compact support, provided
that `(∂̄ρ ∧ u) Φ = O(-ρ)` in `L¹`. -/
theorem IsWeakDbar.integral_mul_eq (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ (dom ρ)) (J : Finset (Fin n))
    (h1 : IntegrableOn (fun z ↦ v J z * Φ z) (dom ρ))
    (h2 : IntegrableOn (fun z ↦ wedge (fun j ↦ dzbar j Φ z) (u · z) J) (dom ρ))
    {k : (Fin n → ℂ) → ℝ} (hk : IntegrableOn k (dom ρ))
    (h3 : ∀ z ∈ dom ρ, ‖tang ρ u z J * Φ z‖ ≤ -ρ z * k z) :
    ∫ z in dom ρ, v J z * Φ z =
      -∫ z in dom ρ, wedge (fun j ↦ dzbar j Φ z) (u · z) J := by
  sorry

/-! ## Integrals over the circles `|w|² = -ρ(z)` -/

/-- The integral of `φ` over the circle `{(z, w) : |w|² = -ρ(z)}`, with respect to `dθ/2`. -/
def circPush (ρ : (Fin n → ℂ) → ℝ) (φ : (Fin (n + 1) → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  Real.pi * ∫ τ, φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure

theorem contDiffOn_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (circPush ρ φ) (dom ρ) := by
  sorry

theorem exists_norm_circPush_le (hρ : IsDefining ρ) (hφ : Continuous φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ φ z‖ ≤ C := by
  sorry

/-- `∫ w φ dθ/2 = O(-ρ)`. -/
theorem exists_norm_circPush_mul_last_le (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ (fun x ↦ x (Fin.last n) * φ x) z‖ ≤ C * -ρ z := by
  sorry

/-- `∂̄ ∫ φ dθ/2 = ∫ ∂̄_z φ dθ/2` modulo `∂̄ρ`. -/
theorem exists_dzbar_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : ∃ R : ℂ, ∀ j, dzbar j (circPush ρ φ) z =
      circPush ρ (dzbar (Fin.castSucc j) φ) z - R * dbarRho ρ z j := by
  sorry

/-- `∂̄ ∫ w φ dθ/2 = ∫ w ∂̄_z φ dθ/2 - ∂̄ρ ∫ ∂φ/∂w̄ dθ/2`. -/
theorem dzbar_circPush_mul_last (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    dzbar j (circPush ρ fun x ↦ x (Fin.last n) * φ x) z =
      circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z -
        dbarRho ρ z j * circPush ρ (dzbar (Fin.last n) φ) z := by
  sorry

/-! ## Proposition 4.1 (ii) -/

/-- `∂̄f = g` in `D` implies `∂̄_b f̃|_b = g̃|_b`. -/
theorem isWeakDbarB_lift (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) : IsWeakDbarB (rhoUp ρ) (lift f) (lift g) := by
  sorry

/-- `∂̄_b F = G` implies `∂̄MF = MG`. -/
theorem isWeakDbar_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) (hG : MemL2B (rhoUp ρ) G)
    (h : IsWeakDbarB (rhoUp ρ) F G) : IsWeakDbar (dom ρ) (opMB ρ F) (opMB ρ G) := by
  sorry

/-- **Proposition 4.1 (ii)** for the boundary. -/
theorem prop41_ii_one (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g) :
    IsWeakDbarB (rhoUp ρ) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g := by
  refine ⟨fun h ↦ ?_, isWeakDbarB_lift hρ hf hg⟩
  have := isWeakDbar_opMB hρ ((prop41_i_mem_one hρ).2 hf) ((prop41_i_mem_one hρ).2 hg) h
  rwa [opMB_lift, opMB_lift] at this

end CH
