/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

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

/-- The discs `{(z, w) : |w|² ≤ -ρ(z)}` over the closure of `D` are in the closure of `D̃`. -/
theorem snoc_mem_closure_dom (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    {w : ℂ} (hw : ‖w‖ ^ 2 ≤ -ρ z) :
    (Fin.snoc z w : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
  sorry

/-- The means `∫∫ τ^m c(z, √(λ(-ρ(z))) τ) dθ/2π dκ(λ)`, `m ∈ ℤ`; for `m < 0`, `τ^m = τ̄^{-m}` on the
circle. -/
def discMean (ρ : (Fin n → ℂ) → ℝ) (κ : Measure ℝ) (m : ℤ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ q : ℝ × ℂ, q.2 ^ m * c (Fin.snoc z ((√(q.1 * -ρ z) : ℂ) * q.2)) ∂κ.prod circleMeasure

/-- The measure that appears in the derivative with respect to `-ρ`: the image of
`(λ/2) dκ(λ) ⊗ ds` under `(λ, s) ↦ s² λ`. -/
def nextMeasure (κ : Measure ℝ) : Measure ℝ :=
  ((κ.withDensity fun l ↦ ENNReal.ofReal (l / 2)).prod (volume.restrict (Ioc (0 : ℝ) 1))).map
    fun q ↦ q.2 ^ 2 * q.1

theorem isFiniteMeasure_nextMeasure {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) :
    IsFiniteMeasure (nextMeasure κ) ∧ ∀ᵐ l ∂nextMeasure κ, l ∈ Icc (0 : ℝ) 1 := by
  sorry

theorem continuousOn_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) (m : ℤ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContinuousOn c (closure (dom (rhoUp ρ)))) :
    ContinuousOn (discMean ρ κ m c) (closure (dom ρ)) := by
  sorry

/-- The derivative within the closure of `D̃` in the direction `v`. -/
def dirWithin (ρ : (Fin n → ℂ) → ℝ) (v : Fin (n + 1) → ℂ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (x : Fin (n + 1) → ℂ) : ℂ :=
  fderivWithin ℝ c (closure (dom (rhoUp ρ))) x v

/-- `∂/∂w` and `∂/∂w̄` within the closure of `D̃`. -/
def dwWithin (ρ : (Fin n → ℂ) → ℝ) (c : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  (dirWithin ρ (Pi.single (Fin.last n) 1) c x -
    Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c x) / 2

@[inherit_doc dwWithin]
def dwbarWithin (ρ : (Fin n → ℂ) → ℝ) (c : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  (dirWithin ρ (Pi.single (Fin.last n) 1) c x +
    Complex.I * dirWithin ρ (Pi.single (Fin.last n) Complex.I) c x) / 2

/-- The coefficient of `d(-ρ)` in the derivative of `discMean`. -/
def rhoDeriv (ρ : (Fin n → ℂ) → ℝ) (κ : Measure ℝ) (m : ℤ) (c : (Fin (n + 1) → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  discMean ρ (nextMeasure κ) (m + 2) (dwWithin ρ (dwWithin ρ c)) z +
    2 * discMean ρ (nextMeasure κ) m (dwWithin ρ (dwbarWithin ρ c)) z +
    discMean ρ (nextMeasure κ) (m - 2) (dwbarWithin ρ (dwbarWithin ρ c)) z

/-- For even `m` the mean of a smooth function is differentiable up to the boundary, and its
derivative is a combination of means of the same kind. -/
theorem hasFDerivWithinAt_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivWithinAt (discMean ρ κ m c) L (closure (dom ρ)) z ∧
      ∀ v, L v = discMean ρ κ m (dirWithin ρ (Fin.snoc v 0) c) z -
        (fderiv ℝ ρ z v : ℂ) * rhoDeriv ρ κ m c z := by
  sorry

/-- Whitney's theorem on even functions, in the form needed here. -/
theorem contDiffOn_discMean (hρ : IsDefining ρ) {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1) {m : ℤ} (hm : Even m) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ContDiffOn ℝ ∞ (discMean ρ κ m c) (closure (dom ρ)) := by
  sorry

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
