/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Definitions for the estimates (6.6)–(6.9)

The definitions that occur in the statements of (6.6)–(6.9) and of Proposition 6.4: the norm of a
`(p,q)`-form in the metric `Ω` of the ball, the volume of `Ω` and the surface measure of the
sphere.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH

variable {n : ℕ}

/-- The square of the norm at `z`, for the metric `Ω` of the ball, of the form with coefficients
`F I J` of `dz̄_J ∧ dz_I`: with `s = 1 - |z|²` and Euclidean norms on the right,
`s² |F|² + s (|∂|z|² ∧ F|² + |∂̄|z|² ∧ F|²) + |∂|z|² ∧ ∂̄|z|² ∧ F|²`.
Its square root is comparable to the expression displayed after (6.9). It is the tensor product of
the norms of `Ω` on `(p,0)`- and on `(0,q)`-forms; see `CH.Kernel.nrmSq_eq_formInner`. -/
def pqNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) : ℝ :=
  (-rhoBall n z) ^ 2 * ∑ I, ∑ J, ‖F I J‖ ^ 2 +
  -rhoBall n z * (∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (F · J) I‖ ^ 2 +
    ∑ I, ∑ J, ‖wedge z (F I) J‖ ^ 2) +
  ∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (fun I' ↦ wedge z (F I') J) I‖ ^ 2

/-- The norm `|f|` at `z` of a `(p,q)`-form, for the metric `Ω` of the ball. -/
def pqNrm (f : PQForm n) (z : Fin n → ℂ) : ℝ := √(pqNrmSq z fun I J ↦ f I J z)

/-- The volume `dV = Ωⁿ/n!` of the ball, `2ⁿ/(1 - |z|²)` times Lebesgue measure. -/
def omegaVolume (n : ℕ) : Measure (Fin n → ℂ) :=
  (volume.restrict (dom (rhoBall n))).withDensity fun z ↦ ENNReal.ofReal (2 ^ n / -rhoBall n z)

/-- The surface measure of the unit sphere of `ℂⁿ`, `n ≥ 1`: `2n` times the image of Lebesgue
measure on the unit ball under `z ↦ z/|z|`, `|z|` the Euclidean length. This is the definition of
`MeasureTheory.Measure.toSphere`, which cannot be used here because the norm of `Fin n → ℂ` is not
Euclidean. The total mass is `2πⁿ/(n-1)!`; see `CH.sphereMeasure_univ`. -/
def sphereMeasure (n : ℕ) : Measure (Fin n → ℂ) :=
  (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map
    fun z ↦ ((√(∑ j, ‖z j‖ ^ 2))⁻¹ : ℝ) • z

end CH
