/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

/-!
# The surface measure of the sphere (task T4)

The total mass, and `2ℓ ∫ (1-|z|²)^{ℓ-1} F dm → ∫ F dσ` as `ℓ → 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ}

/-- `z ↦ z/|z|`, Euclidean length; `0 ↦ 0`. -/
noncomputable def proj (z : Fin n → ℂ) : Fin n → ℂ := ((√(nsq z))⁻¹ : ℝ) • z

theorem sphereMeasure_eq (n : ℕ) : sphereMeasure n =
    (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map proj := rfl

theorem measurable_proj : Measurable (proj (n := n)) := by
  sorry

theorem nsq_proj {z : Fin n → ℂ} (hz : z ≠ 0) : nsq (proj z) = 1 := by
  sorry

theorem proj_smul {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) : proj (t • z) = proj z := by
  sorry

theorem volume_real_ball (n : ℕ) :
    volume.real (dom (rhoBall n)) = Real.pi ^ n / n.factorial := by
  sorry

theorem ae_sphereMeasure (hn : 0 < n) : ∀ᵐ z ∂sphereMeasure n, nsq z = 1 := by
  sorry

theorem integral_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    ∫ z, F z ∂sphereMeasure n = 2 * n * ∫ z in dom (rhoBall n), F (proj z) := by
  sorry

theorem integrable_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Integrable F (sphereMeasure n) := by
  sorry

/-- Radial and angular variables are independent. -/
theorem integral_radial_mul (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z) =
      n.factorial * Real.Gamma ℓ / Real.Gamma (n + ℓ) * ∫ z in dom (rhoBall n), F (proj z) := by
  sorry

theorem tendsto_integral_radial_sub (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n),
      (1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z))) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- The measures `2ℓ (1 - |z|²)^{ℓ-1} dm` tend to the surface measure. -/
theorem tendsto_integral_sphereMeasure (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F z)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂sphereMeasure n)) := by
  sorry

end CH.Kernel

namespace CH

/-- The area of the unit sphere of `ℂⁿ`. -/
theorem sphereMeasure_univ {n : ℕ} (hn : 0 < n) :
    sphereMeasure n Set.univ = ENNReal.ofReal (2 * Real.pi ^ n / (n - 1).factorial) := by
  sorry

end CH
