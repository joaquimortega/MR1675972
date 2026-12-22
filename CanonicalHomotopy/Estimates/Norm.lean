/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

/-!
# The norm of `Ω` on forms (task T1)
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ} {z ζ : Fin n → ℂ} {u v w g : Finset (Fin n) → ℂ}
  {F G : Finset (Fin n) → Finset (Fin n) → ℂ} {f f' : PQForm n}

/-! ### `(0,q)`-forms -/

theorem nrmSq_nonneg (hz : nsq z ≤ 1) (v : Finset (Fin n) → ℂ) : 0 ≤ nrmSq z v := by
  sorry

theorem ofReal_nrmSq (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = ballInner z v v := by
  sorry

/-- `nrm` is the norm of `Ω`. -/
theorem nrmSq_eq_formInner (hz : z ∈ dom (rhoBall n)) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = formInner (omegaMatrix (rhoBall n) z)⁻¹ v v := by
  sorry

theorem norm_ballInner_le_nrm (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    ‖ballInner z v w‖ ≤ nrm z v * nrm z w := by
  sorry

theorem nrm_add_le (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    nrm z (v + w) ≤ nrm z v + nrm z w := by
  sorry

theorem nrm_smul (c : ℂ) (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    nrm z (c • v) = ‖c‖ * nrm z v := by
  sorry

/-- The Euclidean length of `a ∧ v`. -/
theorem sum_norm_wedge_sq_le (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge a v J‖ ^ 2 ≤ nsq a * ∑ J, ‖v J‖ ^ 2 := by
  sorry

/-! ### The operator `G_z` -/

theorem ballInner_eq_sum_opG (z : Fin n → ℂ) (u g : Finset (Fin n) → ℂ) :
    ballInner z u g = ∑ J, u J * conj (opG z g J) := by
  sorry

theorem wedge_opG (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) : wedge z (opG z g) = wedge z g := by
  sorry

/-- `s G g + z ∧ (z̄ ⌟ G g) = s g`. -/
theorem smul_opG_add_wedge (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    ((1 - nsq z : ℝ) : ℂ) • opG z g + wedge z (contract (fun j ↦ conj (z j)) (opG z g)) =
      ((1 - nsq z : ℝ) : ℂ) • g := by
  sorry

theorem opG_eq_zero_of_card {q : ℕ} (hg : ∀ J, #J ≠ q → g J = 0) {J : Finset (Fin n)}
    (hJ : #J ≠ q) : opG z g J = 0 := by
  sorry

/-! ### `(p,q)`-forms -/

theorem pqNrmSq_eq_mixNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    pqNrmSq z F = mixNrmSq z z F := by
  sorry

theorem mixNrmSq_nonneg (hz : nsq z ≤ 1) (hζ : nsq ζ ≤ 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) : 0 ≤ mixNrmSq z ζ F := by
  sorry

/-- On `(0,q)`-forms the tensor norm is `nrm`, whatever the first point is. -/
theorem mixNrmSq_of_eq_zero (hF : ∀ I, I ≠ ∅ → F I = 0) (z ζ : Fin n → ℂ) :
    mixNrmSq z ζ F = nrmSq ζ (F ∅) := by
  sorry

/-- The norm of a complex conjugate form. -/
theorem pqNrm_pqConj (f : PQForm n) (z : Fin n → ℂ) : pqNrm (pqConj f) z = pqNrm f z := by
  sorry

theorem pqNrm_nonneg (f : PQForm n) (z : Fin n → ℂ) : 0 ≤ pqNrm f z := Real.sqrt_nonneg _

theorem pqNrm_smul (c : ℂ) (f : PQForm n) (z : Fin n → ℂ) :
    pqNrm (c • f) z = ‖c‖ * pqNrm f z := by
  sorry

theorem pqNrm_sub_le (hz : nsq z ≤ 1) (f f' : PQForm n) :
    pqNrm (f - f') z ≤ pqNrm f z + pqNrm f' z := by
  sorry

theorem continuousOn_pqNrm (hf : PQSmooth f) : ContinuousOn (pqNrm f) {z | nsq z ≤ 1} := by
  sorry

theorem aemeasurable_pqNrm
    (hf : ∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) :
    AEMeasurable (pqNrm f) (volume.restrict (dom (rhoBall n))) := by
  sorry

theorem integrableOn_rpow_mul_pqNrm {a : ℝ} (ha : -1 < a) (hf : PQSmooth f) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ a * pqNrm f z) (dom (rhoBall n)) := by
  sorry

/-- Minkowski's inequality for the norm at `z`. -/
theorem ofReal_sqrt_pqNrmSq_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hz : nsq z < 1) {W : X → Finset (Fin n) → Finset (Fin n) → ℂ}
    (hW : ∀ I J, AEStronglyMeasurable (fun x ↦ W x I J) μ) :
    ENNReal.ofReal √(pqNrmSq z fun I J ↦ ∫ x, W x I J ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal √(pqNrmSq z (W x)) ∂μ := by
  sorry

end CH.Kernel
