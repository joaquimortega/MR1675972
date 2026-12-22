/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Norm

/-!
# The kernel (5.3) in the metric `Ω` (task T2)

A bound that is uniform up to the boundary, in the norms of `Ω` at `ζ` and at `z`. It holds for the
sum of the three terms of (5.3) and is false for the first two terms separately.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ} {α κ : ℝ} {z ζ : Fin n → ℂ}

/-! ### Geometry -/

/-- `|ζ - z|² ≤ 4 (1 - |a|²) |A|`. -/
theorem nsq_sub_le_mul (hζ : nsq ζ < 1) (hz : nsq z < 1) :
    nsq (ζ - z) ≤ 4 * (1 - absASq ζ z) * ‖1 - bdot ζ z‖ := by
  sorry

/-- `ξ = z - (s/Ā) ζ` satisfies `|ξ ∧ g| ≤ √2 d |g|_z`. -/
theorem sum_norm_xi_wedge_sq_le (hζ : nsq ζ < 1) (hz : nsq z < 1) (g : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge (z - (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹) • ζ) g J‖ ^ 2 ≤
      2 * (1 - absASq ζ z) * nrmSq z g := by
  sorry

/-! ### The kernel -/

/-- The bracket of (5.3) applied to `G_z g`. -/
noncomputable def brk (α : ℝ) (q : ℕ) (ζ z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  (jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) • wedge z g -
    ((jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ) *
      (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹)) • wedge ζ g

/-- The kernel (5.3), summed against `G_z g`, collapses to two terms. -/
theorem sum_opG_mul_conj_kernelInt (hζ : nsq ζ < 1) (hz : nsq z < 1) {q : ℕ}
    {g : Finset (Fin n) → ℂ} (hg : ∀ J, #J ≠ q → g J = 0) (I : Finset (Fin n)) :
    ∑ J, opG z g J * conj (kernelInt α J ζ z I) =
      cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ *
        brk α q ζ z g I := by
  sorry

theorem exists_abs_jacobi_sub_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 →
    |jacobiAt (n - q - 1) (α - 1) (-n) t| ≤ C ∧ |jacobiAt (n - q - 1) α (-n) t| ≤ C ∧
      |jacobiAt (n - q - 1) (α - 1) (-n) t - jacobiAt (n - q - 1) α (-n) t| ≤ C * (1 - t) := by
  sorry

theorem exists_nrm_brk_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (ζ z : Fin n → ℂ)
    (g : Finset (Fin n) → ℂ), nsq ζ < 1 → nsq z < 1 →
      nrm ζ (brk α q ζ z g) ≤ C * √(1 - absASq ζ z) * √‖1 - bdot ζ z‖ * nrm z g := by
  sorry

/-- The kernel estimate for `(0,q)`-forms. -/
theorem exists_nrm_kVec_le (n : ℕ) (hα : 0 < α) : ∃ C, 0 ≤ C ∧ ∀ (f : Form n)
    (ζ z : Fin n → ℂ), nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
      nrm z (kVec α f z ζ) ≤ C * kMaj n α 0 ζ z * nrm ζ (f · ζ) := by
  sorry

/-! ### `(p,q)`-forms -/

/-- Transport of the `dz_I`-part from `ζ` to `z`; it replaces the commutator of the paper. -/
theorem mixNrmSq_le (hζ : nsq ζ < 1) (hz : nsq z < 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    mixNrmSq z ζ F ≤ 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * pqNrmSq ζ F := by
  sorry

/-- The kernel estimate for `(p,q)`-forms, pointwise. -/
theorem exists_sqrt_pqNrmSq_kVec_le (n : ℕ) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) → ∀ ζ z : Fin n → ℂ,
      nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
        √(pqNrmSq z fun I ↦ kVec α (f I) z ζ) ≤ C * kMaj n α κ ζ z * pqNrm f ζ := by
  sorry

theorem aestronglyMeasurable_kVec {f : Form n}
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hz : nsq z < 1) (J : Finset (Fin n)) :
    AEStronglyMeasurable (fun ζ ↦ kVec α f z ζ J) (volume.restrict (dom (rhoBall n))) := by
  sorry

theorem opKInt_eq_integral_kVec (α : ℝ) (f : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    opKInt α f J z = ∫ ζ in dom (rhoBall n), kVec α f z ζ J := by
  by_cases hJ : J = Finset.univ
  · simp [opKInt, kVec, hJ]
  · simp [opKInt_eq hJ, kVec, hJ]

/-- The kernel estimate (2) for `(p,q)`-forms. -/
theorem exists_pqNrm_opKInt_le (hn : 0 < n) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∀ z, nsq z < 1 → ENNReal.ofReal (pqNrm (fun I ↦ opKInt α (f I)) z) ≤
        ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal (C * kMaj n α κ ζ z * pqNrm f ζ) := by
  obtain ⟨C, hC, h⟩ := exists_sqrt_pqNrmSq_kVec_le n hα hκ
  refine ⟨C, hC, fun f hf hm z hz ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [pqNrm, opKInt_eq_integral_kVec]
  refine (ofReal_sqrt_pqNrmSq_integral_le hz (W := fun ζ I J ↦ kVec α (f I) z ζ J)
    fun I J ↦ aestronglyMeasurable_kVec (hm I) hz J).trans (lintegral_mono_ae ?_)
  have h1 : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ≠ z :=
    ae_restrict_of_ae (Measure.ae_ne volume z)
  filter_upwards [ae_restrict_mem measurableSet_dom, h1] with ζ hζ hne
  exact ENNReal.ofReal_le_ofReal (h f hf ζ z (mem_dom_iff.1 hζ) hz hne)

end CH.Kernel
