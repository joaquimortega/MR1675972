/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Core

/-!
# Theorem 5.1, the boundary kernel

The formula (5.2) for the tangential boundary values of the canonical solution, in terms of the
kernel `kernelBdry`.
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH

open Kernel

variable {n q : ℕ} {α : ℝ} {f u : Form n}

namespace Kernel

variable {z ω ζ : Fin n → ℂ}

theorem conj_wedge_basisForm (z : Fin n → ℂ) (J I : Finset (Fin n)) :
    conj (wedge (fun j ↦ conj (z j)) (basisForm J) I) = wedge z (basisForm J) I := by
  simp only [wedge, map_sum, map_mul, conj_sgn, Complex.conj_conj]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  by_cases h : I.erase j = J <;> simp [basisForm, h]

/-- The conjugate of the kernel (5.2) is `κ`. -/
theorem conj_kernelBdry (J I : Finset (Fin n)) (h : 0 < (1 - bdot ζ z).re) :
    conj (kernelBdry α J ζ z I) = kappa α #J z (basisForm J) I ζ := by
  have h1 := congrArg conj (conj_scalarG (expM n α #J) (#J + 1) z ζ h)
  rw [Complex.conj_conj] at h1
  simp only [kernelBdry, Pi.smul_apply, smul_eq_mul, map_mul, conj_wedge_basisForm, kappa]
  congr 1
  rw [h1, Complex.cpow_neg, ← mul_inv, div_eq_mul_inv, map_mul, map_inv₀, map_inv₀, cst, expM,
    Complex.conj_ofReal]

theorem opKBdry_eq (hz : nsq z ≤ 1) {J : Finset (Fin n)} (hJ : J ≠ Finset.univ) :
    opKBdry α f J z = ip (rhoBall n) α f (kappa α #J z (basisForm J)) := by
  rw [opKBdry, ite_eq_right hJ, pairing]
  refine ip_congr_ae (fun _ ↦ .rfl) fun I ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
  exact conj_kernelBdry J I (re_pos' (mem_dom_iff.1 hζ) hz)

theorem contract_basisForm (a : Fin n → ℂ) (J : Finset (Fin n)) :
    contract a (basisForm J) = ∑ j ∈ J, (sgn j J * a j) • basisForm (J.erase j) := by
  ext I
  rw [contract, Finset.sum_apply]
  by_cases h : ∃ j ∈ J, I = J.erase j
  · obtain ⟨j, hj, rfl⟩ := h
    rw [sum_eq_single_of_mem j (by simp) fun k _ hkj ↦ ?_,
      sum_eq_single_of_mem j hj fun k _ hkj ↦ ?_]
    · simp [basisForm, insert_erase hj]
    · have : J.erase j ≠ J.erase k := fun h ↦ by
        have h1 : j ∈ J.erase k := mem_erase.2 ⟨hkj.symm, hj⟩
        rw [← h] at h1
        simp at h1
      simp [basisForm, this]
    · have : insert k (J.erase j) ≠ J := fun h ↦ by
        have h1 : j ∈ insert k (J.erase j) := by rw [h]; exact hj
        simp [hkj.symm] at h1
      simp [basisForm, this]
  · rw [sum_eq_zero fun k hk ↦ ?_, sum_eq_zero fun k hk ↦ ?_]
    · have : I ≠ J.erase k := fun h' ↦ h ⟨k, hk, h'⟩
      simp [basisForm, this]
    · have : insert k I ≠ J := fun h' ↦ h ⟨k, by rw [← h']; simp, by
        rw [← h', erase_insert (by simpa using hk)]⟩
      simp [basisForm, this]

theorem kInt_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (T : ι → Finset (Fin n) → ℂ)
    (ζ : Fin n → ℂ) : kInt α q f z (∑ i ∈ s, c i • T i) ζ =
      ∑ i ∈ s, conj (c i) * kInt α q f z (T i) ζ := by
  have h : wedge z (∑ i ∈ s, c i • T i) = ∑ i ∈ s, c i • wedge z (T i) := by
    ext J
    simp only [wedge, Finset.sum_apply, mul_sum, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp only [kInt, h, ballInner_sum, ballInner_smul, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

/-- `(ω ∧ K_α f(ω))_{J'}` for the operator with kernel (5.2) is the pairing with `κ`. -/
theorem wedge_opKBdry (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    {J' : Finset (Fin n)} (hJ' : #J' = q + 1) :
    wedge ω (opKBdry α f · ω) J' = ip (rhoBall n) α f
      (kappa α q ω (contract (fun j ↦ conj (ω j)) (basisForm J'))) := by
  have hI := fun T ↦ integrableOn_kInt (q := q) hα hm hf hω T
  rw [ip_kappa_eq, contract_basisForm]
  simp_rw [kInt_sum]
  rw [integral_finsetSum _ fun j _ ↦ (hI _).const_mul _, wedge]
  refine sum_congr rfl fun j hj ↦ ?_
  have h1 : #(J'.erase j) = q := by rw [card_erase_of_mem hj, hJ', Nat.add_sub_cancel]
  have h2 : J'.erase j ≠ Finset.univ := fun h ↦ by
    have := h ▸ Finset.mem_univ j
    simp at this
  rw [integral_const_mul, ← ip_kappa_eq, opKBdry_eq hω.le h2, h1, map_mul, conj_sgn,
    Complex.conj_conj]

end Kernel

/-- **Theorem 5.1 (5.2)**: at boundary points the complex tangential part of `K_α f` is given by
the kernel (5.2). Here `u` is the representative of `K_α f` that is smooth up to the boundary; it
exists by Theorem 5.2. The print has `α ≥ 0`; `α > 0` is necessary (NOTEBOOK N-54). -/
theorem theorem51_boundary (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) {z : Fin n → ℂ}
    (hz : rhoBall n z = 0) : wedge z (u · z) = wedge z (opKBdry α f · z) := by
  have hω : Kernel.nsq z = 1 := by rw [rhoBall_eq] at hz; linarith
  have hcl : closure (dom (rhoBall n)) = {ζ | Kernel.nsq ζ ≤ 1} := by
    ext ζ; exact mem_closure_dom_iff
  have hfc : ∀ J, ContinuousOn (f J) {ζ | Kernel.nsq ζ ≤ 1} := fun J ↦ hcl ▸ (hf J).continuousOn
  choose M hM using fun J ↦ isCompact_closedBall.exists_bound_of_continuousOn (hfc J)
  have hb : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ ∑ I, |M I| := fun J ζ hζ ↦
    ((hM J ζ (dom_subset hζ)).trans (le_abs_self _)).trans
      (single_le_sum (f := fun I ↦ |M I|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ J))
  ext J'
  rcases hJ : #J' with _ | q
  · rw [card_eq_zero.1 hJ]
    simp [wedge]
  · rw [wedge_boundary_eq hα h hb (fun J ↦ hcl ▸ (hu J).continuousOn) hω hJ,
      wedge_opKBdry hα h.2.2.choose_spec.1.1.aestronglyMeasurable hb hω hJ]

end CH
