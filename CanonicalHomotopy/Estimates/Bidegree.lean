/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

/-!
# The bidegree of `K_α f` (task T6)
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH

variable {n p q : ℕ} {α : ℝ} {f : PQForm n}

theorem kernelInt_eq_zero_of_card {I J : Finset (Fin n)} (h : #I ≠ #J + 1)
    (ζ z : Fin n → ℂ) : kernelInt α J ζ z I = 0 := by
  have hb : ∀ K : Finset (Fin n), #K ≠ #J → basisForm J K = 0 := fun K hK ↦
    Pi.single_eq_of_ne (fun e ↦ hK (congrArg card e)) _
  have hw (a : Fin n → ℂ) : wedge a (basisForm J) I = 0 :=
    CH.Kernel.wedge_eq_zero_of_card hb h
  have h3 (a b c : Fin n → ℂ) : wedge a (wedge b (contract c (basisForm J))) I = 0 := by
    rcases eq_or_ne #J 0 with h0 | h0
    · have : contract c (basisForm J) = 0 := by
        ext K
        refine sum_eq_zero fun j hj ↦ ?_
        rw [hb _ (by rw [card_insert_of_notMem (by simpa using hj), h0]; omega), mul_zero]
      simp [this, wedge]
    · have hc : ∀ K : Finset (Fin n), #K ≠ #J - 1 → contract c (basisForm J) K = 0 := fun K hK ↦
        CH.Kernel.contract_eq_zero_of_card hb (by omega)
      exact CH.Kernel.wedge_eq_zero_of_card (q := #J - 1 + 1)
        (fun K hK ↦ CH.Kernel.wedge_eq_zero_of_card hc hK) (by omega)
  simp only [kernelInt, Pi.smul_apply, Pi.add_apply, hw, h3, smul_zero, add_zero]

/-- `opK` vanishes on the closed ball where the kernel operator vanishes identically. -/
private theorem opK_apply_eq_zero (hα : 0 < α) (hf : PQSmooth f) {I J : Finset (Fin n)}
    (h : ∀ z, opKInt α (mask (f I)) J z = 0) (z : Fin n → ℂ) : opK α f I J z = 0 := by
  by_cases hz : z ∈ closure (dom (rhoBall n))
  swap
  · simp [opK, hz]
  have hm : SmoothUpTo (rhoBall n) (mask (f I)) := fun K ↦ by
    by_cases hK : K = ∅
    · exact (contDiffOn_const (c := (0 : ℂ))).congr fun _ _ ↦ by simp [mask, hK]
    · exact (hf I K).congr fun _ _ ↦ by simp [mask, hK]
  have hae := IsCanonical.ae_eq (isDefining_rhoBall n) hα
    (isCanonical_opK hα hf.pqBall I) (theorem51_interior hα hm (mask_empty _)) J
  have hc : ContinuousOn (opK α f I J) (closure (dom (rhoBall n))) :=
    (pqSmooth_opK α f I J).continuousOn
  have h0 : EqOn (opK α f I J) 0 (dom (rhoBall n)) :=
    Measure.eqOn_open_of_ae_eq (hae.trans (ae_of_all _ h)) isOpen_dom_ball
      (hc.mono subset_closure) continuousOn_const
  exact h0.of_subset_closure hc continuousOn_const subset_closure Subset.rfl hz

/-- `K_α` maps `(p,q+1)`-forms to `(p,q)`-forms. -/
theorem IsBidegree.opK (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree p (q + 1) f) :
    IsBidegree p q (opK α f) := by
  intro I J hIJ
  funext z
  refine opK_apply_eq_zero hα hf (fun w ↦ ?_) z
  by_cases hJ : J = Finset.univ
  · simp [opKInt, hJ]
  rw [Kernel.opKInt_eq hJ]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ζ ↦ ?_)
  -- every product in the pointwise inner product vanishes
  suffices Kernel.ballInner ζ (mask (f I) · ζ)
      (fun K ↦ conj (kernelInt α J ζ w K)) = 0 by
    rw [Kernel.iInt, this, mul_zero, Pi.zero_apply]
  rcases ne_or_eq #I p with hI | hI
  · have h0 (K : Finset (Fin n)) : mask (f I) K ζ = 0 := by simp [mask, h I K (Or.inl hI)]
    simp [Kernel.ballInner, wedge, h0]
  have hJq : #J ≠ q := hIJ.resolve_left (not_not.2 hI)
  have hu : ∀ K : Finset (Fin n), #K ≠ q + 1 → mask (f I) K ζ = 0 := fun K hK ↦ by
    simp [mask, h I K (Or.inr hK)]
  have hk : ∀ K : Finset (Fin n), #K ≠ #J + 1 → conj (kernelInt α J ζ w K) = 0 := fun K hK ↦ by
    rw [kernelInt_eq_zero_of_card hK, map_zero]
  have h1 (K : Finset (Fin n)) : mask (f I) K ζ * conj (conj (kernelInt α J ζ w K)) = 0 := by
    by_cases hK : #K = q + 1
    · rw [hk K (by omega), map_zero, mul_zero]
    · rw [hu K hK, zero_mul]
  have h2 (K : Finset (Fin n)) : wedge ζ (mask (f I) · ζ) K *
      conj (wedge ζ (fun L ↦ conj (kernelInt α J ζ w L)) K) = 0 := by
    by_cases hK : #K = q + 2
    · rw [CH.Kernel.wedge_eq_zero_of_card (a := ζ) hk (J := K) (by omega), map_zero, mul_zero]
    · rw [CH.Kernel.wedge_eq_zero_of_card (a := ζ) hu (J := K) (by omega), zero_mul]
  simp only [Kernel.ballInner, h1, h2, sum_const_zero, mul_zero, add_zero]

theorem IsBidegree.pqConj (h : IsBidegree p q f) : IsBidegree q p (pqConj f) := by
  intro I J hIJ
  funext z
  simp [CH.pqConj, h J I (hIJ.symm.imp id id)]

/-- `K̄_α` maps `(p+1,q)`-forms to `(p,q)`-forms. -/
theorem IsBidegree.opKbar (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree (p + 1) q f) :
    IsBidegree p q (opKbar α f) := by
  exact IsBidegree.pqConj (IsBidegree.opK hα hf.conjugate (IsBidegree.pqConj h))

end CH
