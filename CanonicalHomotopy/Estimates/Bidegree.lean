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
  sorry

/-- `K_α` maps `(p,q+1)`-forms to `(p,q)`-forms. -/
theorem IsBidegree.opK (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree p (q + 1) f) :
    IsBidegree p q (opK α f) := by
  sorry

theorem IsBidegree.pqConj (h : IsBidegree p q f) : IsBidegree q p (pqConj f) := by
  sorry

/-- `K̄_α` maps `(p+1,q)`-forms to `(p,q)`-forms. -/
theorem IsBidegree.opKbar (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree (p + 1) q f) :
    IsBidegree p q (opKbar α f) := by
  sorry

end CH
