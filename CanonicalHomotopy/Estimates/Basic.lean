/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel
public import CanonicalHomotopy.DDbar
public import CanonicalHomotopy.InteriorKernel
public import CanonicalHomotopy.Remarks
public import CanonicalHomotopy.Estimates.Defs

/-!
# Auxiliary definitions for the estimates (6.6)–(6.9)

Not used in the main statements.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ}

theorem neg_rhoBall (z : Fin n → ℂ) : -rhoBall n z = 1 - nsq z := by
  rw [rhoBall_eq]; ring

/-- `B_z(v,v) = s|v|² + |z ∧ v|²`, the square of the norm of `Ω` on `(0,q)`-forms. -/
def nrmSq (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ :=
  (1 - nsq z) * ∑ J, ‖v J‖ ^ 2 + ∑ J, ‖wedge z v J‖ ^ 2

/-- The norm of `Ω` on `(0,q)`-forms at `z`. -/
def nrm (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ := √(nrmSq z v)

/-- The tensor norm squared with the `dz_I`-part measured at `z` and the `dz̄_J`-part at `ζ`. -/
def mixNrmSq (z ζ : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) : ℝ :=
  (1 - nsq z) * ∑ I, nrmSq ζ (F I) +
    ∑ I, nrmSq ζ fun J ↦ wedge (fun j ↦ conj (z j)) (F · J) I

/-- The majorant `r^{α-1-κ} |A|^{1/2+κ-n-α} d^{1-2n}` of the kernel of `K_α`; `κ = 0` for
`(0,q)`-forms and `κ = 1/2` for `(p,q)`-forms. It is `0` for `ζ = z`. -/
def kMaj (n : ℕ) (α κ : ℝ) (ζ z : Fin n → ℂ) : ℝ :=
  (1 - nsq ζ) ^ (α - 1 - κ) * ‖1 - bdot ζ z‖ ^ (1 / 2 + κ - n - α) *
    (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)

/-- The integrand of `opKInt α f J z` as a covector, with the value `0` for `J = univ`. -/
def kVec (α : ℝ) (f : Form n) (z ζ : Fin n → ℂ) (J : Finset (Fin n)) : ℂ :=
  if J = Finset.univ then 0 else iInt α f z J ζ

/-- `G_z g = s g + z̄ ⌟ (z ∧ g)`; `B_z(u,g) = ⟨u, G_z g⟩`. -/
def opG (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  ((1 - nsq z : ℝ) : ℂ) • g + contract (fun j ↦ conj (z j)) (wedge z g)

/-- `K_α` is the integral operator with kernel (5.3), for all `α > 0`; `mask` removes the component
of degree `0`. -/
theorem opK_ae_eq_opKInt {α : ℝ} {f : PQForm n} (hα : 0 < α) (hf : PQSmooth f)
    (I J : Finset (Fin n)) :
    opK α f I J =ᵐ[volume.restrict (dom (rhoBall n))] opKInt α (mask (f I)) J := by
  have hs : SmoothUpTo (rhoBall n) (mask (f I)) := fun J ↦ by
    by_cases hJ : J = ∅
    · simp only [mask, hJ, ite_true]
      exact contDiffOn_const (c := (0 : ℂ))
    · simpa [mask, hJ] using hf I J
  exact (isCanonical_opK hα hf.pqBall I).ae_eq (isDefining_rhoBall n) hα
    (theorem51_interior hα hs (mask_empty _)) J

end CH.Kernel
