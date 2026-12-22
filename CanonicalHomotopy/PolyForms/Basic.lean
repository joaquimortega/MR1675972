/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms.BallMetric
public import CanonicalHomotopy.PolyForms.Gap
public import CanonicalHomotopy.PolyForms.Pev

/-!
# Polynomial Hodge theory on the ball

Forms with polynomial coefficients in `(z, z̄)`, and the operators `N_α`, `K_α`, `K*_α` and the
projections on them.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n q : ℕ} {α : ℝ} {f g h u : Form n}

/-- The form with polynomial coefficients. -/
def toForm (F : PForm n) : Form n := fun J ↦ pev (F J)

/-- The coefficients of `f` are polynomials in `(z, z̄)`. -/
def IsPoly (f : Form n) : Prop := ∃ F : PForm n, toForm F = f

/-- `□_α = ∂̄∂̄*_α + ∂̄*_α∂̄` in the ball. -/
def boxBall (α : ℝ) (f : Form n) : Form n := dbar (dbarStarBall α f) + dbarStarBall α (dbar f)

/-! ### The bridge between algebraic forms and forms -/

theorem toForm_injective : Function.Injective (toForm (n := n)) := by
  intro F G h
  refine funext fun J ↦ sub_eq_zero.1 (eq_zero_of_pev fun z _ ↦ ?_)
  have := congrFun (congrFun h J) z
  simp only [toForm, pev] at this ⊢
  rw [map_sub, this, sub_self]

theorem toForm_add (F G : PForm n) : toForm (F + G) = toForm F + toForm G := by
  ext J z; simp [toForm, pev]

theorem toForm_sub (F G : PForm n) : toForm (F - G) = toForm F - toForm G := by
  ext J z; simp [toForm, pev]

theorem toForm_smul (c : ℂ) (F : PForm n) : toForm (c • F) = c • toForm F := by
  ext J z; simp [toForm, pev]

theorem toForm_zero : toForm (0 : PForm n) = 0 := by
  ext J z; simp [toForm, pev]

theorem lieDz_toForm (j : Fin n) (F : PForm n) :
    lieDz j (toForm F) = toForm (PForm.der (.inl j) F) :=
  funext fun J ↦ dz_pev j (F J)

theorem dbar_toForm (F : PForm n) : dbar (toForm F) = toForm (PForm.dbarP F) := by
  ext J z
  rw [PForm.dbarP]
  simp only [dbar, toForm, dzbar_pev, FormAlg.P, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, PForm.der_apply, PForm.eps_apply]
  simp only [pev, map_sum]
  rw [← sum_subset (subset_univ J) fun j _ hj ↦ by simp [hj]]
  refine sum_congr rfl fun j hj ↦ ?_
  simp [hj]

theorem dstarP_apply (F : PForm n) (J : Finset (Fin n)) : PForm.dstarP α F J =
    ∑ j ∈ Jᶜ, sgn j J • (-MvPolynomial.pderiv (.inl j) (F (insert j J)) +
      MvPolynomial.X (.inr j) * (∑ k, MvPolynomial.X (.inl k) *
        MvPolynomial.pderiv (.inl k) (F (insert j J)) +
          ((α : ℂ) + n - (#J + 1)) • F (insert j J))) := by
  let A : PForm n := PForm.euler F + ((α : ℂ) + n) • F - PForm.degOp F
  have hAj (j : Fin n) (hj : j ∉ J) : A (insert j J) = ∑ k, MvPolynomial.X (.inl k) *
      MvPolynomial.pderiv (.inl k) (F (insert j J)) +
        ((α : ℂ) + n - (#J + 1)) • F (insert j J) := by
    simp only [A, Pi.sub_apply, Pi.add_apply, PForm.degOp_apply, Pi.smul_apply,
      card_insert_of_notMem hj]
    rw [add_sub_assoc, ← sub_smul]
    simp [PForm.euler, FormAlg.E, PForm.mulX_apply, PForm.der_apply]
  have h1 : PForm.dstarP α F = -FormAlg.G PForm.iot (fun i ↦ PForm.der (.inl i)) F +
      FormAlg.Z PForm.iot (fun i ↦ PForm.mulX (.inr i)) A := by
    rw [PForm.dstarP]; rfl
  rw [h1]
  simp only [Pi.add_apply, Pi.neg_apply, FormAlg.G, FormAlg.Z, LinearMap.sum_apply,
    Finset.sum_apply, mul_apply_eq_comp, PForm.der_apply, PForm.mulX_apply, PForm.iot_apply]
  rw [← sum_neg_distrib, ← sum_add_distrib,
    ← sum_subset (subset_univ Jᶜ) fun j _ hj ↦ by simp_all]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ∉ J := by simpa using hj
  simp only [hj', ite_false, hAj j hj', Derivation.map_smul]
  rw [mul_smul_comm, smul_add, smul_neg]

theorem dbarStarBall_toForm (F : PForm n) :
    dbarStarBall α (toForm F) = toForm (PForm.dstarP α F) := by
  ext J z
  simp only [dbarStarBall, toForm, dz_pev, dstarP_apply]
  simp only [pev, map_sum, map_add, map_neg, map_mul, MvPolynomial.smul_eval,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]

theorem boxBall_toForm (F : PForm n) : boxBall α (toForm F) = toForm (PForm.boxP α F) := by
  rw [boxBall, dbarStarBall_toForm, dbar_toForm, dbar_toForm, dbarStarBall_toForm, ← toForm_add]
  rfl

/-! ### Polynomial forms -/

theorem IsPoly.contDiff (hf : IsPoly f) (J : Finset (Fin n)) : ContDiff ℝ ∞ (f J) := by
  obtain ⟨F, rfl⟩ := hf
  exact contDiff_pev _

theorem IsPoly.smoothUpTo (hf : IsPoly f) : SmoothUpTo (rhoBall n) f :=
  fun J ↦ (hf.contDiff J).contDiffOn

theorem IsPoly.memL2 (hα : 0 < α) (hf : IsPoly f) : MemL2 (rhoBall n) α f :=
  .of_smoothUpTo (isDefining_rhoBall n) hα hf.smoothUpTo

/-- Identity principle for polynomials in `(z, z̄)`. -/
theorem IsPoly.eq_of_eqOn (hf : IsPoly f) (hg : IsPoly g)
    (h : ∀ J, EqOn (f J) (g J) (dom (rhoBall n))) : f = g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  congr 1
  refine funext fun J ↦ sub_eq_zero.1 (eq_zero_of_pev fun z hz ↦ ?_)
  have := h J hz
  simp only [toForm, pev] at this ⊢
  rw [map_sub, this, sub_self]

theorem IsPoly.zero : IsPoly (0 : Form n) := ⟨0, toForm_zero⟩

theorem IsPoly.add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f + g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F + G, toForm_add F G⟩

theorem IsPoly.sub (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f - g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  exact ⟨F - G, toForm_sub F G⟩

theorem IsPoly.const_smul (c : ℂ) (hf : IsPoly f) : IsPoly (c • f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨c • F, toForm_smul c F⟩

theorem IsPoly.dbar (hf : IsPoly f) : IsPoly (dbar f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨_, (dbar_toForm F).symm⟩

theorem IsPoly.dbarStarBall (hf : IsPoly f) : IsPoly (dbarStarBall α f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨_, (dbarStarBall_toForm F).symm⟩

theorem IsPoly.boxBall (hf : IsPoly f) : IsPoly (boxBall α f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨_, (boxBall_toForm F).symm⟩

theorem IsPoly.lieDz (hf : IsPoly f) (j : Fin n) : IsPoly (lieDz j f) := by
  obtain ⟨F, rfl⟩ := hf
  exact ⟨_, (lieDz_toForm j F).symm⟩

/-! ### The operators -/

open Classical in
/-- `N_α`, the inverse of `□_α` on its range, zero on its kernel, for polynomial forms. -/
def polyN (α : ℝ) (f : Form n) : Form n :=
  if h : ∃ u, IsPoly u ∧ (∃ w, IsPoly w ∧ u = boxBall α w) ∧
    boxBall α (f - boxBall α u) = 0 then h.choose else 0

/-- The projection of a polynomial form on the kernel of `□_α`: it is `P_α` on functions and zero
in positive degree. -/
def polyHarm (α : ℝ) (f : Form n) : Form n := f - boxBall α (polyN α f)

/-- `K_α = ∂̄*_α N_α` on polynomial forms. -/
def polyK (α : ℝ) (f : Form n) : Form n := dbarStarBall α (polyN α f)

/-- `K*_α = ∂̄N_α` on polynomial forms. -/
def polyKstar (α : ℝ) (f : Form n) : Form n := dbar (polyN α f)

/-- The orthogonal projection of a polynomial form on the `∂̄`-closed forms. -/
def polyProj (α : ℝ) (f : Form n) : Form n := f - dbarStarBall α (polyKstar α f)

end CH
