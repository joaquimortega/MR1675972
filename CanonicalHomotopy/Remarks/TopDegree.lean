/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint

/-!
# Forms of top degree

For a `(0,n)`-form `f` the density `(-ρ)^α |f|²_Ω dV` is `2ⁿ (-ρ)^α |f_{1…n}|²` times Lebesgue
measure, because `Ωⁿ/n!` cancels the determinant of the metric.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g : Form n} {z : Fin n → ℂ}

theorem formInner_top (G : Matrix (Fin n) (Fin n) ℂ) {v w : Finset (Fin n) → ℂ}
    (h : (∀ J, J ≠ Finset.univ → v J = 0) ∨ ∀ J, J ≠ Finset.univ → w J = 0) :
    formInner G v w = G.det * v Finset.univ * conj (w Finset.univ) := by
  have h0 : ∀ I J : Finset (Fin n), (I ≠ Finset.univ ∨ J ≠ Finset.univ) →
      (if h : #J = #I then (G.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det * v I *
        conj (w J) else 0) = 0 := by
    intro I J hIJ
    split_ifs with hc
    · have hu : I = Finset.univ ↔ J = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, ← Finset.card_eq_iff_eq_univ, hc]
      have hI : I ≠ Finset.univ := by tauto
      have hJ : J ≠ Finset.univ := by tauto
      rcases h with h | h
      · rw [h I hI]; simp
      · rw [h J hJ]; simp
    · rfl
  rw [formInner, Finset.sum_eq_single Finset.univ, Finset.sum_eq_single Finset.univ]
  · rw [dite_eq_left rfl]
    congr 2
    exact Matrix.det_submatrix_equiv_self
      ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl |>.toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ) |>.trans (Equiv.refl _)) G
  · exact fun J _ hJ ↦ h0 _ _ (.inr hJ)
  · simp
  · exact fun I _ hI ↦ Finset.sum_eq_zero fun J _ ↦ h0 _ _ (.inl hI)
  · simp

/-- The density of forms of top degree. -/
theorem density_top (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ)
    (h : (∀ J, J ≠ Finset.univ → f J z = 0) ∨ ∀ J, J ≠ Finset.univ → g J z = 0) :
    density ρ α f g z =
      2 ^ n * ((-ρ z) ^ α : ℝ) * (f Finset.univ z * conj (g Finset.univ z)) := by
  have hd : (omegaMatrix ρ z).det ≠ 0 := (posDef_omegaMatrix hρ hz).det_pos.ne'
  rw [density, formInner_top _ h, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

end CH
