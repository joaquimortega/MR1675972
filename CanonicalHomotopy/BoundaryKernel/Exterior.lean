/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Fibre.Algebra

/-!
# Exterior algebra for the kernels

Identities for `CH.wedge` and `CH.contract` used by the computations with the kernels (5.2), (5.3),
in addition to those of `CanonicalHomotopy/Fibre/Algebra.lean`.
-/

public section

open Finset
open scoped ComplexConjugate

namespace CH.Kernel

variable {n : ℕ}

theorem contract_sub_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract (a - b) v = contract a v - contract b v := by
  ext J
  simp only [contract, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-! ### Degrees, the number operator and adjointness -/

/-- `∑_k dz̄_k ∧ (∂/∂z̄_k ⌟ v) = q v` on forms of degree `q`. -/
theorem sum_wedge_contract_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ k ∈ J, sgn k J * contract (Pi.single k 1) v (J.erase k) = #J * v J := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [contract, sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ by simp at h),
    insert_erase hk, sgn_erase_self, Pi.single_eq_same, mul_one, ← mul_assoc, sgn_mul_self,
    one_mul]

/-- `⟨a ∧ v, w⟩ = ⟨v, ā⌟w⟩`. -/
theorem sum_wedge_mul_conj (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    ∑ J, wedge a v J * conj (w J) =
      ∑ J, v J * conj (contract (fun j ↦ conj (a j)) w J) := by
  rw [← formInner_one, formInner_wedge_left Matrix.isHermitian_one, Matrix.one_mulVec,
    formInner_one]
  rfl

/-- The value of a form as a pairing with a basis form. -/
theorem sum_mul_conj_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ I, v I * conj (basisForm J I) = v J := by
  rw [sum_eq_single J (fun I _ h ↦ by simp [basisForm, h]) (by simp)]
  simp [basisForm]

theorem contract_basisForm_eq_zero {a : Fin n → ℂ} {I J : Finset (Fin n)} (h : #I + 1 ≠ #J) :
    contract a (basisForm J) I = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  have hj' : j ∉ I := by simpa using hj
  have : insert j I ≠ J := fun h' ↦ h (by rw [← h', card_insert_of_notMem hj'])
  simp [basisForm, this]

theorem wedge_eq_zero_of_card {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {q : ℕ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J ≠ q + 1) : wedge a v J = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  have := card_erase_add_one hj
  rw [hv _ (by omega), mul_zero]

/-! ### Conjugation -/

theorem conj_wedge (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (wedge a v I) = wedge (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I := by
  simp only [wedge, map_sum, map_mul, conj_sgn]

theorem conj_contract (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    conj (contract a v I) = contract (fun j ↦ conj (a j)) (fun K ↦ conj (v K)) I := by
  simp only [contract, map_sum, map_mul, conj_sgn]

theorem conj_basisForm (J I : Finset (Fin n)) : conj (basisForm J I) = basisForm J I := by
  by_cases h : I = J <;> simp [basisForm, h]

theorem conj_wedge_basisForm (z : Fin n → ℂ) (J I : Finset (Fin n)) :
    conj (wedge (fun j ↦ conj (z j)) (basisForm J) I) = wedge z (basisForm J) I := by
  simp only [conj_wedge, Complex.conj_conj, conj_basisForm]

end CH.Kernel
