/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Exterior algebra for the kernels

The canonical anticommutation relations for `CH.wedge` and `CH.contract`, in the form used by the
computations with the kernels (5.2), (5.3).
-/

public section

open Finset
open scoped ComplexConjugate

namespace CH.Kernel

variable {n : ℕ}

theorem sgn_mul_self (j : Fin n) (J : Finset (Fin n)) : sgn j J * sgn j J = 1 := by
  rw [sgn, ← mul_pow]; simp

theorem conj_sgn (j : Fin n) (J : Finset (Fin n)) : conj (sgn j J) = sgn j J := by
  simp [sgn]

theorem sgn_insert {j : Fin n} {J : Finset (Fin n)} (hj : j ∉ J) (k : Fin n) :
    sgn k (insert j J) = if j < k then -sgn k J else sgn k J := by
  unfold sgn
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · rfl

theorem sgn_insert_self (j : Fin n) (J : Finset (Fin n)) : sgn j (insert j J) = sgn j J := by
  unfold sgn
  rw [filter_insert, ite_eq_right (lt_irrefl j)]

theorem sgn_erase {j : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) (k : Fin n) :
    sgn k (J.erase j) = if j < k then -sgn k J else sgn k J := by
  have h := sgn_insert (notMem_erase j J) k
  rw [insert_erase hj] at h
  rw [h]
  split_ifs <;> simp

theorem sgn_erase_self (j : Fin n) (J : Finset (Fin n)) : sgn j (J.erase j) = sgn j J := by
  by_cases hj : j ∈ J
  · simp [sgn_erase hj]
  · rw [erase_eq_of_notMem hj]

/-- `ι_a (b ∧ v) + b ∧ ι_a v = (∑ a_j b_j) v`. -/
theorem contract_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (wedge b v) = (∑ j, a j * b j) • v - wedge b (contract a v) := by
  ext J
  have h1 : contract a (wedge b v) J = ∑ j ∈ Jᶜ, a j * b j * v J +
      ∑ j ∈ Jᶜ, ∑ k ∈ J, sgn j J * a j *
        (sgn k (insert j J) * b k * v ((insert j J).erase k)) := by
    rw [contract, ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ J := by simpa using hj
    rw [wedge, sum_insert hj', erase_insert hj', sgn_insert_self, mul_add, mul_sum]
    congr 1
    linear_combination (a j * b j * v J) * sgn_mul_self j J
  have h2 : wedge b (contract a v) J = ∑ j ∈ J, a j * b j * v J +
      ∑ k ∈ J, ∑ j ∈ Jᶜ, sgn k J * b k *
        (sgn j (J.erase k) * a j * v (insert j (J.erase k))) := by
    rw [wedge, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hc : (J.erase k)ᶜ = insert k Jᶜ := by
      ext i; simp only [mem_compl, mem_erase, mem_insert]; tauto
    rw [contract, hc, sum_insert (by simpa using hk), insert_erase hk, sgn_erase_self, mul_add,
      mul_sum]
    congr 1
    linear_combination (a k * b k * v J) * sgn_mul_self k J
  rw [Pi.sub_apply, h1, h2, Pi.smul_apply, smul_eq_mul, ← sum_add_sum_compl J, add_mul, sum_mul,
    sum_mul]
  have h3 : ∑ j ∈ Jᶜ, ∑ k ∈ J, sgn j J * a j *
        (sgn k (insert j J) * b k * v ((insert j J).erase k)) =
      -∑ k ∈ J, ∑ j ∈ Jᶜ, sgn k J * b k *
        (sgn j (J.erase k) * a j * v (insert j (J.erase k))) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ J := by simpa using hj
    have hjk : j ≠ k := fun h ↦ hj' (h ▸ hk)
    rw [erase_insert_of_ne hjk, sgn_insert hj', sgn_erase hk]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
    · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
  rw [h3]
  ring

theorem sum_sum_antisymm {ι : Type*} (s : Finset ι) (t : ι → ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, t i j = -t j i) : ∑ i ∈ s, ∑ j ∈ s, t i j = 0 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, t i j = -∑ i ∈ s, ∑ j ∈ s, t i j := by
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ h j hj i hi
  linear_combination h1 / 2

/-- `a ∧ (a ∧ v) = 0`. -/
theorem wedge_wedge_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge a v) = 0 := by
  ext J
  have h1 : wedge a (wedge a v) J = ∑ j ∈ J, ∑ k ∈ J, if k = j then 0 else
      sgn j J * a j * (sgn k (J.erase j) * a k * v ((J.erase j).erase k)) := by
    rw [wedge]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [wedge, mul_sum, ← add_sum_erase J _ hj, ite_eq_left rfl, zero_add]
    exact sum_congr rfl fun k hk ↦ by rw [ite_eq_right (ne_of_mem_erase hk)]
  rw [h1, Pi.zero_apply]
  refine sum_sum_antisymm J _ fun j hj k hk ↦ ?_
  by_cases hjk : k = j
  · simp [hjk]
  rw [ite_eq_right hjk, ite_eq_right (Ne.symm hjk), sgn_erase hj, sgn_erase hk, erase_right_comm]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring

/-- `ι_a ι_a v = 0`. -/
theorem contract_contract_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract a v) = 0 := by
  ext J
  have h1 : contract a (contract a v) J = ∑ j ∈ Jᶜ, ∑ k ∈ Jᶜ, if k = j then 0 else
      sgn j J * a j * (sgn k (insert j J) * a k * v (insert k (insert j J))) := by
    rw [contract]
    refine sum_congr rfl fun j hj ↦ ?_
    have hc : (insert j J)ᶜ = Jᶜ.erase j := by
      ext i; simp only [mem_compl, mem_erase, mem_insert]; tauto
    rw [contract, hc, mul_sum, ← add_sum_erase Jᶜ _ hj, ite_eq_left rfl, zero_add]
    exact sum_congr rfl fun k hk ↦ by rw [ite_eq_right (ne_of_mem_erase hk)]
  rw [h1, Pi.zero_apply]
  refine sum_sum_antisymm Jᶜ _ fun j hj k hk ↦ ?_
  have hj' : j ∉ J := by simpa using hj
  have hk' : k ∉ J := by simpa using hk
  by_cases hjk : k = j
  · simp [hjk]
  rw [ite_eq_right hjk, ite_eq_right (Ne.symm hjk), sgn_insert hj', sgn_insert hk', insert_comm]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
  · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring

/-! ### Linearity -/

theorem wedge_add_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge (a + b) v = wedge a v + wedge b v := by
  ext J
  simp only [wedge, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

theorem wedge_smul_left (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge (c • a) v = c • wedge a v := by
  ext J
  simp only [wedge, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem wedge_add_right (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    wedge a (v + w) = wedge a v + wedge a w := by
  ext J
  simp only [wedge, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

theorem wedge_smul_right (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (c • v) = c • wedge a v := by
  ext J
  simp only [wedge, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- `a ∧ (b ∧ v) = -b ∧ (a ∧ v)`. -/
theorem wedge_wedge_comm (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge b v) = -wedge b (wedge a v) := by
  have h := wedge_wedge_self (a + b) v
  rw [wedge_add_left, wedge_add_left, wedge_add_right, wedge_add_right, wedge_wedge_self,
    wedge_wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem contract_smul_right (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (c • v) = c • contract a v := by
  ext J
  simp only [contract, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem contract_sub_left (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract (a - b) v = contract a v - contract b v := by
  ext J
  simp only [contract, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

theorem contract_smul_left (c : ℂ) (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract (c • a) v = c • contract a v := by
  ext J
  simp only [contract, Pi.smul_apply, smul_eq_mul, mul_sum]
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

theorem contract_eq_sum_single (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    contract a v J = ∑ k, a k * contract (Pi.single k 1) v J := by
  have h : ∀ k, contract (Pi.single k 1) v J =
      if k ∈ Jᶜ then sgn k J * v (insert k J) else 0 := fun k ↦ by
    rw [contract]
    split_ifs with hk
    · rw [sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hk h)]; simp
    · exact sum_eq_zero fun j hj ↦ by
        rw [Pi.single_eq_of_ne (fun h : j = k ↦ hk (h ▸ hj))]; ring
  simp_rw [h, mul_ite, mul_zero, sum_ite_mem, univ_inter, contract]
  exact sum_congr rfl fun j _ ↦ by ring

/-- `⟨a ∧ v, w⟩ = ⟨v, ā⌟w⟩`. -/
theorem sum_wedge_mul_conj (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    ∑ J, wedge a v J * conj (w J) =
      ∑ J, v J * conj (contract (fun j ↦ conj (a j)) w J) := by
  simp_rw [wedge, contract, map_sum, sum_mul, mul_sum, map_mul, conj_sgn, Complex.conj_conj]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp
  · simp
  · have : x.2 ∈ x.1 := by simpa using hx
    simp [insert_erase this]
  · have : x.2 ∉ x.1 := by simpa using hx
    simp [erase_insert this]
  · have : x.2 ∈ x.1 := by simpa using hx
    simp only [insert_erase this, sgn_erase_self]
    ring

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

end CH.Kernel
