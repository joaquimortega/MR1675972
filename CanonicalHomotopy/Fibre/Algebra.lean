/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Algebra of forms at a point

The anticommutation relations of `wedge` and `contract`, the Gram matrix `gramMatrix G` of all
the forms for a Gram matrix `G` of the `dz̄_j`, the adjointness of `wedge` and `contract`, the
Cauchy–Binet formula and positivity (module M01, part 1; see `blueprint/M01_Fibre.md`).
-/

@[expose] public section

open Set Finset Matrix
open scoped ComplexConjugate ComplexOrder

namespace CH

variable {n : ℕ}

/-! ### Signs -/

theorem sgn_mul_self (j : Fin n) (J : Finset (Fin n)) : sgn j J * sgn j J = 1 := by
  simp [sgn, ← mul_pow]

@[simp]
theorem conj_sgn (j : Fin n) (J : Finset (Fin n)) : conj (sgn j J) = sgn j J := by
  simp [sgn]

@[simp]
theorem sgn_erase_self (j : Fin n) (J : Finset (Fin n)) : sgn j (J.erase j) = sgn j J := by
  have : {i ∈ J.erase j | i < j} = {i ∈ J | i < j} := by
    ext i; simp only [mem_filter, mem_erase]; grind
  rw [sgn, sgn, this]

@[simp]
theorem sgn_insert_self (j : Fin n) (J : Finset (Fin n)) : sgn j (insert j J) = sgn j J := by
  have : {i ∈ insert j J | i < j} = {i ∈ J | i < j} := by
    ext i; simp only [mem_filter]; grind
  rw [sgn, sgn, this]

theorem sgn_insert {j k : Fin n} {J : Finset (Fin n)} (hk : k ∉ J) :
    sgn j (insert k J) = (if k < j then -1 else 1) * sgn j J := by
  rw [sgn, sgn, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hk]), pow_succ, mul_comm]
  · simp

theorem sgn_eq_erase {j k : Fin n} {J : Finset (Fin n)} (hk : k ∈ J) :
    sgn j J = (if k < j then -1 else 1) * sgn j (J.erase k) := by
  conv_lhs => rw [← insert_erase hk]
  exact sgn_insert (by simp)

/-! ### Linearity of `wedge` and `contract` -/

section Linear

variable (a b : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) (c : ℂ)

theorem wedge_add : wedge a (v + w) = wedge a v + wedge a w := by
  ext J; simp [wedge, mul_add, sum_add_distrib]

theorem wedge_smul : wedge a (c • v) = c • wedge a v := by
  ext J; simp only [wedge, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem add_wedge : wedge (a + b) v = wedge a v + wedge b v := by
  ext J; simp [wedge, mul_add, add_mul, sum_add_distrib]

theorem smul_wedge : wedge (c • a) v = c • wedge a v := by
  ext J; simp only [wedge, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem contract_add : contract a (v + w) = contract a v + contract a w := by
  ext J; simp [contract, mul_add, sum_add_distrib]

theorem contract_smul : contract a (c • v) = c • contract a v := by
  ext J; simp only [contract, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem add_contract : contract (a + b) v = contract a v + contract b v := by
  ext J; simp [contract, mul_add, add_mul, sum_add_distrib]

theorem smul_contract : contract (c • a) v = c • contract a v := by
  ext J; simp only [contract, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem wedge_zero : wedge a 0 = 0 := by
  ext J; simp [wedge]

@[simp]
theorem contract_zero : contract a 0 = 0 := by
  ext J; simp [contract]

@[simp]
theorem zero_contract : contract 0 v = 0 := by
  ext J; simp [contract]

@[simp]
theorem zero_wedge : wedge 0 v = 0 := by
  ext J; simp [wedge]

theorem contract_neg : contract a (-v) = -contract a v := by
  simpa using contract_smul a v (-1)

theorem wedge_neg : wedge a (-v) = -wedge a v := by
  simpa using wedge_smul a v (-1)

theorem contract_sum {ι : Type*} (s : Finset ι) (V : ι → Finset (Fin n) → ℂ) :
    contract a (∑ i ∈ s, V i) = ∑ i ∈ s, contract a (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, contract_add, ih]

theorem wedge_sum {ι : Type*} (s : Finset ι) (V : ι → Finset (Fin n) → ℂ) :
    wedge a (∑ i ∈ s, V i) = ∑ i ∈ s, wedge a (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, wedge_add, ih]

theorem sum_contract {ι : Type*} (s : Finset ι) (A : ι → Fin n → ℂ) :
    contract (∑ i ∈ s, A i) v = ∑ i ∈ s, contract (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_contract, ih]

theorem sum_wedge {ι : Type*} (s : Finset ι) (A : ι → Fin n → ℂ) :
    wedge (∑ i ∈ s, A i) v = ∑ i ∈ s, wedge (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_wedge, ih]

theorem wedge_single (j : Fin n) (J : Finset (Fin n)) :
    wedge (Pi.single j 1) v J = if j ∈ J then sgn j J * v (J.erase j) else 0 := by
  simp only [wedge, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']

theorem contract_single (j : Fin n) (J : Finset (Fin n)) :
    contract (Pi.single j 1) v J = if j ∈ J then 0 else sgn j J * v (insert j J) := by
  simp only [contract, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_ite_eq']
  simp [ite_not]

theorem wedge_eq_sum : wedge a v = ∑ j, a j • wedge (Pi.single j 1) v := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [sum_wedge]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← smul_wedge, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem contract_eq_sum : contract a v = ∑ j, a j • contract (Pi.single j 1) v := by
  conv_lhs => rw [← Finset.univ_sum_single a]
  rw [sum_contract]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← smul_contract, ← Pi.single_smul, smul_eq_mul, mul_one]

end Linear

/-! ### The anticommutation relations -/

theorem contract_single_contract_single (j k : Fin n) (v : Finset (Fin n) → ℂ) :
    contract (Pi.single j 1) (contract (Pi.single k 1) v) =
      -contract (Pi.single k 1) (contract (Pi.single j 1) v) := by
  ext J
  simp only [contract_single, Pi.neg_apply]
  by_cases hj : j ∈ J
  · simp [hj]
  by_cases hk : k ∈ J
  · simp [hk]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  rw [ite_eq_right hj, ite_eq_right hk, ite_eq_right (by simp [hk, hjk.symm]),
    ite_eq_right (by simp [hj, hjk]), sgn_insert hj, sgn_insert hk, Finset.insert_comm j k J]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, h.le, not_lt_of_ge] <;> ring

theorem contract_contract (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract b v) = -contract b (contract a v) := by
  rw [contract_eq_sum a, contract_eq_sum a v, contract_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [contract_smul, contract_eq_sum b v, contract_sum, contract_eq_sum b (contract _ v),
    ← smul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [contract_smul, contract_single_contract_single, smul_neg]

theorem contract_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract a v) = 0 :=
  self_eq_neg.mp (contract_contract a a v)

theorem wedge_single_wedge_single (j k : Fin n) (v : Finset (Fin n) → ℂ) :
    wedge (Pi.single j 1) (wedge (Pi.single k 1) v) =
      -wedge (Pi.single k 1) (wedge (Pi.single j 1) v) := by
  ext J
  simp only [wedge_single, Pi.neg_apply, mem_erase]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  by_cases hj : j ∈ J <;> by_cases hk : k ∈ J <;> simp only [hj, hk, hjk, hjk.symm, ne_eq,
    not_false_eq_true, and_self, and_false, ite_true, ite_false, mul_zero, neg_zero]
  rw [sgn_eq_erase (j := j) hk, sgn_eq_erase (j := k) hj, erase_right_comm]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, h.le, not_lt_of_ge] <;> ring

theorem wedge_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge b v) = -wedge b (wedge a v) := by
  rw [wedge_eq_sum a, wedge_eq_sum a v, wedge_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [wedge_smul, wedge_eq_sum b v, wedge_sum, wedge_eq_sum b (wedge _ v), ← smul_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [wedge_smul, wedge_single_wedge_single, smul_neg]

theorem wedge_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : wedge a (wedge a v) = 0 :=
  self_eq_neg.mp (wedge_wedge a a v)

theorem contract_single_wedge_single (j k : Fin n) (v : Finset (Fin n) → ℂ) :
    contract (Pi.single j 1) (wedge (Pi.single k 1) v) =
      (if j = k then v else 0) - wedge (Pi.single k 1) (contract (Pi.single j 1) v) := by
  ext J
  simp only [contract_single, wedge_single, Pi.sub_apply, mem_erase]
  rcases eq_or_ne j k with rfl | hjk
  · by_cases hj : j ∈ J
    · simp [hj, ← mul_assoc, sgn_mul_self]
    · simp [hj, ← mul_assoc, sgn_mul_self]
  rw [ite_eq_right hjk, Pi.zero_apply, zero_sub]
  by_cases hj : j ∈ J
  · simp [hj, hjk]
  by_cases hk : k ∈ J
  swap
  · simp [hk, hjk.symm]
  rw [ite_eq_right hj, ite_eq_left (mem_insert_of_mem hk), ite_eq_left hk,
    ite_eq_right (by simp [hj]), sgn_insert (j := k) hj, sgn_eq_erase (j := j) hk,
    erase_insert_of_ne hjk]
  rcases lt_or_gt_of_ne hjk with h | h <;> simp [h, h.le, not_lt_of_ge] <;> ring

/-- `a⌟(b ∧ v) = ⟨a, b⟩ v - b ∧ (a⌟v)`. -/
theorem contract_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (wedge b v) = (∑ j, a j * b j) • v - wedge b (contract a v) := by
  rw [contract_eq_sum a, contract_eq_sum a v, wedge_sum, sum_smul, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [wedge_smul, wedge_eq_sum b v, contract_sum, wedge_eq_sum b (contract _ v), mul_smul,
    ← smul_sub]
  congr 1
  have : b j • v = ∑ k, b k • (if j = k then v else 0) := by simp
  rw [this, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [contract_smul, contract_single_wedge_single, smul_sub]

/-! ### Induction on the degree -/

/-- A property of forms at a point that is linear, holds for functions and is stable under the
exterior product with the `dz̄_j` holds for all forms. -/
theorem form_induction {P : (Finset (Fin n) → ℂ) → Prop} (h0 : P (Pi.single ∅ 1))
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ (c : ℂ) v, P v → P (c • v))
    (hw : ∀ j v, P v → P (wedge (Pi.single j 1) v)) (v : Finset (Fin n) → ℂ) : P v := by
  have key : ∀ J : Finset (Fin n), P (Pi.single J 1) := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact h0
    | insert j J hj ih =>
      convert hsmul (sgn j J) _ (hw j _ ih)
      ext I
      simp only [Pi.single_apply, Pi.smul_apply, wedge_single, smul_eq_mul]
      by_cases hI : I = insert j J
      · subst hI
        simp [hj, sgn_mul_self]
      · rw [ite_eq_right hI]
        by_cases hjI : j ∈ I
        · have : I.erase j ≠ J := fun h ↦ hI (by rw [← h, insert_erase hjI])
          simp [this]
        · simp [hjI]
  have hzero : P 0 := by simpa using hsmul 0 _ h0
  rw [← Finset.univ_sum_single v]
  refine Finset.sum_induction _ P hadd hzero fun J _ ↦ ?_
  have := hsmul (v J) _ (key J)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

/-! ### The Gram matrix of forms -/

/-- The matrix of all minors of `G`; `formInner G v w = ∑ I J, gramMatrix G I J * v I * conj (w J)`.
It is the Gram matrix of the `dz̄_J`. -/
def gramMatrix (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Matrix.of fun I J ↦ if h : #J = #I then
    (G.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det else 0

theorem gramMatrix_eq_det (G : Matrix (Fin n) (Fin n) ℂ) {I J : Finset (Fin n)} {m : ℕ}
    (hI : #I = m) (hJ : #J = m) : gramMatrix G I J =
      (G.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  subst hI
  simp [gramMatrix, hJ]

theorem gramMatrix_eq_zero (G : Matrix (Fin n) (Fin n) ℂ) {I J : Finset (Fin n)}
    (h : #J ≠ #I) : gramMatrix G I J = 0 := by
  simp [gramMatrix, h]

theorem formInner_eq_sum (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v w = ∑ I, ∑ J, gramMatrix G I J * v I * conj (w J) := by
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  by_cases h : #J = #I <;> simp [gramMatrix, h]

theorem formInner_eq_dotProduct (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v w = v ⬝ᵥ (gramMatrix G *ᵥ star w) := by
  simp only [formInner_eq_sum, dotProduct, mulVec, mul_sum, Pi.star_apply, RCLike.star_def]
  exact sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ by ring

section FormInner

variable (G : Matrix (Fin n) (Fin n) ℂ) (v v' w w' : Finset (Fin n) → ℂ) (c : ℂ)

theorem formInner_add_left : formInner G (v + v') w = formInner G v w + formInner G v' w := by
  simp [formInner_eq_dotProduct, add_dotProduct]

theorem formInner_smul_left : formInner G (c • v) w = c * formInner G v w := by
  simp [formInner_eq_dotProduct]

theorem formInner_add_right : formInner G v (w + w') = formInner G v w + formInner G v w' := by
  simp [formInner_eq_dotProduct, mulVec_add]

theorem formInner_smul_right : formInner G v (c • w) = conj c * formInner G v w := by
  simp [formInner_eq_dotProduct, mulVec_smul]

theorem formInner_sub_left : formInner G (v - v') w = formInner G v w - formInner G v' w := by
  simp [formInner_eq_dotProduct, sub_dotProduct]

theorem formInner_sub_right : formInner G v (w - w') = formInner G v w - formInner G v w' := by
  simp [formInner_eq_dotProduct, mulVec_sub]

theorem formInner_neg_right : formInner G v (-w) = -formInner G v w := by
  simp [formInner_eq_dotProduct, mulVec_neg]

theorem formInner_neg_left : formInner G (-v) w = -formInner G v w := by
  simp [formInner_eq_dotProduct]

@[simp]
theorem formInner_zero_left : formInner G 0 w = 0 := by
  simp [formInner_eq_dotProduct]

@[simp]
theorem formInner_zero_right : formInner G v 0 = 0 := by
  simp [formInner_eq_dotProduct]

theorem formInner_sum_right {ι : Type*} (s : Finset ι) (W : ι → Finset (Fin n) → ℂ) :
    formInner G v (∑ i ∈ s, W i) = ∑ i ∈ s, formInner G v (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, formInner_add_right, ih]

theorem formInner_sum_left {ι : Type*} (s : Finset ι) (V : ι → Finset (Fin n) → ℂ) :
    formInner G (∑ i ∈ s, V i) w = ∑ i ∈ s, formInner G (V i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, formInner_add_left, ih]

/-- On functions `formInner` is the product. -/
theorem formInner_single_empty_left : formInner G (Pi.single ∅ 1) w = conj (w ∅) := by
  rw [formInner_eq_sum, sum_eq_single ∅ (by simp +contextual) (by simp),
    sum_eq_single ∅ _ (by simp)]
  · simp [gramMatrix_eq_det G (m := 0) card_empty card_empty]
  · intro J _ hJ
    rw [gramMatrix_eq_zero G (by simpa using hJ)]; simp

end FormInner

/-! ### Expansion of the minors along a row -/

theorem orderEmbOfFin_erase {m : ℕ} (J : Finset (Fin n)) (hJ : #J = m + 1) (b : Fin (m + 1))
    (hJ' : #(J.erase (J.orderEmbOfFin hJ b)) = m) (a : Fin m) :
    (J.erase (J.orderEmbOfFin hJ b)).orderEmbOfFin hJ' a =
      J.orderEmbOfFin hJ (b.succAbove a) := by
  have := orderEmbOfFin_unique hJ' (f := fun a ↦ J.orderEmbOfFin hJ (b.succAbove a))
    (fun a ↦ mem_erase.2 ⟨fun h ↦ b.succAbove_ne a ((J.orderEmbOfFin hJ).injective h),
      orderEmbOfFin_mem J hJ _⟩)
    ((J.orderEmbOfFin hJ).strictMono.comp (Fin.strictMono_succAbove b))
  exact (congrFun this a).symm

theorem sgn_orderEmbOfFin {m : ℕ} (J : Finset (Fin n)) (hJ : #J = m) (b : Fin m) :
    sgn (J.orderEmbOfFin hJ b) J = (-1) ^ (b : ℕ) := by
  have : {i ∈ J | i < J.orderEmbOfFin hJ b} =
      (Finset.Iio b).map (J.orderEmbOfFin hJ).toEmbedding := by
    ext i
    simp only [mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hi, hlt⟩
      obtain ⟨a, rfl⟩ : i ∈ Set.range (J.orderEmbOfFin hJ) := by
        rw [range_orderEmbOfFin]; exact hi
      exact ⟨a, by simpa using hlt, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨orderEmbOfFin_mem J hJ a, by simpa using ha⟩
  rw [sgn, this, card_map, Fin.card_Iio]

/-- A sum over `J` in increasing order. -/
theorem sum_orderEmbOfFin {m : ℕ} (J : Finset (Fin n)) (hJ : #J = m) (F : Fin n → ℂ) :
    ∑ k ∈ J, F k = ∑ b, F (J.orderEmbOfFin hJ b) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ J hJ, sum_map]
  rfl

private theorem card_erase_orderEmbOfFin {I J : Finset (Fin n)} (hc : #J = #I + 1)
    (b : Fin (#I + 1)) : #(J.erase (J.orderEmbOfFin hc b)) = #I := by
  have := card_erase_add_one (orderEmbOfFin_mem J hc b)
  omega

/-- The row expansion for `j ∈ I`: a determinant with two equal rows. -/
private theorem sum_sgn_mul_gramMatrix_of_mem (G : Matrix (Fin n) (Fin n) ℂ) {j : Fin n}
    {I J : Finset (Fin n)} (hc : #J = #I + 1) (h : j ∈ I) :
    ∑ b, sgn (J.orderEmbOfFin hc b) J * G j (J.orderEmbOfFin hc b) *
      gramMatrix G I (J.erase (J.orderEmbOfFin hc b)) = 0 := by
  have hcard := card_erase_orderEmbOfFin hc
  obtain ⟨a, ha⟩ : j ∈ Set.range (I.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact h
  have h0 := det_zero_of_row_eq (Fin.succ_ne_zero a).symm
    (M := G.submatrix (Fin.cons j (I.orderEmbOfFin rfl)) (J.orderEmbOfFin hc))
    (by ext b; simp [ha])
  rw [det_succ_row_zero] at h0
  rw [← h0]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sgn_orderEmbOfFin, gramMatrix_eq_det G rfl (hcard b)]
  simp only [submatrix_apply, Fin.cons_zero, submatrix_submatrix]
  congr 2
  ext x y
  simp [orderEmbOfFin_erase J hc b (hcard b)]

/-- The row expansion for `j ∉ I`: the Laplace expansion of the minor of `insert j I`. -/
private theorem sum_sgn_mul_gramMatrix_of_notMem (G : Matrix (Fin n) (Fin n) ℂ) {j : Fin n}
    {I J : Finset (Fin n)} (hc : #J = #I + 1) (h : j ∉ I) :
    ∑ b, sgn (J.orderEmbOfFin hc b) J * G j (J.orderEmbOfFin hc b) *
      gramMatrix G I (J.erase (J.orderEmbOfFin hc b)) =
        sgn j I * gramMatrix G (insert j I) J := by
  have hcard := card_erase_orderEmbOfFin hc
  have hI : #(insert j I) = #I + 1 := card_insert_of_notMem h
  obtain ⟨p, hp⟩ : j ∈ Set.range ((insert j I).orderEmbOfFin hI) := by
    rw [range_orderEmbOfFin]; simp
  have hsg : sgn j I = (-1) ^ (p : ℕ) := by
    rw [← sgn_insert_self, ← sgn_orderEmbOfFin _ hI, hp]
  have hI' : #((insert j I).erase ((insert j I).orderEmbOfFin hI p)) = #I := by
    rw [hp, erase_insert h]
  have hrow (x : Fin #I) : (insert j I).orderEmbOfFin hI (p.succAbove x) =
      I.orderEmbOfFin rfl x := by
    rw [← orderEmbOfFin_erase _ hI p hI']
    congr 1
    simp [hp, erase_insert h]
  rw [gramMatrix_eq_det G hI hc, det_succ_row _ p, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sgn_orderEmbOfFin, gramMatrix_eq_det G rfl (hcard b), hsg, pow_add]
  have hsq : ((-1 : ℂ) ^ (p : ℕ)) * (-1) ^ (p : ℕ) = 1 := by simp [← mul_pow]
  have hdet : (G.submatrix (I.orderEmbOfFin rfl)
      ((J.erase (J.orderEmbOfFin hc b)).orderEmbOfFin (hcard b))).det =
      ((G.submatrix ((insert j I).orderEmbOfFin hI) (J.orderEmbOfFin hc)).submatrix
        p.succAbove b.succAbove).det := by
    congr 1
    ext x y
    simp [orderEmbOfFin_erase J hc b (hcard b), hrow]
  rw [hdet, submatrix_apply, hp]
  linear_combination (-(-1 : ℂ) ^ (b : ℕ) * G j (J.orderEmbOfFin hc b) *
    ((G.submatrix ((insert j I).orderEmbOfFin hI) (J.orderEmbOfFin hc)).submatrix
        p.succAbove b.succAbove).det) * hsq

/-- Expansion of a minor of `G` along the row `j`. The sum vanishes for `j ∈ I`: it is the
expansion of a determinant with two equal rows. -/
theorem sum_sgn_mul_gramMatrix (G : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (I J : Finset (Fin n)) :
    ∑ k ∈ J, sgn k J * G j k * gramMatrix G I (J.erase k) =
      if j ∈ I then 0 else sgn j I * gramMatrix G (insert j I) J := by
  by_cases hc : #J = #I + 1
  swap
  · rw [sum_eq_zero, eq_comm]
    · split_ifs with h
      · rfl
      · rw [gramMatrix_eq_zero, mul_zero]
        rwa [card_insert_of_notMem h]
    · intro k hk
      rw [gramMatrix_eq_zero, mul_zero]
      have := card_erase_add_one hk
      omega
  rw [sum_orderEmbOfFin J hc]
  split_ifs with h
  · exact sum_sgn_mul_gramMatrix_of_mem G hc h
  · exact sum_sgn_mul_gramMatrix_of_notMem G hc h

/-! ### `wedge` and `contract` are adjoint -/

/-- Change of variables `I ↔ insert j I`. -/
theorem sum_ite_mem_erase (j : Fin n) (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    ∑ I, (if j ∈ I then F (I.erase j) I else 0) =
      ∑ I, if j ∈ I then 0 else F I (insert j I) := by
  have h (I : Finset (Fin n)) : (if j ∈ I then 0 else F I (insert j I)) =
      if j ∉ I then F I (insert j I) else 0 := by split_ifs <;> simp_all
  simp_rw [h]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun I ↦ I.erase j) (fun I ↦ insert j I) ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual

/-- Change of variables `(k, J) ↔ (k, insert k J)`. -/
theorem sum_sum_compl_insert (F : Fin n → Finset (Fin n) → Finset (Fin n) → ℂ) :
    ∑ J, ∑ k ∈ Jᶜ, F k J (insert k J) = ∑ J, ∑ k ∈ J, F k (J.erase k) J := by
  have h1 (J : Finset (Fin n)) : ∑ k ∈ Jᶜ, F k J (insert k J) =
      ∑ k, if k ∈ J then 0 else F k J (insert k J) := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ J)]
    rw [sum_eq_zero (s := {x | x ∈ J}) (by simp +contextual), zero_add]
    refine sum_congr (by ext; simp) (by simp +contextual)
  have h2 (J : Finset (Fin n)) : ∑ k ∈ J, F k (J.erase k) J =
      ∑ k, if k ∈ J then F k (J.erase k) J else 0 := by simp
  simp_rw [h1, h2]
  rw [sum_comm, sum_comm (f := fun J k ↦ if k ∈ J then F k (J.erase k) J else 0)]
  exact sum_congr rfl fun k _ ↦ (sum_ite_mem_erase k _).symm

theorem formInner_wedge_single_left (G : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (v w : Finset (Fin n) → ℂ) : formInner G (wedge (Pi.single j 1) v) w =
      formInner G v (contract (fun k ↦ conj (G j k)) w) := by
  have hR (I : Finset (Fin n)) :
      ∑ J, gramMatrix G I J * v I * conj (contract (fun k ↦ conj (G j k)) w J) =
        if j ∈ I then 0 else
          ∑ J, sgn j I * gramMatrix G (insert j I) J * v I * conj (w J) := by
    have h1 : ∑ J, gramMatrix G I J * v I * conj (contract (fun k ↦ conj (G j k)) w J) =
        ∑ J, ∑ k ∈ Jᶜ, sgn k (insert k J) * G j k * gramMatrix G I J * v I *
          conj (w (insert k J)) := by
      refine sum_congr rfl fun J _ ↦ ?_
      simp only [contract, map_sum, map_mul, conj_sgn, Complex.conj_conj, mul_sum,
        sgn_insert_self]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [h1, sum_sum_compl_insert (fun k J J' ↦ sgn k J' * G j k * gramMatrix G I J * v I *
          conj (w J'))]
    simp_rw [← sum_mul, sum_sgn_mul_gramMatrix]
    split_ifs <;> simp
  rw [formInner_eq_sum, formInner_eq_sum]
  simp_rw [hR]
  rw [← sum_ite_mem_erase j (fun I I' ↦ ∑ J, sgn j I * gramMatrix G I' J * v I * conj (w J))]
  refine sum_congr rfl fun I _ ↦ ?_
  simp only [wedge_single]
  split_ifs
  · exact sum_congr rfl fun J _ ↦ by rw [sgn_erase_self]; ring
  · simp

/-- The adjoint of `a ∧ ·` is the contraction with the vector `∑_k G_{jk} ā_k`. -/
theorem formInner_wedge_left {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G (wedge a v) w = formInner G v (contract (G *ᵥ star a) w) := by
  have h : G *ᵥ star a = ∑ j, conj (a j) • fun k ↦ conj (G j k) := by
    ext k
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hG.apply k j, mul_comm]; rfl
  rw [wedge_eq_sum, formInner_sum_left, h, sum_contract, formInner_sum_right]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [formInner_smul_left, smul_contract, formInner_smul_right, Complex.conj_conj,
    formInner_wedge_single_left]

/-! ### Change of frame: the Cauchy–Binet formula -/

theorem gramMatrix_empty_left (G : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    gramMatrix G ∅ J = if J = ∅ then 1 else 0 := by
  split_ifs with h
  · subst h; simp [gramMatrix_eq_det G (m := 0) card_empty card_empty]
  · exact gramMatrix_eq_zero G (by simpa using h)

/-- The **Cauchy–Binet formula**: `gramMatrix` is multiplicative. -/
theorem gramMatrix_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    gramMatrix (A * B) = gramMatrix A * gramMatrix B := by
  ext I J
  induction I using Finset.induction_on generalizing J with
  | empty => simp [Matrix.mul_apply, gramMatrix_empty_left]
  | insert j I hj ih =>
    have hs : sgn j I ≠ 0 := fun h ↦ by simpa [h] using sgn_mul_self j I
    apply mul_left_cancel₀ hs
    have e1 := sum_sgn_mul_gramMatrix (A * B) j I J
    rw [ite_eq_right hj] at e1
    have e2 (K) := sum_sgn_mul_gramMatrix A j I K
    simp only [ite_eq_right hj] at e2
    rw [← e1, Matrix.mul_apply, mul_sum]
    calc ∑ k ∈ J, sgn k J * (A * B) j k * gramMatrix (A * B) I (J.erase k)
        = ∑ K, ∑ l, A j l * gramMatrix A I K *
            ∑ k ∈ J, sgn k J * B l k * gramMatrix B K (J.erase k) := by
          simp_rw [ih, Matrix.mul_apply, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun K _ ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by ring
      _ = ∑ K, ∑ l ∈ Kᶜ, sgn l (insert l K) * A j l * gramMatrix A I K *
            gramMatrix B (insert l K) J := by
          refine sum_congr rfl fun K _ ↦ ?_
          simp_rw [sum_sgn_mul_gramMatrix]
          rw [← sum_compl_add_sum K, sum_eq_zero (s := K) (by simp +contextual), add_zero]
          refine sum_congr rfl fun l hl ↦ ?_
          rw [ite_eq_right (by simpa using hl), sgn_insert_self]; ring
      _ = ∑ K, sgn j I * (gramMatrix A (insert j I) K * gramMatrix B K J) := by
          rw [sum_sum_compl_insert (fun l K K' ↦ sgn l K' * A j l * gramMatrix A I K *
            gramMatrix B K' J)]
          refine sum_congr rfl fun K _ ↦ ?_
          rw [← sum_mul, e2, mul_assoc]

theorem gramMatrix_one : gramMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext I J
  induction I using Finset.induction_on generalizing J with
  | empty => simp [gramMatrix_empty_left, Matrix.one_apply, eq_comm]
  | insert j I hj ih =>
    have hs : sgn j I ≠ 0 := fun h ↦ by simpa [h] using sgn_mul_self j I
    apply mul_left_cancel₀ hs
    have e1 := sum_sgn_mul_gramMatrix (1 : Matrix (Fin n) (Fin n) ℂ) j I J
    rw [ite_eq_right hj] at e1
    rw [← e1]
    simp only [Matrix.one_apply (i := j), mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      sum_ite_eq, ih]
    by_cases hJ : insert j I = J
    · subst hJ
      simp [hj, Matrix.one_apply]
    · by_cases hjJ : j ∈ J
      · have : I ≠ J.erase j := fun h ↦ hJ (by rw [h, insert_erase hjJ])
        simp [this, hJ]
      · simp [hjJ, hJ]

theorem gramMatrix_conjTranspose (G : Matrix (Fin n) (Fin n) ℂ) :
    gramMatrix Gᴴ = (gramMatrix G)ᴴ := by
  ext I J
  rw [conjTranspose_apply]
  by_cases h : #J = #I
  · rw [gramMatrix_eq_det Gᴴ rfl h, gramMatrix_eq_det G h rfl, ← det_conjTranspose,
      conjTranspose_submatrix]
  · rw [gramMatrix_eq_zero _ h, gramMatrix_eq_zero _ (Ne.symm h), star_zero]

theorem isHermitian_gramMatrix {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) :
    (gramMatrix G).IsHermitian := by
  rw [IsHermitian, ← gramMatrix_conjTranspose, hG.eq]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix has a Hermitian square root. -/
theorem exists_isHermitian_mul_self {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, S.IsHermitian ∧ S * S = G :=
  ⟨CFC.sqrt G, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian,
    CFC.sqrt_mul_sqrt_self G (nonneg_iff_posSemidef.mpr hG)⟩

theorem posSemidef_gramMatrix {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    (gramMatrix G).PosSemidef := by
  obtain ⟨S, hS, rfl⟩ := exists_isHermitian_mul_self hG
  have := posSemidef_conjTranspose_mul_self (gramMatrix S)
  rwa [(isHermitian_gramMatrix hS).eq, ← gramMatrix_mul] at this

theorem gramMatrix_inv_mul {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G) :
    gramMatrix G⁻¹ * gramMatrix G = 1 := by
  rw [← gramMatrix_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det G).mp hG), gramMatrix_one]

/-- The Gram matrix of the forms is positive definite. -/
theorem posDef_gramMatrix {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    (gramMatrix G).PosDef := by
  rw [(posSemidef_gramMatrix hG.posSemidef).posDef_iff_isUnit]
  exact IsUnit.of_mul_eq_one_right _ (gramMatrix_inv_mul hG.isUnit)

theorem gramMatrix_smul_apply (c : ℂ) (G : Matrix (Fin n) (Fin n) ℂ) (I J : Finset (Fin n)) :
    gramMatrix (c • G) I J = c ^ #I * gramMatrix G I J := by
  by_cases h : #J = #I
  · rw [gramMatrix_eq_det _ rfl h, gramMatrix_eq_det _ rfl h, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, det_smul, Fintype.card_fin]
  · rw [gramMatrix_eq_zero _ h, gramMatrix_eq_zero _ h, mul_zero]

/-! ### Consequences for `formInner` -/

theorem formInner_conj_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (v w : Finset (Fin n) → ℂ) : conj (formInner G v w) = formInner G w v := by
  rw [formInner_eq_sum, formInner_eq_sum, map_sum, sum_comm]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [← (isHermitian_gramMatrix hG).apply J I]
  simp only [map_mul, Complex.conj_conj, RCLike.star_def]
  ring

theorem formInner_wedge_right {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v (wedge a w) = formInner G (contract (G *ᵥ star a) v) w := by
  rw [← formInner_conj_symm hG, formInner_wedge_left hG, formInner_conj_symm hG]

theorem formInner_self_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef)
    (v : Finset (Fin n) → ℂ) : 0 ≤ formInner G v v := by
  simpa [formInner_eq_dotProduct] using
    (posSemidef_gramMatrix hG).dotProduct_mulVec_nonneg (star v)

theorem formInner_self_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {v : Finset (Fin n) → ℂ} (hv : v ≠ 0) : 0 < formInner G v v := by
  simpa [formInner_eq_dotProduct] using
    (posDef_gramMatrix hG).dotProduct_mulVec_pos (x := star v) (by simpa using hv)

/-- For the Euclidean metric the `dz̄_J` are orthonormal. -/
theorem formInner_one (v w : Finset (Fin n) → ℂ) :
    formInner 1 v w = ∑ J, v J * conj (w J) := by
  simp [formInner_eq_dotProduct, gramMatrix_one, dotProduct]

/-- The norm of the rank-one perturbation `G - s c c*` of the metric. -/
theorem formInner_sub_vecMulVec {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (s : ℝ)
    (c : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner (G - (s : ℂ) • vecMulVec c (star c)) v w =
      formInner G v w - s * formInner G (contract c v) (contract c w) := by
  have hG' : (G - (s : ℂ) • vecMulVec c (star c)).IsHermitian := by
    refine hG.sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec, star_star, RCLike.star_def,
      Complex.conj_ofReal]
  induction v using form_induction generalizing w with
  | h0 =>
    have : contract c (Pi.single ∅ 1) = 0 := by ext J; simp [contract]
    simp [formInner_single_empty_left, this]
  | hadd v v' hv hv' =>
    simp only [formInner_add_left, contract_add, hv, hv']; ring
  | hsmul a v hv =>
    simp only [formInner_smul_left, contract_smul, hv]; ring
  | hw j v hv =>
    set b : Fin n → ℂ := Pi.single j 1
    have hb : (G - (s : ℂ) • vecMulVec c (star c)) *ᵥ star b =
        G *ᵥ star b - ((s : ℂ) * (star c ⬝ᵥ star b)) • c := by
      ext i
      simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, mul_comm, mul_left_comm]
    have hc : contract ((G - (s : ℂ) • vecMulVec c (star c)) *ᵥ star b) w =
        contract (G *ᵥ star b) w - ((s : ℂ) * (star c ⬝ᵥ star b)) • contract c w := by
      rw [hb, sub_eq_add_neg, ← neg_smul, add_contract, smul_contract, neg_smul, sub_eq_add_neg]
    have hcb : conj (star c ⬝ᵥ star b) = ∑ i, c i * b i := by
      simp [dotProduct, map_sum]
    rw [formInner_wedge_left hG', hv, hc, formInner_wedge_left hG, contract_wedge c b v,
      formInner_sub_right, formInner_smul_right, sub_eq_add_neg (contract (G *ᵥ star b) w),
      ← neg_smul, contract_add, contract_smul, contract_self, smul_zero, add_zero,
      formInner_sub_left, formInner_smul_left, formInner_wedge_left hG, contract_contract c,
      formInner_neg_right, map_mul, hcb, Complex.conj_ofReal]
    ring

end CH
