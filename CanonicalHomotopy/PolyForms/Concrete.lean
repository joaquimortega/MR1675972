/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
public import CanonicalHomotopy.PolyForms.Algebra

/-!
# The operators on algebraic forms

The space `PForm n` of forms with polynomial coefficients in `z` and `z̄`, the generators of the
algebra of operators on it, and the projections on the forms of given degree and bidegree.
-/

@[expose] public noncomputable section

open Finset MvPolynomial

namespace CH

variable {n : ℕ}

/-- Algebraic forms: the coefficients are polynomials in `z` (`Sum.inl`) and `z̄` (`Sum.inr`). -/
abbrev PForm (n : ℕ) := Finset (Fin n) → MvPolynomial (Fin n ⊕ Fin n) ℂ

namespace PForm

/-! ### Signs -/

theorem sgn_mul_self (i : Fin n) (J : Finset (Fin n)) : sgn i J * sgn i J = 1 := by
  rw [sgn, ← pow_add, ← two_mul, pow_mul]; simp

theorem sgn_insert_self (i : Fin n) (J : Finset (Fin n)) : sgn i (insert i J) = sgn i J := by
  simp [sgn, filter_insert]

theorem sgn_erase_self (i : Fin n) (J : Finset (Fin n)) : sgn i (J.erase i) = sgn i J := by
  rw [sgn, sgn, filter_erase, erase_eq_of_notMem (by simp)]

theorem sgn_insert {i j : Fin n} {J : Finset (Fin n)} (hj : j ∉ J) :
    sgn i (insert j J) = (if j < i then -1 else 1) * sgn i J := by
  rw [sgn, sgn, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hj]), pow_succ']
  · rw [one_mul]

theorem sgn_erase {i j : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) :
    sgn i (J.erase j) = (if j < i then -1 else 1) * sgn i J := by
  have h := sgn_insert (i := i) (notMem_erase j J)
  rw [insert_erase hj] at h
  rw [h, ← mul_assoc]
  split_ifs <;> simp

/-! ### The generators -/

/-- The wedge product with `dz̄_j`. -/
def eps (j : Fin n) : Module.End ℂ (PForm n) where
  toFun F J := if j ∈ J then sgn j J • F (J.erase j) else 0
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by
    ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [smul_comm c]

/-- The contraction with `dz̄_j`. -/
def iot (j : Fin n) : Module.End ℂ (PForm n) where
  toFun F J := if j ∈ J then 0 else sgn j J • F (insert j J)
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by
    ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [smul_comm c]

/-- An operator on polynomials, applied to the coefficients. -/
def coef (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) : Module.End ℂ (PForm n) :=
  D.compLeft _

theorem eps_apply (j : Fin n) (F : PForm n) (J : Finset (Fin n)) :
    eps j F J = if j ∈ J then sgn j J • F (J.erase j) else 0 := rfl

theorem iot_apply (j : Fin n) (F : PForm n) (J : Finset (Fin n)) :
    iot j F J = if j ∈ J then 0 else sgn j J • F (insert j J) := rfl

theorem coef_apply (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (F : PForm n)
    (J : Finset (Fin n)) : coef D F J = D (F J) := rfl

/-- Multiplication by a variable. -/
def mulX (s : Fin n ⊕ Fin n) : Module.End ℂ (PForm n) := coef (LinearMap.mulLeft ℂ (X s))

/-- Derivative with respect to a variable. -/
def der (s : Fin n ⊕ Fin n) : Module.End ℂ (PForm n) := coef (pderiv s).toLinearMap

theorem mulX_apply (s : Fin n ⊕ Fin n) (F : PForm n) (J : Finset (Fin n)) :
    mulX s F J = X s * F J := rfl

theorem der_apply (s : Fin n ⊕ Fin n) (F : PForm n) (J : Finset (Fin n)) :
    der s F J = pderiv s (F J) := rfl

theorem coef_comm_eps (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (j : Fin n) :
    Commute (coef D) (eps j) := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [mul_apply_eq_comp, coef_apply, eps_apply]
  split_ifs <;> simp

theorem coef_comm_iot (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (j : Fin n) :
    Commute (coef D) (iot j) := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [mul_apply_eq_comp, coef_apply, iot_apply]
  split_ifs <;> simp

theorem car (i j : Fin n) : eps i * iot j + iot j * eps i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, Pi.add_apply, eps_apply, iot_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ J
    · simp [hi, sgn_erase_self, smul_smul, sgn_mul_self]
    · simp [hi, sgn_insert_self, smul_smul, sgn_mul_self]
  · rw [ite_eq_right hij]
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
      simp only [hi, hj, mem_erase, mem_insert, Ne.symm hij, hij, ite_true, ite_false, and_true,
        and_false, or_true, or_false, ne_eq, not_false_eq_true, smul_zero, add_zero,
        LinearMap.zero_apply, Pi.zero_apply]
    rw [sgn_erase hi, sgn_insert hj, erase_insert_of_ne (Ne.symm hij), smul_smul, smul_smul,
      ← add_smul]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, h.not_gt, mul_comm]
    · simp [h, h.not_gt, mul_comm]

theorem eps_anti (i j : Fin n) : eps i * eps j = -(eps j * eps i) := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [LinearMap.neg_apply, mul_apply_eq_comp, Pi.neg_apply, eps_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
      simp only [hi, hj, mem_erase, Ne.symm hij, hij, ite_true, ite_false, and_true, and_false,
        ne_eq, not_false_eq_true, smul_zero, neg_zero]
    rw [sgn_erase hi, sgn_erase hj, erase_right_comm, smul_smul, smul_smul, ← neg_smul]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, h.not_gt, mul_comm]
    · simp [h, h.not_gt, mul_comm]

theorem iot_anti (i j : Fin n) : iot i * iot j = -(iot j * iot i) := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [LinearMap.neg_apply, mul_apply_eq_comp, Pi.neg_apply, iot_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
      simp only [hi, hj, mem_insert, Ne.symm hij, hij, ite_true, ite_false, or_true, or_false,
        smul_zero, neg_zero]
    rw [sgn_insert hi, sgn_insert hj, insert_comm, smul_smul, smul_smul, ← neg_smul]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, h.not_gt, mul_comm]
    · simp [h, h.not_gt, mul_comm]

theorem coef_comm {D D' : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)}
    (h : ∀ p, D (D' p) = D' (D p)) : Commute (coef D) (coef D') :=
  LinearMap.ext fun F ↦ funext fun J ↦ h (F J)

theorem der_comm (s t : Fin n ⊕ Fin n) : Commute (der s) (der t) :=
  coef_comm fun p ↦ pderiv_comm s t p

theorem mulX_comm (s t : Fin n ⊕ Fin n) : Commute (mulX s) (mulX t) :=
  coef_comm fun p ↦ mul_left_comm (X s) (X t) p

theorem der_mul_mulX (s t : Fin n ⊕ Fin n) :
    der s * mulX t = mulX t * der s + if s = t then 1 else 0 := by
  refine LinearMap.ext fun F ↦ funext fun J ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, Pi.add_apply, der_apply, mulX_apply,
    pderiv_mul]
  split_ifs with h
  · subst h; simp [add_comm]
  · simp [pderiv_X_of_ne (Ne.symm h)]

theorem der_comm_mulX {s t : Fin n ⊕ Fin n} (h : s ≠ t) : Commute (der s) (mulX t) := by
  have := der_mul_mulX s t
  rwa [ite_eq_right h, add_zero] at this

/-- The operators on `PForm n` satisfy the relations of `FormAlg`. -/
theorem formAlg (n : ℕ) : FormAlg (R := Module.End ℂ (PForm n)) eps iot
    (fun i ↦ mulX (.inl i)) (fun i ↦ mulX (.inr i)) (fun i ↦ der (.inl i))
    (fun i ↦ der (.inr i)) where
  car := car
  εε := eps_anti
  ιι := iot_anti
  xε _ _ := coef_comm_eps _ _
  yε _ _ := coef_comm_eps _ _
  dε _ _ := coef_comm_eps _ _
  bε _ _ := coef_comm_eps _ _
  xι _ _ := coef_comm_iot _ _
  yι _ _ := coef_comm_iot _ _
  dι _ _ := coef_comm_iot _ _
  bι _ _ := coef_comm_iot _ _
  yy _ _ := mulX_comm _ _
  dd _ _ := der_comm _ _
  bb _ _ := der_comm _ _
  db _ _ := der_comm _ _
  dy _ _ := der_comm_mulX (by simp)
  xb _ _ := (der_comm_mulX (by simp)).symm
  xy _ _ := mulX_comm _ _
  dx i j := by simpa using der_mul_mulX (Sum.inl i) (Sum.inl j)
  bY i j := by simpa using der_mul_mulX (Sum.inr i) (Sum.inr j)

/-- `∂̄` on algebraic forms. -/
@[irreducible] def dbarP : Module.End ℂ (PForm n) := FormAlg.P eps fun i ↦ der (.inr i)

/-- `∂̄*_α` on algebraic forms. -/
@[irreducible] def dstarP (α : ℝ) : Module.End ℂ (PForm n) :=
  FormAlg.S eps iot (fun i ↦ mulX (.inl i)) (fun i ↦ mulX (.inr i)) (fun i ↦ der (.inl i))
    ((α : ℂ) + n)

/-- `□_α` on algebraic forms. -/
def boxP (α : ℝ) : Module.End ℂ (PForm n) := dbarP * dstarP α + dstarP α * dbarP

theorem dbarP_dbarP (F : PForm n) : dbarP (dbarP F) = 0 := by
  have h : dbarP * dbarP = (0 : Module.End ℂ (PForm n)) := by
    rw [dbarP]; exact (formAlg n).P_mul_P
  exact LinearMap.congr_fun h F

theorem dstarP_dstarP (α : ℝ) (F : PForm n) : dstarP α (dstarP α F) = 0 := by
  have h : dstarP α * dstarP α = (0 : Module.End ℂ (PForm n)) := by
    rw [dstarP]; exact (formAlg n).S_mul_S _
  exact LinearMap.congr_fun h F

theorem der_dbarP (j : Fin n) (F : PForm n) :
    der (.inl j) (dbarP F) = dbarP (der (.inl j) F) := by
  have h : der (.inl j) * dbarP = dbarP * der (.inl j) := by
    rw [dbarP]; exact ((formAlg n).d_mul_P j).eq
  exact LinearMap.congr_fun h F

theorem der_dstarP (α : ℝ) (j : Fin n) (F : PForm n) :
    der (.inl j) (dstarP α F) = dstarP (α + 1) (der (.inl j) F) := by
  have h1 : (α : ℂ) + n + 1 = ((α + 1 : ℝ) : ℂ) + n := by push_cast; ring
  have h : der (.inl j) * dstarP α = dstarP (α + 1) * der (.inl j) := by
    rw [dstarP, dstarP, ← h1]
    exact (formAlg n).d_mul_S j _
  exact LinearMap.congr_fun h F

theorem der_boxP (α : ℝ) (j : Fin n) (F : PForm n) :
    der (.inl j) (boxP α F) = boxP (α + 1) (der (.inl j) F) := by
  simp only [boxP, LinearMap.add_apply, mul_apply_eq_comp, map_add, der_dbarP, der_dstarP]

end PForm

end CH
