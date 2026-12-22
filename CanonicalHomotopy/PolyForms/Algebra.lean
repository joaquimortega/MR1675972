/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The algebra behind (H1)–(H3)

An abstract version, in a `ℂ`-algebra `R`, of the identities for `∂̄`, `∂̄*_α` and `□_α` on
polynomial forms: `ε i`, `ι i` are the wedge product and the contraction with `dz̄_i`, `x i`, `y i`
the multiplications by `z_i`, `z̄_i`, and `d i`, `b i` the derivatives `∂_i`, `∂̄_i`.
-/

@[expose] public noncomputable section

open Finset

namespace CH

/-- Generators and relations satisfied by the operators on polynomial forms. -/
structure FormAlg {I R : Type*} [DecidableEq I] [Ring R] (ε ι x y d b : I → R) : Prop where
  car : ∀ i j, ε i * ι j + ι j * ε i = if i = j then 1 else 0
  εε : ∀ i j, ε i * ε j = -(ε j * ε i)
  ιι : ∀ i j, ι i * ι j = -(ι j * ι i)
  xε : ∀ i j, Commute (x i) (ε j)
  yε : ∀ i j, Commute (y i) (ε j)
  dε : ∀ i j, Commute (d i) (ε j)
  bε : ∀ i j, Commute (b i) (ε j)
  xι : ∀ i j, Commute (x i) (ι j)
  yι : ∀ i j, Commute (y i) (ι j)
  dι : ∀ i j, Commute (d i) (ι j)
  bι : ∀ i j, Commute (b i) (ι j)
  yy : ∀ i j, Commute (y i) (y j)
  dd : ∀ i j, Commute (d i) (d j)
  bb : ∀ i j, Commute (b i) (b j)
  db : ∀ i j, Commute (d i) (b j)
  dy : ∀ i j, Commute (d i) (y j)
  xb : ∀ i j, Commute (x i) (b j)
  xy : ∀ i j, Commute (x i) (y j)
  dx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0
  bY : ∀ i j, b i * y j = y j * b i + if i = j then 1 else 0

namespace FormAlg

variable {I R : Type*} [DecidableEq I] [Fintype I] [Ring R]

theorem sum_delta (i : I) (a : I → R) : ∑ j, (if i = j then a j else 0) = a i := by simp

theorem sum_add_delta (j : I) (f g a : I → R) (h : ∀ i, f i = g i + if j = i then a i else 0) :
    ∑ i, f i = ∑ i, g i + a j := by
  simp [h, sum_add_distrib]

omit [DecidableEq I] in
theorem sum_antisymm [Algebra ℂ R] (t : I → I → R) (h : ∀ i j, t i j = -t j i) :
    ∑ i, ∑ j, t i j = 0 := by
  have h1 : ∑ i, ∑ j, t i j = -∑ i, ∑ j, t i j := by
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ h j i
  have h2 : (2 : ℂ) • ∑ i, ∑ j, t i j = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; simp
  simpa using h2

/-- `∂̄` -/
def P (ε b : I → R) : R := ∑ i, b i * ε i
/-- Contraction with `∑ z̄_i ∂/∂z̄_i`. -/
def Z (ι y : I → R) : R := ∑ i, y i * ι i
/-- `∑ ∂_i ι_i`. -/
def G (ι d : I → R) : R := ∑ i, d i * ι i
/-- The Euler operator `∑ z_i ∂_i`, also used for `∑ z̄_i ∂̄_i`. -/
def E (x d : I → R) : R := ∑ i, x i * d i
/-- The degree operator. -/
def Q (ε ι : I → R) : R := ∑ i, ε i * ι i
/-- `∂̄*_α`, with `c = α + n`. -/
def S [Algebra ℂ R] (ε ι x y d : I → R) (c : ℂ) : R :=
  -G ι d + Z ι y * (E x d + algebraMap ℂ R c - Q ε ι)

variable {ε ι x y d b : I → R} (h : FormAlg ε ι x y d b)
include h

theorem P_mul_P [Algebra ℂ R] : P ε b * P ε b = 0 := by
  simp_rw [P, sum_mul_sum]
  refine sum_antisymm _ fun i j ↦ ?_
  rw [(h.bε j i).symm.mul_mul_mul_comm, (h.bε i j).symm.mul_mul_mul_comm, h.εε i j,
    (h.bb i j).eq, mul_neg]

theorem Z_mul_Z [Algebra ℂ R] : Z ι y * Z ι y = 0 := by
  simp_rw [Z, sum_mul_sum]
  refine sum_antisymm _ fun i j ↦ ?_
  rw [(h.yι j i).symm.mul_mul_mul_comm, (h.yι i j).symm.mul_mul_mul_comm, h.ιι i j,
    (h.yy i j).eq, mul_neg]

theorem G_mul_G [Algebra ℂ R] : G ι d * G ι d = 0 := by
  simp_rw [G, sum_mul_sum]
  refine sum_antisymm _ fun i j ↦ ?_
  rw [(h.dι j i).symm.mul_mul_mul_comm, (h.dι i j).symm.mul_mul_mul_comm, h.ιι i j,
    (h.dd i j).eq, mul_neg]

theorem G_mul_Z : G ι d * Z ι y = -(Z ι y * G ι d) := by
  simp_rw [G, Z, sum_mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [(h.yι i j).symm.mul_mul_mul_comm, (h.dι j i).symm.mul_mul_mul_comm, h.ιι j i,
    (h.dy j i).eq, mul_neg]

theorem P_mul_Z : P ε b * Z ι y + Z ι y * P ε b = E y b + Q ε ι := by
  simp_rw [P, Z, E, Q, sum_mul_sum]
  rw [sum_comm (f := fun i j ↦ y i * ι i * (b j * ε j)), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_delta i fun j ↦ y j * b j + ε j * ι j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [(h.yε j i).symm.mul_mul_mul_comm, (h.bι i j).symm.mul_mul_mul_comm, h.bY i j]
  have := h.car i j
  split_ifs at this ⊢ with hij
  · subst hij
    rw [add_mul, one_mul, add_right_comm, ← mul_add, this, mul_one]
  · rw [add_zero, ← mul_add, this, mul_zero]

theorem P_mul_G : P ε b * G ι d + G ι d * P ε b = E d b := by
  simp_rw [P, G, E, sum_mul_sum]
  rw [sum_comm (f := fun i j ↦ d i * ι i * (b j * ε j)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib, ← sum_delta i fun j ↦ d j * b j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [(h.dε j i).symm.mul_mul_mul_comm, (h.bι i j).symm.mul_mul_mul_comm, (h.db j i).symm.eq]
  have := h.car i j
  split_ifs at this ⊢ with hij
  · subst hij; rw [← mul_add, this, mul_one]
  · rw [← mul_add, this, mul_zero]

theorem Q_mul_ε (j : I) : Q ε ι * ε j = ε j * Q ε ι + ε j := by
  simp_rw [Q, sum_mul, mul_sum]
  refine sum_add_delta j _ _ ε fun i ↦ ?_
  have h1 := h.car j i
  rw [mul_assoc, eq_sub_of_add_eq' h1, mul_sub, ← mul_assoc, h.εε i j]
  split_ifs with hij
  · subst hij; noncomm_ring
  · noncomm_ring

theorem Q_mul_ι (j : I) : Q ε ι * ι j = ι j * Q ε ι - ι j := by
  simp_rw [Q, sum_mul, mul_sum, sub_eq_add_neg]
  refine sum_add_delta j _ _ (fun i ↦ -ι i) fun i ↦ ?_
  have h1 := h.car i j
  rw [mul_assoc, h.ιι i j, mul_neg, ← mul_assoc, eq_sub_of_add_eq h1, ← mul_assoc]
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; noncomm_ring
  · simp only [hij, Ne.symm hij, ite_false]; noncomm_ring

omit [DecidableEq I] h in
theorem commute_Q {a : R} (h1 : ∀ i, Commute a (ε i)) (h2 : ∀ i, Commute a (ι i)) :
    Commute a (Q ε ι) :=
  Commute.sum_right _ _ _ fun i _ ↦ (h1 i).mul_right (h2 i)

theorem Q_mul_P : Q ε ι * P ε b = P ε b * Q ε ι + P ε b := by
  simp_rw [P, mul_sum, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← (commute_Q (h.bε i) (h.bι i)).eq, mul_assoc, h.Q_mul_ε]
  noncomm_ring

theorem Q_mul_Z : Q ε ι * Z ι y = Z ι y * Q ε ι - Z ι y := by
  simp_rw [Z, mul_sum, sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← (commute_Q (h.yε i) (h.yι i)).eq, mul_assoc, h.Q_mul_ι]
  noncomm_ring

theorem Q_mul_G : Q ε ι * G ι d = G ι d * Q ε ι - G ι d := by
  simp_rw [G, mul_sum, sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← (commute_Q (h.dε i) (h.dι i)).eq, mul_assoc, h.Q_mul_ι]
  noncomm_ring

theorem d_mul_E (j : I) : d j * E x d = E x d * d j + d j := by
  simp_rw [E, mul_sum, sum_mul]
  refine sum_add_delta j _ _ d fun i ↦ ?_
  rw [← mul_assoc, h.dx j i, add_mul, mul_assoc, (h.dd j i).eq, ← mul_assoc]
  split_ifs <;> simp_all

theorem E_mul_G : E x d * G ι d = G ι d * E x d - G ι d := by
  simp_rw [G, mul_sum, sum_mul]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : Commute (ι i) (E x d) :=
    Commute.sum_right _ _ _ fun j _ ↦ ((h.xι j i).symm).mul_right (h.dι j i).symm
  rw [mul_assoc, h1.eq, ← mul_assoc, ← mul_assoc, h.d_mul_E i, add_mul, add_sub_cancel_right]

theorem E_comm_P : Commute (E x d) (P ε b) :=
  Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((h.xb i j).mul_right (h.xε i j)).mul_left ((h.db i j).mul_right (h.dε i j))

theorem E_comm_Z : Commute (E x d) (Z ι y) :=
  Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((h.xy i j).mul_right (h.xι i j)).mul_left ((h.dy i j).mul_right (h.dι i j))

/-- `∂̄*² = 0`. -/
theorem S_mul_S [Algebra ℂ R] (c : ℂ) : S ε ι x y d c * S ε ι x y d c = 0 := by
  have h1 := h.G_mul_G
  have h2 := h.Z_mul_Z
  have h3 := h.G_mul_Z
  have h4 := h.Q_mul_G
  have h5 := h.Q_mul_Z
  have h6 := h.E_mul_G
  have h7 := h.E_comm_Z.eq
  have h8 := Algebra.commutes c (G ι d)
  have h9 := Algebra.commutes c (Z ι y)
  have hA : (E x d + algebraMap ℂ R c - Q ε ι) * G ι d =
      G ι d * (E x d + algebraMap ℂ R c - Q ε ι) := by
    rw [sub_mul, add_mul, h4, h6, h8]; noncomm_ring
  have hB : (E x d + algebraMap ℂ R c - Q ε ι) * Z ι y =
      Z ι y * (E x d + algebraMap ℂ R c - Q ε ι + 1) := by
    rw [sub_mul, add_mul, h5, h7, h9]; noncomm_ring
  rw [S]
  set A := E x d + algebraMap ℂ R c - Q ε ι
  calc (-G ι d + Z ι y * A) * (-G ι d + Z ι y * A)
      = G ι d * G ι d - G ι d * Z ι y * A - Z ι y * (A * G ι d) + Z ι y * (A * Z ι y) * A := by
        noncomm_ring
    _ = -(G ι d * Z ι y + Z ι y * G ι d) * A + (Z ι y * Z ι y) * (A + 1) * A := by
        rw [hA, hB, h1]; noncomm_ring
    _ = 0 := by rw [h2, h3]; noncomm_ring

/-- **(H3)**: `□_α = (Ē + q)(E + α + n - q) - ι∂̄ - ∑ ∂_i∂̄_i`. -/
theorem box_eq [Algebra ℂ R] (c : ℂ) : P ε b * S ε ι x y d c + S ε ι x y d c * P ε b =
    (E y b + Q ε ι) * (E x d + algebraMap ℂ R c - Q ε ι) - Z ι y * P ε b - E d b := by
  have hA : (E x d + algebraMap ℂ R c - Q ε ι) * P ε b =
      P ε b * (E x d + algebraMap ℂ R c - Q ε ι - 1) := by
    rw [sub_mul, add_mul, h.Q_mul_P, h.E_comm_P.eq, Algebra.commutes c (P ε b)]; noncomm_ring
  rw [S, ← h.P_mul_Z, ← h.P_mul_G]
  set A := E x d + algebraMap ℂ R c - Q ε ι
  calc P ε b * (-G ι d + Z ι y * A) + (-G ι d + Z ι y * A) * P ε b
      = -(P ε b * G ι d + G ι d * P ε b) + P ε b * Z ι y * A + Z ι y * (A * P ε b) := by
        noncomm_ring
    _ = _ := by rw [hA]; noncomm_ring

/-- `(ι∂̄)² = (Ē + q) ι∂̄`. -/
theorem ZP_mul_ZP [Algebra ℂ R] :
    Z ι y * P ε b * (Z ι y * P ε b) = (E y b + Q ε ι) * (Z ι y * P ε b) := by
  rw [← h.P_mul_Z]
  calc _ = Z ι y * (P ε b * Z ι y + Z ι y * P ε b) * P ε b
        - Z ι y * Z ι y * (P ε b * P ε b) := by noncomm_ring
    _ = Z ι y * (P ε b * Z ι y + Z ι y * P ε b) * P ε b
        + P ε b * (Z ι y * Z ι y) * P ε b - Z ι y * (Z ι y * (P ε b * P ε b)) := by
        rw [h.P_mul_P, h.Z_mul_Z]; noncomm_ring
    _ = _ := by noncomm_ring

theorem d_mul_P (j : I) : Commute (d j) (P ε b) :=
  Commute.sum_right _ _ _ fun i _ ↦ (h.db j i).mul_right (h.dε j i)

/-- **(H2)**: `∂_j ∂̄*_α = ∂̄*_{α+1} ∂_j`. -/
theorem d_mul_S [Algebra ℂ R] (j : I) (c : ℂ) :
    d j * S ε ι x y d c = S ε ι x y d (c + 1) * d j := by
  have h1 : Commute (d j) (G ι d) :=
    Commute.sum_right _ _ _ fun i _ ↦ (h.dd j i).mul_right (h.dι j i)
  have h2 : Commute (d j) (Z ι y) :=
    Commute.sum_right _ _ _ fun i _ ↦ (h.dy j i).mul_right (h.dι j i)
  have h3 := (commute_Q (h.dε j) (h.dι j)).eq
  have h4 := h.d_mul_E j
  have h5 := (Algebra.commutes c (d j)).symm
  rw [S, S, map_add, map_one, mul_add, mul_neg, h1.eq, ← mul_assoc, h2.eq, mul_assoc, mul_sub,
    mul_add, h3, h4, h5]
  noncomm_ring

end FormAlg

end CH
