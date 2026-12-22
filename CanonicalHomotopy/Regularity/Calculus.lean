/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Fibre.Wirtinger
public import CanonicalHomotopy.HilbertComplex
public import CanonicalHomotopy.PolyForms

/-!
# Regularity in the ball: calculus of `∂/∂z_j`, `∂/∂z̄_j` and of the rotation fields

Rules for `CH.dz`, `CH.dzbar`, the words `CH.wd` in these derivatives, the operator
`CH.boxBall`, the Lie derivative `CH.lieRot` along the rotation field of the `j`-th coordinate,
and the commutation relations `∂_j □_α = □_{α+1} ∂_j`, `L_j □_α = □_α L_j`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ}

/-! ### Rules at a point -/

variable {g h : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ} {U : Set (Fin n → ℂ)}

theorem dz_def (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : dz j g z =
    (fderiv ℝ g z (Pi.single j 1) - Complex.I * fderiv ℝ g z (Pi.single j Complex.I)) / 2 := rfl

theorem dzbar_def (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : dzbar j g z =
    (fderiv ℝ g z (Pi.single j 1) + Complex.I * fderiv ℝ g z (Pi.single j Complex.I)) / 2 := rfl

theorem fderiv_conj (hg : DifferentiableAt ℝ g z) (v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ conj (g w)) z v = conj (fderiv ℝ g z v) := by
  have := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ g) z v = _
  rw [this]; rfl

theorem differentiableAt_coord (k : Fin n) (z : Fin n → ℂ) :
    DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).differentiableAt

theorem contDiff_coord (k : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : Fin n → ℂ ↦ w k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff

theorem contDiff_conj_coord (k : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : Fin n → ℂ ↦ conj (w k)) :=
  Complex.conjCLE.contDiff.comp (contDiff_coord k)

/-! ### Smoothness and symmetry of second derivatives -/

theorem ContDiffOn.dz (j : Fin n) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (dz j g) U := by
  have h := hg.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact ((h.clm_apply contDiffOn_const).sub
    (contDiffOn_const.mul (h.clm_apply contDiffOn_const))).div_const _

theorem ContDiffOn.dzbar (j : Fin n) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (dzbar j g) U := by
  have h := hg.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact ((h.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (h.clm_apply contDiffOn_const))).div_const _

theorem contDiffAt_two (hg : ContDiff ℝ ∞ g) (z : Fin n → ℂ) : ContDiffAt ℝ 2 g z :=
  (contDiff_infty.1 hg 2).contDiffAt

/-! ### Words in the derivatives -/

/-- The derivative along a word: `inl j` is `∂/∂z_j`, `inr j` is `∂/∂z̄_j`. -/
def wd : List (Fin n ⊕ Fin n) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | [], g => g
  | .inl j :: D, g => dz j (wd D g)
  | .inr j :: D, g => dzbar j (wd D g)

@[simp] theorem wd_nil : wd [] g = g := rfl
@[simp] theorem wd_inl (j : Fin n) (D : List (Fin n ⊕ Fin n)) :
    wd (.inl j :: D) g = dz j (wd D g) := rfl
@[simp] theorem wd_inr (j : Fin n) (D : List (Fin n ⊕ Fin n)) :
    wd (.inr j :: D) g = dzbar j (wd D g) := rfl

theorem ContDiffOn.wd (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (D : List (Fin n ⊕ Fin n)) :
    ContDiffOn ℝ ∞ (wd D g) U := by
  induction D with
  | nil => exact hg
  | cons d D ih => rcases d with j | j
                   · exact ContDiffOn.dz j hU ih
                   · exact ContDiffOn.dzbar j hU ih

theorem contDiff_wd (hg : ContDiff ℝ ∞ g) (D : List (Fin n ⊕ Fin n)) : ContDiff ℝ ∞ (wd D g) :=
  contDiffOn_univ.1 (ContDiffOn.wd isOpen_univ hg.contDiffOn D)

theorem contDiff_infty_dz (j : Fin n) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dz j g) :=
  contDiff_wd hg [.inl j]

theorem contDiff_infty_dzbar (j : Fin n) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dzbar j g) :=
  contDiff_wd hg [.inr j]

theorem wd_congr (hU : IsOpen U) (e : EqOn g h U) (D : List (Fin n ⊕ Fin n)) :
    EqOn (wd D g) (wd D h) U := by
  induction D with
  | nil => exact e
  | cons d D ih =>
    intro z hz
    have := ih.eventuallyEq_of_mem (hU.mem_nhds hz)
    rcases d with j | j
    · exact dz_congr this
    · exact dzbar_congr this

theorem wd_append (D D' : List (Fin n ⊕ Fin n)) : wd (D ++ D') g = wd D (wd D' g) := by
  induction D with
  | nil => rfl
  | cons d D ih => rcases d with j | j <;> simp [ih]

theorem wd_dz_comm (hg : ContDiff ℝ ∞ g) (j : Fin n) (D : List (Fin n ⊕ Fin n)) :
    wd D (dz j g) = dz j (wd D g) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    ext z
    have h := contDiffAt_two (contDiff_wd hg D) z
    rcases d with k | k
    · simp only [wd_inl, ih]; exact dz_dz_comm h
    · simp only [wd_inr, ih]; exact (dz_dzbar_comm h).symm

theorem wd_add (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (D : List (Fin n ⊕ Fin n)) :
    EqOn (wd D fun w ↦ g w + h w) (fun w ↦ wd D g w + wd D h w) U := by
  induction D with
  | nil => exact fun _ _ ↦ rfl
  | cons d D ih =>
    intro z hz
    have e := ih.eventuallyEq_of_mem (hU.mem_nhds hz)
    have h1 := ((ContDiffOn.wd hU hg D).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h2 := ((ContDiffOn.wd hU hh D).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rcases d with j | j
    · exact (dz_congr e).trans (dz_add h1 h2)
    · exact (dzbar_congr e).trans (dzbar_add h1 h2)

theorem wd_sub (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (D : List (Fin n ⊕ Fin n)) :
    EqOn (wd D fun w ↦ g w - h w) (fun w ↦ wd D g w - wd D h w) U := by
  induction D with
  | nil => exact fun _ _ ↦ rfl
  | cons d D ih =>
    intro z hz
    have e := ih.eventuallyEq_of_mem (hU.mem_nhds hz)
    have h1 := ((ContDiffOn.wd hU hg D).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h2 := ((ContDiffOn.wd hU hh D).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rcases d with j | j
    · exact (dz_congr e).trans (dz_sub h1 h2)
    · exact (dzbar_congr e).trans (dzbar_sub h1 h2)

theorem wd_const_mul (hg : ContDiff ℝ ∞ g) (c : ℂ) (D : List (Fin n ⊕ Fin n)) :
    wd D (fun w ↦ c * g w) = fun w ↦ c * wd D g w := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    ext z
    have h1 := (contDiff_wd hg D).differentiable (by simp) z
    rcases d with j | j
    · simp only [wd_inl, ih]; exact dz_const_mul c h1
    · simp only [wd_inr, ih]; exact dzbar_const_mul c h1

/-! ### The rotation fields -/

/-- The rotation field `z_j ∂/∂z_j - z̄_j ∂/∂z̄_j` acting on functions. -/
def rot (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  z j * dz j g z - conj (z j) * dzbar j g z

theorem contDiff_rot (j : Fin n) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (rot j g) :=
  ((contDiff_coord j).mul (contDiff_infty_dz j hg)).sub
    ((contDiff_conj_coord j).mul (contDiff_infty_dzbar j hg))

theorem rot_add (j : Fin n) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    rot j (fun w ↦ g w + h w) z = rot j g z + rot j h z := by
  simp only [rot, dz_add hg hh, dzbar_add hg hh]; ring

theorem rot_mul (j : Fin n) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    rot j (fun w ↦ g w * h w) z = rot j g z * h z + g z * rot j h z := by
  simp only [rot, dz_mul hg hh, dzbar_mul hg hh]; ring

theorem rot_const_mul (j : Fin n) (c : ℂ) (hg : DifferentiableAt ℝ g z) :
    rot j (fun w ↦ c * g w) z = c * rot j g z := by
  simp only [rot, dz_const_mul c hg, dzbar_const_mul c hg]; ring

theorem rot_neg (j : Fin n) : rot j (fun w ↦ -g w) z = -rot j g z := by
  simp only [rot, dz_neg, dzbar_neg]; ring

theorem rot_sum {ι : Type*} (j : Fin n) (s : Finset ι) {G : ι → (Fin n → ℂ) → ℂ}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) z) :
    rot j (fun w ↦ ∑ i ∈ s, G i w) z = ∑ i ∈ s, rot j (G i) z := by
  simp only [rot, dz_sum s hG, dzbar_sum s hG, Finset.mul_sum, ← Finset.sum_sub_distrib]

theorem rot_coord (j k : Fin n) (z : Fin n → ℂ) :
    rot j (fun w ↦ w k) z = if k = j then z k else 0 := by
  simp only [rot, dz_coord, dzbar_coord, eq_comm (a := j)]; split_ifs with e <;> simp [e]

theorem rot_conj_coord (j k : Fin n) (z : Fin n → ℂ) :
    rot j (fun w ↦ conj (w k)) z = if k = j then -conj (z k) else 0 := by
  simp only [rot, dz_conj_coord, dzbar_conj_coord, eq_comm (a := j)]; split_ifs with e <;> simp [e]

theorem rot_dz (hg : ContDiff ℝ ∞ g) (j k : Fin n) (z : Fin n → ℂ) :
    rot j (dz k g) z = dz k (rot j g) z - if j = k then dz k g z else 0 := by
  have h2 := contDiffAt_two hg z
  have d1 := (contDiff_infty_dz j hg).differentiable (by simp) z
  have d2 := (contDiff_infty_dzbar j hg).differentiable (by simp) z
  have c1 := differentiableAt_coord j z
  have c2 := (contDiff_conj_coord (m := 1) j).differentiable (by simp) z
  have : dz k (rot j g) z = _ := dz_sub (c1.mul d1) (c2.mul d2)
  rw [this, dz_mul c1 d1, dz_mul c2 d2, dz_coord, dz_conj_coord, dz_dz_comm h2 (j := k) (k := j),
    dz_dzbar_comm h2 (j := k) (k := j)]
  simp only [rot, eq_comm (a := k)]; split_ifs with e
  · subst e; ring
  · ring

theorem rot_dzbar (hg : ContDiff ℝ ∞ g) (j k : Fin n) (z : Fin n → ℂ) :
    rot j (dzbar k g) z = dzbar k (rot j g) z + if j = k then dzbar k g z else 0 := by
  have h2 := contDiffAt_two hg z
  have d1 := (contDiff_infty_dz j hg).differentiable (by simp) z
  have d2 := (contDiff_infty_dzbar j hg).differentiable (by simp) z
  have c1 := differentiableAt_coord j z
  have c2 := (contDiff_conj_coord (m := 1) j).differentiable (by simp) z
  have : dzbar k (rot j g) z = _ := dzbar_sub (c1.mul d1) (c2.mul d2)
  rw [this, dzbar_mul c1 d1, dzbar_mul c2 d2, dzbar_coord, dzbar_conj_coord,
    dzbar_dzbar_comm h2 (j := k) (k := j), ← dz_dzbar_comm h2 (j := j) (k := k)]
  simp only [rot, eq_comm (a := k)]; split_ifs with e
  · subst e; ring
  · ring

/-- The number of letters `∂/∂z̄_j` minus the number of letters `∂/∂z_j` of a word. -/
def wdChar (j : Fin n) : List (Fin n ⊕ Fin n) → ℂ
  | [] => 0
  | .inl k :: D => wdChar j D - if j = k then 1 else 0
  | .inr k :: D => wdChar j D + if j = k then 1 else 0

theorem rot_wd (hg : ContDiff ℝ ∞ g) (j : Fin n) (D : List (Fin n ⊕ Fin n)) :
    rot j (wd D g) = fun z ↦ wd D (rot j g) z + wdChar j D * wd D g z := by
  induction D with
  | nil => ext z; simp [wdChar]
  | cons d D ih =>
    ext z
    have h1 := (contDiff_wd (contDiff_rot j hg) D).differentiable (by simp) z
    have h2 := (contDiff_wd hg D).differentiable (by simp) z
    rcases d with k | k
    · rw [wd_inl, rot_dz (contDiff_wd hg D), ih, dz_add h1 (h2.const_mul _),
        dz_const_mul _ h2]
      simp only [wd_inl, wdChar]; split_ifs <;> ring
    · rw [wd_inr, rot_dzbar (contDiff_wd hg D), ih, dzbar_add h1 (h2.const_mul _),
        dzbar_const_mul _ h2]
      simp only [wd_inr, wdChar]; split_ifs <;> ring

/-! ### Forms -/

variable {α : ℝ} {f v : Form n}

/-- The coefficients are smooth on the whole space. -/
def Smooth (f : Form n) : Prop := ∀ J, ContDiff ℝ ∞ (f J)

/-- The Lie derivative along the `j`-th rotation field: `dz̄_j` has weight `-1`. -/
def lieRot (j : Fin n) (f : Form n) : Form n := fun J z ↦
  rot j (f J) z - (if j ∈ J then 1 else 0) * f J z

theorem Smooth.lieRot (hf : Smooth f) (j : Fin n) : Smooth (lieRot j f) := fun J ↦
  (contDiff_rot j (hf J)).sub (contDiff_const.mul (hf J))

theorem Smooth.lieDz (hf : Smooth f) (j : Fin n) : Smooth (lieDz j f) := fun J ↦
  contDiff_infty_dz j (hf J)

theorem Smooth.dbar (hf : Smooth f) : Smooth (dbar f) := fun _ ↦
  ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_infty_dzbar j (hf _))

/-- The Euler field `E = ∑ z_k ∂/∂z_k`. -/
def eulerFn (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ := ∑ k, z k * dz k g z

/-- One term of `dbarStarBall`. -/
def starTerm (l : Fin n) (c : ℂ) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  -dz l g z + conj (z l) * (eulerFn g z + c * g z)

theorem dbarStarBall_eq (α : ℝ) (f : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    dbarStarBall α f J z =
      ∑ l ∈ Jᶜ, sgn l J * starTerm l (α + n - (#J + 1)) (f (insert l J)) z := rfl

theorem contDiff_eulerFn (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (eulerFn g) :=
  ContDiff.sum fun k _ ↦ (contDiff_coord k).mul (contDiff_infty_dz k hg)

theorem contDiff_starTerm (hg : ContDiff ℝ ∞ g) (l : Fin n) (c : ℂ) :
    ContDiff ℝ ∞ (starTerm l c g) :=
  (contDiff_infty_dz l hg).neg.add
    ((contDiff_conj_coord l).mul ((contDiff_eulerFn hg).add (contDiff_const.mul hg)))

theorem Smooth.dbarStarBall (hf : Smooth f) (α : ℝ) : Smooth (dbarStarBall α f) :=
  fun _ ↦ ContDiff.sum fun l _ ↦ contDiff_const.mul (contDiff_starTerm (hf _) l _)

theorem starTerm_sub_mul (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (l : Fin n) (c e : ℂ)
    (z : Fin n → ℂ) :
    starTerm l c (fun w ↦ g w - e * h w) z = starTerm l c g z - e * starTerm l c h z := by
  have d1 := hg.differentiable (by simp) z
  have d2 := hh.differentiable (by simp) z
  have H (k : Fin n) : dz k (fun w ↦ g w - e * h w) z = dz k g z - e * dz k h z := by
    rw [dz_sub d1 (d2.const_mul _), dz_const_mul _ d2]
  simp only [starTerm, eulerFn, H, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ e,
    ← Finset.mul_sum]
  ring

theorem dz_starTerm (hg : ContDiff ℝ ∞ g) (j l : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    dz j (starTerm l c g) z = starTerm l (c + 1) (dz j g) z := by
  have h2 := contDiffAt_two hg z
  have dg := hg.differentiable (by simp) z
  have dd (k : Fin n) := (contDiff_infty_dz k hg).differentiable (by simp) z
  have dE := (contDiff_eulerFn hg).differentiable (by simp) z
  have dc : DifferentiableAt ℝ (fun w ↦ c * g w) z := dg.const_mul c
  have dB : DifferentiableAt ℝ (fun w ↦ eulerFn g w + c * g w) z := dE.add dc
  have dm (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k * dz k g w) z :=
    (differentiableAt_coord k z).mul (dd k)
  have dl := (contDiff_conj_coord (m := 1) l).differentiable (by simp) z
  have e1 : dz j (starTerm l c g) z = _ :=
    dz_add (dd l).neg (dl.mul dB)
  have e2 : dz j (eulerFn g) z = dz j g z + eulerFn (dz j g) z := by
    have : dz j (eulerFn g) z = _ := dz_sum _ (fun k _ ↦ dm k)
    simp only [this, dz_mul (differentiableAt_coord _ z) (dd _), dz_coord,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, dz_dz_comm h2 (j := j), eulerFn]
  rw [e1, dz_neg, dz_mul dl dB, dz_conj_coord, dz_add dE dc, dz_const_mul c dg, e2,
    dz_dz_comm h2 (j := j) (k := l)]
  simp only [starTerm]
  ring

theorem rot_starTerm (hg : ContDiff ℝ ∞ g) (j l : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    rot j (starTerm l c g) z =
      starTerm l c (rot j g) z - (if j = l then 1 else 0) * starTerm l c g z := by
  have dg := hg.differentiable (by simp) z
  have dd (k : Fin n) := (contDiff_infty_dz k hg).differentiable (by simp) z
  have dE := (contDiff_eulerFn hg).differentiable (by simp) z
  have dc : DifferentiableAt ℝ (fun w ↦ c * g w) z := dg.const_mul c
  have dB : DifferentiableAt ℝ (fun w ↦ eulerFn g w + c * g w) z := dE.add dc
  have dm (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k * dz k g w) z :=
    (differentiableAt_coord k z).mul (dd k)
  have dl := (contDiff_conj_coord (m := 1) l).differentiable (by simp) z
  have e1 : rot j (starTerm l c g) z = _ :=
    rot_add j (dd l).neg (dl.mul dB)
  have e2 : rot j (eulerFn g) z = eulerFn (rot j g) z := by
    have : rot j (eulerFn g) z = _ := rot_sum j _ (fun k _ ↦ dm k)
    rw [this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rot_mul j (differentiableAt_coord k z) (dd k), rot_coord, rot_dz hg]
    by_cases e : j = k
    · subst e; simp; ring
    · simp [e, Ne.symm e]
  rw [e1, rot_neg, rot_mul j dl dB, rot_conj_coord,
    rot_add j dE dc, rot_const_mul j c dg, e2, rot_dz hg]
  simp only [starTerm]
  by_cases e : j = l
  · subst e; simp; ring
  · simp [e, Ne.symm e]

theorem lieDz_dbar_of_smooth (hf : Smooth f) (j : Fin n) : lieDz j (dbar f) = dbar (lieDz j f) := by
  ext J z
  have hd (l : Fin n) (I : Finset (Fin n)) :=
    (contDiff_infty_dzbar l (hf I)).differentiable (by simp) z
  have : lieDz j (dbar f) J z = _ := dz_sum J (fun l _ ↦ (hd l (J.erase l)).const_mul (sgn l J))
  rw [this]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [dz_const_mul _ (hd l _), dz_dzbar_comm (contDiffAt_two (hf _) z)]; rfl

/-- **Proposition 3.2** on globally smooth forms. -/
theorem lieDz_dbarStarBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieDz j (dbarStarBall α f) = dbarStarBall (α + 1) (lieDz j f) := by
  ext J z
  have hd (l : Fin n) (c : ℂ) (I : Finset (Fin n)) :=
    (contDiff_starTerm (hf I) l c).differentiable (by simp) z
  have : lieDz j (dbarStarBall α f) J z = ∑ l ∈ Jᶜ,
      dz j (fun w ↦ sgn l J * starTerm l (α + n - (#J + 1)) (f (insert l J)) w) z :=
    dz_sum Jᶜ (fun l _ ↦ (hd l (α + n - (#J + 1)) (insert l J)).const_mul (sgn l J))
  rw [this, dbarStarBall_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dz_const_mul _ (hd l _ _), dz_starTerm (hf _)]
  congr 2; push_cast; ring

/-- `L_j` commutes with `∂̄`. -/
theorem lieRot_dbar_of_smooth (hf : Smooth f) (j : Fin n) :
    lieRot j (dbar f) = dbar (lieRot j f)
    := by
  ext J z
  have hd (l : Fin n) (I : Finset (Fin n)) :=
    (contDiff_infty_dzbar l (hf I)).differentiable (by simp) z
  have e1 : rot j (dbar f J) z = _ :=
    rot_sum j J (fun l _ ↦ (hd l (J.erase l)).const_mul (sgn l J))
  simp only [lieRot]
  rw [e1]
  simp only [dbar, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have d1 := (hf (J.erase l)).differentiable (by simp) z
  have d2 := (contDiff_rot j (hf (J.erase l))).differentiable (by simp) z
  have e2 (c : ℂ) : dzbar l (fun w ↦ rot j (f (J.erase l)) w - c * f (J.erase l) w) z =
      dzbar l (rot j (f (J.erase l))) z - c * dzbar l (f (J.erase l)) z := by
    rw [dzbar_sub d2 (d1.const_mul _), dzbar_const_mul _ d1]
  rw [rot_const_mul j _ (hd l _), rot_dzbar (hf _)]
  change _ = sgn l J * dzbar l (fun w ↦ rot j (f (J.erase l)) w - _ * f (J.erase l) w) z
  rw [e2]
  by_cases e : j = l
  · subst e; simp [hl]; ring
  · by_cases hj : j ∈ J <;> simp [e, hj]; ring

/-- `L_j` commutes with `∂̄*_α`. -/
theorem lieRot_dbarStarBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieRot j (dbarStarBall α f) = dbarStarBall α (lieRot j f) := by
  ext J z
  have hd (l : Fin n) (c : ℂ) (I : Finset (Fin n)) :=
    (contDiff_starTerm (hf I) l c).differentiable (by simp) z
  have e1 : rot j (dbarStarBall α f J) z = ∑ l ∈ Jᶜ,
      rot j (fun w ↦ sgn l J * starTerm l (α + n - (#J + 1)) (f (insert l J)) w) z :=
    rot_sum j Jᶜ (fun l _ ↦ (hd l (α + n - (#J + 1)) (insert l J)).const_mul (sgn l J))
  simp only [lieRot]
  rw [e1]
  simp only [dbarStarBall_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_compl] at hl
  rw [rot_const_mul j _ (hd l _ _), rot_starTerm (hf _)]
  change _ = sgn l J * starTerm l _ (fun w ↦ rot j (f (insert l J)) w - _ * f (insert l J) w) z
  rw [starTerm_sub_mul (contDiff_rot j (hf _)) (hf _)]
  by_cases e : j = l
  · subst e; simp [hl]
  · by_cases hj : j ∈ J <;> simp [e, hj]; ring

theorem lieDz_boxBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieDz j (boxBall α f) = boxBall (α + 1) (lieDz j f) := by
  rw [boxBall, boxBall, ← lieDz_dbar_of_smooth hf, ← lieDz_dbarStarBall_of_smooth hf,
    ← lieDz_dbar_of_smooth (hf.dbarStarBall α),
    ← lieDz_dbarStarBall_of_smooth hf.dbar]
  ext J z
  exact dz_add (((hf.dbarStarBall α).dbar J).differentiable (by simp) z)
    ((hf.dbar.dbarStarBall α J).differentiable (by simp) z)

theorem lieRot_boxBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieRot j (boxBall α f) = boxBall α (lieRot j f) := by
  rw [boxBall, boxBall, ← lieRot_dbar_of_smooth hf, ← lieRot_dbarStarBall_of_smooth hf,
    ← lieRot_dbar_of_smooth (hf.dbarStarBall α), ← lieRot_dbarStarBall_of_smooth hf.dbar]
  ext J z
  have : rot j ((dbar (dbarStarBall α f) + dbarStarBall α (dbar f)) J) z = _ :=
    rot_add j (((hf.dbarStarBall α).dbar J).differentiable (by simp) z)
      ((hf.dbar.dbarStarBall α J).differentiable (by simp) z)
  change rot j ((dbar (dbarStarBall α f) + dbarStarBall α (dbar f)) J) z - _ * (_ + _) = _
  rw [this]; simp only [lieRot, Pi.add_apply]; ring

end CH
