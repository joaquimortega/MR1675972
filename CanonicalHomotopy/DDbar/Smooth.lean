/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity

/-!
# Calculus of forms that are smooth up to the boundary of the ball

The derivatives `dz`, `dzbar` are defined with `fderiv`, so at a boundary point the derivative of a
function that is only smooth on the closed ball has no meaning. The class `BallSmooth` of the forms
that agree on the open ball with a form smooth on the closed ball is stable under all the operators
of Section 6.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {α : ℝ} {f g : Form n}

/-! ### The ball -/

theorem isOpen_dom_ball : IsOpen (dom (rhoBall n)) := by
  have : Continuous (rhoBall n) := by unfold rhoBall; fun_prop
  exact isOpen_lt this continuous_const

theorem convex_dom_rhoBall : Convex ℝ (dom (rhoBall n)) := by
  have h : ConvexOn ℝ univ (rhoBall n) := by
    have h1 : ∀ j : Fin n, ConvexOn ℝ univ fun z : Fin n → ℂ ↦ ‖z j‖ ^ 2 := fun j ↦
      ((convexOn_norm convex_univ).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)).pow (fun _ _ ↦ norm_nonneg _) 2
    have h2 : ConvexOn ℝ univ fun z : Fin n → ℂ ↦ ∑ j, ‖z j‖ ^ 2 := by
      have := Finset.sum_induction (fun j (z : Fin n → ℂ) ↦ ‖z j‖ ^ 2) (ConvexOn ℝ univ)
        (fun _ _ ↦ ConvexOn.add) (convexOn_const 0 convex_univ) (s := Finset.univ) fun j _ ↦ h1 j
      convert this using 1
      ext z; simp
    have h3 := h2.add (convexOn_const (-1) convex_univ)
    have e : rhoBall n = (fun z : Fin n → ℂ ↦ ∑ j, ‖z j‖ ^ 2) + fun _ ↦ -1 := by
      ext z; simp [rhoBall, sub_eq_add_neg]
    rwa [e]
  simpa [dom] using h.convex_lt 0

theorem zero_mem_dom_rhoBall : (0 : Fin n → ℂ) ∈ dom (rhoBall n) := by
  simp [dom, rhoBall]

theorem uniqueDiffOn_closure_rhoBall : UniqueDiffOn ℝ (closure (dom (rhoBall n))) :=
  uniqueDiffOn_convex convex_dom_rhoBall.closure
    ⟨0, mem_interior.2 ⟨_, subset_closure, isOpen_dom_ball, zero_mem_dom_rhoBall⟩⟩

/-! ### The derivatives -/

theorem dz_eqOn {D : Set (Fin n → ℂ)} (hD : IsOpen D) {u v : (Fin n → ℂ) → ℂ} (h : EqOn u v D)
    (j : Fin n) : EqOn (dz j u) (dz j v) D := fun z hz ↦ by
  have : u =ᶠ[nhds z] v := h.eventuallyEq_of_mem (hD.mem_nhds hz)
  simp only [dz, this.fderiv_eq]

theorem dzbar_eqOn {D : Set (Fin n → ℂ)} (hD : IsOpen D) {u v : (Fin n → ℂ) → ℂ}
    (h : EqOn u v D) (j : Fin n) : EqOn (dzbar j u) (dzbar j v) D := fun z hz ↦ by
  have : u =ᶠ[nhds z] v := h.eventuallyEq_of_mem (hD.mem_nhds hz)
  simp only [dzbar, this.fderiv_eq]

theorem dz_const_smul (j : Fin n) (c : ℂ) (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dz j (c • u) z = c * dz j u z := by
  have h : fderiv ℝ (c • u) z = c • fderiv ℝ u z := by
    rw [fderiv_const_smul_field]; rfl
  simp only [dz, h, smul_apply, smul_eq_mul]; ring

theorem dzbar_const_smul (j : Fin n) (c : ℂ) (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dzbar j (c • u) z = c * dzbar j u z := by
  have h : fderiv ℝ (c • u) z = c • fderiv ℝ u z := by
    rw [fderiv_const_smul_field]; rfl
  simp only [dzbar, h, smul_apply, smul_eq_mul]; ring

/-! ### Functions that are smooth up to the boundary, after a change outside the open ball -/

/-- `u` agrees on the open ball with a function that is smooth on the closed ball. -/
def FunSmooth (u : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ v, ContDiffOn ℝ ∞ v (closure (dom (rhoBall n))) ∧ EqOn u v (dom (rhoBall n))

namespace FunSmooth

variable {u v : (Fin n → ℂ) → ℂ}

theorem of_contDiffOn (h : ContDiffOn ℝ ∞ u (closure (dom (rhoBall n)))) : FunSmooth u :=
  ⟨u, h, fun _ _ ↦ rfl⟩

theorem congr (h : FunSmooth u) (e : EqOn v u (dom (rhoBall n))) : FunSmooth v :=
  let ⟨w, hw, hu⟩ := h; ⟨w, hw, e.trans hu⟩

theorem contDiffOn (h : FunSmooth u) : ContDiffOn ℝ ∞ u (dom (rhoBall n)) :=
  let ⟨_, hw, hu⟩ := h; (hw.mono subset_closure).congr hu

theorem contDiffAt (h : FunSmooth u) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    ContDiffAt ℝ ∞ u z :=
  h.contDiffOn.contDiffAt (isOpen_dom_ball.mem_nhds hz)

theorem differentiableAt (h : FunSmooth u) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    DifferentiableAt ℝ u z :=
  (h.contDiffAt hz).differentiableAt (by simp)

theorem zero : FunSmooth (0 : (Fin n → ℂ) → ℂ) := of_contDiffOn contDiffOn_const

theorem add (hu : FunSmooth u) (hv : FunSmooth v) : FunSmooth (fun z ↦ u z + v z) :=
  let ⟨a, ha, ea⟩ := hu; let ⟨b, hb, eb⟩ := hv
  ⟨fun z ↦ a z + b z, ha.add hb, fun z hz ↦ by simp only [ea hz, eb hz]⟩

theorem mul (hu : FunSmooth u) (hv : FunSmooth v) : FunSmooth (fun z ↦ u z * v z) :=
  let ⟨a, ha, ea⟩ := hu; let ⟨b, hb, eb⟩ := hv
  ⟨fun z ↦ a z * b z, ha.mul hb, fun z hz ↦ by simp only [ea hz, eb hz]⟩

theorem const_mul (c : ℂ) (hu : FunSmooth u) : FunSmooth (fun z ↦ c * u z) :=
  (of_contDiffOn contDiffOn_const).mul hu

theorem sum {ι : Type*} {s : Finset ι} {w : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ s, FunSmooth (w i)) : FunSmooth (fun z ↦ ∑ i ∈ s, w i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero (n := n)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk ↦ h k (by simp [hk]))

theorem conjugate (hu : FunSmooth u) : FunSmooth (fun z ↦ conj (u z)) :=
  let ⟨a, ha, ea⟩ := hu
  ⟨_, Complex.conjCLE.contDiff.comp_contDiffOn ha, fun z hz ↦ by simp [ea hz]⟩

/-- The key point: on the open ball `fderiv` is `fderivWithin` of the closed ball. -/
theorem fderiv_apply (hu : FunSmooth u) (a : Fin n → ℂ) : FunSmooth (fun z ↦ fderiv ℝ u z a) := by
  obtain ⟨v, hv, e⟩ := hu
  refine ⟨fun z ↦ fderivWithin ℝ v (closure (dom (rhoBall n))) z a,
    (hv.fderivWithin uniqueDiffOn_closure_rhoBall (by simp)).clm_apply contDiffOn_const,
    fun z hz ↦ ?_⟩
  have hz' := isOpen_dom_ball.mem_nhds hz
  simp only [(e.eventuallyEq_of_mem hz').fderiv_eq,
    fderivWithin_of_mem_nhds (Filter.mem_of_superset hz' subset_closure)]

theorem dz (hu : FunSmooth u) (j : Fin n) : FunSmooth (dz j u) := by
  refine ((((hu.fderiv_apply (Pi.single j 1)).add
    ((hu.fderiv_apply (Pi.single j Complex.I)).const_mul (-Complex.I))).const_mul 2⁻¹)).congr
      fun z _ ↦ ?_
  simp only [CH.dz]; ring

theorem dzbar (hu : FunSmooth u) (j : Fin n) : FunSmooth (dzbar j u) := by
  refine ((((hu.fderiv_apply (Pi.single j 1)).add
    ((hu.fderiv_apply (Pi.single j Complex.I)).const_mul Complex.I)).const_mul 2⁻¹)).congr
      fun z _ ↦ ?_
  simp only [CH.dzbar]; ring

theorem coord (j : Fin n) : FunSmooth (fun z : Fin n → ℂ ↦ z j) :=
  of_contDiffOn (by fun_prop : ContDiff ℝ ∞ fun z : Fin n → ℂ ↦ z j).contDiffOn

end FunSmooth

/-! ### Forms -/

/-- `f` agrees on the open ball with a form that is smooth on the closed ball. -/
def BallSmooth (f : Form n) : Prop := ∀ J, FunSmooth (f J)

/-- `f = g` on the open ball. -/
def BallEq (f g : Form n) : Prop := ∀ J, EqOn (f J) (g J) (dom (rhoBall n))

theorem SmoothUpTo.ballSmooth (h : SmoothUpTo (rhoBall n) f) : BallSmooth f :=
  fun J ↦ .of_contDiffOn (h J)

theorem BallSmooth.exists_smoothUpTo (h : BallSmooth f) :
    ∃ g, SmoothUpTo (rhoBall n) g ∧ BallEq f g := by
  choose g hg e using h
  exact ⟨g, hg, e⟩

theorem BallSmooth.congr (h : BallSmooth f) (e : BallEq g f) : BallSmooth g :=
  fun J ↦ (h J).congr (e J)

theorem BallSmooth.contDiffOn_one (h : BallSmooth f) (J : Finset (Fin n)) :
    ContDiffOn ℝ 1 (f J) (dom (rhoBall n)) := (h J).contDiffOn.of_le (by simp)

theorem BallSmooth.lieDz (h : BallSmooth f) (j : Fin n) : BallSmooth (lieDz j f) :=
  fun J ↦ (h J).dz j

theorem BallSmooth.dbar (h : BallSmooth f) : BallSmooth (dbar f) :=
  fun _ ↦ .sum fun j _ ↦ ((h _).dzbar j).const_mul _

theorem BallSmooth.dbarStarBall (h : BallSmooth f) (α : ℝ) : BallSmooth (dbarStarBall α f) :=
  fun J ↦ .sum fun j _ ↦ .const_mul _ (.add ((((h (insert j J)).dz j).const_mul (-1)).congr
    fun z _ ↦ by simp) ((FunSmooth.coord j).conjugate.mul
      (.add (.sum fun k _ ↦ (FunSmooth.coord k).mul ((h _).dz k)) ((h _).const_mul _))))

theorem BallSmooth.add (hf : BallSmooth f) (hg : BallSmooth g) : BallSmooth (f + g) :=
  fun J ↦ (hf J).add (hg J)

theorem BallSmooth.const_smul (c : ℂ) (hf : BallSmooth f) : BallSmooth (c • f) :=
  fun J ↦ (hf J).const_mul c

theorem BallSmooth.sub (hf : BallSmooth f) (hg : BallSmooth g) : BallSmooth (f - g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_smul (-1))

theorem dbar_ballEq (h : BallEq f g) : BallEq (dbar f) (dbar g) := fun J z hz ↦ by
  simp only [dbar]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dzbar_eqOn isOpen_dom_ball (h _) j hz]

theorem lieDz_ballEq (h : BallEq f g) (j : Fin n) : BallEq (lieDz j f) (lieDz j g) :=
  fun J ↦ dz_eqOn isOpen_dom_ball (h J) j

theorem dbarStarBall_ballEq (h : BallEq f g) (α : ℝ) :
    BallEq (dbarStarBall α f) (dbarStarBall α g) := fun J z hz ↦ by
  simp only [dbarStarBall]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dz_eqOn isOpen_dom_ball (h _) j hz, h _ hz]
  simp only [dz_eqOn isOpen_dom_ball (h _) _ hz]

/-- `∂/∂z_j` commutes with `∂̄`. -/
theorem lieDz_dbar_ballEq (h : BallSmooth f) (j : Fin n) :
    BallEq (lieDz j (dbar f)) (dbar (lieDz j f)) := fun J z hz ↦ by
  have e : dbar f J = fun w ↦ ∑ k ∈ J, (sgn k J • dzbar k (f (J.erase k))) w := by
    ext w; simp [dbar]
  simp only [lieDz, e]
  rw [dz_sum _ fun k _ ↦ (((h _).dzbar k).differentiableAt hz).const_smul _]
  simp only [dbar, dz_const_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dz_dzbar_comm (((h _).contDiffAt hz).of_le (by norm_cast))]
  rfl

theorem dbar_add_ballEq (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq (dbar (f + g)) (dbar f + dbar g) := fun J z hz ↦ by
  simp only [dbar, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [dzbar, fderiv_add ((hf _).differentiableAt hz) ((hg _).differentiableAt hz),
    add_apply]
  ring

theorem lieDz_add_ballEq (hf : BallSmooth f) (hg : BallSmooth g) (j : Fin n) :
    BallEq (lieDz j (f + g)) (lieDz j f + lieDz j g) := fun J z hz ↦ by
  simp only [lieDz, Pi.add_apply, dz,
    fderiv_add ((hf _).differentiableAt hz) ((hg _).differentiableAt hz),
    add_apply]
  ring

theorem dbar_smul (c : ℂ) (f : Form n) : dbar (c • f) = c • dbar f := by
  ext J z
  simp only [dbar, Pi.smul_apply, dzbar_const_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem lieDz_smul (c : ℂ) (f : Form n) (j : Fin n) : lieDz j (c • f) = c • lieDz j f := by
  ext J z
  simp [lieDz, dz_const_smul]

theorem dbar_sub_ballEq (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq (dbar (f - g)) (dbar f - dbar g) := fun J z hz ↦ by
  have := dbar_add_ballEq hf (hg.const_smul (-1)) J hz
  rw [dbar_smul] at this
  simpa [sub_eq_add_neg] using this

theorem lieDz_sub_ballEq (hf : BallSmooth f) (hg : BallSmooth g) (j : Fin n) :
    BallEq (lieDz j (f - g)) (lieDz j f - lieDz j g) := fun J z hz ↦ by
  have := lieDz_add_ballEq hf (hg.const_smul (-1)) j J hz
  rw [lieDz_smul] at this
  simpa [sub_eq_add_neg] using this

/-- The sign rule behind `∂̄∂̄ = 0`. -/
theorem sgn_mul_sgn_erase {j k : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) (hk : k ∈ J)
    (h : j ≠ k) : sgn j J * sgn k (J.erase j) = -(sgn k J * sgn j (J.erase k)) := by
  wlog hlt : j < k generalizing j k
  · rw [this hk hj h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm), neg_neg]
  have e1 : #{i ∈ J | i < k} = #{i ∈ J.erase j | i < k} + 1 := by
    rw [Finset.filter_erase, Finset.card_erase_add_one (by simp [hj, hlt])]
  have e2 : {i ∈ J.erase k | i < j} = {i ∈ J | i < j} := by
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hlt.le])]
  simp only [sgn, e1, e2, pow_succ]
  ring

theorem dbar_dbar (h : BallSmooth f) : BallEq (dbar (dbar f)) 0 := fun J z hz ↦ by
  have e : ∀ I, dbar f I = fun w ↦ ∑ k ∈ I, (sgn k I • dzbar k (f (I.erase k))) w := fun I ↦ by
    ext w; simp [dbar]
  let F : Fin n → Fin n → ℂ := fun j k ↦ if k = j then 0 else
    sgn j J * sgn k (J.erase j) * dzbar j (dzbar k (f ((J.erase j).erase k))) z
  have e1 : dbar (dbar f) J z = ∑ j ∈ J, ∑ k ∈ J, F j k := by
    change ∑ j ∈ J, sgn j J * dzbar j (dbar f (J.erase j)) z = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_erase (a := j) J (by simp [F]), e,
      dzbar_sum _ fun k _ ↦ (((h _).dzbar k).differentiableAt hz).const_smul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [F, ite_eq_right (Finset.ne_of_mem_erase hk), dzbar_const_smul]
    ring
  have e2 : ∀ j ∈ J, ∀ k ∈ J, F j k = -F k j := fun j hj k hk ↦ by
    by_cases hjk : j = k
    · simp [F, hjk]
    · simp only [F, ite_eq_right hjk, ite_eq_right (Ne.symm hjk)]
      rw [sgn_mul_sgn_erase hj hk hjk, Finset.erase_right_comm,
        dzbar_dzbar_comm (((h _).contDiffAt hz).of_le (by norm_cast))]
      ring
  have e3 : ∑ j ∈ J, ∑ k ∈ J, F j k = -∑ j ∈ J, ∑ k ∈ J, F j k := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ e2 k hk j hj
  rw [e1]
  exact self_eq_neg.1 e3

end CH
