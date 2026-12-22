/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.DDbar.Theorem61

/-!
# The operators `K_α`, `Q_α` on `(p,q)`-forms and Proposition 6.2

`Q_α = opQ α` is the projection on the `∂̄`-closed forms. The relations proved here,

* `Q_α = I - K_α ∂̄` (`opK_pqDbar`), `∂̄K_α = Q_α` on forms without component of degree `(p,0)`
  (`pqDbar_opK`), `∂̄Q_α = 0`,
* `∂K_α = -K_{α+1}∂`, `∂Q_α = Q_{α+1}∂` (Proposition 6.2),

and their conjugates are all that Theorem 6.3 needs.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {α : ℝ} {u v : Form n} {f g h : PQForm n}

/-! ### Forms that are smooth on the ball, and equality on the ball -/

/-- `f` agrees on the open ball with a form smooth on the closed ball. -/
def PQBall (f : PQForm n) : Prop := ∀ I, BallSmooth (f I)

theorem PQSmooth.pqBall (h : PQSmooth f) : PQBall f := fun I ↦ (h I).ballSmooth

/-- A form of bidegree `(p,q)` with `q ≠ 0` has no component of degree `(·,0)`. -/
theorem IsBidegree.apply_empty_right {p q : ℕ} (h : IsBidegree p q f) (hq : q ≠ 0)
    (I : Finset (Fin n)) : f I ∅ = 0 :=
  h I ∅ (.inr (by rw [Finset.card_empty]; exact hq.symm))

/-- A form of bidegree `(p,q)` with `p ≠ 0` has no component of degree `(0,·)`. -/
theorem IsBidegree.apply_empty_left {p q : ℕ} (h : IsBidegree p q f) (hp : p ≠ 0)
    (J : Finset (Fin n)) : f ∅ J = 0 :=
  h ∅ J (.inl (by rw [Finset.card_empty]; exact hp.symm))

namespace EqBall

theorem of_ballEq (h : ∀ I, BallEq (f I) (g I)) : EqBall f g := h

theorem ballEq (h : EqBall f g) (I : Finset (Fin n)) : BallEq (f I) (g I) := h I

theorem refl (f : PQForm n) : EqBall f f := fun _ _ _ _ ↦ rfl

theorem symm (h : EqBall f g) : EqBall g f := fun I J ↦ (h I J).symm

theorem trans (h₁ : EqBall f g) (h₂ : EqBall g h) : EqBall f h :=
  fun I J ↦ (h₁ I J).trans (h₂ I J)

theorem add {f' g' : PQForm n} (h : EqBall f g) (h' : EqBall f' g') :
    EqBall (f + f') (g + g') := fun I J z hz ↦ by
  simp only [Pi.add_apply, h I J hz, h' I J hz]

theorem sub {f' g' : PQForm n} (h : EqBall f g) (h' : EqBall f' g') :
    EqBall (f - f') (g - g') := fun I J z hz ↦ by
  simp only [Pi.sub_apply, h I J hz, h' I J hz]

theorem smul (c : ℂ) (h : EqBall f g) : EqBall (c • f) (c • g) := fun I J z hz ↦ by
  simp only [Pi.smul_apply, h I J hz]

theorem neg (h : EqBall f g) : EqBall (-f) (-g) := fun I J z hz ↦ by
  simp only [Pi.neg_apply, h I J hz]

end EqBall

instance : Trans (EqBall (n := n)) EqBall EqBall := ⟨EqBall.trans⟩

namespace PQBall

theorem congr (h : PQBall f) (e : EqBall g f) : PQBall g := fun I ↦ (h I).congr (e I)

theorem add (hf : PQBall f) (hg : PQBall g) : PQBall (f + g) := fun I ↦ (hf I).add (hg I)

theorem sub (hf : PQBall f) (hg : PQBall g) : PQBall (f - g) := fun I ↦ (hf I).sub (hg I)

theorem smul (c : ℂ) (hf : PQBall f) : PQBall (c • f) := fun I ↦ (hf I).const_smul c

theorem neg (hf : PQBall f) : PQBall (-f) := by simpa using hf.smul (-1)

theorem dbar (hf : PQBall f) : PQBall (pqDbar f) := fun I ↦ (hf I).dbar

theorem d (hf : PQBall f) : PQBall (pqD f) := fun _ J ↦
  .const_mul _ (.sum fun k _ ↦ ((hf _ J).dz k).const_mul _)

theorem conjugate (hf : PQBall f) : PQBall (pqConj f) := fun I J ↦ (hf J I).conjugate.const_mul _

end PQBall

theorem PQSmooth.add (hf : PQSmooth f) (hg : PQSmooth g) : PQSmooth (f + g) :=
  fun I J ↦ (hf I J).add (hg I J)

theorem PQSmooth.sub (hf : PQSmooth f) (hg : PQSmooth g) : PQSmooth (f - g) :=
  fun I J ↦ (hf I J).sub (hg I J)

theorem PQSmooth.smul (c : ℂ) (hf : PQSmooth f) : PQSmooth (c • f) :=
  fun I J ↦ contDiffOn_const.mul (hf I J)

theorem PQSmooth.conjugate (hf : PQSmooth f) : PQSmooth (pqConj f) :=
  fun I J ↦ contDiffOn_const.mul (Complex.conjCLE.contDiff.comp_contDiffOn (hf J I))

/-! ### `∂`, `∂̄` and conjugation -/

theorem pqDbar_congr (h : EqBall f g) : EqBall (pqDbar f) (pqDbar g) := fun I ↦ dbar_ballEq (h I)

theorem pqDbar_smul (c : ℂ) (f : PQForm n) : pqDbar (c • f) = c • pqDbar f :=
  funext fun I ↦ dbar_smul c (f I)

theorem pqDbar_sub (hf : PQBall f) (hg : PQBall g) :
    EqBall (pqDbar (f - g)) (pqDbar f - pqDbar g) := fun I ↦ dbar_sub_ballEq (hf I) (hg I)

theorem pqDbar_pqDbar (hf : PQBall f) : EqBall (pqDbar (pqDbar f)) 0 := fun I ↦ dbar_dbar (hf I)

theorem pqConj_pqConj (f : PQForm n) : pqConj (pqConj f) = f := by
  ext I J z
  have : (-1 : ℂ) ^ (#I * #J) * (-1) ^ (#I * #J) = 1 := by rw [← mul_pow]; simp
  simp only [pqConj, map_mul, map_pow, map_neg, map_one, Complex.conj_conj, mul_comm #J #I,
    ← mul_assoc, this, one_mul]

theorem pqConj_congr (h : EqBall f g) : EqBall (pqConj f) (pqConj g) := fun I J z hz ↦ by
  simp only [pqConj, h J I hz]

theorem pqConj_smul (c : ℂ) (f : PQForm n) : pqConj (c • f) = conj c • pqConj f := by
  ext I J z; simp only [pqConj, Pi.smul_apply, smul_eq_mul, map_mul]; ring

theorem pqConj_sub (f g : PQForm n) : pqConj (f - g) = pqConj f - pqConj g := by
  ext I J z; simp only [pqConj, Pi.sub_apply, map_sub]; ring

theorem pqConj_add (f g : PQForm n) : pqConj (f + g) = pqConj f + pqConj g := by
  ext I J z; simp only [pqConj, Pi.add_apply, map_add]; ring

theorem pqConj_neg (f : PQForm n) : pqConj (-f) = -pqConj f := by
  ext I J z; simp [pqConj]

theorem pqConj_zero : pqConj (0 : PQForm n) = 0 := by ext I J z; simp [pqConj]

/-- `∂f̄` is the conjugate of `∂̄f`. -/
theorem pqD_pqConj (f : PQForm n) : pqD (pqConj f) = pqConj (pqDbar f) := by
  ext I J z
  simp only [pqD, pqConj, pqDbar, dbar, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have e : pqConj f (I.erase k) J =
      ((-1 : ℂ) ^ (#(I.erase k) * #J)) • fun z ↦ conj (f J (I.erase k) z) := rfl
  have hs : conj (sgn k I) = sgn k I := by simp [sgn]
  have hc : #I * #J = #(I.erase k) * #J + #J := by
    rw [← Finset.card_erase_add_one hk]; ring
  rw [e, dz_const_smul, dz_conj, hs, hc, pow_add]
  ring

theorem pqDbar_pqConj (f : PQForm n) : pqDbar (pqConj f) = pqConj (pqD f) := by
  have := pqD_pqConj (pqConj f)
  rw [pqConj_pqConj] at this
  rw [this, pqConj_pqConj]

theorem pqD_congr (h : EqBall f g) : EqBall (pqD f) (pqD g) := by
  have := pqConj_congr (pqDbar_congr (pqConj_congr h))
  simpa only [pqDbar_pqConj, pqConj_pqConj] using this

theorem pqD_smul (c : ℂ) (f : PQForm n) : pqD (c • f) = c • pqD f := by
  ext I J z
  have : ∀ k, (c • f) (I.erase k) J = c • f (I.erase k) J := fun _ ↦ rfl
  simp only [pqD, this, dz_const_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem pqD_sub (hf : PQBall f) (hg : PQBall g) : EqBall (pqD (f - g)) (pqD f - pqD g) := by
  have := pqConj_congr (pqDbar_sub hf.conjugate hg.conjugate)
  simpa only [← pqConj_sub, pqDbar_pqConj, pqConj_pqConj] using this

/-- `∂∂̄ = -∂̄∂`. -/
theorem pqD_pqDbar (hf : PQBall f) : EqBall (pqD (pqDbar f)) (-pqDbar (pqD f)) := fun I J z hz ↦ by
  have e1 : ∀ k, dz k (pqDbar f (I.erase k) J) z =
      ∑ j ∈ J, sgn j J * dz k (dzbar j (f (I.erase k) (J.erase j))) z := fun k ↦ by
    have : pqDbar f (I.erase k) J =
        fun w ↦ ∑ j ∈ J, (sgn j J • dzbar j (f (I.erase k) (J.erase j))) w := by
      ext w; simp [pqDbar, dbar]
    rw [this, dz_sum _ fun j _ ↦ (((hf _ _).dzbar j).differentiableAt hz).const_smul _]
    simp only [dz_const_smul]
  have e2 : ∀ j, dzbar j (pqD f I (J.erase j)) z = (-1) ^ #(J.erase j) *
      ∑ k ∈ I, sgn k I * dzbar j (dz k (f (I.erase k) (J.erase j))) z := fun j ↦ by
    have : pqD f I (J.erase j) = (-1 : ℂ) ^ #(J.erase j) •
        fun w ↦ ∑ k ∈ I, (sgn k I • dz k (f (I.erase k) (J.erase j))) w := by
      ext w; simp [pqD]
    rw [this, dzbar_const_smul,
      dzbar_sum _ fun k _ ↦ (((hf _ _).dz k).differentiableAt hz).const_smul _]
    simp only [dzbar_const_smul]
  change (-1) ^ #J * ∑ k ∈ I, sgn k I * dz k (pqDbar f (I.erase k) J) z =
    -∑ j ∈ J, sgn j J * dzbar j (pqD f I (J.erase j)) z
  simp only [e1, e2, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dz_dzbar_comm (((hf _ _).contDiffAt hz).of_le (by norm_cast)),
    ← Finset.card_erase_add_one hj, pow_succ]
  ring

/-! ### The operators `K_α` and `Q_α` -/

/-- Remove the component of degree `0`. -/
def mask (u : Form n) : Form n := fun J ↦ if J = ∅ then 0 else u J

theorem mask_empty (u : Form n) : mask u ∅ = 0 := by simp [mask]

theorem mask_eq (h : u ∅ = 0) : mask u = u := by
  ext J z; by_cases hJ : J = ∅ <;> simp [mask, hJ, h]

/-- Removing the part of degree `0` preserves smoothness up to the boundary. -/
theorem _root_.CH.SmoothUpTo.mask (h : SmoothUpTo (rhoBall n) u) :
    SmoothUpTo (rhoBall n) (mask u) := fun J ↦ by
  by_cases hJ : J = ∅
  · simp only [CH.mask, hJ, ite_true]
    exact contDiffOn_const (c := (0 : ℂ))
  · simpa [CH.mask, hJ] using h J

theorem BallSmooth.mask (h : BallSmooth u) : BallSmooth (mask u) := fun J ↦ by
  by_cases hJ : J = ∅
  · simpa [CH.mask, hJ] using FunSmooth.zero (n := n)
  · simpa [CH.mask, hJ] using h J

theorem mask_congr (h : BallEq u v) : BallEq (mask u) (mask v) := fun J z hz ↦ by
  by_cases hJ : J = ∅ <;> simp [mask, hJ, h J hz]

/-- `K_α f` is smooth up to the boundary, whatever `f` is. -/
theorem pqSmooth_opK (α : ℝ) (f : PQForm n) : PQSmooth (opK α f) := fun I J ↦ by
  by_cases h : ∃ u, SmoothUpTo (rhoBall n) u ∧
      IsCanonical (rhoBall n) α (fun J ↦ if J = ∅ then 0 else f I J) u
  · exact (h.choose_spec.1 J).congr fun z hz ↦ by simp [opK, hz, h]
  · exact (contDiffOn_const (c := (0 : ℂ))).congr fun z _ ↦ by
      simp only [opK, h, and_false, dite_false]

theorem pqSmooth_opQ (α : ℝ) (f : PQForm n) : PQSmooth (opQ α f) := fun I J ↦ by
  by_cases h : ∃ u, SmoothUpTo (rhoBall n) u ∧ IsProj (rhoBall n) α (f I) u
  · exact (h.choose_spec.1 J).congr fun z hz ↦ by simp [opQ, hz, h]
  · exact (contDiffOn_const (c := (0 : ℂ))).congr fun z _ ↦ by
      simp only [opQ, h, and_false, dite_false]

/-- The defining property of `opK`. -/
theorem isCanonical_opK (hα : 0 < α) (hf : PQBall f) (I : Finset (Fin n)) :
    IsCanonical (rhoBall n) α (mask (f I)) (opK α f I) := by
  obtain ⟨s, hs, e⟩ := (hf I).mask.exists_smoothUpTo
  have e' : BallEq (mask s) (mask (f I)) := fun J z hz ↦ by
    by_cases hJ : J = ∅
    · simp [mask, hJ]
    · simpa [mask, hJ] using (e J hz).symm
  obtain ⟨u, hu, h⟩ := theorem52_canonical hα hs.mask (mask_empty s)
  have h : ∃ u, SmoothUpTo (rhoBall n) u ∧
      IsCanonical (rhoBall n) α (fun J ↦ if J = ∅ then 0 else f I J) u :=
    ⟨u, hu, h.congr e'.aeForm (mask_empty _) (AEForm.refl u)⟩
  refine h.choose_spec.2.congr (AEForm.refl _) (mask_empty _) (BallEq.aeForm fun J z hz ↦ ?_)
  simp [opK, subset_closure hz, h]

/-- The defining property of `opQ`. -/
theorem isProj_opQ (hα : 0 < α) (hf : PQBall f) (I : Finset (Fin n)) :
    IsProj (rhoBall n) α (f I) (opQ α f I) := by
  obtain ⟨s, hs, e⟩ := (hf I).exists_smoothUpTo
  obtain ⟨u, hu, h⟩ := theorem52_proj hα hs
  have h : ∃ u, SmoothUpTo (rhoBall n) u ∧ IsProj (rhoBall n) α (f I) u :=
    ⟨u, hu, h.congr e.symm.aeForm (AEForm.refl u)⟩
  refine h.choose_spec.2.congr (AEForm.refl _) (BallEq.aeForm fun J z hz ↦ ?_)
  simp [opQ, subset_closure hz, h]

theorem PQBall.opK (α : ℝ) (f : PQForm n) : PQBall (opK α f) := (pqSmooth_opK α f).pqBall

theorem PQBall.opQ (α : ℝ) (f : PQForm n) : PQBall (opQ α f) := (pqSmooth_opQ α f).pqBall

theorem opK_unique (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)} (hu : BallSmooth u)
    (h : IsCanonical (rhoBall n) α (mask (f I)) u) : BallEq (opK α f I) u :=
  AEForm.ballEq (IsCanonical.ae_eq (isDefining_rhoBall n) hα (isCanonical_opK hα hf I) h)
    ((pqSmooth_opK α f).pqBall I) hu

theorem opQ_unique (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)} (hu : BallSmooth u)
    (h : IsProj (rhoBall n) α (f I) u) : BallEq (opQ α f I) u :=
  AEForm.ballEq (IsProj.ae_unique (isDefining_rhoBall n) hα (isProj_opQ hα hf I) h)
    ((pqSmooth_opQ α f).pqBall I) hu

theorem opK_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opK α f) (opK α g) := fun I ↦
  opK_unique hα (hg.congr h) (PQBall.opK α g I)
    ((isCanonical_opK hα hg I).congr (mask_congr (h I)).symm.aeForm (mask_empty _) (AEForm.refl _))

theorem opQ_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opQ α f) (opQ α g) := fun I ↦
  opQ_unique hα (hg.congr h) (PQBall.opQ α g I)
    ((isProj_opQ hα hg I).congr (BallEq.symm (h I)).aeForm (AEForm.refl _))

theorem opK_smul (hα : 0 < α) (c : ℂ) (hf : PQBall f) :
    EqBall (opK α (c • f)) (c • opK α f) := fun I ↦
  opK_unique hα (hf.smul c) ((PQBall.opK α f).smul c I) (by
    have := (isCanonical_opK hα hf I).const_smul c
    convert this using 1
    ext J z; by_cases hJ : J = ∅ <;> simp [mask, hJ])

theorem opQ_sub (hα : 0 < α) (hf : PQBall f) (hg : PQBall g) :
    EqBall (opQ α (f - g)) (opQ α f - opQ α g) := fun I ↦
  opQ_unique hα (hf.sub hg) ((PQBall.opQ α f).sub (.opQ α g) I) (by
    have := (isProj_opQ hα hf I).add (isDefining_rhoBall n) ((isProj_opQ hα hg I).const_smul (-1))
    simpa [sub_eq_add_neg] using this)

/-- `∂̄Q_α = 0`. -/
theorem pqDbar_opQ (hα : 0 < α) (hf : PQBall f) : EqBall (pqDbar (opQ α f)) 0 := fun I ↦
  (BallSmooth.isClosedL2_iff hα (PQBall.opQ α f I)).1 (isProj_opQ hα hf I).2.1

theorem isCoclosedL2_zero : IsCoclosedL2 (rhoBall n) α (0 : Form n) :=
  ⟨MemL2.zero, fun g _ ↦ by simpa using ip_smul_left (ρ := rhoBall n) (α := α) 0 0 g⟩

/-- `Q_α f = f` for closed forms. -/
theorem opQ_eq_self (hα : 0 < α) (hf : PQBall f) (h : EqBall (pqDbar f) 0) :
    EqBall (opQ α f) f := fun I ↦
  opQ_unique hα hf (hf I) ⟨(hf I).memL2 hα, (BallSmooth.isClosedL2_iff hα (hf I)).2 (h I), by
    simpa using isCoclosedL2_zero⟩

/-- **The homotopy formula** in all degrees: `K_α∂̄f = f - Q_α f`. -/
theorem opK_pqDbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opK α (pqDbar f)) (f - opQ α f) := fun I ↦ by
  have hs : BallSmooth (f I - opQ α f I) := (hf I).sub (PQBall.opQ α f I)
  have h0 : dbar (f I) ∅ = 0 := by ext z; simp [dbar]
  refine opK_unique hα hf.dbar hs ⟨mask_empty _, (isProj_opQ hα hf I).2.2, dbar (f I), ?_, ?_⟩
  · rw [pqDbar, mask_eq h0]
    exact ⟨(hf I).dbar.memL2 hα,
      (BallSmooth.isClosedL2_iff hα (hf I).dbar).2 (dbar_dbar (hf I)), by
        simpa using isCoclosedL2_zero⟩
  · refine hs.isWeakDbar.congr_ae (AEForm.refl _) (BallEq.aeForm fun J z hz ↦ ?_)
    have h1 := dbar_sub_ballEq (hf I) (PQBall.opQ α f I) J hz
    have h2 := pqDbar_opQ hα hf I J hz
    simp only [pqDbar, Pi.sub_apply, Pi.zero_apply] at h1 h2
    rw [h1, h2, sub_zero]

/-- `∂̄K_α = Q_α` on the forms without component of degree `(p,0)`. -/
theorem pqDbar_opK (hα : 0 < α) (hf : PQBall f) (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) :
    EqBall (pqDbar (opK α f)) (opQ α f) := fun I ↦ by
  have hρ := isDefining_rhoBall n
  have hm : BallEq (mask (f I)) (f I) := fun J z hz ↦ by
    by_cases hJ : J = ∅
    · simpa [mask, hJ] using (h0 I hz).symm
    · simp [mask, hJ]
  obtain ⟨_, _, p, hp, h⟩ := isCanonical_opK hα hf I
  have h1 := (hp.congr hm.aeForm (AEForm.refl p)).ae_unique hρ hα (isProj_opQ hα hf I)
  exact BallEq.symm ((h.congr_ae (AEForm.refl _) h1).ballEq (PQBall.opK α f I) (PQBall.opQ α f I))

/-! ### Proposition 6.2 -/

theorem mask_lieDz (j : Fin n) (u : Form n) : mask (lieDz j u) = lieDz j (mask u) := by
  ext J z
  by_cases hJ : J = ∅
  · simp only [mask, lieDz, hJ, ite_true]
    exact (dz_const (j := j) (0 : ℂ)).symm
  · simp [mask, hJ, lieDz]

theorem pqD_eq_sum (f : PQForm n) (I : Finset (Fin n)) :
    pqD f I = ∑ k ∈ I, sgn k I • twist (lieDz k (f (I.erase k))) := by
  ext J z
  simp only [pqD, twist, lieDz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem IsProj.sum {ι : Type*} (s : Finset ι) {F G : ι → Form n}
    (h : ∀ i ∈ s, IsProj (rhoBall n) α (F i) (G i)) :
    IsProj (rhoBall n) α (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemL2.zero, ⟨MemL2.zero, IsWeakDbar.zero⟩, by simpa using isCoclosedL2_zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (isDefining_rhoBall n) (ih fun k hk ↦ h k (by simp [hk]))

theorem IsCanonical.sum {ι : Type*} (s : Finset ι) {F G : ι → Form n}
    (h : ∀ i ∈ s, IsCanonical (rhoBall n) α (F i) (G i)) :
    IsCanonical (rhoBall n) α (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl, isCoclosedL2_zero, 0, ⟨MemL2.zero, ⟨MemL2.zero, IsWeakDbar.zero⟩,
      by simpa using isCoclosedL2_zero⟩, IsWeakDbar.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (isDefining_rhoBall n) (ih fun k hk ↦ h k (by simp [hk]))

/-- `∂K_α = -K_{α+1}∂`. -/
theorem pqD_opK (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqD (opK α f)) (-opK (α + 1) (pqD f)) := by
  have hα' : 0 < α + 1 := by linarith
  suffices h : EqBall (opK (α + 1) (pqD f)) (-pqD (opK α f)) by simpa using h.neg.symm
  refine fun I ↦ opK_unique hα' hf.d ((PQBall.opK α f).d.neg I) ?_
  have h1 := IsCanonical.sum I fun k _ ↦ (((isCanonical_opK hα hf (I.erase k)).lieDz hα k
    (hf _).mask (PQBall.opK α f _)).twist).const_smul (sgn k I)
  convert h1 using 1
  · rw [pqD_eq_sum]
    ext J z
    simp only [← mask_lieDz]
    by_cases hJ : J = ∅ <;> simp [mask, twist, hJ]
  · rw [Pi.neg_apply, pqD_eq_sum]
    simp

/-- `∂Q_α = Q_{α+1}∂`. -/
theorem pqD_opQ (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqD (opQ α f)) (opQ (α + 1) (pqD f)) := by
  have hα' : 0 < α + 1 := by linarith
  refine EqBall.symm fun I ↦ opQ_unique hα' hf.d ((PQBall.opQ α f).d I) ?_
  rw [pqD_eq_sum, pqD_eq_sum]
  exact IsProj.sum I fun k _ ↦ (((isProj_opQ hα hf (I.erase k)).lieDz hα k
    (hf _) (PQBall.opQ α f _)).twist).const_smul (sgn k I)

/-- **Proposition 6.2** for `K_α`. -/
theorem prop62_canonical (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opK α f)) (-opK (α + 1) (pqD f)) := pqD_opK hα hf.pqBall

/-- **Proposition 6.2** for the projections; on `(p,0)`-forms `opQ` is `P_α`. -/
theorem prop62_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opQ α f)) (opQ (α + 1) (pqD f)) := pqD_opQ hα hf.pqBall

/-- `opQ` is `∂̄K_α` on `(p,q)`-forms with `q ≥ 1`. -/
theorem opQ_eq_pqDbar_opK {p q : ℕ} (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q)
    (hd : IsBidegree p q f) : EqBall (opQ α f) (pqDbar (opK α f)) := by
  have h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n)) := fun I z _ ↦
    congrFun (hd.apply_empty_right (by lia) I) z
  exact fun I J z hz ↦ (pqDbar_opK hα hf.pqBall h0 I J hz).symm

/-- The homotopy formula in every bidegree: `K_α ∂̄f = f - ∂̄K_α f`, and `K_α ∂̄f = f - P_α f` on
`(p,0)`-forms. -/
theorem homotopy_pq_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (opK α (pqDbar f)) (f - opQ α f) := opK_pqDbar hα hf.pqBall

/-- The homotopy formula for `(p,q)`-forms, `q ≥ 1`. -/
theorem homotopy_pq {p q : ℕ} (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q)
    (hd : IsBidegree p q f) : EqBall (pqDbar (opK α f) + opK α (pqDbar f)) f := by
  have h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n)) := fun I z _ ↦
    congrFun (hd.apply_empty_right (by lia) I) z
  have h1 := (pqDbar_opK hα hf.pqBall h0).add (opK_pqDbar hα hf.pqBall)
  simpa using h1

end CH
