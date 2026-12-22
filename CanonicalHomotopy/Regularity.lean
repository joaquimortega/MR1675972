/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Approx

/-!
# Theorem 5.2: regularity up to the boundary in the ball

For every form `f` smooth on the closed ball there are forms `v`, `h`, smooth on the closed ball,
with `f = ∂̄∂̄*_α v + ∂̄*_α∂̄v + h`, where `h` is a holomorphic function
(`CH.exists_smooth_decomp`).
Theorem 5.2 for `K_α`, for the projections, for `K*_α` and for `□_α` follows by algebra, because
forms in `𝓔_*` are in the domain of `∂̄*_α` (Proposition 3.6).
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {α : ℝ} {f g h u v w : Form n}

/-- Equality on the open ball. -/
def EqB (f g : Form n) : Prop := ∀ J, EqOn (f J) (g J) (dom (rhoBall n))

/-! ### Linearity and locality of the operators on the open ball -/

/-- The coefficients are smooth on the open ball. -/
def SmoothB (f : Form n) : Prop := ∀ J, ContDiffOn ℝ ∞ (f J) (dom (rhoBall n))

theorem SmoothUpTo.smoothB (hf : SmoothUpTo (rhoBall n) f) : SmoothB f :=
  fun J ↦ (hf J).mono subset_closure

theorem Smooth.smoothB (hf : Smooth f) : SmoothB f := fun J ↦ (hf J).contDiffOn

theorem dbar_congr (e : EqB f g) : EqB (dbar f) (dbar g) := fun J z hz ↦
  Finset.sum_congr rfl fun j _ ↦ by
    rw [dzbar_congr ((e (J.erase j)).eventuallyEq_of_mem (isOpen_domBall.mem_nhds hz))]

theorem dbarStarBall_congr (e : EqB f g) : EqB (dbarStarBall α f) (dbarStarBall α g) :=
  fun J z hz ↦ Finset.sum_congr rfl fun j _ ↦ by
    have := (e (insert j J)).eventuallyEq_of_mem (isOpen_domBall.mem_nhds hz)
    simp only [fun k ↦ dz_congr (j := k) this, this.eq_of_nhds]

theorem SmoothB.dbar (hf : SmoothB f) : SmoothB (dbar f) := fun _ ↦
  ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (ContDiffOn.dzbar j isOpen_domBall (hf _))

theorem dbar_sub (hf : SmoothB f) (hg : SmoothB g) :
    EqB (dbar (f - g)) (dbar f - dbar g) := by
  intro J z hz
  have d {f : Form n} (hf : SmoothB f) (I : Finset (Fin n)) : DifferentiableAt ℝ (f I) z :=
    ((hf I).contDiffAt (isOpen_domBall.mem_nhds hz)).differentiableAt (by simp)
  simp only [CH.dbar, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact dzbar_sub (d hf _) (d hg _)

theorem dbarStarBall_sub (hf : SmoothB f) (hg : SmoothB g) :
    EqB (dbarStarBall α (f - g)) (dbarStarBall α f - dbarStarBall α g) := by
  intro J z hz
  have d {f : Form n} (hf : SmoothB f) (I : Finset (Fin n)) : DifferentiableAt ℝ (f I) z :=
    ((hf I).contDiffAt (isOpen_domBall.mem_nhds hz)).differentiableAt (by simp)
  have e (k : Fin n) (I : Finset (Fin n)) : dz k ((f - g) I) z = dz k (f I) z - dz k (g I) z :=
    dz_sub (d hf _) (d hg _)
  simp only [CH.dbarStarBall, Pi.sub_apply] at e ⊢
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [e, mul_sub, Finset.sum_sub_distrib]
  ring

theorem SmoothB.dbarStarBall (hf : SmoothB f) : SmoothB (dbarStarBall α f) := fun _ ↦
  ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul
    ((ContDiffOn.dz j isOpen_domBall (hf _)).neg.add ((contDiff_conj_coord j).contDiffOn.mul
      ((ContDiffOn.sum fun k _ ↦ (contDiff_coord k).contDiffOn.mul
        (ContDiffOn.dz k isOpen_domBall (hf _))).add (contDiffOn_const.mul (hf _)))))

theorem boxBall_sub (hf : SmoothB f) (hg : SmoothB g) :
    EqB (boxBall α (f - g)) (boxBall α f - boxBall α g) := by
  intro J z hz
  have h1 := dbar_congr (dbarStarBall_sub (α := α) hf hg) J hz
  have h2 := dbar_sub (hf.dbarStarBall (α := α)) (hg.dbarStarBall (α := α)) J hz
  have h3 := dbarStarBall_congr (α := α) (dbar_sub hf hg) J hz
  have h4 := dbarStarBall_sub (α := α) hf.dbar hg.dbar J hz
  simp only [boxBall, Pi.add_apply, Pi.sub_apply] at *
  rw [h1, h2, h3, h4]; ring

/-! ### Representatives smooth on the closed ball -/

theorem smoothUpTo_zero : SmoothUpTo (rhoBall n) (0 : Form n) := fun _ ↦ contDiffOn_const

theorem exists_rep_dbar (hf : SmoothUpTo (rhoBall n) f) :
    ∃ g, SmoothUpTo (rhoBall n) g ∧ EqB g (dbar f) := by
  obtain ⟨g, h1, h2⟩ := hf.exists_dbar (isDefining_rhoBall n)
  exact ⟨g, h1, fun J z hz ↦ (h2 J hz).symm⟩

theorem exists_rep_dbarStar (α : ℝ) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ g, SmoothUpTo (rhoBall n) g ∧ EqB g (dbarStarBall α f) := by
  obtain ⟨g, h1, h2⟩ := hf.exists_dbarStar (α := α) (isDefining_rhoBall n)
  rw [dbarStar_rhoBall] at h2
  exact ⟨g, h1, fun J z hz ↦ (h2 J hz).symm⟩

/-! ### Constant null families -/

/-- A constant family that is null in `L²` vanishes on the ball. -/
theorem eqOn_zero_of_null {g : (Fin n → ℂ) → ℂ}
    (hg : AllNull (L2Null (atTop : Filter ℕ)) fun _ ↦ g) : EqOn g 0 (dom (rhoBall n)) := by
  have h0 : eLpNorm g 2 (volume.restrict (dom (rhoBall n))) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hg.null [])
  have hc := (hg.smooth 0).continuousOn
  have h1 := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
  exact Measure.eqOn_open_of_ae_eq h1 isOpen_domBall hc continuousOn_const

theorem UnifNull.comp_tendsto {ι κ : Type*} {l : Filter ι} {m : Filter κ} {φ : κ → ι}
    (hφ : Tendsto φ m l) {a : ι → (Fin n → ℂ) → ℂ} (ha : AllNull (UnifNull l) a) :
    AllNull (UnifNull m) fun i ↦ a (φ i) :=
  ⟨fun _ ↦ ha.smooth _, fun D ε hε ↦ hφ.eventually (ha.null D ε hε)⟩

/-- `∂̄² = 0` on forms smooth up to the boundary, by density of the polynomial forms. -/
theorem dbar_dbar_eqB (hf : SmoothUpTo (rhoBall n) f) : EqB (dbar (dbar f)) 0 := by
  obtain ⟨p, hp, -, h⟩ := exists_poly_approx_smooth hf
  have hQ := isNullClass_L2 (n := n) (atTop : Filter ℕ)
  intro J
  have h1 := AllNull.dbar hQ (AllNull.dbar (F := fun k ↦ p k - f) hQ fun I ↦ (h I).l2Null) J
  have h2 : AllNull (L2Null atTop) fun _ : ℕ ↦ dbar (dbar f) J := by
    refine (h1.const_mul hQ (-1)).congr hQ fun k z hz ↦ ?_
    have e1 := dbar_congr (dbar_sub (hp k).smooth.smoothB hf.smoothB) J hz
    have e2 := dbar_sub (hp k).smooth.dbar.smoothB hf.smoothB.dbar J hz
    simp only [Pi.sub_apply] at e2
    rw [e1, e2, dbar_dbar_of_isPoly (hp k)]
    simp
  exact eqOn_zero_of_null h2

/-! ### The decomposition -/

/-- The limit of `N_α` on the approximations. -/
theorem exists_limit_polyN (hα : 0 < α) {p : ℕ → Form n} (hp : ∀ k, IsPoly (p k))
    (h : ∀ J, AllNull (UnifNull atTop) fun k z ↦ p k J z - f J z) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧
      ∀ J, AllNull (L2Null atTop) fun k z ↦ polyN α (p k) J z - v J z := by
  have hQ := isNullClass_unif (n := n) (atTop : Filter (ℕ × ℕ))
  have t1 : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have t2 : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hc (J : Finset (Fin n)) :
      AllNull (UnifNull (atTop : Filter (ℕ × ℕ))) fun q ↦ (p q.1 - p q.2) J :=
    ((UnifNull.comp_tendsto t1 (h J)).sub hQ (UnifNull.comp_tendsto t2 (h J))).congr hQ
      fun q z _ ↦ by simp
  have hN := null_polyN hα (fun q : ℕ × ℕ ↦ (hp q.1).sub (hp q.2)) hc
  have e (k l : ℕ) : polyN α (p k - p l) = polyN α (p k) - polyN α (p l) := by
    rw [eq_sub_iff_add_eq, ← polyN_add hα ((hp k).sub (hp l)) (hp l), sub_add_cancel]
  choose v hv hv' using fun J ↦ exists_limit (u := fun k ↦ polyN α (p k) J)
    (fun k ↦ ((hp k).polyN hα).smooth J) (by
      simp only [e] at hN
      exact hN J)
  exact ⟨v, hv, hv'⟩

/-- Every `f ∈ 𝓔_*` is `□_α v + h`, `v ∈ 𝓔_*`, with a holomorphic function `h`. -/
theorem exists_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ (∀ J ≠ ∅, EqOn ((f - boxBall α v) J) 0 (dom (rhoBall n))) ∧
      EqB (dbar (f - boxBall α v)) 0 ∧ (f ∅ = 0 → EqB (f - boxBall α v) 0) := by
  obtain ⟨p, hp, h0, h⟩ := exists_poly_approx_smooth hf
  obtain ⟨v, hv, hv'⟩ := exists_limit_polyN hα hp h
  have hQ := isNullClass_L2 (n := n) (atTop : Filter ℕ)
  have hN (k : ℕ) := ((hp k).polyN hα).smooth
  have sbox : SmoothB (boxBall α v) := fun J ↦
    (hv.smoothB.dbarStarBall.dbar J).add (hv.smoothB.dbar.dbarStarBall J)
  have sh : SmoothB (f - boxBall α v) := fun J ↦ (hf.smoothB J).sub (sbox J)
  have sH (k : ℕ) : Smooth (polyHarm α (p k)) := fun J ↦ ((hp k).smooth J).sub
    ((((hN k).dbarStarBall α).dbar J).add ((hN k).dbar.dbarStarBall α J))
  -- `P_α p_k → f - □_α v`
  have H (J : Finset (Fin n)) : AllNull (L2Null atTop) fun k ↦
      (polyHarm α (p k) - (f - boxBall α v)) J := by
    refine ((h J).l2Null.sub hQ (AllNull.boxBall (F := fun k ↦ polyN α (p k) - v) hQ hv' α J)).congr
      hQ fun k z hz ↦ ?_
    have := boxBall_sub (α := α) (hN k).smoothB hv.smoothB J hz
    simp only [this, polyHarm, Pi.sub_apply]; ring
  have key (J : Finset (Fin n)) (hJ : ∀ k, polyHarm α (p k) J = 0) :
      EqOn ((f - boxBall α v) J) 0 (dom (rhoBall n)) :=
    eqOn_zero_of_null (((H J).const_mul hQ (-1)).congr hQ fun k z _ ↦ by simp [hJ k])
  refine ⟨v, hv, fun J hJ ↦ key J fun k ↦ polyHarm_apply hα (hp k) hJ, fun J ↦ ?_, fun hf0 J ↦
    key J fun k ↦ by rw [polyHarm_eq_zero hα (hp k) (h0 ∅ hf0 k)]; rfl⟩
  refine eqOn_zero_of_null (((AllNull.dbar hQ H J).const_mul hQ (-1)).congr hQ fun k z hz ↦ ?_)
  have := dbar_sub (sH k).smoothB sh J hz
  simp only [this, Pi.sub_apply, dbar_polyHarm hα (hp k)]
  simp

/-- The decomposition `f = ∂̄u + ∂̄*_α w + h`, `u = ∂̄*_α v`, `w = ∂̄v`, with all forms in `𝓔_*`. -/
theorem exists_smooth_decomp (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v u w q r h : Form n, SmoothUpTo (rhoBall n) v ∧ SmoothUpTo (rhoBall n) u ∧
      SmoothUpTo (rhoBall n) w ∧ SmoothUpTo (rhoBall n) q ∧ SmoothUpTo (rhoBall n) r ∧
      SmoothUpTo (rhoBall n) h ∧ EqB u (dbarStarBall α v) ∧ EqB w (dbar v) ∧ w ∅ = 0 ∧
      EqB q (dbar u) ∧ EqB r (dbarStarBall α w) ∧ EqB f (q + r + h) ∧ EqB (dbar h) 0 ∧
      (∀ J ≠ ∅, h J = 0) ∧ (f ∅ = 0 → EqB h 0) ∧ EqB (boxBall α v) (q + r) := by
  obtain ⟨v, hv, h1, h2, h3⟩ := exists_box hα hf
  obtain ⟨u, hu, eu⟩ := exists_rep_dbarStar α hv
  obtain ⟨w', hw', ew'⟩ := exists_rep_dbar hv
  obtain ⟨w, hw, ew, w0⟩ : ∃ w, SmoothUpTo (rhoBall n) w ∧ EqB w (dbar v) ∧ w ∅ = 0 := by
    refine ⟨fun J ↦ if J = ∅ then 0 else w' J, fun J ↦ ?_, fun J ↦ ?_, ite_eq_left rfl⟩
    · by_cases hJ : J = ∅
      · simpa [hJ] using smoothUpTo_zero J
      · simpa [hJ] using hw' J
    · by_cases hJ : J = ∅
      · subst hJ; intro z _; simp [dbar]
      · simpa [hJ] using ew' J
  obtain ⟨q, hq, eq⟩ := exists_rep_dbar hu
  obtain ⟨r, hr, er⟩ := exists_rep_dbarStar α hw
  have eb : EqB (boxBall α v) (q + r) := fun J z hz ↦ by
    have a1 := dbar_congr eu J hz
    have a2 := dbarStarBall_congr (α := α) ew J hz
    simp only [boxBall, Pi.add_apply]
    rw [eq J hz, er J hz, a1, a2]
  have e : EqB (fun J ↦ if J = ∅ then f ∅ - q ∅ - r ∅ else 0) (f - boxBall α v) := by
    intro J z hz
    have a := eb J hz
    by_cases hJ : J = ∅
    · subst hJ
      simp only [ite_true, Pi.sub_apply, Pi.add_apply] at a ⊢
      rw [a]; ring
    · simp only [ite_eq_right hJ]; exact (h1 J hJ hz).symm
  refine ⟨v, u, w, q, r, fun J ↦ if J = ∅ then f ∅ - q ∅ - r ∅ else 0, hv, hu, hw, hq, hr,
    fun J ↦ ?_, eu, ew, w0, eq, er, fun J z hz ↦ ?_,
    fun J z hz ↦ (dbar_congr e J hz).trans (h2 J hz), fun J hJ ↦ ite_eq_right hJ,
    fun h0 J z hz ↦ (e J hz).trans (h3 h0 J hz), eb⟩
  · by_cases hJ : J = ∅
    · subst hJ; exact ((hf ∅).sub (hq ∅)).sub (hr ∅)
    · simpa [hJ] using smoothUpTo_zero J
  · have a := e J hz
    have b := eb J hz
    simp only [Pi.add_apply, Pi.sub_apply] at a b ⊢
    rw [a, b]; ring

/-! ### Closed and coclosed forms -/

theorem EqB.ae_eq (e : EqB f g) (J : Finset (Fin n)) :
    f J =ᵐ[volume.restrict (dom (rhoBall n))] g J :=
  (ae_restrict_mem measurableSet_domBall).mono fun _ hz ↦ e J hz

theorem EqB.symm (e : EqB f g) : EqB g f := fun J _ hz ↦ (e J hz).symm

theorem EqB.trans (e : EqB f g) (e' : EqB g h) : EqB f h := fun J _ hz ↦ (e J hz).trans (e' J hz)

theorem IsWeakDbar.congr_right (hw : IsWeakDbar (dom (rhoBall n)) f g) (e : EqB g h) :
    IsWeakDbar (dom (rhoBall n)) f h := fun φ hφ J ↦ by
  rw [← hw φ hφ J]
  exact setIntegral_congr_fun measurableSet_domBall fun z hz ↦ by
    simp only [e J hz]

theorem isWeakDbar_of_eqB (hf : SmoothUpTo (rhoBall n) f) (e : EqB g (dbar f)) :
    IsWeakDbar (dom (rhoBall n)) f g :=
  (IsWeakDbar.of_contDiffOn isOpen_domBall fun J ↦
    (hf.smoothB J).of_le (by exact_mod_cast le_top)).congr_right e.symm

theorem isClosedL2_of_dbar_eq (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (e : EqB (dbar f) 0) : IsClosedL2 (rhoBall n) α f :=
  ⟨.of_smoothUpTo (isDefining_rhoBall n) hα hf, isWeakDbar_of_eqB hf e.symm⟩

theorem ip_zero_left (g : Form n) : ip (rhoBall n) α 0 g = 0 := by
  simp [ip, density, formInner]

/-- For a representative `u` of `∂̄*_α v`: `(a, u)_α = (b, v)_α` if `∂̄a = b`. -/
theorem ip_eq_of_eqB (hα : 0 < α) (hv : SmoothUpTo (rhoBall n) v)
    (e : EqB u (dbarStarBall α v)) (hf : MemL2 (rhoBall n) α f) (hg : MemL2 (rhoBall n) α g)
    (hfg : IsWeakDbar (dom (rhoBall n)) f g) :
    ip (rhoBall n) α f u = ip (rhoBall n) α g v := by
  have h := (prop36 (isDefining_rhoBall n) hα hv).2.2 f g hf hg hfg
  rw [dbarStar_rhoBall] at h
  rw [← h]
  exact ip_congr_ae (fun _ ↦ .rfl) e.ae_eq

/-- `∂̄*_α v` is orthogonal to the closed forms. -/
theorem isCoclosedL2_of_eqB (hα : 0 < α) (hv : SmoothUpTo (rhoBall n) v)
    (hu : MemL2 (rhoBall n) α u) (e : EqB u (dbarStarBall α v)) :
    IsCoclosedL2 (rhoBall n) α u := by
  refine ⟨hu, fun g hg ↦ ?_⟩
  rw [← ip_conj_symm (isDefining_rhoBall n), ip_eq_of_eqB hα hv e hg.1
    (.of_smoothUpTo (isDefining_rhoBall n) hα smoothUpTo_zero) hg.2, ip_zero_left, map_zero]

theorem isProj_of_decomp {q r : Form n} (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (hw : SmoothUpTo (rhoBall n) w)
    (hq : SmoothUpTo (rhoBall n) q) (hh : SmoothUpTo (rhoBall n) h) (eq : EqB q (dbar u))
    (er : EqB r (dbarStarBall α w)) (ef : EqB f (q + r + h)) (eh : EqB (dbar h) 0) :
    IsProj (rhoBall n) α f (q + h) := by
  have hD := isDefining_rhoBall n
  have mem {a : Form n} (ha : SmoothUpTo (rhoBall n) a) := MemL2.of_smoothUpTo hD hα ha
  have hqh : SmoothUpTo (rhoBall n) (q + h) := fun J ↦ (hq J).add (hh J)
  refine ⟨mem hf, isClosedL2_of_dbar_eq hα hqh fun J z hz ↦ ?_,
    isCoclosedL2_of_eqB hα hw ((mem hf).sub hD (mem hqh)) fun J z hz ↦ ?_⟩
  · have hz' := isOpen_domBall.mem_nhds hz
    have a := ((dbar_congr eq).trans (dbar_dbar_eqB hu)) J hz
    have b := eh J hz
    simp only [dbar, Pi.zero_apply] at a b ⊢
    have c := congrArg₂ (· + ·) a b
    simp only [add_zero, ← Finset.sum_add_distrib] at c
    rw [← c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : dzbar j ((q + h) (J.erase j)) z = _ := dzbar_add
      (((hq.smoothB _).contDiffAt hz').differentiableAt (by simp))
      (((hh.smoothB _).contDiffAt hz').differentiableAt (by simp))
    rw [this]; ring
  · have a := ef J hz
    simp only [Pi.add_apply, Pi.sub_apply] at a ⊢
    rw [← er J hz, a]; ring

/-! ### Theorem 5.2 -/

/-- **Theorem 5.2** for `K_α`. The print has `α ≥ 0`; `α > 0` is necessary (NOTEBOOK N-62). -/
theorem theorem52_canonical (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ u, SmoothUpTo (rhoBall n) u ∧ IsCanonical (rhoBall n) α f u := by
  obtain ⟨v, u, w, q, r, h, hv, hu, hw, hq, -, -, eu, -, -, eq, er, ef, -, -, h2, -⟩ :=
    exists_smooth_decomp hα hf
  have hD := isDefining_rhoBall n
  have mem {a : Form n} (ha : SmoothUpTo (rhoBall n) a) := MemL2.of_smoothUpTo hD hα ha
  refine ⟨u, hu, h0, isCoclosedL2_of_eqB hα hv (mem hu) eu, q, ⟨mem hf, ?_, ?_⟩,
    isWeakDbar_of_eqB hu eq⟩
  · exact isClosedL2_of_dbar_eq hα hq ((dbar_congr eq).trans (dbar_dbar_eqB hu))
  · refine isCoclosedL2_of_eqB hα hw ((mem hf).sub hD (mem hq)) fun J z hz ↦ ?_
    have a := ef J hz
    have b := h2 h0 J hz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at a b ⊢
    rw [← er J hz, a, b]; ring

/-- **Theorem 5.2** for the orthogonal projections; in degree `0` this is `P_α`. -/
theorem theorem52_proj (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p, SmoothUpTo (rhoBall n) p ∧ IsProj (rhoBall n) α f p := by
  obtain ⟨v, u, w, q, r, h, -, hu, hw, hq, -, hh, -, -, -, eq, er, ef, eh, -, -, -⟩ :=
    exists_smooth_decomp hα hf
  exact ⟨q + h, fun J ↦ (hq J).add (hh J), isProj_of_decomp hα hf hu hw hq hh eq er ef eh⟩

/-- **Theorem 5.2** for the adjoint `K*_α`. -/
theorem theorem52_adjoint (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ v ∅ = 0 ∧
      ∀ g u, IsCanonical (rhoBall n) α g u → ip (rhoBall n) α u f = ip (rhoBall n) α g v := by
  obtain ⟨v, u, w, q, r, h, hv, hu, hw, hq, hr, hh, -, ew, w0, eq, er, ef, eh, -, -, -⟩ :=
    exists_smooth_decomp hα hf
  have hD := isDefining_rhoBall n
  have mem {a : Form n} (ha : SmoothUpTo (rhoBall n) a) := MemL2.of_smoothUpTo hD hα ha
  have hp := isProj_of_decomp hα hf hu hw hq hh eq er ef eh
  have hwc : IsClosedL2 (rhoBall n) α w :=
    isClosedL2_of_dbar_eq hα hw ((dbar_congr ew).trans (dbar_dbar_eqB hv))
  refine ⟨w, hw, w0, fun g u' ⟨_, hu', π, hπ, hwk⟩ ↦ ?_⟩
  have e1 : ip (rhoBall n) α u' f = ip (rhoBall n) α u' ((q + h) + r) :=
    ip_congr_ae (fun _ ↦ .rfl) (EqB.ae_eq fun J z hz ↦ by
      rw [ef J hz]; simp only [Pi.add_apply]; ring)
  have e2 : ip (rhoBall n) α (g - π) w = 0 := hπ.2.2.2 w hwc
  rw [ip_sub_left hD hπ.1 hπ.2.1.1 (mem hw), sub_eq_zero] at e2
  rw [e1, ip_add_right hD hu'.1 hp.2.1.1 (mem hr), hu'.2 _ hp.2.1, zero_add,
    ip_eq_of_eqB hα hw er hu'.1 hπ.2.1.1 hwk, e2]

/-- **Theorem 5.2** for the equation `□_α v = f - P_α f`: it has a solution smooth up to the
boundary. The operator `E_α` of the paper gives the solution `v - P_α v`. -/
theorem theorem52_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) : ∃ v p,
    SmoothUpTo (rhoBall n) v ∧ IsProj (rhoBall n) α (fun J ↦ if J = ∅ then f ∅ else 0) p ∧
      ∀ J, EqOn (dbar (dbarStarBall α v) J + dbarStarBall α (dbar v) J) (f J - p J)
        (dom (rhoBall n)) := by
  obtain ⟨v, u, w, q, r, h, hv, -, hw, -, -, hh, -, -, -, eq, er, ef, eh, h1, -, eb⟩ :=
    exists_smooth_decomp hα hf
  have hD := isDefining_rhoBall n
  have hf0 : SmoothUpTo (rhoBall n) fun J ↦ if J = ∅ then f ∅ else 0 := fun J ↦ by
    by_cases hJ : J = ∅
    · simpa [hJ] using hf ∅
    · simpa [hJ] using smoothUpTo_zero J
  refine ⟨v, h, hv, ⟨.of_smoothUpTo hD hα hf0, isClosedL2_of_dbar_eq hα hh eh, ?_⟩,
    fun J z hz ↦ ?_⟩
  · -- `f₀ - h = ∂̄*_α w₁`, `w₁` the component of `w` of degree one
    have hw1 : SmoothUpTo (rhoBall n) fun J ↦ if #J = 1 then w J else 0 := fun J ↦ by
      by_cases hJ : #J = 1
      · simpa [hJ] using hw J
      · simpa [hJ] using smoothUpTo_zero J
    refine isCoclosedL2_of_eqB hα hw1 ((MemL2.of_smoothUpTo hD hα hf0).sub hD
      (.of_smoothUpTo hD hα hh)) fun J z hz ↦ ?_
    by_cases hJ : J = ∅
    · subst hJ
      have a := ef ∅ hz
      have b : q ∅ z = 0 := by rw [eq ∅ hz]; simp [dbar]
      have c := er ∅ hz
      simp only [Pi.add_apply, Pi.sub_apply, ite_true] at a ⊢
      rw [a, b, c, zero_add, add_sub_cancel_right]
      simp [dbarStarBall]
    · have hc (l) (hl : l ∈ Jᶜ) : #(insert l J) ≠ 1 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hl)]
        have := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hJ)
        omega
      simp only [Pi.sub_apply, ite_eq_right hJ, h1 J hJ, dbarStarBall]
      rw [Finset.sum_eq_zero fun l hl ↦ ?_]
      · simp
      · simp only [ite_eq_right (hc l hl)]
        have (k : Fin n) : dz k (0 : (Fin n → ℂ) → ℂ) z = 0 := dz_const 0
        simp [this]
  · have a := ef J hz
    have b := eb J hz
    simp only [boxBall, Pi.add_apply, Pi.sub_apply] at a b ⊢
    rw [a, b]; ring

end CH
