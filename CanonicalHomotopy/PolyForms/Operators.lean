/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# The operators `N_α`, `K_α`, `K*_α`, `Π_α` on polynomial forms

Defining equations, bounds and commutations with `∂/∂z_j`; everything rests on the spectral gap of
`□_α`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n q : ℕ} {α β : ℝ} {f g h u w : Form n}

/-! ### Linearity on polynomial forms -/

theorem dbar_add_poly (hf : IsPoly f) (hg : IsPoly g) : dbar (f + g) = dbar f + dbar g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_add, dbar_toForm, map_add, toForm_add, dbar_toForm, dbar_toForm]

theorem dbar_smul_poly (c : ℂ) (hf : IsPoly f) : dbar (c • f) = c • dbar f := by
  obtain ⟨F, rfl⟩ := hf
  rw [← toForm_smul, dbar_toForm, map_smul, toForm_smul, dbar_toForm]

theorem dbar_zero_poly : dbar (0 : Form n) = 0 := by
  rw [← toForm_zero, dbar_toForm, map_zero]

theorem dbar_sub_poly (hf : IsPoly f) (hg : IsPoly g) : dbar (f - g) = dbar f - dbar g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_sub, dbar_toForm, map_sub, toForm_sub, dbar_toForm, dbar_toForm]

theorem dbarStarBall_add_poly (hf : IsPoly f) (hg : IsPoly g) :
    dbarStarBall α (f + g) = dbarStarBall α f + dbarStarBall α g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_add, dbarStarBall_toForm, map_add, toForm_add, dbarStarBall_toForm,
    dbarStarBall_toForm]

theorem dbarStarBall_sub_poly (hf : IsPoly f) (hg : IsPoly g) :
    dbarStarBall α (f - g) = dbarStarBall α f - dbarStarBall α g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_sub, dbarStarBall_toForm, map_sub, toForm_sub, dbarStarBall_toForm,
    dbarStarBall_toForm]

theorem dbarStarBall_smul_poly (c : ℂ) (hf : IsPoly f) :
    dbarStarBall α (c • f) = c • dbarStarBall α f := by
  obtain ⟨F, rfl⟩ := hf
  rw [← toForm_smul, dbarStarBall_toForm, map_smul, toForm_smul, dbarStarBall_toForm]

theorem dbarStarBall_zero_poly : dbarStarBall α (0 : Form n) = 0 := by
  rw [← toForm_zero, dbarStarBall_toForm, map_zero]

theorem dbarStarBall_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Form n)
    (hf : ∀ i, IsPoly (f i)) :
    dbarStarBall α (∑ i ∈ s, f i) = ∑ i ∈ s, dbarStarBall α (f i) := by
  choose F hF using hf
  have h : ∑ i ∈ s, f i = toForm (∑ i ∈ s, F i) := by
    ext J z; simp [← hF, toForm, pev, Finset.sum_apply]
  rw [h, dbarStarBall_toForm, map_sum]
  ext J z
  simp only [← hF, dbarStarBall_toForm]
  simp [toForm, pev, Finset.sum_apply]

theorem boxBall_add_poly (hf : IsPoly f) (hg : IsPoly g) :
    boxBall α (f + g) = boxBall α f + boxBall α g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_add, boxBall_toForm, map_add, toForm_add, boxBall_toForm, boxBall_toForm]

theorem boxBall_sub_poly (hf : IsPoly f) (hg : IsPoly g) :
    boxBall α (f - g) = boxBall α f - boxBall α g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_sub, boxBall_toForm, map_sub, toForm_sub, boxBall_toForm, boxBall_toForm]

theorem boxBall_smul_poly (c : ℂ) (hf : IsPoly f) : boxBall α (c • f) = c • boxBall α f := by
  obtain ⟨F, rfl⟩ := hf
  rw [← toForm_smul, boxBall_toForm, map_smul, toForm_smul, boxBall_toForm]

theorem boxBall_zero_poly : boxBall α (0 : Form n) = 0 := by
  rw [← toForm_zero, boxBall_toForm, map_zero]

theorem lieDz_add_poly (hf : IsPoly f) (hg : IsPoly g) (j : Fin n) :
    lieDz j (f + g) = lieDz j f + lieDz j g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_add, lieDz_toForm, map_add, toForm_add, lieDz_toForm, lieDz_toForm]

theorem lieDz_sub_poly (hf : IsPoly f) (hg : IsPoly g) (j : Fin n) :
    lieDz j (f - g) = lieDz j f - lieDz j g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← toForm_sub, lieDz_toForm, map_sub, toForm_sub, lieDz_toForm, lieDz_toForm]

/-! ### Algebraic identities -/

theorem dbar_dbar_of_isPoly (hf : IsPoly f) : dbar (dbar f) = 0 := by
  obtain ⟨F, rfl⟩ := hf
  rw [dbar_toForm, dbar_toForm, PForm.dbarP_dbarP, toForm_zero]

theorem dbarStarBall_dbarStarBall (hf : IsPoly f) :
    dbarStarBall α (dbarStarBall α f) = 0 := by
  obtain ⟨F, rfl⟩ := hf
  rw [dbarStarBall_toForm, dbarStarBall_toForm, PForm.dstarP_dstarP, toForm_zero]

theorem lieDz_dbar_poly (hf : IsPoly f) (j : Fin n) : lieDz j (dbar f) = dbar (lieDz j f) := by
  obtain ⟨F, rfl⟩ := hf
  rw [dbar_toForm, lieDz_toForm, lieDz_toForm, dbar_toForm, PForm.der_dbarP]

theorem lieDz_dbarStarBall_poly (hf : IsPoly f) (j : Fin n) :
    lieDz j (dbarStarBall α f) = dbarStarBall (α + 1) (lieDz j f) := by
  obtain ⟨F, rfl⟩ := hf
  rw [dbarStarBall_toForm, lieDz_toForm, lieDz_toForm, dbarStarBall_toForm, PForm.der_dstarP]

theorem lieDz_boxBall (hf : IsPoly f) (j : Fin n) :
    lieDz j (boxBall α f) = boxBall (α + 1) (lieDz j f) := by
  obtain ⟨F, rfl⟩ := hf
  rw [boxBall_toForm, lieDz_toForm, lieDz_toForm, boxBall_toForm, PForm.der_boxP]

theorem IsPoly.isWeakDbar (hf : IsPoly f) : IsWeakDbar (dom (rhoBall n)) f (CH.dbar f) :=
  .of_contDiffOn isOpen_domBall fun J ↦ ((hf.contDiff J).of_le (by simp)).contDiffOn

/-- **Proposition 3.6** for polynomial forms. -/
theorem IsPoly.isAdjointDbar (hα : 0 < α) (hf : IsPoly f) :
    IsAdjointDbar (rhoBall n) α f (CH.dbarStarBall α f) := by
  have h := prop36 (isDefining_rhoBall n) hα hf.smoothUpTo
  rwa [dbarStar_rhoBall] at h

/-- `∂̄*_α` is the adjoint of `∂̄` on polynomial forms. -/
theorem ip_dbar_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (CH.dbar f) g = ip (rhoBall n) α f (CH.dbarStarBall α g) :=
  ((hg.isAdjointDbar hα).2.2 f _ (hf.memL2 hα) (hf.dbar.memL2 hα) hf.isWeakDbar).symm

/-- `(,)_α` on algebraic forms. -/
theorem isHodgeForm (hα : 0 < α) : PForm.IsHodgeForm (n := n) α
    fun F G ↦ ip (rhoBall n) α (toForm F) (toForm G) where
  add_left F G H := by
    rw [toForm_add]
    exact ip_add_left (isDefining_rhoBall n) (IsPoly.memL2 hα ⟨F, rfl⟩)
      (IsPoly.memL2 hα ⟨G, rfl⟩) (IsPoly.memL2 hα ⟨H, rfl⟩)
  smul_left c F G := by rw [toForm_smul]; exact ip_smul_left _ _ _
  conj_symm F G := ip_conj_symm (isDefining_rhoBall n) _ _
  nonneg F := (Complex.le_def.1 (ip_self_nonneg (isDefining_rhoBall n) hα
    (IsPoly.memL2 hα ⟨F, rfl⟩))).1
  definite F hF := by
    refine toForm_injective ?_
    rw [toForm_zero]
    refine IsPoly.eq_of_eqOn ⟨F, rfl⟩ .zero fun J ↦ ?_
    have h1 := ae_eq_zero_of_ip_self (isDefining_rhoBall n) hα (IsPoly.memL2 hα ⟨F, rfl⟩) hF J
    exact Measure.eqOn_open_of_ae_eq h1 (isOpen_domBall)
      (IsPoly.contDiff ⟨F, rfl⟩ J).continuous.continuousOn continuousOn_const
  adjoint F G := by
    rw [← dbar_toForm, ← dbarStarBall_toForm]
    exact ip_dbar_left hα ⟨F, rfl⟩ ⟨G, rfl⟩

/-- The kernel of `□_α`: the holomorphic polynomials, in degree `0`. -/
theorem boxBall_eq_zero_iff (hα : 0 < α) (hf : IsPoly f) :
    boxBall α f = 0 ↔ (∀ J ≠ ∅, f J = 0) ∧ dbar f = 0 := by
  obtain ⟨F, rfl⟩ := hf
  have h := isHodgeForm (n := n) hα
  rw [boxBall_toForm, dbar_toForm]
  constructor
  · intro h0
    have h1 : PForm.boxP α F = 0 := toForm_injective (h0.trans toForm_zero.symm)
    refine ⟨fun J hJ ↦ ?_, by rw [((h.boxP_eq_zero_iff F).1 h1).1, toForm_zero]⟩
    ext z
    simp [toForm, pev, h.apply_eq_zero_of_boxP hα h1 hJ]
  · rintro ⟨h1, h2⟩
    have h3 : PForm.dbarP F = 0 := toForm_injective (h2.trans toForm_zero.symm)
    have h4 : toForm (PForm.dstarP α F) = 0 := by
      rw [← dbarStarBall_toForm]
      ext J z
      have h5 (j : Fin n) : toForm F (insert j J) = 0 := h1 _ (Finset.insert_nonempty j J).ne_empty
      simp [dbarStarBall, h5, dz]
    have h5 : PForm.dstarP α F = 0 := toForm_injective (h4.trans toForm_zero.symm)
    rw [(h.boxP_eq_zero_iff F).2 ⟨h3, h5⟩, toForm_zero]

/-- **The spectral gap** of `□_α`. -/
theorem spectral_gap (hα : 0 < α) (hu : IsPoly u) :
    α * (ip (rhoBall n) α (boxBall α u) u).re ≤
      (ip (rhoBall n) α (boxBall α u) (boxBall α u)).re := by
  obtain ⟨F, rfl⟩ := hu
  rw [boxBall_toForm]
  exact ((isHodgeForm hα).gap hα F).1

/-! ### `(,)_α` on polynomial forms -/

section ip

variable (hα : 0 < α)
include hα

theorem ip_add_left_poly (hf : IsPoly f) (hg : IsPoly g) (hh : IsPoly h) :
    ip (rhoBall n) α (f + g) h = ip (rhoBall n) α f h + ip (rhoBall n) α g h :=
  ip_add_left (isDefining_rhoBall n) (hf.memL2 hα) (hg.memL2 hα) (hh.memL2 hα)

theorem ip_add_right_poly (hf : IsPoly f) (hg : IsPoly g) (hh : IsPoly h) :
    ip (rhoBall n) α h (f + g) = ip (rhoBall n) α h f + ip (rhoBall n) α h g :=
  ip_add_right (isDefining_rhoBall n) (hh.memL2 hα) (hf.memL2 hα) (hg.memL2 hα)

omit hα in
theorem ip_zero_left_poly (h : Form n) : ip (rhoBall n) α 0 h = 0 := by
  simpa using ip_smul_left (ρ := rhoBall n) (α := α) 0 0 h

omit hα in
theorem ip_zero_right_poly (h : Form n) : ip (rhoBall n) α h 0 = 0 := by
  rw [← ip_conj_symm (isDefining_rhoBall n), ip_zero_left_poly, map_zero]

theorem ip_self_nonneg_poly (hf : IsPoly f) : 0 ≤ (ip (rhoBall n) α f f).re :=
  (Complex.le_def.1 (ip_self_nonneg (isDefining_rhoBall n) hα (hf.memL2 hα))).1

theorem ip_dbarStarBall_left (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (dbarStarBall α f) g = ip (rhoBall n) α f (dbar g) := by
  have hρ := isDefining_rhoBall n
  rw [← ip_conj_symm hρ, ← ip_dbar_left hα hg hf, ip_conj_symm hρ]

theorem ip_boxBall_left (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (boxBall α f) g = ip (rhoBall n) α f (boxBall α g) := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [boxBall_toForm, boxBall_toForm]
  exact (isHodgeForm hα).symm_boxP F G

/-- `(□u, u) = |∂̄u|² + |∂̄*u|²`. -/
theorem ip_boxBall_self (hf : IsPoly f) : ip (rhoBall n) α (boxBall α f) f =
    ip (rhoBall n) α (dbar f) (dbar f) +
      ip (rhoBall n) α (dbarStarBall α f) (dbarStarBall α f) := by
  obtain ⟨F, rfl⟩ := hf
  rw [boxBall_toForm, dbar_toForm, dbarStarBall_toForm]
  exact (isHodgeForm hα).boxP_self F

/-- Pythagoras. -/
theorem ip_add_self_of_orth (hf : IsPoly f) (hg : IsPoly g) (h0 : ip (rhoBall n) α f g = 0) :
    (ip (rhoBall n) α (f + g) (f + g)).re =
      (ip (rhoBall n) α f f).re + (ip (rhoBall n) α g g).re := by
  have h1 : ip (rhoBall n) α g f = 0 := by
    rw [← ip_conj_symm (isDefining_rhoBall n), h0, map_zero]
  rw [ip_add_left_poly hα hf hg (hf.add hg), ip_add_right_poly hα hf hg hf,
    ip_add_right_poly hα hf hg hg, h0, h1, add_zero, zero_add, Complex.add_re]

end ip

/-! ### Defining properties -/

/-- The three properties that define `N_α f`. -/
theorem polyN_spec (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyN α f) ∧
    (∃ w, IsPoly w ∧ polyN α f = boxBall α w) ∧
      boxBall α (f - boxBall α (polyN α f)) = 0 := by
  have h : ∃ u, IsPoly u ∧ (∃ w, IsPoly w ∧ u = boxBall α w) ∧
      boxBall α (f - boxBall α u) = 0 := by
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨W, H, h1, h2⟩ := (isHodgeForm hα).exists_decomp F
    refine ⟨toForm (PForm.boxP α W), ⟨_, rfl⟩, ⟨toForm W, ⟨W, rfl⟩, (boxBall_toForm W).symm⟩, ?_⟩
    rw [boxBall_toForm, ← toForm_sub, boxBall_toForm]
    nth_rewrite 1 [h1]
    rw [add_sub_cancel_left, h2, toForm_zero]
  rw [polyN, dite_eq_left h]
  exact h.choose_spec

theorem boxBall_eq_zero_of_boxBall_boxBall (hα : 0 < α) (hw : IsPoly w)
    (h : boxBall α (boxBall α w) = 0) : boxBall α w = 0 := by
  obtain ⟨W, rfl⟩ := hw
  rw [boxBall_toForm] at h ⊢
  rw [boxBall_toForm] at h
  rw [(isHodgeForm hα).boxP_eq_zero_of_boxP_boxP (toForm_injective (h.trans toForm_zero.symm)),
    toForm_zero]

/-- `N_α f` is a polynomial form for every `α`: it is `0` if the defining properties fail. -/
theorem IsPoly.polyN (_hf : IsPoly f) : IsPoly (polyN α f) := by
  rw [CH.polyN]
  split_ifs with h
  exacts [h.choose_spec.1, .zero]

theorem IsPoly.polyK (hf : IsPoly f) : IsPoly (polyK α f) := hf.polyN.dbarStarBall

theorem IsPoly.polyKstar (hf : IsPoly f) : IsPoly (polyKstar α f) := hf.polyN.dbar

theorem IsPoly.polyHarm (hf : IsPoly f) : IsPoly (polyHarm α f) := hf.sub hf.polyN.boxBall

theorem IsPoly.polyProj (hf : IsPoly f) : IsPoly (polyProj α f) :=
  hf.sub hf.polyKstar.dbarStarBall

theorem polyN_mem_range (hα : 0 < α) (hf : IsPoly f) :
    ∃ w, IsPoly w ∧ polyN α f = boxBall α w := (polyN_spec hα hf).2.1

theorem boxBall_polyHarm (hα : 0 < α) (hf : IsPoly f) : boxBall α (polyHarm α f) = 0 :=
  (polyN_spec hα hf).2.2

/-- `f = □_α N_α f + P_α f`. -/
theorem boxBall_polyN_add (f : Form n) : boxBall α (polyN α f) + polyHarm α f = f :=
  add_sub_cancel _ _

/-- Uniqueness: `N_α f` is the only `u` in the range of `□_α` with `□_α(f - □_α u) = 0`. -/
theorem polyN_unique (hα : 0 < α) (hf : IsPoly f) (hw : IsPoly w)
    (h : boxBall α (f - boxBall α (boxBall α w)) = 0) : polyN α f = boxBall α w := by
  obtain ⟨-, ⟨v, hv, hv'⟩, h1⟩ := polyN_spec hα hf
  rw [hv'] at h1 ⊢
  rw [boxBall_sub_poly hf hw.boxBall.boxBall] at h
  rw [boxBall_sub_poly hf hv.boxBall.boxBall] at h1
  have h2 : boxBall α (boxBall α (boxBall α (v - w))) = 0 := by
    rw [boxBall_sub_poly hv hw, boxBall_sub_poly hv.boxBall hw.boxBall,
      boxBall_sub_poly hv.boxBall.boxBall hw.boxBall.boxBall, ← sub_eq_zero.1 h,
      ← sub_eq_zero.1 h1, sub_self]
  have h3 := boxBall_eq_zero_of_boxBall_boxBall hα (hv.sub hw)
    (boxBall_eq_zero_of_boxBall_boxBall hα (hv.sub hw).boxBall h2)
  rw [boxBall_sub_poly hv hw] at h3
  exact sub_eq_zero.1 h3

/-- An operator that intertwines `□_α` and `□_β` intertwines `N_α` and `N_β`. -/
theorem polyN_comm (hα : 0 < α) (hβ : 0 < β) (T : Form n → Form n)
    (hT : ∀ f, IsPoly f → IsPoly (T f))
    (hadd : ∀ f g, IsPoly f → IsPoly g → T (f + g) = T f + T g)
    (hbox : ∀ f, IsPoly f → T (boxBall α f) = boxBall β (T f)) (hf : IsPoly f) :
    T (polyN α f) = polyN β (T f) := by
  obtain ⟨hN, ⟨w, hw, hw'⟩, -⟩ := polyN_spec hα hf
  have h2 : T f = boxBall β (T (polyN α f)) + T (polyHarm α f) := by
    rw [← hbox _ hN, ← hadd _ _ hN.boxBall hf.polyHarm, boxBall_polyN_add]
  have h3 : boxBall β (T (polyHarm α f)) = 0 := by
    rw [← hbox _ hf.polyHarm, boxBall_polyHarm hα hf]
    have h4 := hadd 0 0 .zero .zero
    rwa [add_zero, left_eq_add] at h4
  rw [hw', hbox _ hw]
  refine (polyN_unique hβ (hT f hf) (hT w hw) ?_).symm
  rw [← hbox _ hw, ← hw', h2, add_sub_cancel_left, h3]

theorem polyN_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyN α (f + g) = polyN α f + polyN α g := by
  obtain ⟨-, ⟨v, hv, hv'⟩, h1⟩ := polyN_spec hα hf
  obtain ⟨-, ⟨w, hw, hw'⟩, h2⟩ := polyN_spec hα hg
  rw [hv'] at h1 ⊢
  rw [hw'] at h2 ⊢
  rw [← boxBall_add_poly hv hw]
  refine polyN_unique hα (hf.add hg) (hv.add hw) ?_
  rw [boxBall_add_poly hv hw, boxBall_add_poly hv.boxBall hw.boxBall, add_sub_add_comm,
    boxBall_add_poly (hf.sub hv.boxBall.boxBall) (hg.sub hw.boxBall.boxBall), h1, h2, add_zero]

theorem polyN_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) : polyN α (c • f) = c • polyN α f := by
  refine (polyN_comm hα hα (c • ·) (fun f hf ↦ hf.const_smul c) (fun f g _ _ ↦ smul_add c f g)
    (fun f hf ↦ (boxBall_smul_poly c hf).symm) hf).symm

theorem polyK_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyK α (f + g) = polyK α f + polyK α g := by
  rw [polyK, polyN_add hα hf hg, dbarStarBall_add_poly (hf.polyN) hg.polyN]; rfl

theorem polyK_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) : polyK α (c • f) = c • polyK α f := by
  rw [polyK, polyN_smul hα c hf, dbarStarBall_smul_poly c hf.polyN]; rfl

theorem polyKstar_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyKstar α (f + g) = polyKstar α f + polyKstar α g := by
  rw [polyKstar, polyN_add hα hf hg, dbar_add_poly (hf.polyN) hg.polyN]; rfl

theorem polyKstar_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) :
    polyKstar α (c • f) = c • polyKstar α f := by
  rw [polyKstar, polyN_smul hα c hf, dbar_smul_poly c hf.polyN]; rfl

theorem polyProj_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyProj α (f + g) = polyProj α f + polyProj α g := by
  rw [polyProj, polyKstar_add hα hf hg,
    dbarStarBall_add_poly (hf.polyKstar) hg.polyKstar, add_sub_add_comm]; rfl

theorem polyProj_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) :
    polyProj α (c • f) = c • polyProj α f := by
  rw [polyProj, polyKstar_smul hα c hf, dbarStarBall_smul_poly c hf.polyKstar, ← smul_sub]
  rfl

/-- `P_α f` vanishes in positive degree. -/
theorem polyHarm_apply (hα : 0 < α) (hf : IsPoly f) {J : Finset (Fin n)} (hJ : J ≠ ∅) :
    polyHarm α f J = 0 :=
  ((boxBall_eq_zero_iff hα hf.polyHarm).1 (boxBall_polyHarm hα hf)).1 J hJ

theorem dbar_polyHarm (hα : 0 < α) (hf : IsPoly f) : dbar (polyHarm α f) = 0 :=
  ((boxBall_eq_zero_iff hα hf.polyHarm).1 (boxBall_polyHarm hα hf)).2

theorem polyN_zero (hα : 0 < α) : polyN α (0 : Form n) = 0 := by
  simpa using polyN_smul hα 0 (IsPoly.zero (n := n))

open Classical in
/-- The components whose degree satisfies `S`. -/
def trunc (S : ℕ → Prop) (f : Form n) : Form n := fun J ↦ if S #J then f J else 0

theorem IsPoly.trunc (S : ℕ → Prop) (hf : IsPoly f) : IsPoly (trunc S f) := by
  classical
  obtain ⟨F, rfl⟩ := hf
  refine ⟨fun J ↦ if S #J then F J else 0, ?_⟩
  ext J z
  simp only [toForm, CH.trunc]
  split_ifs <;> simp [pev]

theorem trunc_add (S : ℕ → Prop) (f g : Form n) :
    trunc S (f + g) = trunc S f + trunc S g := by
  ext J z
  simp only [trunc, Pi.add_apply]
  split_ifs <;> simp

theorem dbar_trunc (S : ℕ → Prop) (f : Form n) :
    dbar (trunc (fun k ↦ S (k + 1)) f) = trunc S (dbar f) := by
  ext J z
  have h (j : Fin n) (hj : j ∈ J) : #(J.erase j) + 1 = #J := card_erase_add_one hj
  by_cases hS : S #J
  · simp only [trunc, hS, ite_true, dbar]
    refine sum_congr rfl fun j hj ↦ ?_
    have hS' : S (#(J.erase j) + 1) := by rwa [h j hj]
    simp only [hS', ite_true]
  · simp only [trunc, hS, ite_false, dbar]
    refine sum_eq_zero fun j hj ↦ ?_
    have hS' : ¬S (#(J.erase j) + 1) := by rwa [h j hj]
    simp only [hS', ite_false]
    simp [dzbar]

theorem dbarStarBall_trunc (S : ℕ → Prop) (f : Form n) :
    dbarStarBall α (trunc S f) = trunc (fun k ↦ S (k + 1)) (dbarStarBall α f) := by
  ext J z
  have h (j : Fin n) (hj : j ∈ Jᶜ) : #(insert j J) = #J + 1 :=
    card_insert_of_notMem (by simpa using hj)
  by_cases hS : S (#J + 1)
  · simp only [trunc, hS, ite_true, dbarStarBall]
    refine sum_congr rfl fun j hj ↦ ?_
    have hS' : S #(insert j J) := by rwa [h j hj]
    simp only [hS', ite_true]
  · simp only [trunc, hS, ite_false, dbarStarBall]
    refine sum_eq_zero fun j hj ↦ ?_
    have hS' : ¬S #(insert j J) := by rwa [h j hj]
    simp only [hS', ite_false]
    simp [dz]

theorem boxBall_trunc (S : ℕ → Prop) (f : Form n) :
    trunc S (boxBall α f) = boxBall α (trunc S f) := by
  have h1 : trunc S f = trunc (fun k ↦ (fun m ↦ S (m - 1)) (k + 1)) f := by simp
  rw [boxBall, boxBall, trunc_add, ← dbar_trunc, ← dbarStarBall_trunc]
  congr 1
  conv_rhs => rw [h1, dbar_trunc (fun m ↦ S (m - 1)), dbarStarBall_trunc]
  simp

/-- `N_α` preserves the degree. -/
theorem trunc_polyN (hα : 0 < α) (S : ℕ → Prop) (hf : IsPoly f) :
    trunc S (polyN α f) = polyN α (trunc S f) :=
  polyN_comm hα hα (trunc S) (fun _ h ↦ h.trunc S) (fun f g _ _ ↦ trunc_add S f g)
    (fun g _ ↦ boxBall_trunc S g) hf

theorem isDegree_iff_trunc : IsDegree q f ↔ trunc (· = q) f = f := by
  constructor
  · intro h
    ext1 J
    by_cases hJ : #J = q
    · simp [trunc, hJ]
    · simp [trunc, hJ, h J hJ]
  · intro h J hJ
    rw [← h]; simp [trunc, hJ]

/-- `P_α f` depends only on the component of degree `0`. -/
theorem polyHarm_eq_zero (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) : polyHarm α f = 0 := by
  have h1 : trunc (· = 0) f = 0 := by
    ext1 J
    by_cases hJ : J = ∅
    · simp [trunc, hJ, h0]
    · simp [trunc, hJ]
  have h2 : trunc (· = 0) (polyHarm α f) = 0 := by
    have h3 := trunc_add (· = 0) (boxBall α (polyN α f)) (polyHarm α f)
    rw [boxBall_polyN_add, h1, boxBall_trunc, trunc_polyN hα _ hf, h1,
      polyN_zero hα, boxBall_zero_poly, zero_add] at h3
    exact h3.symm
  ext1 J
  by_cases hJ : J = ∅
  · have h3 := congrFun h2 J
    simpa [trunc, hJ] using h3
  · exact polyHarm_apply hα hf hJ

/-- `Π_α = ∂̄K_α + P_α`. -/
theorem polyProj_eq (f : Form n) :
    polyProj α f = dbar (polyK α f) + polyHarm α f := by
  rw [polyProj, polyHarm, boxBall, polyK, polyKstar]; abel

/-- `∂̄K_α f = Π_α f` when `f` has no component of degree `0`. -/
theorem dbar_polyK (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) :
    dbar (polyK α f) = polyProj α f := by
  rw [polyProj_eq, polyHarm_eq_zero hα hf h0, add_zero]

theorem dbar_polyProj (hα : 0 < α) (hf : IsPoly f) : dbar (polyProj α f) = 0 := by
  rw [polyProj_eq, dbar_add_poly hf.polyK.dbar hf.polyHarm,
    dbar_dbar_of_isPoly hf.polyK, dbar_polyHarm hα hf, add_zero]

/-- `∂̄*_α K*_α f = f - Π_α f`. -/
theorem dbarStarBall_polyKstar (f : Form n) :
    dbarStarBall α (polyKstar α f) = f - polyProj α f :=
  (sub_sub_cancel _ _).symm

/-- `f = Π_α f + ∂̄*_α K*_α f`. -/
theorem polyProj_add_dbarStarBall (f : Form n) :
    polyProj α f + dbarStarBall α (polyKstar α f) = f :=
  sub_add_cancel _ _

/-- `K_α = N_α ∂̄*_α`. -/
theorem polyK_eq (hα : 0 < α) (hf : IsPoly f) : polyK α f = polyN α (dbarStarBall α f) :=
  polyN_comm hα hα (dbarStarBall α) (fun _ h ↦ h.dbarStarBall)
    (fun _ _ h h' ↦ dbarStarBall_add_poly h h') (fun f h ↦ by
      rw [boxBall, boxBall, dbarStarBall_add_poly h.dbarStarBall.dbar h.dbar.dbarStarBall,
        dbarStarBall_dbarStarBall h.dbar, dbarStarBall_dbarStarBall h, dbar_zero_poly,
        add_comm]) hf

/-- `K*_α = N_α ∂̄`. -/
theorem polyKstar_eq (hα : 0 < α) (hf : IsPoly f) : polyKstar α f = polyN α (dbar f) :=
  polyN_comm hα hα dbar (fun _ h ↦ h.dbar) (fun _ _ h h' ↦ dbar_add_poly h h') (fun f h ↦ by
    rw [boxBall, boxBall, dbar_add_poly h.dbarStarBall.dbar h.dbar.dbarStarBall,
      dbar_dbar_of_isPoly h.dbarStarBall, dbar_dbar_of_isPoly h, dbarStarBall_zero_poly,
      add_comm]) hf

/-- `Π_α f = f` for closed `f`. -/
theorem polyProj_of_dbar_eq_zero (hα : 0 < α) (hf : IsPoly f) (h0 : dbar f = 0) :
    polyProj α f = f := by
  rw [polyProj, polyKstar_eq hα hf, h0, polyN_zero hα, dbarStarBall_zero_poly, sub_zero]

theorem dbarStarBall_polyK (hf : IsPoly f) :
    dbarStarBall α (polyK α f) = 0 :=
  dbarStarBall_dbarStarBall hf.polyN

/-- The homotopy formula on polynomial forms. -/
theorem polyK_homotopy (hα : 0 < α) (hf : IsPoly f) :
    dbar (polyK α f) + polyK α (dbar f) = f - polyHarm α f := by
  rw [polyK, polyK, ← polyKstar_eq hα hf, polyHarm, sub_sub_cancel]; rfl

/-! ### Degrees -/

theorem IsDegree.dbar_succ (hd : IsDegree q f) : IsDegree (q + 1) (dbar f) := by
  rw [isDegree_iff_trunc] at hd ⊢
  rw [← dbar_trunc]
  simpa using congrArg dbar hd

theorem IsDegree.dbarStarBall_pred (hd : IsDegree (q + 1) f) :
    IsDegree q (dbarStarBall α f) := by
  rw [isDegree_iff_trunc] at hd ⊢
  conv_rhs => rw [← hd, dbarStarBall_trunc]
  simp

theorem IsDegree.polyN (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree q (polyN α f) := by
  rw [isDegree_iff_trunc] at hd ⊢
  rw [trunc_polyN hα _ hf, hd]

theorem IsDegree.polyK (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree (q + 1) f) :
    IsDegree q (polyK α f) :=
  (hd.polyN hα hf).dbarStarBall_pred

theorem IsDegree.polyKstar (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree (q + 1) (polyKstar α f) :=
  (hd.polyN hα hf).dbar_succ

theorem IsDegree.polyProj (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree q (polyProj α f) := by
  intro J hJ
  rw [CH.polyProj, Pi.sub_apply, hd J hJ, (hd.polyKstar hα hf).dbarStarBall_pred J hJ, sub_zero]

theorem polyKstar_empty (α : ℝ) (f : Form n) : polyKstar α f ∅ = 0 := by
  ext z; simp [polyKstar, dbar]

/-! ### Bounds and adjoints -/

theorem ip_polyN_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyN α f) g = ip (rhoBall n) α f (polyN α g) := by
  have key {f g : Form n} (hf : IsPoly f) (hg : IsPoly g) : ip (rhoBall n) α (polyN α f) g =
      ip (rhoBall n) α (polyN α f) (boxBall α (polyN α g)) := by
    obtain ⟨w, hw, hw'⟩ := polyN_mem_range hα hf
    conv_lhs => rw [← boxBall_polyN_add (α := α) g]
    rw [ip_add_right_poly hα hg.polyN.boxBall (hg.polyHarm) hf.polyN, hw',
      ip_boxBall_left hα hw hg.polyHarm, boxBall_polyHarm hα hg, ip_zero_right_poly,
      add_zero]
  have hρ := isDefining_rhoBall n
  rw [key hf hg, ← ip_boxBall_left hα (hf.polyN) hg.polyN, ← ip_conj_symm hρ,
    ← key hg hf, ip_conj_symm hρ]

theorem ip_polyK_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyK α f) g = ip (rhoBall n) α f (polyKstar α g) := by
  rw [polyK, ip_dbarStarBall_left hα hf.polyN hg, ip_polyN_left hα hf hg.dbar,
    polyKstar_eq hα hg]

/-- `Π_α f` is orthogonal to `∂̄*_α K*_α g`. -/
theorem ip_polyProj_dbarStarBall (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyProj α f) (dbarStarBall α (polyKstar α g)) = 0 := by
  rw [← ip_dbar_left hα hf.polyProj hg.polyKstar, dbar_polyProj hα hf, ip_zero_left_poly]

theorem ip_polyProj_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyProj α f) g = ip (rhoBall n) α f (polyProj α g) := by
  have h2 {f g : Form n} (hf : IsPoly f) (hg : IsPoly g) :
      ip (rhoBall n) α (polyProj α f) (dbarStarBall α (polyKstar α g)) = 0 :=
    ip_polyProj_dbarStarBall hα hf hg
  have hρ := isDefining_rhoBall n
  conv_lhs => rw [← polyProj_add_dbarStarBall (α := α) g]
  conv_rhs => rw [← polyProj_add_dbarStarBall (α := α) f]
  rw [ip_add_right_poly hα (hg.polyProj) hg.polyKstar.dbarStarBall hf.polyProj,
    h2 hf hg, ip_add_left_poly hα (hf.polyProj) hf.polyKstar.dbarStarBall
      hg.polyProj, ← ip_conj_symm hρ (polyProj α g) (dbarStarBall α _), h2 hg hf, map_zero]

/-- `|□N f|² ≤ |f|²`. -/
theorem norm_boxBall_polyN_add (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α f f).re =
      (ip (rhoBall n) α (boxBall α (polyN α f)) (boxBall α (polyN α f))).re +
        (ip (rhoBall n) α (polyHarm α f) (polyHarm α f)).re := by
  rw [← ip_add_self_of_orth hα hf.polyN.boxBall hf.polyHarm, boxBall_polyN_add]
  rw [ip_boxBall_left hα (hf.polyN) hf.polyHarm, boxBall_polyHarm hα hf,
    ip_zero_right_poly]

/-- The spectral gap on the range of `□_α`. -/
theorem gap_polyN (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyN α f) (polyN α f)).re ≤
      (ip (rhoBall n) α (boxBall α (polyN α f)) (polyN α f)).re := by
  obtain ⟨w, ⟨W, rfl⟩, hw'⟩ := polyN_mem_range hα hf
  rw [hw', boxBall_toForm, boxBall_toForm]
  exact ((isHodgeForm hα).gap hα W).2

theorem norm_dbar_polyN_add (hα : 0 < α) (hf : IsPoly f) :
    α * ((ip (rhoBall n) α (polyKstar α f) (polyKstar α f)).re +
      (ip (rhoBall n) α (polyK α f) (polyK α f)).re) ≤ (ip (rhoBall n) α f f).re := by
  have h1 := spectral_gap hα (hf.polyN (α := α))
  rw [ip_boxBall_self hα hf.polyN, Complex.add_re] at h1
  have h2 := norm_boxBall_polyN_add hα hf
  have h3 := ip_self_nonneg_poly hα (hf.polyHarm (α := α))
  simp only [polyK, polyKstar]
  linarith

/-- `‖N_α‖ ≤ 1/α`. -/
theorem norm_polyN_le (hα : 0 < α) (hf : IsPoly f) :
    α ^ 2 * (ip (rhoBall n) α (polyN α f) (polyN α f)).re ≤ (ip (rhoBall n) α f f).re := by
  have h1 := gap_polyN hα hf
  have h2 := spectral_gap hα (hf.polyN (α := α))
  have h3 := norm_boxBall_polyN_add hα hf
  have h4 := ip_self_nonneg_poly hα (hf.polyHarm (α := α))
  have h5 := mul_le_mul_of_nonneg_left h1 hα.le
  rw [pow_two, mul_assoc]
  linarith

/-- `‖K_α‖² ≤ 1/α`. -/
theorem norm_polyK_le (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyK α f) (polyK α f)).re ≤ (ip (rhoBall n) α f f).re := by
  have h1 := norm_dbar_polyN_add hα hf
  have h2 := mul_nonneg hα.le (ip_self_nonneg_poly hα (hf.polyKstar (α := α)))
  linarith

/-- `‖K*_α‖² ≤ 1/α`. -/
theorem norm_polyKstar_le (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyKstar α f) (polyKstar α f)).re ≤ (ip (rhoBall n) α f f).re := by
  have h1 := norm_dbar_polyN_add hα hf
  have h2 := mul_nonneg hα.le (ip_self_nonneg_poly hα (hf.polyK (α := α)))
  linarith

theorem norm_polyProj_le (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α (polyProj α f) (polyProj α f)).re ≤ (ip (rhoBall n) α f f).re := by
  have h2 := ip_add_self_of_orth hα (hf.polyProj) hf.polyKstar.dbarStarBall
    (ip_polyProj_dbarStarBall hα hf hf)
  rw [polyProj_add_dbarStarBall] at h2
  have h3 := ip_self_nonneg_poly hα ((hf.polyKstar (α := α)).dbarStarBall (α := α))
  linarith

theorem norm_polyHarm_le (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α (polyHarm α f) (polyHarm α f)).re ≤ (ip (rhoBall n) α f f).re := by
  have h1 := norm_boxBall_polyN_add hα hf
  have h2 := ip_self_nonneg_poly hα ((hf.polyN (α := α)).boxBall (α := α))
  linarith

/-! ### Commutation with `∂/∂z_j`, for every `α > 0` -/

theorem lieDz_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyN α f) = polyN (α + 1) (lieDz j f) :=
  polyN_comm hα (by linarith) (lieDz j) (fun _ h ↦ h.lieDz j)
    (fun _ _ h h' ↦ lieDz_add_poly h h' j) (fun _ h ↦ lieDz_boxBall h j) hf

theorem lieDz_polyK (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyK α f) = polyK (α + 1) (lieDz j f) := by
  rw [polyK, lieDz_dbarStarBall_poly hf.polyN, lieDz_polyN hα hf, polyK]

theorem lieDz_polyKstar (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyKstar α f) = polyKstar (α + 1) (lieDz j f) := by
  rw [polyKstar, lieDz_dbar_poly hf.polyN, lieDz_polyN hα hf, polyKstar]

theorem lieDz_polyHarm (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyHarm α f) = polyHarm (α + 1) (lieDz j f) := by
  rw [polyHarm, lieDz_sub_poly hf hf.polyN.boxBall, lieDz_boxBall hf.polyN,
    lieDz_polyN hα hf, polyHarm]

theorem lieDz_polyProj (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyProj α f) = polyProj (α + 1) (lieDz j f) := by
  rw [polyProj, lieDz_sub_poly hf hf.polyKstar.dbarStarBall,
    lieDz_dbarStarBall_poly hf.polyKstar, lieDz_polyKstar hα hf, polyProj]

/-! ### Dependence on `α` -/

/-- The forms of total degree at most `N` without component of degree `0`. -/
def degPos (N : ℕ) : Submodule ℂ (PForm n) :=
  PForm.degLE N ⊓ LinearMap.ker (LinearMap.proj (R := ℂ)
    (φ := fun _ : Finset (Fin n) ↦ MvPolynomial (Fin n ⊕ Fin n) ℂ) ∅)

theorem mem_degPos {N : ℕ} {F : PForm n} : F ∈ degPos N ↔ F ∈ PForm.degLE N ∧ F ∅ = 0 :=
  Iff.rfl

instance (N : ℕ) : FiniteDimensional ℂ (degPos (n := n) N) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem boxP_apply_empty {F : PForm n} (hF : F ∅ = 0) : PForm.boxP α F ∅ = 0 := by
  have h1 : trunc (· = 0) (toForm F) = 0 := by
    ext J z
    by_cases hJ : J = ∅ <;> simp [trunc, hJ, toForm, hF, pev]
  have h2 := boxBall_trunc (α := α) (· = 0) (toForm F)
  rw [h1, boxBall_zero_poly, boxBall_toForm] at h2
  have h3 := congrFun h2 ∅
  refine eq_zero_of_pev fun z _ ↦ ?_
  simpa [trunc, toForm] using congrFun h3 z

/-- `□_α` on `degPos N`. -/
def boxPos (α : ℝ) (N : ℕ) : degPos (n := n) N →ₗ[ℂ] degPos (n := n) N :=
  (PForm.boxP α).restrict fun _ h ↦
    ⟨PForm.boxP_mem_degLE α (mem_degPos.1 h).1, boxP_apply_empty (mem_degPos.1 h).2⟩

/-- `□_α` is affine in `α`. -/
theorem boxPos_affine (α : ℝ) (N : ℕ) (F : degPos (n := n) N) : boxPos α N F =
    boxPos 0 N F + (α : ℂ) • (boxPos 1 N F - boxPos 0 N F) := by
  refine Subtype.ext ?_
  change PForm.boxP α F.val = PForm.boxP 0 F.val +
    (α : ℂ) • (PForm.boxP 1 F.val - PForm.boxP 0 F.val)
  simp only [PForm.boxP_apply, map_add, map_sub, map_smul, Complex.ofReal_zero,
    Complex.ofReal_one]
  module

theorem boxPos_injective (hα : 0 < α) (N : ℕ) :
    Function.Injective (boxPos (n := n) α N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  have h1 : PForm.boxP α F.val = 0 := congrArg Subtype.val hF
  refine Subtype.ext (funext fun J ↦ ?_)
  by_cases hJ : J = ∅
  · rw [hJ]; exact (mem_degPos.1 F.property).2
  · exact (isHodgeForm hα).apply_eq_zero_of_boxP hα h1 hJ

/-- On forms without component of degree `0`, `N_α` is the inverse of `□_α`. -/
theorem polyN_toForm_boxPos (hα : 0 < α) (N : ℕ) (G : degPos (n := n) N) :
    polyN α (toForm (boxPos α N G).val) = toForm G.val := by
  obtain ⟨W, hW⟩ := (LinearMap.injective_iff_surjective.1 (boxPos_injective hα N)) G
  have h1 : boxBall α (toForm W.val) = toForm G.val := by
    rw [boxBall_toForm, ← hW]; rfl
  rw [← h1]
  refine polyN_unique hα ⟨_, rfl⟩ ⟨_, rfl⟩ ?_
  have h2 : toForm (boxPos α N G).val = boxBall α (toForm G.val) := by
    rw [boxBall_toForm]; rfl
  rw [h2, h1, sub_self, boxBall_zero_poly]

theorem analyticAt_dbarStarBall (f : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ dbarStarBall s f J z) t := by
  simp only [dbarStarBall]
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add (.mul ?_ analyticAt_const))))
  exact ((Complex.ofRealCLM.analyticAt t).add analyticAt_const).sub analyticAt_const

/-- `K_α f` does not depend on the component of degree `0` of `f`. -/
theorem polyK_trunc_ne_zero (hα : 0 < α) (hf : IsPoly f) :
    polyK α (trunc (· ≠ 0) f) = polyK α f := by
  rw [polyK, ← trunc_polyN hα _ hf]
  exact (dbarStarBall_trunc (· ≠ 0) _).trans <| by
    ext J z
    simp [trunc, polyK]

private theorem analyticOnNhd_polyK_of_apply_empty (hf : IsPoly f) (h0 : f ∅ = 0)
    (J : Finset (Fin n)) (z : Fin n → ℂ) :
    AnalyticOnNhd ℝ (fun α : ℝ ↦ polyK α f J z) (Ioi 0) := by
  classical
  intro t ht
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨N, hN⟩ := PForm.exists_mem_degLE F
  have hF0 : F ∅ = 0 := eq_zero_of_pev fun z _ ↦ congrFun h0 z
  let F' : degPos (n := n) N := ⟨F, hN, hF0⟩
  let b := Module.finBasis ℂ (degPos (n := n) N)
  let A : ℝ → Matrix _ _ ℂ := fun s ↦ LinearMap.toMatrix b b (boxPos s N)
  have hA (i j) : AnalyticAt ℝ (fun s ↦ A s i j) t := by
    have h1 (s : ℝ) : A s i j = b.repr (boxPos 0 N (b j)) i +
        (s : ℂ) * b.repr (boxPos 1 N (b j) - boxPos 0 N (b j)) i := by
      simp only [A, LinearMap.toMatrix_apply]
      rw [boxPos_affine s N, map_add, map_smul]; rfl
    simp only [h1]
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
  have hdet {s : ℝ} (hs : 0 < s) : (A s).det ≠ 0 := by
    simp only [A, LinearMap.det_toMatrix]
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 (boxPos_injective hs N)))).ne_zero
  -- the coordinates of `N_α f`
  let x : ℝ → _ → ℂ := fun s ↦ (A s)⁻¹ *ᵥ (b.repr F')
  have hx (i) : AnalyticAt ℝ (fun s ↦ x s i) t := by
    simp only [x, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦
      (AnalyticAt.matrix_inv_apply hA (hdet ht) i j).mul analyticAt_const
  have key {s : ℝ} (hs : 0 < s) : polyN s (toForm F) = ∑ i, x s i • toForm (b i).val := by
    have h1 : boxPos s N (∑ i, x s i • b i) = F' := by
      apply b.repr.injective
      ext i
      have h2 : A s *ᵥ x s = b.repr F' := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet hs).isUnit, Matrix.one_mulVec]
      have h3 := LinearMap.toMatrix_mulVec_repr b b (boxPos s N) (∑ i, x s i • b i)
      have h4 : ⇑(b.repr (∑ i, x s i • b i)) = x s := by
        ext i; exact congrFun (b.repr_sum_self (x s)) i
      rw [h4] at h3
      exact congrFun (h3.symm.trans h2) i
    have h2 := polyN_toForm_boxPos hs N (∑ i, x s i • b i)
    rw [h1] at h2
    rw [h2]
    ext J z
    simp [toForm, pev, Finset.sum_apply]
  have h2 : (fun s : ℝ ↦ ∑ i, x s i * dbarStarBall s (toForm (b i).val) J z) =ᶠ[nhds t]
      fun s ↦ polyK s (toForm F) J z := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [polyK, key hs, dbarStarBall_sum_poly]
    · simp [Finset.sum_apply, dbarStarBall_smul_poly _ ⟨_, rfl⟩]
    · exact fun i ↦ IsPoly.const_smul _ ⟨_, rfl⟩
  exact AnalyticAt.congr (Finset.analyticAt_fun_sum _ fun i _ ↦
    (hx i).mul (analyticAt_dbarStarBall _ J z t)) h2

/-- `K_α f(z)` is a real-analytic function of `α > 0` (it is even rational). -/
theorem analyticOnNhd_polyK (hf : IsPoly f) (J : Finset (Fin n))
    (z : Fin n → ℂ) : AnalyticOnNhd ℝ (fun α : ℝ ↦ polyK α f J z) (Ioi 0) := by
  -- reduce to a form without component of degree `0`
  refine (analyticOnNhd_polyK_of_apply_empty (hf.trunc (· ≠ 0)) (by simp [trunc]) J z).congr
    isOpen_Ioi fun α hα ↦ ?_
  exact congrFun (congrFun (polyK_trunc_ne_zero hα hf) J) z

end CH
