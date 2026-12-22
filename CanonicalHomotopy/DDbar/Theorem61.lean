/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.DDbar.Smooth

/-!
# Theorem 6.1: `∂/∂z_j` intertwines the canonical operators and the projections

`∂/∂z_j K_α = K_{α+1} ∂/∂ζ_j` and `∂/∂z_j P_α = P_{α+1} ∂/∂ζ_j` in the ball, for forms of any
degree. The key is `IsCoclosedL2.lieDz`: a smooth form orthogonal to the `∂̄`-closed forms is
`∂̄*_α` of a smooth form.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v w p : Form n}

/-! ### Dependence on the almost everywhere classes -/

/-- `f = g` almost everywhere on the domain. -/
def AEForm (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) : Prop :=
  ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J

theorem AEForm.symm (h : AEForm ρ f g) : AEForm ρ g f := fun J ↦ (h J).symm

theorem AEForm.refl (f : Form n) : AEForm ρ f f := fun _ ↦ .rfl

theorem AEForm.sub (h : AEForm ρ f g) (h' : AEForm ρ u v) : AEForm ρ (f - u) (g - v) :=
  fun J ↦ (h J).sub (h' J)

theorem AEForm.eventually (h : AEForm ρ f g) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (f · z) = (g · z) := by
  filter_upwards [ae_all_iff.2 h] with z hz using funext hz

theorem BallEq.aeForm (h : BallEq f g) : AEForm (rhoBall n) f g := fun J ↦
  (ae_restrict_iff' isOpen_dom_ball.measurableSet).2 (.of_forall fun _ hz ↦ h J hz)

theorem BallEq.symm (h : BallEq f g) : BallEq g f := fun J ↦ (h J).symm

theorem BallEq.trans (h : BallEq f g) (h' : BallEq g u) : BallEq f u :=
  fun J ↦ (h J).trans (h' J)

theorem IsClosedL2.congr (h : IsClosedL2 ρ α f) (e : AEForm ρ f g) : IsClosedL2 ρ α g :=
  ⟨h.1.congr_ae e, h.2.congr_ae e (AEForm.refl _)⟩

theorem IsCoclosedL2.congr (h : IsCoclosedL2 ρ α f) (e : AEForm ρ f g) : IsCoclosedL2 ρ α g :=
  ⟨h.1.congr_ae e, fun k hk ↦ by rw [ip_congr_ae e.symm (AEForm.refl k), h.2 k hk]⟩

theorem IsProj.congr (h : IsProj ρ α f p) (hf : AEForm ρ f g) (hp : AEForm ρ p u) :
    IsProj ρ α g u :=
  ⟨h.1.congr_ae hf, h.2.1.congr hp, h.2.2.congr (hf.sub hp)⟩

theorem IsCanonical.congr (h : IsCanonical ρ α f u) (hf : AEForm ρ f g) (h0 : g ∅ = 0)
    (hu : AEForm ρ u v) : IsCanonical ρ α g v :=
  let ⟨_, h1, p, h2, h3⟩ := h
  ⟨h0, h1.congr hu, p, h2.congr hf (AEForm.refl p), h3.congr_ae hu (AEForm.refl p)⟩

/-! ### Linear algebra in `L²_α` -/

theorem IsClosedL2.const_smul (c : ℂ) (h : IsClosedL2 ρ α f) : IsClosedL2 ρ α (c • f) :=
  ⟨h.1.const_smul c, by simpa using h.2.const_smul c⟩

theorem IsClosedL2.add (hρ : IsDefining ρ) (hf : IsClosedL2 ρ α f) (hg : IsClosedL2 ρ α g) :
    IsClosedL2 ρ α (f + g) :=
  ⟨hf.1.add hρ hg.1, by
    simpa using hf.2.add (isOpen_dom hρ) hg.2 (hf.1.locallyIntegrableOn hρ)
      ((MemL2.zero (α := α)).locallyIntegrableOn hρ) (hg.1.locallyIntegrableOn hρ)
      ((MemL2.zero (α := α)).locallyIntegrableOn hρ)⟩

theorem IsClosedL2.sub (hρ : IsDefining ρ) (hf : IsClosedL2 ρ α f) (hg : IsClosedL2 ρ α g) :
    IsClosedL2 ρ α (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hρ (hg.const_smul (-1))

theorem IsCoclosedL2.const_smul (c : ℂ) (h : IsCoclosedL2 ρ α f) : IsCoclosedL2 ρ α (c • f) :=
  ⟨h.1.const_smul c, fun g hg ↦ by rw [ip_smul_left, h.2 g hg, mul_zero]⟩

theorem IsCoclosedL2.add (hρ : IsDefining ρ) (hf : IsCoclosedL2 ρ α f)
    (hg : IsCoclosedL2 ρ α g) : IsCoclosedL2 ρ α (f + g) :=
  ⟨hf.1.add hρ hg.1, fun k hk ↦ by
    rw [ip_add_left hρ hf.1 hg.1 hk.1, hf.2 k hk, hg.2 k hk, add_zero]⟩

theorem IsCoclosedL2.sub (hρ : IsDefining ρ) (hf : IsCoclosedL2 ρ α f)
    (hg : IsCoclosedL2 ρ α g) : IsCoclosedL2 ρ α (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hρ (hg.const_smul (-1))

/-- `𝒦_α ∩ 𝒦_α^⊥ = 0`. -/
theorem IsClosedL2.ae_zero (hρ : IsDefining ρ) (hα : 0 < α) (h : IsClosedL2 ρ α f)
    (h' : IsCoclosedL2 ρ α f) : AEForm ρ f 0 :=
  ae_eq_zero_of_ip_self hρ hα h.1 (h'.2 f h)

/-- Uniqueness of the projection. -/
theorem IsProj.ae_unique (hρ : IsDefining ρ) (hα : 0 < α) (hu : IsProj ρ α f u)
    (hv : IsProj ρ α f v) : AEForm ρ u v := by
  have h1 : IsClosedL2 ρ α (u - v) := hu.2.1.sub hρ hv.2.1
  have h2 : IsCoclosedL2 ρ α (u - v) := by
    have := hv.2.2.sub hρ hu.2.2
    rwa [sub_sub_sub_cancel_left] at this
  intro J
  filter_upwards [h1.ae_zero hρ hα h2 J] with z hz
  simpa [sub_eq_zero] using hz

theorem IsProj.add (hρ : IsDefining ρ) (hf : IsProj ρ α f u) (hg : IsProj ρ α g v) :
    IsProj ρ α (f + g) (u + v) :=
  ⟨hf.1.add hρ hg.1, hf.2.1.add hρ hg.2.1, by
    rw [add_sub_add_comm]; exact hf.2.2.add hρ hg.2.2⟩

theorem IsProj.const_smul (c : ℂ) (hf : IsProj ρ α f u) : IsProj ρ α (c • f) (c • u) :=
  ⟨hf.1.const_smul c, hf.2.1.const_smul c, by rw [← smul_sub]; exact hf.2.2.const_smul c⟩

theorem IsCanonical.add (hρ : IsDefining ρ) (hf : IsCanonical ρ α f u)
    (hg : IsCanonical ρ α g v) : IsCanonical ρ α (f + g) (u + v) := by
  obtain ⟨h0, h1, p, hp, h2⟩ := hf
  obtain ⟨k0, k1, q, hq, k2⟩ := hg
  exact ⟨by rw [Pi.add_apply, h0, k0, add_zero], h1.add hρ k1, p + q, hp.add hρ hq,
    h2.add (isOpen_dom hρ) k2 (h1.1.locallyIntegrableOn hρ) (hp.2.1.1.locallyIntegrableOn hρ)
      (k1.1.locallyIntegrableOn hρ) (hq.2.1.1.locallyIntegrableOn hρ)⟩

theorem IsCanonical.const_smul (c : ℂ) (hf : IsCanonical ρ α f u) :
    IsCanonical ρ α (c • f) (c • u) :=
  let ⟨h0, h1, p, hp, h2⟩ := hf
  ⟨by rw [Pi.smul_apply, h0, smul_zero], h1.const_smul c, c • p, hp.const_smul c,
    h2.const_smul c⟩

/-! ### The sign `(-1)^q` -/

/-- Multiplication of the `(0,q)`-component by `(-1)^q`. -/
def twist (f : Form n) : Form n := fun J ↦ (-1 : ℂ) ^ #J • f J

theorem twist_twist (f : Form n) : twist (twist f) = f := by
  ext J z
  simp only [twist, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp

theorem twist_sub (f g : Form n) : twist (f - g) = twist f - twist g := by
  ext J z; simp [twist, mul_sub]

theorem twist_zero : twist (0 : Form n) = 0 := by ext J z; simp [twist]

theorem density_twist (f g : Form n) : density ρ α (twist f) (twist g) = density ρ α f g := by
  ext z
  simp only [density, formInner]
  congr 2
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  split_ifs with h
  · have : (-1 : ℂ) ^ #I * (-1) ^ #I = 1 := by rw [← mul_pow]; simp
    simp only [twist, Pi.smul_apply, smul_eq_mul, h, map_mul, map_pow, map_neg, map_one]
    linear_combination (_ * f I z * conj (g J z)) * this
  · rfl

theorem MemL2.twist (h : MemL2 ρ α f) : MemL2 ρ α (twist f) :=
  ⟨fun J ↦ (h.aestronglyMeasurable J).const_smul _, by rw [density_twist]; exact h.integrable⟩

theorem IsWeakDbar.twist {D : Set (Fin n → ℂ)} (h : IsWeakDbar D u f) :
    IsWeakDbar D (twist u) (-twist f) := fun φ hφ J ↦ by
  have e : ∀ (c : ℂ) (a : (Fin n → ℂ) → ℂ) (ψ : (Fin n → ℂ) → ℂ),
      ∫ z in D, (c • a) z * ψ z = c * ∫ z in D, a z * ψ z := fun c a ψ ↦ by
    rw [← integral_const_mul]; simp [mul_assoc]
  have e1 : (-CH.twist f) J = (-(-1) ^ #J : ℂ) • f J := by ext z; simp [CH.twist]
  rw [e1, e, h φ hφ J, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hc : #J = #(J.erase j) + 1 := (Finset.card_erase_add_one hj).symm
  rw [CH.twist, e, hc, pow_succ]
  ring

theorem IsClosedL2.twist (h : IsClosedL2 ρ α f) : IsClosedL2 ρ α (twist f) :=
  ⟨h.1.twist, by simpa [twist_zero] using h.2.twist⟩

theorem IsCoclosedL2.twist (h : IsCoclosedL2 ρ α f) : IsCoclosedL2 ρ α (twist f) :=
  ⟨h.1.twist, fun g hg ↦ by
    rw [← twist_twist g, ip, density_twist]; exact h.2 _ hg.twist⟩

theorem IsProj.twist (h : IsProj ρ α f p) : IsProj ρ α (twist f) (twist p) :=
  ⟨h.1.twist, h.2.1.twist, by rw [← twist_sub]; exact h.2.2.twist⟩

/-- `K_α` anticommutes with the sign `(-1)^q`. -/
theorem IsCanonical.twist (h : IsCanonical ρ α f u) : IsCanonical ρ α (twist f) (-twist u) := by
  obtain ⟨h0, h1, p, hp, h2⟩ := h
  refine ⟨by simp [CH.twist, h0], by simpa using h1.twist.const_smul (-1), _, hp.twist, ?_⟩
  simpa using h2.twist.const_smul (-1)

/-! ### Smooth forms in the ball -/

theorem BallSmooth.memL2 (hα : 0 < α) (h : BallSmooth f) : MemL2 (rhoBall n) α f := by
  obtain ⟨g, hg, e⟩ := h.exists_smoothUpTo
  exact (MemL2.of_smoothUpTo (isDefining_rhoBall n) hα hg).congr_ae e.symm.aeForm

theorem BallSmooth.isWeakDbar (h : BallSmooth f) : IsWeakDbar (dom (rhoBall n)) f (CH.dbar f) :=
  .of_contDiffOn isOpen_dom_ball h.contDiffOn_one

theorem BallSmooth.locallyIntegrableOn (h : BallSmooth f) (J : Finset (Fin n)) :
    LocallyIntegrableOn (f J) (dom (rhoBall n)) :=
  (h J).contDiffOn.continuousOn.locallyIntegrableOn isOpen_dom_ball.measurableSet

/-- Two forms that are continuous on the open ball and agree almost everywhere are equal. -/
theorem AEForm.ballEq (h : AEForm (rhoBall n) f g) (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq f g := fun J ↦
  Measure.eqOn_open_of_ae_eq (h J) isOpen_dom_ball (hf J).contDiffOn.continuousOn
    (hg J).contDiffOn.continuousOn

/-- Forms smooth on the closed ball that agree on the open ball agree on the closed ball. -/
theorem BallEq.closure (h : BallEq f g) (hf : SmoothUpTo (rhoBall n) f)
    (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    EqOn (f J) (g J) (closure (dom (rhoBall n))) :=
  (h J).of_subset_closure (hf J).continuousOn (hg J).continuousOn subset_closure le_rfl

/-- The weak `∂̄` of a function smooth on the ball is the classical one. -/
theorem IsWeakDbar.ballEq (h : IsWeakDbar (dom (rhoBall n)) u f) (hu : BallSmooth u)
    (hf : BallSmooth f) : BallEq f (dbar u) :=
  AEForm.ballEq (h.ae_eq isOpen_dom_ball hu.isWeakDbar hf.locallyIntegrableOn
    hu.dbar.locallyIntegrableOn) hf hu.dbar

/-- `∂̄*_α` of a smooth form is orthogonal to the `∂̄`-closed forms. -/
theorem BallSmooth.isCoclosedL2_dbarStarBall (hα : 0 < α) (h : BallSmooth f) :
    IsCoclosedL2 (rhoBall n) α (CH.dbarStarBall α f) := by
  have hρ := isDefining_rhoBall n
  refine ⟨(h.dbarStarBall α).memL2 hα, fun g hg ↦ ?_⟩
  obtain ⟨s, hs, e⟩ := h.exists_smoothUpTo
  have h1 := (prop36 hρ hα hs).2.2 g 0 hg.1 MemL2.zero hg.2
  rw [dbarStar_rhoBall] at h1
  rw [ip_congr_ae (dbarStarBall_ballEq e α).aeForm (AEForm.refl g), ← ip_conj_symm hρ, h1]
  simp [ip, density, formInner]

/-- The class of closed smooth forms. -/
theorem BallSmooth.isClosedL2_iff (hα : 0 < α) (h : BallSmooth f) :
    IsClosedL2 (rhoBall n) α f ↔ BallEq (CH.dbar f) 0 :=
  ⟨fun hf ↦ (hf.2.ballEq h (fun _ ↦ .zero)).symm,
    fun hf ↦ ⟨h.memL2 hα, h.isWeakDbar.congr_ae (AEForm.refl f) hf.aeForm⟩⟩

/-- A smooth form orthogonal to the closed forms is `∂̄*_α` of a smooth form. -/
theorem IsCoclosedL2.exists_dbarStarBall (hα : 0 < α) (hw : SmoothUpTo (rhoBall n) w)
    (h : IsCoclosedL2 (rhoBall n) α w) : ∃ s, BallSmooth s ∧ BallEq w (dbarStarBall α s) := by
  have hρ := isDefining_rhoBall n
  obtain ⟨v, p, hv, hp, e⟩ := theorem52_box hα hw
  have hv := hv.ballSmooth
  set a := dbar (dbarStarBall α v)
  set b := dbarStarBall α (dbar v)
  have ha : BallSmooth a := (hv.dbarStarBall α).dbar
  have hb : BallSmooth b := hv.dbar.dbarStarBall α
  have ha' : IsClosedL2 (rhoBall n) α a :=
    (BallSmooth.isClosedL2_iff hα ha).2 (dbar_dbar (hv.dbarStarBall α))
  have e' : BallEq (p + a) (w - b) := fun J z hz ↦ by
    have := e J hz
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linear_combination this
  have h1 : IsClosedL2 (rhoBall n) α (w - b) := (hp.2.1.add hρ ha').congr e'.aeForm
  have h2 : IsCoclosedL2 (rhoBall n) α (w - b) :=
    h.sub hρ (hv.dbar.isCoclosedL2_dbarStarBall hα)
  refine ⟨dbar v, hv.dbar, AEForm.ballEq (fun J ↦ ?_) hw.ballSmooth hb⟩
  filter_upwards [h1.ae_zero hρ hα h2 J] with z hz
  simpa [sub_eq_zero] using hz

/-- `∂/∂z_j` maps the smooth forms of `𝒦_α^⊥` to `𝒦_{α+1}^⊥`. -/
theorem IsCoclosedL2.lieDz (hα : 0 < α) (hw : BallSmooth w)
    (h : IsCoclosedL2 (rhoBall n) α w) (j : Fin n) :
    IsCoclosedL2 (rhoBall n) (α + 1) (CH.lieDz j w) := by
  obtain ⟨w', hw', e'⟩ := hw.exists_smoothUpTo
  obtain ⟨s, hs, e⟩ := (h.congr e'.aeForm).exists_dbarStarBall hα hw'
  have h1 := (hs.lieDz j).isCoclosedL2_dbarStarBall (α := α + 1) (by linarith)
  refine h1.congr (BallEq.symm fun J z hz ↦ ?_).aeForm
  rw [lieDz_ballEq (e'.trans e) j J hz]
  exact prop32 j isOpen_dom_ball
    (fun J ↦ (hs J).contDiffOn.of_le (by norm_cast)) J hz

/-- **Theorem 6.1 (6.1)** for forms that are smooth on the ball. -/
theorem IsProj.lieDz (hα : 0 < α) (j : Fin n) (hf : BallSmooth f) (hu : BallSmooth u)
    (h : IsProj (rhoBall n) α f u) : IsProj (rhoBall n) (α + 1) (CH.lieDz j f) (CH.lieDz j u) := by
  have hα' : 0 < α + 1 := by linarith
  refine ⟨(hf.lieDz j).memL2 hα', (BallSmooth.isClosedL2_iff hα' (hu.lieDz j)).2 ?_, ?_⟩
  · refine (lieDz_dbar_ballEq hu j).symm.trans
      ((lieDz_ballEq ((BallSmooth.isClosedL2_iff hα hu).1 h.2.1) j).trans fun J z _ ↦ ?_)
    have := dz_const_smul j 0 (0 : (Fin n → ℂ) → ℂ) z
    simpa [CH.lieDz] using this
  · exact (h.2.2.lieDz hα (hf.sub hu) j).congr (lieDz_sub_ballEq hf hu j).aeForm

/-- **Theorem 6.1 (6.2)** for forms that are smooth on the ball. -/
theorem IsCanonical.lieDz (hα : 0 < α) (j : Fin n) (hf : BallSmooth f) (hu : BallSmooth u)
    (h : IsCanonical (rhoBall n) α f u) :
    IsCanonical (rhoBall n) (α + 1) (CH.lieDz j f) (CH.lieDz j u) := by
  have hρ := isDefining_rhoBall n
  obtain ⟨h0, h1, p, hp, h2⟩ := h
  obtain ⟨f', hf', e⟩ := hf.exists_smoothUpTo
  obtain ⟨p', hp', k⟩ := theorem52_proj hα hf'
  have k := k.congr e.symm.aeForm (.refl p')
  have h3 : BallEq p' (dbar u) :=
    (h2.congr_ae (AEForm.refl u) (hp.ae_unique hρ hα k)).ballEq hu hp'.ballSmooth
  refine ⟨?_, h1.lieDz hα hu j, _, k.lieDz hα j hf hp'.ballSmooth, ?_⟩
  · ext z
    have := dz_const_smul j 0 (0 : (Fin n → ℂ) → ℂ) z
    simpa [CH.lieDz, h0] using this
  · exact (hu.lieDz j).isWeakDbar.congr_ae (AEForm.refl _)
      ((lieDz_ballEq h3 j).trans (lieDz_dbar_ballEq hu j)).symm.aeForm

/-- **Theorem 6.1 (6.2)**: `∂/∂z_j K_α = K_{α+1} ∂/∂ζ_j`. Here `u` is the smooth
representative of `K_α f`, which exists by Theorem 5.2. -/
theorem theorem61_canonical (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) :
    IsCanonical (rhoBall n) (α + 1) (lieDz j f) (lieDz j u) :=
  h.lieDz hα j hf.ballSmooth hu.ballSmooth

/-- **Theorem 6.1 (6.1)**: `∂/∂z_j P_α = P_{α+1} ∂/∂ζ_j`, for forms of any degree. Here `u` is
the smooth representative of the projection, which exists by Theorem 5.2. -/
theorem theorem61_proj (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsProj (rhoBall n) α f u) :
    IsProj (rhoBall n) (α + 1) (lieDz j f) (lieDz j u) :=
  h.lieDz hα j hf.ballSmooth hu.ballSmooth

end CH
