/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.DDbar.Theorem61
public import CanonicalHomotopy.InteriorKernel.Box
public import CanonicalHomotopy.InteriorKernel.Expansion
public import CanonicalHomotopy.InteriorKernel.Lift

/-!
# Theorem 5.1, formula (5.3)

For `α > 1` the formula follows from the ball of `ℂⁿ⁺¹`; both sides are real analytic in the
weight along the affine family of `Box.lean`, which gives all `α > 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate

namespace CH

variable {n : ℕ} {α β : ℝ} {f g h : Form n} {z : Fin n → ℂ} {J : Finset (Fin n)}

namespace Kernel

theorem exists_bound (hg : SmoothUpTo (rhoBall n) g) :
    ∃ M, ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖g J ζ‖ ≤ M := by
  have hc := (isDefining_rhoBall n).isBounded.isCompact_closure
  choose C hC using fun J ↦ hc.exists_bound_of_continuousOn (hg J).continuousOn
  refine ⟨∑ J, |C J|, fun J ζ hζ ↦ ((hC J ζ (subset_closure hζ)).trans (le_abs_self _)).trans ?_⟩
  exact single_le_sum (f := fun J ↦ |C J|) (fun J _ ↦ abs_nonneg _) (Finset.mem_univ J)

theorem aesm_smooth (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    AEStronglyMeasurable (g J) (volume.restrict (dom (rhoBall n))) :=
  ((hg J).continuousOn.mono subset_closure).aestronglyMeasurable measurableSet_domBall

theorem continuousOn_ball (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    ContinuousOn (g J) {ζ | nsq ζ ≤ 1} :=
  (hg J).continuousOn.mono fun _ h ↦ mem_closure_dom_iff.2 h

/-- The operator (5.3) is linear on forms that are smooth on the closed ball. -/
theorem opKInt_affine (hβ : 0 < β) (hg : SmoothUpTo (rhoBall n) g)
    (hh : SmoothUpTo (rhoBall n) h) (hz : nsq z < 1) (hJ : #J < n) :
    opKInt β (g + (β : ℂ) • h) J z = opKInt β g J z + β * opKInt β h J z := by
  have hJu : J ≠ Finset.univ := fun h ↦ by simp [h] at hJ
  obtain ⟨M, hM⟩ := exists_bound hg
  obtain ⟨M', hM'⟩ := exists_bound hh
  have h1 := integrableOn_iInt hz (aesm_smooth hg) hM hJ hβ
  have h2 := integrableOn_iInt hz (aesm_smooth hh) hM' hJ hβ
  rw [opKInt_eq hJu, opKInt_eq hJu, opKInt_eq hJu, ← integral_const_mul,
    ← integral_add h1 (h2.const_mul _)]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have h3 : (fun I ↦ (g + (β : ℂ) • h) I ζ) = (g · ζ) + (β : ℂ) • (h · ζ) := rfl
  simp only [iInt, h3, ballInner_add_left, ballInner_smul_left]
  ring

/-- `opKInt` depends only on the class of the form. -/
theorem opKInt_congr_ae
    (hgh : ∀ J, g J =ᵐ[volume.restrict (dom (rhoBall n))] h J) : opKInt β g = opKInt β h := by
  ext J z
  simp only [opKInt, pairing]
  rw [ip_congr_ae hgh fun _ ↦ .rfl]

/-- **Analytic continuation in the weight.** An affine family of canonical solutions is given by
the kernel (5.3) for all `β > 0`. -/
theorem affine_eq_opKInt {F₀ F₁ W₀ W₁ : Form n} (hF₀ : SmoothUpTo (rhoBall n) F₀)
    (hF₁ : SmoothUpTo (rhoBall n) F₁) (hW₀ : SmoothUpTo (rhoBall n) W₀)
    (hW₁ : SmoothUpTo (rhoBall n) W₁)
    (hc : ∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁))
    (hα : 0 < α) (hz : nsq z < 1) (J : Finset (Fin n)) :
    (W₀ + (α : ℂ) • W₁) J z = opKInt α (F₀ + (α : ℂ) • F₁) J z := by
  by_cases hJu : J = Finset.univ
  · rw [opKInt, ite_eq_left hJu, hJu]
    exact coclosed_top hα (hc α hα).2.1 (continuousOn_ball (smoothUpTo_affine α hW₀ hW₁)) hz
  have hJ : #J < n := by
    have h1 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hJu)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨M, hM⟩ := exists_bound hF₀
  obtain ⟨M', hM'⟩ := exists_bound hF₁
  have hcast : ∀ β : ℝ, AnalyticAt ℝ (fun β : ℝ ↦ (β : ℂ)) β := fun β ↦
    Complex.ofRealCLM.analyticAt β
  have hL : AnalyticOnNhd ℝ (fun β : ℝ ↦ W₀ J z + β * W₁ J z) (Ioi 0) := fun β _ ↦
    analyticAt_const.add ((hcast β).mul analyticAt_const)
  have hR : AnalyticOnNhd ℝ (fun β : ℝ ↦ opKInt β F₀ J z + β * opKInt β F₁ J z) (Ioi 0) :=
    fun β hβ ↦ (analyticOnNhd_opKInt hz (aesm_smooth hF₀) hM hJ β hβ).add
      ((hcast β).mul (analyticOnNhd_opKInt hz (aesm_smooth hF₁) hM' hJ β hβ))
  have h2 : (fun β : ℝ ↦ W₀ J z + β * W₁ J z) =ᶠ[𝓝 2]
      fun β : ℝ ↦ opKInt β F₀ J z + β * opKInt β F₁ J z := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with β hβ
    have hβ1 : 1 < β := hβ
    have hβ0 : 0 < β := by linarith
    obtain ⟨M'', hM''⟩ := exists_bound (smoothUpTo_affine β hF₀ hF₁)
    rw [← opKInt_affine hβ0 hF₀ hF₁ hz hJ, ← canonical_eq_opKInt hβ1 (hc β hβ0) hM''
      (continuousOn_ball (smoothUpTo_affine β hW₀ hW₁)) hz J]
    rfl
  rw [opKInt_affine hα hF₀ hF₁ hz hJ]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_Ioi
    (Set.mem_Ioi.2 (two_pos (α := ℝ))) h2 (Set.mem_Ioi.2 hα)

end Kernel

open Kernel in
/-- **Theorem 5.1 (5.3)**: the canonical operator of the ball has the kernel (5.3). The
print has `α ≥ 0`; `α > 0` is necessary (NOTEBOOK N-54). -/
theorem theorem51_interior (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (opKInt α f) := by
  obtain ⟨F₀, F₁, W₀, W₁, hF₀, hF₁, hW₀, hW₁, hc, hF⟩ := exists_affine_family hα hf h0
  refine (hc α hα).congr_ae h0 hF fun J ↦
    ae_restrict_of_forall_mem measurableSet_domBall fun z hz ↦ ?_
  rw [affine_eq_opKInt hF₀ hF₁ hW₀ hW₁ hc hα (mem_dom_iff.1 hz) J, opKInt_congr_ae hF]

open Kernel in
/-- **Theorem 5.1 (5.3)** at every point of the ball, for the representative `u` of `K_α f` that is
smooth up to the boundary. -/
theorem theorem51_interior_eqOn {u : Form n} (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) (J : Finset (Fin n)) :
    EqOn (u J) (opKInt α f J) (dom (rhoBall n)) := by
  obtain ⟨F₀, F₁, W₀, W₁, hF₀, hF₁, hW₀, hW₁, hc, hF⟩ := exists_affine_family hα hf h.1
  have hcan := (hc α hα).congr_ae h.1 hF fun J ↦ Filter.EventuallyEq.rfl
  have e := AEForm.ballEq (IsCanonical.ae_eq (isDefining_rhoBall n) hα h hcan) hu.ballSmooth
    (smoothUpTo_affine α hW₀ hW₁).ballSmooth
  intro z hz
  rw [e J hz, affine_eq_opKInt hF₀ hF₁ hW₀ hW₁ hc hα (mem_dom_iff.1 hz) J, opKInt_congr_ae hF]

end CH
