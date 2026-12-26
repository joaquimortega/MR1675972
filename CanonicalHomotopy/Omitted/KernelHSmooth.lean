/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
import CanonicalHomotopy.Boundary
import CanonicalHomotopy.Omitted.FibreH

/-!
# Lemma 5.3: `H'_α` preserves regularity

`H'_α` is defined in the paper by the operator `H^b_{α-1}` on the sphere of `ℂⁿ⁺¹`, which preserves
regularity because it commutes with the unitary group; see `blueprint/M16_Omitted.md`, part E2.
-/

public section

open MeasureTheory Set Finset
open scoped ContDiff

namespace CH

open Kernel

variable {n : ℕ} {α : ℝ}

/-- `H^b_α` maps forms that are smooth up to the boundary to smooth tangential forms (p. 261).
The integrals converge for `|z| = 1` (`Kernel.integrableOn_ballW_hbScalar_mul`). -/
theorem isSmoothB_opHBdry (hα : 0 < α) {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    IsSmoothB (rhoBall n) (opHBdry α f) := by
  intro K
  choose E hE h using fun J ↦ exists_smooth_opHBdry hα hf J
  refine ⟨fun x ↦ wedge x (E · x) K, ?_, fun x hx ↦ ?_⟩
  · unfold wedge
    exact ContDiffOn.sum fun j _ ↦ (contDiffOn_const.mul (contDiff_apply ℝ
      (fun _ : Fin n ↦ ℂ) j).contDiffOn).mul (hE _).contDiffOn
  · have hρ := (isDefining_rhoBall n).contDiff.continuous
    have h0 : rhoBall n x = 0 := frontier_lt_subset_eq hρ continuous_const hx
    have hx1 : Kernel.nsq x = 1 := by
      rw [rhoBall_eq] at h0
      linarith
    have h1 : (opHBdry α f · x) = (E · x) := funext fun J ↦ h J x hx1
    rw [tang, dbarRho_rhoBall, h1]

/-- **The operator `H'_α` of p. 262**: `(H'_α f)~ = H^b_{α-1} f̃` as tangential forms, almost
everywhere on the sphere of `ℂⁿ⁺¹`. -/
theorem opHBdry_lift (hn : 0 < n) (hα : 1 < α) {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    TangEq (rhoBall (n + 1)) (opHBdry (α - 1) (lift f)) (lift (opH α f)) := by
  have hρ := isDefining_rhoBall n
  rw [← rhoUp_rhoBall, tangEq_rhoUp_iff hρ]
  simp only [fibreForm_lift]
  filter_upwards [ae_mem_fibProd hρ] with q hq
  have hz : Kernel.nsq q.1 < 1 := by
    have h1 : rhoBall n q.1 < 0 := hq.1
    rw [rhoBall_eq] at h1
    linarith
  exact funext fun J ↦ fibreForm_opHBdry hn hα hf hz hq.2 J

/-- `f̃` is smooth up to the boundary if `f` is. -/
private theorem smoothUpTo_lift_ball {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    SmoothUpTo (rhoBall (n + 1)) (lift f) := fun K ↦ by
  unfold lift
  split_ifs
  · exact contDiffOn_const
  refine (hf _).comp (contDiff_pi.2 fun j ↦ contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ ℂ)
    (Fin.castSucc j)).contDiffOn fun x hx ↦ ?_
  rw [closure_domBall] at hx ⊢
  exact (nsq_init_le x).trans hx

/-- `H'_α f` is continuous in the ball. -/
private theorem continuousOn_opH (hn : 0 < n) (hα : 1 < α) {f : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (J : Finset (Fin n)) :
    ContinuousOn (opH α f J) (dom (rhoBall n)) := by
  choose E hE h using fun K ↦ exists_smooth_opHBdry (α := α - 1) (by linarith)
    (smoothUpTo_lift_ball hf) K
  set w : (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun z ↦ Fin.snoc z (√(1 - Kernel.nsq z) : ℂ)
  have hw : Continuous w := by
    have := (Kernel.continuous_nsq (n := n))
    exact Continuous.finSnoc continuous_id (by fun_prop)
  set G : (Fin n → ℂ) → ℂ := fun z ↦ E (lowSet J) (w z) - 1 / (√(1 - Kernel.nsq z) : ℂ) *
    wedge z (fun I ↦ (-1) ^ #I * E (insert (Fin.last n) (lowSet I)) (w z)) J
  have hG : ContinuousOn G (dom (rhoBall n)) := by
    have hc (K) : Continuous fun z ↦ E K (w z) := (hE K).continuous.comp hw
    have h1 : ContinuousOn (fun z : Fin n → ℂ ↦ 1 / (√(1 - Kernel.nsq z) : ℂ))
        (dom (rhoBall n)) := by
      have := (Kernel.continuous_nsq (n := n))
      refine continuousOn_const.div (Continuous.continuousOn (by fun_prop)) fun z hz ↦ ?_
      exact_mod_cast (Real.sqrt_pos.2 (by linarith [mem_dom_iff.1 hz])).ne'
    refine (hc _).continuousOn.sub (h1.mul (Continuous.continuousOn ?_))
    unfold wedge
    exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (continuous_apply j)).mul
      (continuous_const.mul (hc _))
  refine hG.congr fun z hz ↦ ?_
  have hz1 := mem_dom_iff.1 hz
  have h1 : Kernel.nsq (w z) = 1 := by simpa [w] using nsq_snoc_sqrt hz1.le (τ := 1) norm_one
  have h2 := fibreForm_opHBdry hn hα hf hz1 (τ := 1) norm_one J
  have hr : √(-rhoBall n z) = √(1 - Kernel.nsq z) := by rw [rhoBall_eq, neg_sub]
  rw [← h2, fibreForm, hr, dbarRho_rhoBall, map_one, mul_one]
  simp only [G, w, h _ _ h1, lowSet]

/-- **Lemma 5.3**, the regularity: `H'_α f` is smooth up to the boundary if `f` is. -/
theorem lemma53_smooth (hα : 1 < α) {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    ∃ F : Form n, SmoothUpTo (rhoBall n) F ∧ ∀ J, EqOn (F J) (opH α f J) (dom (rhoBall n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun J _ ↦ opH α f J 0, fun J ↦ contDiffOn_const, fun J z _ ↦ ?_⟩
    rw [Subsingleton.elim z 0]
  have hρ := isDefining_rhoBall n
  have h1 : IsSmoothB (rhoUp (rhoBall n)) (opHBdry (α - 1) (lift f)) := by
    rw [rhoUp_rhoBall]
    exact isSmoothB_opHBdry (by linarith) (smoothUpTo_lift_ball hf)
  have h2 : TangEq (rhoUp (rhoBall n)) (opHBdry (α - 1) (lift f)) (lift (opH α f)) := by
    rw [rhoUp_rhoBall]
    exact opHBdry_lift hn hα hf
  obtain ⟨F, hF, h⟩ := (prop42_smooth hρ (opH α f)).2 ⟨_, h1, h2⟩
  refine ⟨F, hF, fun J ↦ Measure.eqOn_open_of_ae_eq (h J) isOpen_domBall
    ((hF J).continuousOn.mono subset_closure) (continuousOn_opH hn hα hf J)⟩

end CH
