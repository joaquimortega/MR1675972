/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity
public import CanonicalHomotopy.BoundaryKernel.Core

/-!
# An affine family of canonical solutions

For `f` smooth on the closed ball with `f ∅ = 0` and `α > 0`, the solution `v` of `□_α v = f`
gives forms `F₀ + β F₁` and `W₀ + β W₁`, smooth on the closed ball, such that `W₀ + β W₁` is the
canonical solution for `F₀ + β F₁` for every weight `β > 0`, and `F₀ + α F₁ = f`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff

namespace CH.Kernel

variable {n : ℕ} {α β : ℝ} {f g h p v E F G H V W : Form n} {z : Fin n → ℂ}

theorem ae_of_eqOn {a b : (Fin n → ℂ) → ℂ} (hab : EqOn a b (dom (rhoBall n))) :
    a =ᵐ[volume.restrict (dom (rhoBall n))] b := by
  filter_upwards [ae_restrict_mem measurableSet_dom] with z hz using hab hz

theorem dzbar_congr {a b : (Fin n → ℂ) → ℂ} (j : Fin n) (hab : EqOn a b (dom (rhoBall n)))
    (hz : z ∈ dom (rhoBall n)) : dzbar j a z = dzbar j b z := by
  have h : a =ᶠ[𝓝 z] b := by
    filter_upwards [isOpen_dom.mem_nhds hz] with w hw using hab hw
  rw [dzbar, dzbar, h.fderiv_eq]

theorem dz_congr {a b : (Fin n → ℂ) → ℂ} (j : Fin n) (hab : EqOn a b (dom (rhoBall n)))
    (hz : z ∈ dom (rhoBall n)) : dz j a z = dz j b z := by
  have h : a =ᶠ[𝓝 z] b := by
    filter_upwards [isOpen_dom.mem_nhds hz] with w hw using hab hw
  rw [dz, dz, h.fderiv_eq]

theorem dbar_congr {J : Finset (Fin n)}
    (hab : ∀ j ∈ J, EqOn (g (J.erase j)) (h (J.erase j)) (dom (rhoBall n))) :
    EqOn (dbar g J) (dbar h J) (dom (rhoBall n)) := fun z hz ↦
  sum_congr rfl fun j hj ↦ by rw [dzbar_congr j (hab j hj) hz]

theorem dbarStarBall_congr {J : Finset (Fin n)}
    (hab : ∀ j ∈ Jᶜ, EqOn (g (insert j J)) (h (insert j J)) (dom (rhoBall n))) :
    EqOn (dbarStarBall β g J) (dbarStarBall β h J) (dom (rhoBall n)) := fun z hz ↦
  sum_congr rfl fun j hj ↦ by
    rw [hab j hj hz, dz_congr j (hab j hj) hz]
    simp_rw [dz_congr _ (hab j hj) hz]

theorem differentiableAt_smooth (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n))
    (hz : z ∈ dom (rhoBall n)) : DifferentiableAt ℝ (g J) z :=
  (((hg J).mono subset_closure).contDiffAt (isOpen_dom.mem_nhds hz)).differentiableAt (by simp)

/-- `g ↦ z̄⌟g`, the derivative of `∂̄*_β` in `β`. -/
noncomputable def ctr (g : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (conj (z j) * g (insert j J) z)

theorem dbarStarBall_affine (β : ℝ) (g : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    dbarStarBall β g J z = dbarStarBall 0 g J z + β * ctr g J z := by
  simp only [dbarStarBall, ctr, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

theorem smoothUpTo_ctr (hg : SmoothUpTo (rhoBall n) g) : SmoothUpTo (rhoBall n) (ctr g) := by
  intro J
  have h1 : ∀ j : Fin n, ContDiff ℝ ∞ fun z : Fin n → ℂ ↦ conj (z j) := fun j ↦
    Complex.conjCLE.contDiff.comp (g := Complex.conjCLE) (by fun_prop)
  exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul ((h1 j).contDiffOn.mul (hg _))

theorem smoothUpTo_affine (β : ℝ) (hg : SmoothUpTo (rhoBall n) g)
    (hh : SmoothUpTo (rhoBall n) h) : SmoothUpTo (rhoBall n) (g + (β : ℂ) • h) := fun J ↦
  (hg J).add (contDiffOn_const.mul (hh J))

/-- `∂̄*_β V` is orthogonal to the closed forms. -/
theorem isCoclosedL2_dbarStar (hβ : 0 < β) (hV : SmoothUpTo (rhoBall n) V) :
    IsCoclosedL2 (rhoBall n) β (dbarStarBall β V) := by
  have hρ := isDefining_rhoBall n
  have h := prop36 hρ hβ hV
  rw [dbarStar_rhoBall] at h
  refine ⟨h.2.1, fun g hg ↦ ?_⟩
  have h1 := h.2.2 g 0 hg.1 .zero hg.2
  have h2 : ip (rhoBall n) β (0 : Form n) V = 0 := by
    have := ip_smul_left (ρ := rhoBall n) (α := β) 0 (0 : Form n) V
    simpa using this
  rw [← ip_conj_symm hρ, h1, h2, map_zero]

/-- If `W = ∂̄*_β V`, `G = ∂̄W`, `E = ∂̄V`, `H = ∂̄*_β E`, then `W` is canonical for `G + H`. -/
theorem isCanonical_of_box (hβ : 0 < β) (hV : SmoothUpTo (rhoBall n) V)
    (hE : SmoothUpTo (rhoBall n) E) (hW : SmoothUpTo (rhoBall n) W)
    (hG : SmoothUpTo (rhoBall n) G) (hF : SmoothUpTo (rhoBall n) F)
    (hWV : ∀ J, EqOn (W J) (dbarStarBall β V J) (dom (rhoBall n)))
    (hGW : ∀ J, EqOn (G J) (dbar W J) (dom (rhoBall n)))
    (hE1 : ∀ j, E {j} = 0) (hF0 : F ∅ = 0)
    (hFG : ∀ J, J ≠ ∅ → EqOn (F J) (G J + dbarStarBall β E J) (dom (rhoBall n))) :
    IsCanonical (rhoBall n) β F W := by
  have hρ := isDefining_rhoBall n
  have hWG : IsWeakDbar (dom (rhoBall n)) W G :=
    (IsWeakDbar.of_contDiffOn isOpen_dom
      fun J ↦ ((hW J).mono subset_closure).of_le (by exact_mod_cast le_top)).congr_ae
      (fun _ ↦ .rfl) fun J ↦ (ae_of_eqOn (hGW J)).symm
  refine ⟨hF0, (isCoclosedL2_dbarStar hβ hV).congr_ae fun J ↦ (ae_of_eqOn (hWV J)).symm, G,
    ⟨.of_smoothUpTo hρ hβ hF, ⟨.of_smoothUpTo hρ hβ hG, hWG.isWeakDbar_zero⟩, ?_⟩, hWG⟩
  refine (isCoclosedL2_dbarStar hβ hE).congr_ae fun J ↦ ae_of_eqOn fun z hz ↦ ?_
  simp only [Pi.sub_apply]
  by_cases hJ : J = ∅
  · subst hJ
    have h1 : dbarStarBall β E ∅ z = 0 := sum_eq_zero fun j _ ↦ by
      have h2 : ∀ k, dz k (0 : (Fin n → ℂ) → ℂ) z = 0 := fun k ↦ dz_const k 0
      simp [hE1, h2]
    rw [h1, hF0, hGW ∅ hz]
    simp [dbar]
  · rw [hFG J hJ hz]
    simp

/-- For `f ∅ = 0` the projection in Theorem 5.2 vanishes. -/
theorem box_proj_eq_zero (hα : 0 < α)
    (hp : IsProj (rhoBall n) α (0 : Form n) p) (J : Finset (Fin n)) :
    p J =ᵐ[volume.restrict (dom (rhoBall n))] 0 := by
  have hρ := isDefining_rhoBall n
  refine ae_eq_zero_of_ip_self hρ hα hp.2.1.1 ?_ J
  have h1 := hp.2.2.2 p hp.2.1
  have h2 : ip (rhoBall n) α (0 : Form n) p = 0 := by
    have := ip_smul_left (ρ := rhoBall n) (α := α) 0 (0 : Form n) p
    simpa using this
  rwa [ip_sub_left hρ .zero hp.2.1.1 hp.2.1.1, h2, zero_sub, neg_eq_zero] at h1

/-- The data of the box equation without component of degree `0`. -/
theorem exists_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ V E, SmoothUpTo (rhoBall n) V ∧ SmoothUpTo (rhoBall n) E ∧ (∀ j, E {j} = 0) ∧
      ∀ J, J ≠ ∅ → f J =ᵐ[volume.restrict (dom (rhoBall n))]
        dbar (dbarStarBall α V) J + dbarStarBall α E J := by
  have hρ := isDefining_rhoBall n
  obtain ⟨v, p, hv, hp, hb⟩ := theorem52_box hα hf
  obtain ⟨E, hE, hE'⟩ := hv.exists_dbar hρ
  have h1 : (fun J ↦ if J = ∅ then f ∅ else 0) = (0 : Form n) := by
    ext J z; simp [h0]
  rw [h1] at hp
  refine ⟨v, fun J ↦ if #J ≤ 1 then 0 else E J, hv, fun J ↦ ?_, fun j ↦ by simp, fun J hJ ↦ ?_⟩
  · by_cases h : #J ≤ 1
    · simp only [h, ite_true]
      exact contDiffOn_const
    · simp only [h, ite_false]
      exact hE J
  · have h2 : EqOn (dbarStarBall α (fun J ↦ if #J ≤ 1 then 0 else E J) J)
        (dbarStarBall α (dbar v) J) (dom (rhoBall n)) := dbarStarBall_congr fun j hj ↦ by
      have h3 : ¬ #(insert j J) ≤ 1 := by
        rw [card_insert_of_notMem (by simpa using hj)]
        have := card_pos.2 (ne_empty_iff_nonempty.1 hJ)
        omega
      simp only [h3, ite_false]
      exact (hE' _).symm
    filter_upwards [ae_restrict_mem measurableSet_dom, box_proj_eq_zero hα hp J] with z hz h4
    have h5 := hb J hz
    simp only [Pi.add_apply, Pi.sub_apply, h4, Pi.zero_apply, sub_zero] at h5 ⊢
    rw [h2 hz, h5]

/-- **The affine family of canonical solutions.** -/
theorem exists_affine_family (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ F₀ F₁ W₀ W₁ : Form n, SmoothUpTo (rhoBall n) F₀ ∧ SmoothUpTo (rhoBall n) F₁ ∧
      SmoothUpTo (rhoBall n) W₀ ∧ SmoothUpTo (rhoBall n) W₁ ∧
      (∀ β : ℝ, 0 < β → IsCanonical (rhoBall n) β (F₀ + (β : ℂ) • F₁) (W₀ + (β : ℂ) • W₁)) ∧
      ∀ J, (F₀ + (α : ℂ) • F₁) J =ᵐ[volume.restrict (dom (rhoBall n))] f J := by
  have hρ := isDefining_rhoBall n
  obtain ⟨V, E, hV, hE, hE1, hb⟩ := exists_box hα hf h0
  obtain ⟨W₀, hW₀, hW₀'⟩ := hV.exists_dbarStar (α := 0) hρ
  obtain ⟨H₀, hH₀, hH₀'⟩ := hE.exists_dbarStar (α := 0) hρ
  rw [dbarStar_rhoBall] at hW₀' hH₀'
  have hW₁ := smoothUpTo_ctr hV
  have hH₁ := smoothUpTo_ctr hE
  obtain ⟨G₀, hG₀, hG₀'⟩ := hW₀.exists_dbar hρ
  obtain ⟨G₁, hG₁, hG₁'⟩ := hW₁.exists_dbar hρ
  have cut : ∀ {A B : Form n}, SmoothUpTo (rhoBall n) A → SmoothUpTo (rhoBall n) B →
      SmoothUpTo (rhoBall n) fun J ↦ if J = ∅ then 0 else A J + B J := fun hA hB J ↦ by
    by_cases h : J = ∅
    · simp only [h, ite_true]
      exact contDiffOn_const
    · simp only [h, ite_false]
      exact (hA J).add (hB J)
  set F₀ : Form n := fun J ↦ if J = ∅ then 0 else G₀ J + H₀ J with hF₀
  set F₁ : Form n := fun J ↦ if J = ∅ then 0 else G₁ J + ctr E J with hF₁
  have hWV : ∀ β : ℝ, ∀ J, EqOn ((W₀ + (β : ℂ) • ctr V) J) (dbarStarBall β V J)
      (dom (rhoBall n)) := fun β J z hz ↦ by
    rw [dbarStarBall_affine, hW₀' J hz]
    rfl
  have hGW : ∀ β : ℝ, ∀ J, EqOn ((G₀ + (β : ℂ) • G₁) J) (dbar (W₀ + (β : ℂ) • ctr V) J)
      (dom (rhoBall n)) := fun β J z hz ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hG₀' J hz, ← hG₁' J hz, dbar, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : W₀ (J.erase j) + (β : ℂ) • ctr V (J.erase j) =
        fun x ↦ W₀ (J.erase j) x + (β : ℂ) * ctr V (J.erase j) x := rfl
    have h2 := differentiableAt_smooth hW₁ (J.erase j) hz
    rw [h1, dzbar_add j (differentiableAt_smooth hW₀ _ hz) (h2.const_mul _),
      dzbar_mul j (by fun_prop) h2, dzbar_const]
    ring
  have hFG : ∀ β : ℝ, ∀ J, J ≠ ∅ → EqOn ((F₀ + (β : ℂ) • F₁) J)
      ((G₀ + (β : ℂ) • G₁) J + dbarStarBall β E J) (dom (rhoBall n)) := fun β J hJ z hz ↦ by
    simp only [hF₀, hF₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJ, ite_false,
      dbarStarBall_affine β, hH₀' J hz]
    ring
  refine ⟨F₀, F₁, W₀, ctr V, cut hG₀ hH₀, cut hG₁ hH₁, hW₀, hW₁, fun β hβ ↦ ?_, fun J ↦ ?_⟩
  · exact isCanonical_of_box hβ hV hE (smoothUpTo_affine β hW₀ hW₁)
      (smoothUpTo_affine β hG₀ hG₁) (smoothUpTo_affine β (cut hG₀ hH₀) (cut hG₁ hH₁))
      (hWV β) (hGW β) hE1 (by ext z; simp [hF₀, hF₁]) (hFG β)
  · by_cases hJ : J = ∅
    · subst hJ
      refine .of_forall fun z ↦ ?_
      simp [hF₀, hF₁, h0]
    · refine (ae_of_eqOn fun z hz ↦ ?_).trans (hb J hJ).symm
      have h1 := hGW α J hz
      rw [dbar_congr (fun j _ ↦ hWV α (J.erase j)) hz] at h1
      exact (hFG α J hJ hz).trans (congrArg (· + dbarStarBall α E J z) h1)

end CH.Kernel
