/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
import CanonicalHomotopy.Adjoint
import CanonicalHomotopy.DDbar.Smooth
import CanonicalHomotopy.Fibre.Wirtinger
import CanonicalHomotopy.Remarks.Disc
import CanonicalHomotopy.Remarks.RadialForm
import CanonicalHomotopy.Remarks.Sharp

/-!
# Lemma 3.5

The lemma is false as printed. It holds for the operator `∂̄`, with approximations of compact
support; see `blueprint/M16_Omitted.md`, part B, and NOTEBOOK N-26.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ}

private theorem dbar_add_of_differentiable {f g : Form n} (hf : ∀ J, Differentiable ℝ (f J))
    (hg : ∀ J, Differentiable ℝ (g J)) : dbar (f + g) = dbar f + dbar g := by
  funext J z
  simp only [dbar, Pi.add_apply, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact dzbar_add (hf _ z) (hg _ z)

/-- The pairs `(φ, ∂̄φ)`, `φ` a test form, in `L²_α ⊕ L²_α`. -/
private noncomputable def graphSubmodule (hρ : IsDefining ρ) (α : ℝ) :
    Submodule ℂ (WithLp 2 (L2 ρ α × L2 ρ α)) where
  carrier := {F | ∃ (φ : Form n) (hφ : ∀ J, IsTest (dom ρ) (φ J)),
    WithLp.toLp 2 ((MemL2.of_isTest hρ hφ).toL2 hρ,
      (MemL2.of_isTest hρ (isTest_dbar hφ)).toL2 hρ) = F}
  zero_mem' := by
    refine ⟨0, fun _ ↦ IsTest.zero, ?_⟩
    have h : dbar (0 : Form n) = 0 := by
      simpa using dbar_smul (0 : ℂ) (0 : Form n)
    simp only [h, toL2_zero hρ]
    rfl
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    refine ⟨φ + ψ, fun J ↦ (hφ J).add (hψ J), ?_⟩
    have h : dbar (φ + ψ) = dbar φ + dbar ψ :=
      dbar_add_of_differentiable (fun J ↦ (hφ J).1.differentiable (by simp))
        (fun J ↦ (hψ J).1.differentiable (by simp))
    simp only [h]
    rw [toL2_add hρ (MemL2.of_isTest hρ hφ) (MemL2.of_isTest hρ hψ),
      toL2_add hρ (MemL2.of_isTest hρ (isTest_dbar hφ)) (MemL2.of_isTest hρ (isTest_dbar hψ))]
    rfl
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    refine ⟨c • φ, fun J ↦ (hφ J).const_mul c, ?_⟩
    simp only [dbar_smul]
    rw [toL2_const_smul hρ (MemL2.of_isTest hρ hφ),
      toL2_const_smul hρ (MemL2.of_isTest hρ (isTest_dbar hφ))]
    rfl

/-- The pair `(f, ∂̄f)` is in the closure of the pairs `(φ, ∂̄φ)`. -/
private theorem mem_closure_graph (hρ : IsDefining ρ) (hα : 1 ≤ α) {f g : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g) :
    WithLp.toLp 2 (hf.toL2 hρ, hg.toL2 hρ) ∈ (graphSubmodule hρ α).topologicalClosure := by
  have hα0 : 0 < α := one_pos.trans_le hα
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro F hF
  obtain ⟨a, ha, haF⟩ := exists_rep hρ hα0 F.fst
  obtain ⟨b, hb, hbF⟩ := exists_rep hρ hα0 F.snd
  have h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) →
      ip ρ α φ (-a) = ip ρ α (dbar φ) b := by
    intro φ hφ
    have h1 := (Submodule.mem_orthogonal' _ _).1 hF _ ⟨φ, hφ, rfl⟩
    have hφ1 := MemL2.of_isTest (α := α) hρ hφ
    have hφ2 := MemL2.of_isTest (α := α) hρ (isTest_dbar hφ)
    rw [WithLp.prod_inner_apply] at h1
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, ← haF, ← hbF] at h1
    rw [inner_toL2 hρ hα0 hφ1 ha, inner_toL2 hρ hα0 hφ2 hb] at h1
    have h2 : ip ρ α φ (-a) = -ip ρ α φ a := by
      simpa using ip_smul_right (ρ := ρ) (α := α) (-1) φ a
    rw [h2]
    linear_combination -h1
  have h3 := (prop34 hρ hα hb ha.neg h).2.2 f g hf hg hfg
  have h4 : ip ρ α f (-a) = -ip ρ α f a := by
    simpa using ip_smul_right (ρ := ρ) (α := α) (-1) f a
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, ← haF, ← hbF]
  rw [inner_toL2 hρ hα0 hf ha, inner_toL2 hρ hα0 hg hb]
  linear_combination -h3 + h4

/-- **Lemma 3.5**, corrected: for `α ≥ 1`, if `f` and `∂̄f = g` are in `L²_α`, then there are test
forms `φ` with `φ → f` and `∂̄φ → g` in `L²_α`. -/
theorem lemma35 (hρ : IsDefining ρ) (hα : 1 ≤ α) {f g : Form n} (hf : MemL2 ρ α f)
    (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) ∧ (ip ρ α (f - φ) (f - φ)).re < ε ∧
      (ip ρ α (g - dbar φ) (g - dbar φ)).re < ε := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have h := mem_closure_graph hρ hα hf hg hfg
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 h _ (Real.sqrt_pos.2 hε)
  have hφ1 := MemL2.of_isTest (α := α) hρ hφ
  have hφ2 := MemL2.of_isTest (α := α) hρ (isTest_dbar hφ)
  rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2] at hd
  have h1 := norm_toL2_sq hρ hα0 (hf.sub hρ hφ1)
  have h2 := norm_toL2_sq hρ hα0 (hg.sub hρ hφ2)
  rw [toL2_sub hρ hf hφ1] at h1
  rw [toL2_sub hρ hg hφ2] at h2
  simp only [WithLp.sub_fst, WithLp.sub_snd] at hd
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [← h1, Complex.ofReal_re]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hd
  · rw [← h2, Complex.ofReal_re]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd

/-! ### The printed lemma, in the disc -/

/-- The form `(1-|z|²)^s v`. -/
private noncomputable def powForm (s : ℝ) (v : Form 1) : Form 1 := fun J z ↦
  (((-rhoBall 1 z) ^ s : ℝ) : ℂ) * v J z

/-- The function `z̄`, as a form of degree `0`. -/
private noncomputable def zbarForm : Form 1 := fun J z ↦ if J = ∅ then conj (z 0) else 0

/-- The form `dz̄`. -/
private noncomputable def dzbarForm : Form 1 := fun J _ ↦ if J = Finset.univ then 1 else 0

private theorem contDiffOn_powForm (s : ℝ) {v : Form 1} (hv : ∀ J, ContDiff ℝ ∞ (v J))
    (J : Finset (Fin 1)) : ContDiffOn ℝ ∞ (powForm s v J) (dom (rhoBall 1)) := by
  refine ContDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_) (hv J).contDiffOn
  exact (contDiff_rhoBall 1).contDiffOn.neg.rpow_const_of_ne fun z hz ↦ (neg_pos.2 hz).ne'

private theorem contDiff_zbarForm (J : Finset (Fin 1)) : ContDiff ℝ ∞ (zbarForm J) := by
  unfold zbarForm
  split_ifs
  · exact Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℂ) 0)
  · exact contDiff_const

private theorem contDiff_dzbarForm (J : Finset (Fin 1)) : ContDiff ℝ ∞ (dzbarForm J) := by
  unfold dzbarForm
  exact contDiff_const

private theorem dzbarForm_empty (z : Fin 1 → ℂ) : dzbarForm ∅ z = 0 :=
  ite_eq_right (by decide)

private theorem dzbarForm_univ (z : Fin 1 → ℂ) : dzbarForm Finset.univ z = 1 := ite_eq_left rfl

/-- A form in the disc with `|u|²_α ≤ 2 (1-|z|²)^{s-1}`, `s > 0`, is in `L²_α`. -/
private theorem memL2_disc {s : ℝ} (hs : 0 < s) {u : Form 1}
    (hu : ∀ J, ContDiffOn ℝ ∞ (u J) (dom (rhoBall 1)))
    (h : ∀ z ∈ dom (rhoBall 1), ‖density (rhoBall 1) α u u z‖ ≤ 2 * (-rhoBall 1 z) ^ (s - 1)) :
    MemL2 (rhoBall 1) α u := by
  have hρ := isDefining_rhoBall 1
  have hm (J) : AEStronglyMeasurable (u J) (volume.restrict (dom (rhoBall 1))) :=
    (hu J).continuousOn.aestronglyMeasurable (measurableSet_dom hρ)
  refine ⟨hm, Integrable.mono' ((integrableOn_rpow hρ hs).const_mul 2)
    (aestronglyMeasurable_density hρ α hm hm) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz using h z hz

/-- `|u|²_α` in the disc. -/
private theorem norm_density_disc (u : Form 1) {z : Fin 1 → ℂ} (hz : z ∈ dom (rhoBall 1)) :
    ‖density (rhoBall 1) α u u z‖ = 2 * ((-rhoBall 1 z) ^ (α - 1) *
      (-rhoBall 1 z * (‖u ∅ z‖ ^ 2 + ‖u Finset.univ z‖ ^ 2) + ‖z 0‖ ^ 2 * ‖u ∅ z‖ ^ 2)) := by
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have e : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  have h0 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  have h1 : wedge z (u · z) ∅ = 0 := by simp [wedge]
  have h2 : wedge z (u · z) Finset.univ = z 0 * u ∅ z := by
    simp [wedge, sgn, Finset.filter_singleton]
  rw [density_ball_self u hz, Complex.norm_real, e, sum_pair h0, sum_pair h0, h1, h2,
    Real.norm_of_nonneg (by positivity), norm_mul, norm_zero]
  ring

private theorem norm_apply_sq_add_rhoBall (z : Fin 1 → ℂ) : ‖z 0‖ ^ 2 = 1 - -rhoBall 1 z := by
  simp [rhoBall]

private theorem norm_powForm (s : ℝ) (v : Form 1) (J : Finset (Fin 1)) {z : Fin 1 → ℂ}
    (hz : z ∈ dom (rhoBall 1)) :
    ‖powForm s v J z‖ ^ 2 = (-rhoBall 1 z) ^ (2 * s) * ‖v J z‖ ^ 2 := by
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  rw [powForm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    mul_pow, two_mul, Real.rpow_add hr, sq ((-rhoBall 1 z) ^ s)]

/-- `f = (1-|z|²)^{-c} dz̄` is in `L²_α`. -/
private theorem memL2_counter {c : ℝ} (hc : c = α / 2 + 1 / 4) :
    MemL2 (rhoBall 1) α (powForm (-c) dzbarForm) := by
  refine memL2_disc (s := 1 / 2) (by norm_num)
    (contDiffOn_powForm _ contDiff_dzbarForm) fun z hz ↦ le_of_eq ?_
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have e : (-rhoBall 1 z) ^ (α - 1) * (-rhoBall 1 z * (-rhoBall 1 z) ^ (2 * -c)) =
      (-rhoBall 1 z) ^ ((1 : ℝ) / 2 - 1) := by
    nth_rewrite 2 [← Real.rpow_one (-rhoBall 1 z)]
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, hc]; congr 1; ring
  rw [norm_density_disc _ hz, norm_powForm _ _ _ hz, norm_powForm _ _ _ hz, ← e]
  rw [dzbarForm_empty, dzbarForm_univ, norm_zero, norm_one]
  ring

/-- The function `(1-|z|²)^{c-α} z̄` is in `L²_α`. -/
private theorem memL2_counter_zbar {c : ℝ} (hc : c = α / 2 + 1 / 4) :
    MemL2 (rhoBall 1) α (powForm (c - α) zbarForm) := by
  refine memL2_disc (s := 1 / 2) (by norm_num)
    (contDiffOn_powForm _ contDiff_zbarForm) fun z hz ↦ ?_
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have h0 : (Finset.univ : Finset (Fin 1)) ≠ ∅ := by decide
  have h1 : ‖z 0‖ ^ 2 ≤ 1 := by rw [norm_apply_sq_add_rhoBall]; linarith
  have e : (-rhoBall 1 z) ^ (α - 1) * (-rhoBall 1 z) ^ (2 * (c - α)) =
      (-rhoBall 1 z) ^ ((1 : ℝ) / 2 - 1) := by
    rw [← Real.rpow_add hr, hc]; congr 1; ring
  rw [norm_density_disc _ hz, norm_powForm _ _ _ hz, norm_powForm _ _ _ hz]
  simp only [zbarForm, h0, ↓reduceIte, norm_zero, Complex.norm_conj]
  have h2 : -rhoBall 1 z * ((-rhoBall 1 z) ^ (2 * (c - α)) * ‖z 0‖ ^ 2 +
        (-rhoBall 1 z) ^ (2 * (c - α)) * 0 ^ 2) +
      ‖z 0‖ ^ 2 * ((-rhoBall 1 z) ^ (2 * (c - α)) * ‖z 0‖ ^ 2) =
      (-rhoBall 1 z) ^ (2 * (c - α)) * ‖z 0‖ ^ 2 := by
    rw [norm_apply_sq_add_rhoBall]; ring
  rw [h2, ← mul_assoc ((-rhoBall 1 z) ^ (α - 1)), e]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) h1)
    zero_le_two

/-- The form `(1-|z|²)^{c-α} dz̄` is in `L²_α`. -/
private theorem memL2_counter_dzbar {c : ℝ} (hc : c = α / 2 + 1 / 4) :
    MemL2 (rhoBall 1) α (powForm (c - α) dzbarForm) := by
  refine memL2_disc (s := 3 / 2) (by norm_num)
    (contDiffOn_powForm _ contDiff_dzbarForm) fun z hz ↦ le_of_eq ?_
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have e : (-rhoBall 1 z) ^ (α - 1) * (-rhoBall 1 z * (-rhoBall 1 z) ^ (2 * (c - α))) =
      (-rhoBall 1 z) ^ ((3 : ℝ) / 2 - 1) := by
    nth_rewrite 2 [← Real.rpow_one (-rhoBall 1 z)]
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, hc]; congr 1; ring
  rw [norm_density_disc _ hz, norm_powForm _ _ _ hz, norm_powForm _ _ _ hz, ← e]
  rw [dzbarForm_empty, dzbarForm_univ, norm_zero, norm_one]
  ring

/-- `∂̄*_c ((1-|z|²)^{-c} dz̄) = 0`. -/
private theorem dbarStarBall_counter (c : ℝ) {z : Fin 1 → ℂ} (hz : z ∈ dom (rhoBall 1))
    (J : Finset (Fin 1)) : dbarStarBall c (powForm (-c) dzbarForm) J z = 0 := by
  by_cases hJ : J = ∅
  swap
  · have : Jᶜ = ∅ := by
      rw [(Finset.nonempty_of_ne_empty hJ).eq_univ, Finset.compl_univ]
    simp [dbarStarBall, this]
  subst hJ
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have h1 : 1 - (1 + rhoBall 1 z) = -rhoBall 1 z := by ring
  have hf : powForm (-c) dzbarForm Finset.univ =
      fun w ↦ (((1 - (1 + rhoBall 1 w)) ^ (-c) : ℝ) : ℂ) := by
    funext w
    simp [powForm, dzbarForm]
  have hG := hasDerivAt_one_sub_rpow (-c) (s := 1 + rhoBall 1 z) (by linarith)
  have hd : dz 0 (powForm (-c) dzbarForm Finset.univ) z =
      ((c * (-rhoBall 1 z) ^ (-c - 1) : ℝ) : ℂ) * conj (z 0) := by
    rw [hf, dz_radial (G := fun s ↦ (1 - s) ^ (-c)) hG.differentiableAt, hG.deriv, neg_neg, h1]
  have hv : powForm (-c) dzbarForm Finset.univ z = ((-rhoBall 1 z) ^ (-c) : ℝ) := by
    simp [powForm, dzbarForm]
  have hp : (-rhoBall 1 z) ^ (-c) = (-rhoBall 1 z) ^ (-c - 1) * -rhoBall 1 z := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hn : z 0 * conj (z 0) = 1 - ((-rhoBall 1 z : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_apply_sq_add_rhoBall]
    push_cast; ring
  have e : insert (0 : Fin 1) (∅ : Finset (Fin 1)) = Finset.univ := by decide
  have hs : sgn (0 : Fin 1) ∅ = 1 := by simp [sgn]
  simp only [dbarStarBall, Finset.compl_empty, Fin.sum_univ_one, e, hs, one_mul, Finset.card_empty,
    hd, hv]
  rw [hp]
  push_cast at hn ⊢
  linear_combination (conj (z 0) * c * ((((-rhoBall 1 z) ^ (-c - 1) : ℝ)) : ℂ)) * hn

/-- `|·|²` with the weight `(-ρ)^c` is `|·|²` with the weight `(-ρ)^α`. -/
private theorem density_powForm (c : ℝ) (u v : Form 1) {z : Fin 1 → ℂ}
    (hz : z ∈ dom (rhoBall 1)) :
    density (rhoBall 1) c u v z = density (rhoBall 1) α (powForm (c - α) u) v z := by
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have h : (powForm (c - α) u · z) = (((-rhoBall 1 z) ^ (c - α) : ℝ) : ℂ) • (u · z) := rfl
  have e : (-rhoBall 1 z) ^ c = (-rhoBall 1 z) ^ α * (-rhoBall 1 z) ^ (c - α) := by
    rw [← Real.rpow_add hr, add_sub_cancel]
  rw [density, density, h, formInner_smul_left, e, Complex.ofReal_mul]
  ring

/-- Proposition 3.6 with the weight `c`, the function `z̄`, read in `L²_α`. -/
private theorem ip_counter {c : ℝ} (hc0 : 0 < c) {g : Form 1}
    (hg : SmoothUpTo (rhoBall 1) g) :
    ip (rhoBall 1) α (powForm (c - α) zbarForm) (dbarStarBall c g) =
      ip (rhoBall 1) α (powForm (c - α) dzbarForm) g := by
  have hρ := isDefining_rhoBall 1
  have h0 : SmoothUpTo (rhoBall 1) zbarForm := fun J ↦ (contDiff_zbarForm J).contDiffOn
  have h1 : SmoothUpTo (rhoBall 1) dzbarForm := fun J ↦ (contDiff_dzbarForm J).contDiffOn
  have hd : ∀ J, ∀ z ∈ dom (rhoBall 1), dbar zbarForm J z = dzbarForm J z := fun J z _ ↦ by
    have hJ : J = ∅ ∨ J = Finset.univ := by
      revert J; decide
    rcases hJ with rfl | rfl
    · simp [dbar, dzbarForm]
    · have h : zbarForm ∅ = fun w ↦ conj (w 0) := by funext w; simp [zbarForm]
      have h2 : dzbar 0 (fun w : Fin 1 → ℂ ↦ conj (w 0)) z = 1 := by
        have h3 : HasFDerivAt (fun w : Fin 1 → ℂ ↦ conj (w 0))
            (Complex.conjCLE.toContinuousLinearMap.comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) z :=
          (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)).hasFDerivAt
        rw [dzbar, h3.fderiv]
        simp
      simp [dbar, dzbarForm, sgn, Finset.filter_singleton, h, h2]
  have hw : IsWeakDbar (dom (rhoBall 1)) zbarForm dzbarForm :=
    (IsWeakDbar.of_contDiffOn (isOpen_dom hρ) fun J ↦
      ((contDiff_zbarForm J).of_le (by simp)).contDiffOn).congr_ae (fun _ ↦ .rfl) fun J ↦
        (ae_restrict_iff' (measurableSet_dom hρ)).2 (.of_forall fun z hz ↦ hd J z hz)
  have h := (prop36 hρ hc0 hg).2.2 zbarForm dzbarForm (MemL2.of_smoothUpTo hρ hc0 h0)
    (MemL2.of_smoothUpTo hρ hc0 h1) hw
  rw [dbarStar_rhoBall, ip_eq, ip_eq] at h
  have h2 := mul_left_cancel₀ (by exact_mod_cast (ipConst_pos 1 hc0).ne') h
  rw [ip_eq, ip_eq,
    ← setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ density_powForm c _ _ hz,
    ← setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ density_powForm c _ _ hz, h2]

/-- The product of the two forms of the counterexample is not `0`. -/
private theorem ip_counter_ne_zero (c : ℝ) (hα : 0 < α) :
    ip (rhoBall 1) α (powForm (c - α) dzbarForm) (powForm (-c) dzbarForm) ≠ 0 := by
  have hρ := isDefining_rhoBall 1
  have h : EqOn (density (rhoBall 1) α (powForm (c - α) dzbarForm) (powForm (-c) dzbarForm))
      (fun _ ↦ 2) (dom (rhoBall 1)) := fun z hz ↦ by
    have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
    have e : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
    have h0 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
    have h1 (v : Finset (Fin 1) → ℂ) : wedge z v ∅ = 0 := by simp [wedge]
    have h2 (s : ℝ) : wedge z (powForm s dzbarForm · z) Finset.univ = 0 := by
      simp [wedge, sgn, Finset.filter_singleton, powForm, dzbarForm]
    have e2 : (-rhoBall 1 z) ^ (α - 1) *
        (-rhoBall 1 z * ((-rhoBall 1 z) ^ (c - α) * (-rhoBall 1 z) ^ (-c))) = 1 := by
      nth_rewrite 2 [← Real.rpow_one (-rhoBall 1 z)]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      conv_rhs => rw [← Real.rpow_zero (-rhoBall 1 z)]
      congr 1; ring
    rw [density_ball_eq _ _ hz, e, sum_pair h0, sum_pair h0, h1, h1, h2, h2]
    have e3 := congrArg (fun x : ℝ ↦ (x : ℂ)) e2
    push_cast at e3
    simp only [powForm, dzbarForm, h0, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one,
      Complex.conj_ofReal, add_zero, pow_one]
    linear_combination (2 : ℂ) * e3
  rw [ip_eq, setIntegral_congr_fun (measurableSet_dom hρ) h, setIntegral_const]
  refine mul_ne_zero (by exact_mod_cast (ipConst_pos 1 hα).ne') (smul_ne_zero ?_ two_ne_zero)
  exact (ENNReal.toReal_pos ((isOpen_dom hρ).measure_pos volume hρ.nonempty).ne'
    volume_dom_rhoBall_ne_top).ne'

/-- **Lemma 3.5 is false as printed**, for every `α ≥ 1`: in the disc, for the operator
`𝒫 = ∂̄*_c` of order one with smooth coefficients, there is `f ∈ L²_α`, smooth in the disc, with
`𝒫f = 0`, such that `(f, 𝒫f)` is not a limit of `(g, 𝒫g)` with `g` smooth up to the boundary. -/
theorem lemma35_printed_false (hα : 1 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : Form 1, (∀ J, ContDiffOn ℝ ∞ (f J) (dom (rhoBall 1))) ∧
      MemL2 (rhoBall 1) α f ∧ (∀ J, ∀ z ∈ dom (rhoBall 1), dbarStarBall c f J z = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : Form 1, SmoothUpTo (rhoBall 1) g →
        MemL2 (rhoBall 1) α (f - g) ∧ MemL2 (rhoBall 1) α (dbarStarBall c g) ∧
        ε ≤ (ip (rhoBall 1) α (f - g) (f - g)).re +
          (ip (rhoBall 1) α (dbarStarBall c g) (dbarStarBall c g)).re := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hρ := isDefining_rhoBall 1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = α / 2 + 1 / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hf := memL2_counter hc
  have ha := memL2_counter_zbar hc
  have hb := memL2_counter_dzbar hc
  set f := powForm (-c) dzbarForm
  set a := powForm (c - α) zbarForm with haa
  set b := powForm (c - α) dzbarForm with hbb
  set N := ip (rhoBall 1) α b f
  set A := √(ip (rhoBall 1) α a a).re
  set B := √(ip (rhoBall 1) α b b).re
  have hN : 0 < ‖N‖ := norm_pos_iff.2 (ip_counter_ne_zero c hα0)
  refine ⟨c, hc0, f, contDiffOn_powForm _ contDiff_dzbarForm, hf,
    fun J z hz ↦ dbarStarBall_counter c hz J, ‖N‖ ^ 2 / (A ^ 2 + B ^ 2 + 1),
    by positivity, fun g hg ↦ ?_⟩
  have hgL := MemL2.of_smoothUpTo (α := α) hρ hα0 hg
  obtain ⟨h, hh, hgh⟩ := hg.exists_dbarStar (α := c) hρ
  have hPg : MemL2 (rhoBall 1) α (dbarStarBall c g) :=
    (MemL2.of_smoothUpTo hρ hα0 hh).congr_on hρ fun J z hz ↦ by
      rw [← dbarStar_rhoBall]; exact hgh J hz
  have hfg := hf.sub hρ hgL
  refine ⟨hfg, hPg, ?_⟩
  set X := √(ip (rhoBall 1) α (f - g) (f - g)).re
  set Y := √(ip (rhoBall 1) α (dbarStarBall c g) (dbarStarBall c g)).re
  have hX : X ^ 2 = (ip (rhoBall 1) α (f - g) (f - g)).re := Real.sq_sqrt (by
    rw [← norm_toL2_sq hρ hα0 hfg, Complex.ofReal_re]; positivity)
  have hY : Y ^ 2 = (ip (rhoBall 1) α (dbarStarBall c g) (dbarStarBall c g)).re := Real.sq_sqrt (by
    rw [← norm_toL2_sq hρ hα0 hPg, Complex.ofReal_re]; positivity)
  have e : N = ip (rhoBall 1) α b (f - g) + ip (rhoBall 1) α a (dbarStarBall c g) := by
    rw [haa, ip_counter hc0 hg, ← hbb, ip_sub_right hρ hb hf hgL, sub_add_cancel]
  have hle : ‖N‖ ≤ B * X + A * Y := by
    rw [e]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_ip_le hρ hα0 hb hfg) (norm_ip_le hρ hα0 ha hPg))
  rw [← hX, ← hY, div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  nlinarith [sq_nonneg (B * Y - A * X), sq_nonneg X, sq_nonneg Y]

end CH
