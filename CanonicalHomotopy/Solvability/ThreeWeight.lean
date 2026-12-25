/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundApriori
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
public import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Solvability of `∂̄` with three weights, for a fixed level of the exhaustion

For a smooth strictly plurisubharmonic exhaustion `Ψ` of an open set `U`, a nonnegative `C²`
weight `W` and a level `k`, the equation `∂̄u = v` has a solution with `∫ |u|² e^{-φ₁}` at most
`(1 + δ) ∫ H e^{-W}`, where `φ₁ = W` on `{Ψ ≤ k}` and `H` measures `v` against the curvature of
`W` (module M14, part 2, steps 1–3; see `blueprint/M14_Solvability.md`).

The proof is adapted from `exists_weak_dbar_three_weight_two_region` of the repository
google-deepmind/formal-papers (The Formal Papers Authors, Apache 2.0 license; commit da9b15a), file
`PaperLib/Analysis/SeveralComplexVariables/DbarNeumannCompactness/WeightedDbarSolvability.lean`.
The changes: the constant is `1 + δ`, the data are measured by a function `H` with
`|⟨v, g⟩|² ≤ H Q(g)`, and `U` is an open set of `Fin n → ℂ`.
-/

public section

open Complex ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory
  Metric Set TauCeti TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace CH.ThreeWeight

variable {n q : ℕ} {U : Set (Fin n → ℂ)}

/-! ### Cutoff functions and bounds on the sublevel sets of the exhaustion -/

private theorem exists_bound_wirtinger {η : (Fin n → ℂ) → ℝ} (hη_sm : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ z : Fin n → ℂ,
      ∑ j : Fin n, (‖dbarC (fun w ↦ (η w : ℂ)) j z‖ ^ 2 +
        ‖wderivC (fun w ↦ (η w : ℂ)) j z‖ ^ 2) ≤ S := by
  let ηC (z : Fin n → ℂ) : ℂ := (η z : ℂ)
  let F (z : Fin n → ℂ) : ℝ :=
    ∑ j : Fin n, (‖dbarC ηC j z‖ ^ 2 + ‖wderivC ηC j z‖ ^ 2)
  have hηC_sm : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη_sm
  have hF_cont : Continuous F := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have d := (hηC_sm.of_le (by simp)).continuous_fderiv one_ne_zero
    have hc1 : Continuous fun z ↦ dbarC (ηC) j z := by
      simp only [dbarC_def, conjWirtingerDeriv_apply]
      exact (((d.clm_apply continuous_const).add
        ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    have hc2 : Continuous fun z ↦ wderivC (ηC) j z := by
      simp only [wderivC_def, wirtingerDeriv_apply]
      exact (((d.clm_apply continuous_const).sub
        ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    exact (hc1.norm.pow 2).add (hc2.norm.pow 2)
  obtain ⟨B, hB⟩ := hη_cpt.exists_bound_of_continuousOn hF_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport η
  · have hnn : 0 ≤ F z := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (Real.norm_of_nonneg hnn ▸ hB z hz).trans (le_max_left _ _)
  · have h0 : ηC =ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy ↦ by simp [ηC, hy]
    have hFz0 : F z = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [dbarC_def, wderivC_def, h0.conjWirtingerDeriv_eq, h0.wirtingerDeriv_eq]
    change F z ≤ max B 0
    rw [hFz0]; exact le_max_right _ _

/-- Cut-off functions for the sublevel sets of an exhaustion, with bounded gradients. -/
theorem exists_cutoff_seq (hU : IsOpen U) {Ψ : (Fin n → ℂ) → ℝ} (hΨ : ContinuousOn Ψ U)
    (hK_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψ z ≤ (m : ℝ)}) :
    ∃ (η : ℕ → (Fin n → ℂ) → ℝ) (S : ℕ → ℝ),
      (∀ m, ContDiff ℝ ∞ (η m)) ∧ (∀ m z, 0 ≤ η m z ∧ η m z ≤ 1) ∧
      (∀ m : ℕ, ∀ z ∈ {z ∈ U | Ψ z ≤ (m : ℝ)}, η m =ᶠ[𝓝 z] 1) ∧
      (∀ m, HasCompactSupport (η m)) ∧
      (∀ m, tsupport (η m) ⊆ {z ∈ U | Ψ z < ((m + 1 : ℕ) : ℝ)}) ∧ (∀ m, 0 ≤ S m) ∧
      ∀ m z, ∑ j : Fin n, (‖dbarC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2 +
        ‖wderivC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2) ≤ S m := by
  have hη_ex (m : ℕ) : ∃ η : (Fin n → ℂ) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
      (∀ z ∈ {z ∈ U | Ψ z ≤ (m : ℝ)}, η =ᶠ[𝓝 z] 1) ∧ HasCompactSupport η ∧
      tsupport η ⊆ {z ∈ U | Ψ z < ((m + 1 : ℕ) : ℝ)} := by
    obtain ⟨η, hsm, h01, hone, hcpt, hts⟩ :=
      (hK_cpt m).exists_contDiff_cutoff_eventuallyEq_one
        (U := {z ∈ U | Ψ z < ((m + 1 : ℕ) : ℝ)})
        (hΨ.isOpen_inter_preimage hU isOpen_Iio)
        fun z ⟨hzU, hle⟩ ↦ ⟨hzU, by push_cast; linarith⟩
    exact ⟨η, hsm, fun z ↦ h01 (mem_range_self z), hone, hcpt, hts⟩
  choose η hsm h01 hone hcpt hts using hη_ex
  choose S hS0 hS using fun m ↦ exists_bound_wirtinger (hsm m) (hcpt m)
  exact ⟨η, S, hsm, h01, hone, hcpt, hts, hS0, hS⟩

private theorem exists_bound_wderiv_sq (hU : IsOpen U) {Ψ : (Fin n → ℂ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ K, ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψ y : ℂ)) j z‖ ^ 2 ≤ G := by
  have hc : ContinuousOn (fun z ↦ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψ y : ℂ)) j z‖ ^ 2) U := by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hdf := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hΨ).fderiv_of_isOpen hU
      (m := 0) (by simp)).continuousOn
    have hw : ContinuousOn (fun z ↦ wderivC (fun y ↦ (Ψ y : ℂ)) j z) U := by
      simp only [wderivC_def, wirtingerDeriv_apply]
      exact (((hdf.clm_apply continuousOn_const).sub
        ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
    exact hw.norm.pow 2
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max G 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hnn : 0 ≤ ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψ y : ℂ)) j z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (Real.norm_of_nonneg hnn ▸ hG z hz).trans (le_max_left _ _)

/-! ### The two convex ramps -/

private theorem exists_nat_between {k : ℕ} {t : ℝ} (ht : (k : ℝ) + 1 < t) :
    ∃ j : ℕ, (k : ℝ) + (j : ℝ) + 1 ≤ t ∧ t ≤ ((k + j + 2 : ℕ) : ℝ) := by
  refine ⟨Nat.floor (t - ((k : ℝ) + 1)), ?_, ?_⟩
  · have := Nat.floor_le (show 0 ≤ t - ((k : ℝ) + 1) by linarith)
    linarith
  · have := Nat.lt_floor_add_one (t - ((k : ℝ) + 1))
    push_cast; linarith

private theorem monotone_deriv_of_ramp {γ : ℝ → ℝ} (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_pos : ∀ t, 0 ≤ γ t ∧ 0 ≤ deriv γ t ∧ 0 ≤ iteratedDeriv 2 γ t) :
    Monotone (deriv γ) := by
  have hdd : ∀ t, 0 ≤ deriv (deriv γ) t := fun t ↦ by
    have h2 := (hγ_pos t).2.2
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd_diff : Differentiable ℝ (deriv γ) := by
    have h1 := hγ_sm.differentiable_iteratedDeriv 1 (by simp)
    rwa [iteratedDeriv_one] at h1
  exact monotone_of_deriv_nonneg hd_diff hdd

private theorem deriv_eq_zero_of_ramp {γ : ℝ → ℝ} (hγ_sm : ContDiff ℝ ∞ γ)
    (hγ_pos : ∀ t, 0 ≤ deriv γ t) {a : ℝ} (hγ_zero : ∀ t ≤ a, γ t = 0) {t : ℝ} (ht : t ≤ a) :
    deriv γ t = 0 := by
  have hneg : deriv γ t ≤ 0 := by
    have hhas := (hγ_sm.differentiable (by simp) t).hasDerivAt
    have hlim : Tendsto (fun s : ℝ ↦ (γ s - γ t) / (s - t)) (𝓝[<] t) (𝓝 (deriv γ t)) :=
      ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio t) (lt_irrefl t)).1
        hhas.hasDerivWithinAt).congr fun s ↦ slope_def_field γ t s
    have hev : ∀ᶠ s in 𝓝[<] t, (γ s - γ t) / (s - t) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      rw [hγ_zero s (hs.le.trans ht), hγ_zero t ht, sub_self, zero_div]
    exact (tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))).le
  exact le_antisymm hneg (hγ_pos t)

/-- The two ramps of the three weights `W + r∘Ψ - γ∘Ψ`, `W + r∘Ψ`, `W + r∘Ψ + γ∘Ψ`. -/
structure Ramps (U : Set (Fin n → ℂ)) (Ψ : (Fin n → ℂ) → ℝ) (S : ℕ → ℝ) (b : ℝ)
    (k : ℕ) (γ r : ℝ → ℝ) : Prop where
  γ_smooth : ContDiff ℝ ∞ γ
  γ_zero : ∀ t ≤ (k : ℝ) + 1, γ t = 0
  γ_pos : ∀ t, 0 ≤ γ t ∧ 0 ≤ deriv γ t ∧ 0 ≤ iteratedDeriv 2 γ t
  γ_ge : ∀ j : ℕ, ∀ t, ((k : ℝ) + 1) + (j : ℝ) + 1 ≤ t →
    Real.log ((S (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1)) ≤ γ t
  r_smooth : ContDiff ℝ ∞ r
  r_zero : ∀ t ≤ (k : ℝ), r t = 0
  r_pos : ∀ t, 0 ≤ r t ∧ 0 ≤ deriv r t ∧ 0 ≤ iteratedDeriv 2 r t
  le : ∀ t, γ t ≤ r t
  grad : ∀ z ∈ U,
    2 * b * ∑ j : Fin n, ‖wderivC (fun y ↦ (γ (Ψ y) : ℂ)) j z‖ ^ 2 ≤ deriv r (Ψ z)

private theorem sum_normSq_wderiv_comp (hU : IsOpen U) {Ψ : (Fin n → ℂ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {z : Fin n → ℂ} (hz : z ∈ U) :
    ∑ j : Fin n, ‖wderivC (fun y ↦ (γ (Ψ y) : ℂ)) j z‖ ^ 2 =
      (deriv γ (Ψ z)) ^ 2 * ∑ j : Fin n, ‖wderivC (fun y ↦ (Ψ y : ℂ)) j z‖ ^ 2 := by
  have hchain (j : Fin n) :
      wderivC (fun y ↦ (γ (Ψ y) : ℂ)) j z =
        ((deriv γ (Ψ z) : ℝ) : ℂ) * wderivC (fun y ↦ (Ψ y : ℂ)) j z :=
    wderivC_ofReal_comp_real ((hγ.differentiable (by simp)) (Ψ z))
      ((hΨ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hchain j, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The two ramps exist. -/
theorem exists_ramps (hU : IsOpen U) {Ψ : (Fin n → ℂ) → ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hK_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψ z ≤ (m : ℝ)}) (S : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (k : ℕ) : ∃ γ r : ℝ → ℝ, Ramps U Ψ S b k γ r := by
  choose G _ hG using fun m : ℕ ↦ exists_bound_wderiv_sq hU hΨ (hK_cpt m) fun _ hz ↦ hz.1
  obtain ⟨γ, hγ_sm, hγ_zero, hγ_pos, hγ_ge⟩ := exists_smooth_convex_ramp_ge ((k : ℝ) + 1)
    fun j ↦ Real.log ((S (k + j + 2) + 1) * (((k + j + 2 : ℕ) : ℝ) + 1))
  have hγ_mono : Monotone γ :=
    monotone_of_deriv_nonneg (hγ_sm.differentiable (by simp)) fun t ↦ (hγ_pos t).2.1
  have hdγ_mono := monotone_deriv_of_ramp hγ_sm hγ_pos
  let M (j : ℕ) : ℝ :=
    max (γ ((k + j + 2 : ℕ) : ℝ)) (2 * b * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * G (k + j + 2))
  obtain ⟨r, hr_sm, hr_zero, hr_pos, hr_ge⟩ := exists_smooth_convex_ramp_ge (k : ℝ) M
  refine ⟨γ, r, hγ_sm, hγ_zero, hγ_pos, fun j t ht ↦ (hγ_ge j t ht).1, hr_sm, hr_zero, hr_pos,
    fun t ↦ ?_, fun z hz ↦ ?_⟩
  · rcases le_or_gt t ((k : ℝ) + 1) with hle | hgt
    · rw [hγ_zero _ hle]; exact (hr_pos t).1
    obtain ⟨j, hj_lo, hj_hi⟩ := exists_nat_between hgt
    exact (hγ_mono hj_hi).trans ((le_max_left _ _).trans (hr_ge j t hj_lo).1)
  rw [sum_normSq_wderiv_comp hU hΨ hγ_sm hz]
  rcases le_or_gt (Ψ z) ((k : ℝ) + 1) with hle | hgt
  · rw [deriv_eq_zero_of_ramp hγ_sm (fun t ↦ (hγ_pos t).2.1) hγ_zero hle]
    simp [(hr_pos (Ψ z)).2.1]
  obtain ⟨j, hj_lo, hj_hi⟩ := exists_nat_between hgt
  have hdg_le : (deriv γ (Ψ z)) ^ 2 ≤ (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (hγ_pos (Ψ z)).2.1 (hdγ_mono hj_hi) 2
  have h1 : 2 * b * ((deriv γ (Ψ z)) ^ 2 *
        ∑ i : Fin n, ‖wderivC (fun y ↦ (Ψ y : ℂ)) i z‖ ^ 2) ≤
      2 * b * (deriv γ ((k + j + 2 : ℕ) : ℝ)) ^ 2 * G (k + j + 2) := by
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdg_le (by positivity)) (hG _ z ⟨hz, hj_hi⟩)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  exact h1.trans ((le_max_right _ _).trans (hr_ge j (Ψ z) hj_lo).2)

/-! ### The data and the weights -/

/-- The curvature term of the weight `W` on the form `g`. -/
private noncomputable def curv (W : (Fin n → ℂ) → ℝ) (q : ℕ)
    (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
    (leviForm W z (signedFormSlice g K z) (signedFormSlice g K z)).re

/-- The hypotheses of `exists_weak_dbar_three_weight`. -/
private structure Data (U : Set (Fin n → ℂ)) (Ψ W H : (Fin n → ℂ) → ℝ)
    (vt : Finset (Fin n) → (Fin n → ℂ) → ℂ) (q : ℕ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ Ψ U
  le_leviForm : ∀ z ∈ U, ∀ w : Fin n → ℂ, ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψ z w w).re
  compact : ∀ m : ℕ, IsCompact {z ∈ U | Ψ z ≤ (m : ℝ)}
  contDiffOn_weight : ContDiffOn ℝ 2 W U
  weight_nonneg : ∀ z ∈ U, 0 ≤ W z
  curv_nonneg : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ U, 0 ≤ curv W q g z
  memLp : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
    MemLp (vt I) 2 ((piMeasure n).restrict U)
  closed : HasWeakDelBarFormOn (piMeasure n) U (q + 1) vt 0
  H_nonneg : ∀ z ∈ U, 0 ≤ H z
  H_integrable : IntegrableOn H U (piMeasure n)
  sq_le : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ U,
    ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), conj (vt I z) * g I z‖ ^ 2 ≤
      H z * curv W q g z

variable {Ψ W H ψ φ₁ φ₂ : (Fin n → ℂ) → ℝ} {vt : Finset (Fin n) → (Fin n → ℂ) → ℂ}

/-- The multi-indices of length `q`. -/
private abbrev Idx (n q : ℕ) :=
  {I : Finset (Fin n) // I ∈ powersetCard q (Finset.univ : Finset (Fin n))}

private theorem insert_mem_powersetCard {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) {j : Fin n}
    (hj : j ∈ Finset.univ \ K) :
    insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)) :=
  Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2, (Finset.mem_powersetCard.1 hK).2]⟩

/-! ### The weighted adjoint of a compactly supported form -/

/-- The weighted adjoint is additive on test forms. -/
theorem weightedDelBarAdj_add (φ : (Fin n → ℂ) → ℝ)
    (ψ₁ ψ₂ : c2CompactFormsOn U (q + 1)) {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) (z : Fin n → ℂ) :
    weightedDelBarAdj φ (ψ₁ + ψ₂).val K z =
      weightedDelBarAdj φ ψ₁.val K z + weightedDelBarAdj φ ψ₂.val K z := by
  rw [weightedDelBarAdj_def, weightedDelBarAdj_def, weightedDelBarAdj_def, ← neg_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hI := insert_mem_powersetCard hK hj
  rw [← mul_add]
  congr 1
  exact twistedWirtingerDeriv_add (φ := φ)
    ((ψ₁.property _ hI).1.differentiable (by norm_num) z)
    ((ψ₂.property _ hI).1.differentiable (by norm_num) z) j

/-- The weighted adjoint commutes with the product by a constant. -/
theorem weightedDelBarAdj_smul (φ : (Fin n → ℂ) → ℝ) (s : ℂ)
    (ψ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K : Finset (Fin n)) (z : Fin n → ℂ) :
    weightedDelBarAdj φ (s • ψ) K z = s * weightedDelBarAdj φ ψ K z := by
  rw [weightedDelBarAdj_def, weightedDelBarAdj_def, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : twistedWirtingerDeriv φ j ((s • ψ) (insert j K)) z =
      s * twistedWirtingerDeriv φ j (ψ (insert j K)) z :=
    twistedWirtingerDeriv_const_mul φ j s (ψ (insert j K)) z
  rw [h]; ring

/-- `ψ ↦ e^{-ψfun} ϑ_φ ψ`, on the `q`-indices. -/
private noncomputable def theta (ψfun φ : (Fin n → ℂ) → ℝ) :
    c2CompactFormsOn U (q + 1) →ₗ[ℂ] (Idx n q → (Fin n → ℂ) → ℂ) where
  toFun ψ K z := (Real.exp (-ψfun z) : ℂ) * weightedDelBarAdj φ ψ.val K.val z
  map_add' ψ₁ ψ₂ := by
    funext K z
    simp only [Pi.add_apply]
    rw [weightedDelBarAdj_add φ ψ₁ ψ₂ K.property, mul_add]
  map_smul' s ψ := by
    funext K z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul]
    rw [weightedDelBarAdj_smul]; ring

/-- The support of the weighted adjoint of a form. -/
theorem tsupport_theta_subset (ψ : Finset (Fin n) → (Fin n → ℂ) → ℂ) (K : Finset (Fin n))
    (hS : IsClosed (⋃ j ∈ Finset.univ \ K, tsupport (ψ (insert j K))))
    (c : (Fin n → ℂ) → ℂ) (φ : (Fin n → ℂ) → ℝ) :
    tsupport (fun z ↦ c z * weightedDelBarAdj φ ψ K z) ⊆
      ⋃ j ∈ Finset.univ \ K, tsupport (ψ (insert j K)) := by
  refine closure_minimal (fun z hz ↦ ?_) hS
  by_contra hnot
  have hadj0 : weightedDelBarAdj φ ψ K z = 0 := by
    rw [weightedDelBarAdj_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjnot : z ∉ tsupport (ψ (insert j K)) := fun hm ↦ hnot (mem_iUnion₂.2 ⟨j, hj, hm⟩)
    have h0 : ψ (insert j K) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hjnot
    rw [twistedWirtingerDeriv_def, h0.wirtingerDeriv_eq, h0.self_of_nhds,
      wirtingerDeriv_apply]; simp
  exact hz (by simp [hadj0])

private theorem theta_properties (hU : IsOpen U) {ψfun φ : (Fin n → ℂ) → ℝ}
    (hψ : ContinuousOn ψfun U) (hφ : ContDiffOn ℝ 2 φ U) (ψ : c2CompactFormsOn U (q + 1))
    (K : Idx n q) :
    Continuous (theta ψfun φ ψ K) ∧ HasCompactSupport (theta ψfun φ ψ K) ∧
      tsupport (theta ψfun φ ψ K) ⊆ U := by
  obtain ⟨K, hK⟩ := K
  let S : Set (Fin n → ℂ) := ⋃ j ∈ Finset.univ \ K, tsupport (ψ.val (insert j K))
  have hS_cpt : IsCompact S := (Finset.univ \ K).isCompact_biUnion fun j hj ↦
    (ψ.property _ (insert_mem_powersetCard hK hj)).2.1
  have hS_sub : S ⊆ U := iUnion₂_subset fun j hj ↦
    (ψ.property _ (insert_mem_powersetCard hK hj)).2.2
  have hts : tsupport (theta ψfun φ ψ ⟨K, hK⟩) ⊆ S :=
    tsupport_theta_subset ψ.val K hS_cpt.isClosed _ φ
  have hcontOn : ContinuousOn (theta ψfun φ ψ ⟨K, hK⟩) U := by
    refine (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.neg)).mul ?_
    rw [funext (weightedDelBarAdj_def φ ψ.val K)]
    refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
    exact continuousOn_const.mul
      ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hφ
        ((ψ.property _ (insert_mem_powersetCard hK hj)).1.contDiffOn.of_le (by norm_num))
        (by norm_num) j).continuousOn)
  refine ⟨continuous_iff_continuousAt.2 fun z ↦ ?_,
    hS_cpt.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hS_sub⟩
  by_cases hz : z ∈ S
  · exact hcontOn.continuousAt (hU.mem_nhds (hS_sub hz))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hz (hts hm))] with y hy
    exact hy.symm

/-! ### Two facts of functional analysis -/

/-- Riesz representation of a functional `L` with `|L ψ| ≤ C ‖T ψ‖`. -/
theorem exists_riesz {E G : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (T : E →ₗ[ℂ] G) (L : E →ₗ[ℂ] ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hL : ∀ ψ, ‖L ψ‖ ≤ C * ‖T ψ‖) :
    ∃ x : G, ‖x‖ ≤ C ∧ ∀ ψ, ⟪x, T ψ⟫_ℂ = L ψ := by
  let V := (LinearMap.range T).topologicalClosure
  let e : E →ₗ[ℂ] V := T.codRestrict V fun ψ ↦
    (LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T ψ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun W hW ↦ by
    rw [nhds_induced] at hW
    obtain ⟨W', hW'_nhds, hW'W⟩ := hW
    obtain ⟨_, hw', ψ, rfl⟩ := mem_closure_iff_nhds.1 y.property W' hW'_nhds
    exact ⟨e ψ, hW'W hw', ⟨ψ, rfl⟩⟩
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let ℓ : StrongDual ℂ V := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ C := LinearMap.opNorm_extendOfNorm_le he_dense hC hL
  let x : V := (InnerProductSpace.toDual ℂ V).symm ℓ
  refine ⟨x, (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ V).symm ℓ).trans_le
    hℓ_norm, fun ψ ↦ ?_⟩
  have h1 : ⟪x, e ψ⟫_ℂ = L ψ :=
    InnerProductSpace.toDual_symm_apply.trans
      (LinearMap.extendOfNorm_eq he_dense ⟨C, hL⟩ ψ)
  exact h1

/-- Riesz representation for a finite family of `L²` functions. -/
theorem exists_riesz_pi {E ι X : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    [MeasurableSpace X] (ν : Measure X) (θ : E →ₗ[ℂ] (ι → X → ℂ)) (hθ : ∀ ψ i, MemLp (θ ψ i) 2 ν)
    (L : E →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ ψ, ‖L ψ‖ ≤ C * √(∑ i, ‖(hθ ψ i).toLp (θ ψ i)‖ ^ 2)) :
    ∃ u : ι → Lp ℂ 2 ν, ∑ i, ‖u i‖ ^ 2 ≤ C ^ 2 ∧
      ∀ ψ, ∑ i, ⟪u i, (hθ ψ i).toLp (θ ψ i)⟫_ℂ = L ψ := by
  let T : E →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ Lp ℂ 2 ν) :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun i ↦ (hθ ψ i).toLp (θ ψ i)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext1 i
        change (hθ (ψ₁ + ψ₂) i).toLp _ = (hθ ψ₁ i).toLp _ + (hθ ψ₂ i).toLp _
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [map_add]; rfl)
      map_smul' := fun s ψ ↦ by
        ext1 i
        change (hθ (s • ψ) i).toLp _ = s • (hθ ψ i).toLp _
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [map_smul]; rfl) }
  have hT (ψ : E) : ‖T ψ‖ = √(∑ i, ‖(hθ ψ i).toLp (θ ψ i)‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (T ψ)), PiLp.norm_sq_eq_of_L2]; rfl
  obtain ⟨x, hx, hxT⟩ := exists_riesz T L hC fun ψ ↦ (hT ψ).symm ▸ hL ψ
  refine ⟨fun i ↦ x i, ?_, fun ψ ↦ ?_⟩
  · rw [← PiLp.norm_sq_eq_of_L2]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  · rw [← hxT ψ, PiLp.inner_apply]; rfl

/-! ### The estimate of the pairing -/

/-- The product of two functions of a weighted `L²` space is integrable for the weight. -/
theorem integrableOn_conj_mul (hU : IsOpen U) (hφ : ContinuousOn φ₂ U)
    {f g : (Fin n → ℂ) → ℂ}
    (hf : MemLp f 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₂)))
    (hg : MemLp g 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₂))) :
    IntegrableOn (fun z ↦ conj (f z) * g z * Real.exp (-φ₂ z)) U (piMeasure n) := by
  have hm : Measurable (U.indicator φ₂) := measurable_indicator_of_continuousOn_open hU hφ
  have hi := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)
  have hi_eq : Integrable (fun z ↦ conj (f z) * g z)
      (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₂)) :=
    hi.congr (hf.coeFn_toLp.and hg.coeFn_toLp |>.mono
      fun z ⟨h1, h2⟩ ↦ by
        dsimp only; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm])
  have h' : Integrable (fun z ↦ conj (f z) * g z * Real.exp (-U.indicator φ₂ z))
      ((piMeasure n).restrict U) :=
    ((integrable_expWeightMeasure_iff hm).1 hi_eq).congr (.of_forall fun z ↦ by
      change (Real.exp (-U.indicator φ₂ z) : ℝ) • (conj (f z) * g z) = _
      rw [Complex.real_smul]; ring)
  exact h'.congr ((ae_restrict_iff' hU.measurableSet).2
    (.of_forall fun z hz ↦ by simp [Set.indicator_of_mem hz]))

private theorem integrableOn_H_mul_exp (D : Data U Ψ W H vt q) {φ : (Fin n → ℂ) → ℝ}
    (hφc : ContinuousOn φ U) (hφ0 : ∀ z ∈ U, 0 ≤ φ z) :
    IntegrableOn (fun z ↦ H z * Real.exp (-φ z)) U (piMeasure n) := by
  refine Integrable.mono' D.H_integrable (D.H_integrable.aestronglyMeasurable.mul
    ((Real.continuous_exp.comp_continuousOn hφc.neg).aestronglyMeasurable
      D.isOpen.measurableSet)) ?_
  refine (ae_restrict_iff' D.isOpen.measurableSet).2 (.of_forall fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (D.H_nonneg z hz) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (D.H_nonneg z hz) (Real.exp_le_one_iff.2 (by linarith [hφ0 z hz]))

/-- Cauchy–Schwarz with the data measured by `H`, for weights with `φ₁ + φ₃ = 2 φ₂`. -/
private theorem norm_pairing_le (D : Data U Ψ W H vt q) {φ₃ : (Fin n → ℂ) → ℝ}
    (hφ₁ : ContinuousOn φ₁ U) (hle : ∀ z ∈ U, W z ≤ φ₁ z)
    (h123 : ∀ z, φ₁ z + φ₃ z = 2 * φ₂ z) (g : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (hint : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      IntegrableOn (fun z ↦ conj (vt I z) * g I z * Real.exp (-φ₂ z)) U (piMeasure n))
    (hQ : IntegrableOn (fun z ↦ curv W q g z * Real.exp (-φ₃ z)) U (piMeasure n)) :
    ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * g I z * Real.exp (-φ₂ z) ∂(piMeasure n)‖ ≤
      √(∫ z in U, H z * Real.exp (-W z) ∂(piMeasure n)) *
        √(∫ z in U, curv W q g z * Real.exp (-φ₃ z) ∂(piMeasure n)) := by
  classical
  have hUm := D.isOpen.measurableSet
  rw [← integral_finsetSum _ hint]
  let f1 (z : Fin n → ℂ) : ℝ := if z ∈ U then H z * Real.exp (-φ₁ z) else 0
  let f2 (z : Fin n → ℂ) : ℝ := if z ∈ U then curv W q g z * Real.exp (-φ₃ z) else 0
  have hf1_nn (z : Fin n → ℂ) : 0 ≤ f1 z := by
    dsimp only [f1]; split_ifs with hz
    · exact mul_nonneg (D.H_nonneg z hz) (Real.exp_nonneg _)
    · exact le_rfl
  have hf2_nn (z : Fin n → ℂ) : 0 ≤ f2 z := by
    dsimp only [f2]; split_ifs with hz
    · exact mul_nonneg (D.curv_nonneg g z hz) (Real.exp_nonneg _)
    · exact le_rfl
  have hf1_int : IntegrableOn f1 U (piMeasure n) :=
    (integrableOn_H_mul_exp D hφ₁ fun z hz ↦ (D.weight_nonneg z hz).trans (hle z hz)).congr_fun
      (fun z hz ↦ by simp [f1, hz]) hUm
  have hf2_int : IntegrableOn f2 U (piMeasure n) :=
    hQ.congr_fun (fun z hz ↦ by simp [f2, hz]) hUm
  have hcs := integral_sqrt_mul_sqrt_le (μ := (piMeasure n).restrict U) hf1_nn hf2_nn hf1_int
    hf2_int
  have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          conj (vt I z) * g I z * Real.exp (-φ₂ z)‖ ≤ √(f1 z) * √(f2 z) := by
    rw [← Finset.sum_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← Real.sqrt_mul (hf1_nn z)]
    refine Real.le_sqrt_of_sq_le ?_
    have hexp : (Real.exp (-φ₂ z)) ^ 2 = Real.exp (-φ₁ z) * Real.exp (-φ₃ z) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith [h123 z]
    rw [mul_pow, hexp]
    simp only [f1, f2, hz, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_right (D.sq_le g z hz) (by positivity)).trans_eq (by ring)
  have hf1_le : ∫ z in U, f1 z ∂(piMeasure n) ≤ ∫ z in U, H z * Real.exp (-W z) ∂(piMeasure n) := by
    refine setIntegral_mono_on hf1_int (integrableOn_H_mul_exp D
      D.contDiffOn_weight.continuousOn D.weight_nonneg) hUm fun z hz ↦ ?_
    simp only [f1, hz, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hle z hz))) (D.H_nonneg z hz)
  have hf2_eq : ∫ z in U, f2 z ∂(piMeasure n) =
      ∫ z in U, curv W q g z * Real.exp (-φ₃ z) ∂(piMeasure n) :=
    setIntegral_congr_fun hUm fun z hz ↦ by simp [f2, hz]
  rw [← hf2_eq]
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (integrable_finsetSum _ hint).norm hcs.1 hUm hpt).trans
      (hcs.2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf1_le) (Real.sqrt_nonneg _))))

/-! ### From the identity of pairings to the weak equation -/

/-- The test form `e^{φ} η̄ dz̄_{I₀}`. -/
private theorem testForm_mem (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ₂ U) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U)
    (I₀ : Finset (Fin n)) :
    (fun I y ↦ if I = I₀ then (Real.exp (φ₂ y) : ℂ) * conj (η y) else 0) ∈
      c2CompactFormsOn U (q + 1) := fun I _ ↦ by
  by_cases hI : I = I₀
  · simp only [hI, ↓reduceIte]
    have he_c2 : ContDiffOn ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hφ)
    have hη_conj_c2 : ContDiff ℝ 2 (fun y ↦ conj (η y)) :=
      conjCLE.contDiff.comp (hη.of_le (by simp))
    have hc2 : ContDiff ℝ 2 (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ U
      · exact (he_c2.contDiffAt (hU.mem_nhds hy)).mul hη_conj_c2.contDiffAt
      · have h0 : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hy (hηs hm)
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (h0.mono fun w hw ↦ by simp [hw])
    have hts : tsupport (fun y ↦ (Real.exp (φ₂ y) : ℂ) * conj (η y)) ⊆ tsupport η :=
      closure_minimal (fun y hy ↦ by
        by_contra hnot
        exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])) (isClosed_tsupport η)
    exact ⟨hc2, hηc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hηs⟩
  · simp only [hI, ↓reduceIte]
    exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private theorem conj_pairing_testForm (hU : IsOpen U) {η : (Fin n → ℂ) → ℂ} (hηs : tsupport η ⊆ U)
    {I₀ : Finset (Fin n)} (hI₀ : I₀ ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
    conj (∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      ∫ z in U, conj (vt I z) *
        (if I = I₀ then (Real.exp (φ₂ z) : ℂ) * conj (η z) else 0) * Real.exp (-φ₂ z)
          ∂(piMeasure n)) =
      ∫ z, vt I₀ z * η z ∂(piMeasure n) := by
  rw [Finset.sum_eq_single I₀ (fun I _ hne ↦ by simp [hne]) (fun h ↦ absurd hI₀ h),
    ← integral_conj,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := fun z ↦ vt I₀ z * η z)
      fun z hz ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
  refine setIntegral_congr_fun hU.measurableSet fun z _ ↦ ?_
  simp only [↓reduceIte, map_mul, conj_conj, conj_ofReal]
  have hexp : (Real.exp (φ₂ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  linear_combination vt I₀ z * η z * hexp

private theorem integrableOn_mul_conjWirtingerDeriv {u η : (Fin n → ℂ) → ℂ}
    (hu : LocallyIntegrableOn u U (piMeasure n)) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ U) (j : Fin n) :
    IntegrableOn (fun z ↦ u z * conjWirtingerDeriv η z (Pi.single j 1)) U (piMeasure n) := by
  have hd_c : Continuous fun z ↦ conjWirtingerDeriv η z (Pi.single j 1) := by
    have d := (hη.of_le (by simp)).continuous_fderiv one_ne_zero
    simp only [conjWirtingerDeriv_apply]
    exact (((d.clm_apply continuous_const).add
      ((d.clm_apply continuous_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hd_ts : tsupport (fun z ↦ conjWirtingerDeriv η z (Pi.single j 1)) ⊆ tsupport η :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot
      have h0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      exact hz (by simp [h0.conjWirtingerDeriv_eq])) (isClosed_tsupport η)
  exact (locallyIntegrableOn_integrable_mul_right hu hd_c
    (hηc.of_isClosed_subset (isClosed_tsupport _) hd_ts) (hd_ts.trans hηs)).integrableOn

private theorem conj_integral_testForm (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ₂ U)
    {u : (Fin n → ℂ) → ℂ} (hu : LocallyIntegrableOn u U (piMeasure n)) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U)
    {I₀ K : Finset (Fin n)} (hI₀ : I₀ ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)))
    (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
    conj (∫ z in U, conj (u z) * weightedDelBarAdj φ₂
        (fun I y ↦ if I = I₀ then (Real.exp (φ₂ y) : ℂ) * conj (η y) else 0) K z *
          Real.exp (-φ₂ z) ∂(piMeasure n)) =
      -∑ j ∈ I₀, if I₀.erase j = K then (-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
        ∫ z, u z * conjWirtingerDeriv η z (Pi.single j 1) ∂(piMeasure n) else 0 := by
  rw [← integral_conj]
  have hpt (z : Fin n → ℂ) (hz : z ∈ U) :
      conj (conj (u z) * weightedDelBarAdj φ₂
        (fun I y ↦ if I = I₀ then (Real.exp (φ₂ y) : ℂ) * conj (η y) else 0) K z *
          Real.exp (-φ₂ z)) =
        -∑ j ∈ I₀, if I₀.erase j = K then (-1 : ℂ) ^ #{i ∈ I₀ | i < j} *
          (u z * conjWirtingerDeriv η z (Pi.single j 1)) else 0 := by
    have hw := weightedDelBarAdj_single_exp_mul_conj_of_mem hU hφ hη hI₀ hK hz
    dsimp only at hw
    simp only [map_mul, conj_conj, conj_ofReal]
    rw [mul_assoc, hw, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [setIntegral_congr_fun hU.measurableSet hpt, integral_neg]
  congr 1
  have hint (j : Fin n) : IntegrableOn (fun z ↦ if I₀.erase j = K then
      (-1 : ℂ) ^ #{i ∈ I₀ | i < j} * (u z * conjWirtingerDeriv η z (Pi.single j 1)) else 0)
      U (piMeasure n) := by
    split_ifs
    · exact (integrableOn_mul_conjWirtingerDeriv hu hη hηc hηs j).const_mul _
    · exact integrableOn_zero
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [integral_const_mul]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have h0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
      simp [h0.conjWirtingerDeriv_eq]
  · exact integral_zero _ _

/-- The equation `∂̄u = v` follows from its pairings with the weighted adjoints of test forms. -/
theorem hasWeakDelBarFormOn_of_pairing (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ₂ U)
    {u : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hu : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      LocallyIntegrableOn (u K) U (piMeasure n))
    (hvt : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      LocallyIntegrableOn (vt I) U (piMeasure n))
    (hpair : ∀ ψ : c2CompactFormsOn U (q + 1),
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (u K z) * weightedDelBarAdj φ₂ ψ.val K z * Real.exp (-φ₂ z) ∂(piMeasure n) =
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂(piMeasure n)) :
    HasWeakDelBarFormOn (piMeasure n) U q u vt := by
  refine ⟨hu, hvt, fun η hη hηc hηs I₀ hI₀ ↦ ?_⟩
  have hid := congrArg conj (hpair ⟨_, testForm_mem (q := q) hU hφ hη hηc hηs I₀⟩)
  rw [conj_pairing_testForm hU hηs hI₀, map_sum, Finset.sum_congr rfl fun K hK ↦
    conj_integral_testForm hU hφ (hu K hK) hη hηc hηs hI₀ hK, Finset.sum_neg_distrib,
    Finset.sum_comm] at hid
  rw [← hid]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hKm : I₀.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI₀).2]; rfl⟩
  rw [Finset.sum_eq_single (I₀.erase j) (fun K _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd hKm h)]
  simp

/-! ### The solution for a fixed level -/

variable {γ r : ℝ → ℝ} {S : ℕ → ℝ} {δ : ℝ} {k : ℕ}

private theorem memLp_data (D : Data U Ψ W H vt q) (hφ : ContDiffOn ℝ 2 φ₂ U)
    (hφ0 : ∀ z ∈ U, 0 ≤ φ₂ z) (I : Finset (Fin n))
    (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
    MemLp (vt I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ₂)) := by
  have hUm := D.isOpen.measurableSet
  have hm : Measurable (U.indicator φ₂) :=
    measurable_indicator_of_continuousOn_open D.isOpen hφ.continuousOn
  rw [memLp_two_expWeightMeasure_iff hm, ← integrableOn_exp_neg_iff_indicator_open D.isOpen]
  refine ⟨(D.memLp I hI).aestronglyMeasurable, ?_⟩
  refine ((memLp_two_iff_integrable_sq_norm (D.memLp I hI).aestronglyMeasurable).1
    (D.memLp I hI)).mono' (((D.memLp I hI).aestronglyMeasurable.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg).aestronglyMeasurable hUm)) ?_
  refine (ae_restrict_iff' hUm).2 (.of_forall fun z hz ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hφ0 z hz]))

private theorem sq_norm_add_le (hδ : 0 < δ) (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 + (1 + δ⁻¹) * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 : 0 ≤ δ⁻¹ * (δ * ‖x‖ - ‖y‖) ^ 2 := by positivity
  have h3 : δ⁻¹ * (δ * ‖x‖ - ‖y‖) ^ 2 = δ * ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ + δ⁻¹ * ‖y‖ ^ 2 := by
    field_simp
    ring
  nlinarith

/-- The weights `W + r ∘ Ψ` and `W + r ∘ Ψ - γ ∘ Ψ`. -/
private theorem weight_properties (D : Data U Ψ W H vt q)
    (R : Ramps U Ψ S (1 + δ⁻¹) k γ r) :
    ContDiffOn ℝ 2 (fun z ↦ W z + r (Ψ z)) U ∧
      ContDiffOn ℝ 2 (fun z ↦ W z + r (Ψ z) - γ (Ψ z)) U ∧
      (∀ z ∈ U, W z ≤ W z + r (Ψ z) - γ (Ψ z)) ∧ ∀ z ∈ U, 0 ≤ W z + r (Ψ z) := by
  have h2 : ContDiffOn ℝ 2 (fun z ↦ W z + r (Ψ z)) U :=
    D.contDiffOn_weight.add ((R.r_smooth.comp_contDiffOn D.smooth).of_le (by simp))
  exact ⟨h2, h2.sub ((R.γ_smooth.comp_contDiffOn D.smooth).of_le (by simp)),
    fun z _ ↦ by linarith [R.le (Ψ z)],
    fun z hz ↦ add_nonneg (D.weight_nonneg z hz) (R.r_pos (Ψ z)).1⟩

private theorem memLp_theta (D : Data U Ψ W H vt q) (R : Ramps U Ψ S (1 + δ⁻¹) k γ r)
    (ψ : c2CompactFormsOn U (q + 1)) (K : Idx n q) :
    MemLp (theta (fun z ↦ γ (Ψ z)) (fun z ↦ W z + r (Ψ z)) ψ K) 2
      (expWeightMeasure ((piMeasure n).restrict U)
        (U.indicator fun z ↦ W z + r (Ψ z) - γ (Ψ z))) := by
  obtain ⟨h2, h1, -, -⟩ := weight_properties D R
  obtain ⟨hc, hcs, hts⟩ := theta_properties D.isOpen
    (R.γ_smooth.comp_contDiffOn D.smooth).continuousOn h2 ψ K
  exact memLp_two_open_of_continuous_compact D.isOpen h1.continuousOn hc hcs hts

/-- The bound of the pairing of the data with a test form. -/
private theorem norm_pairing_data_le (D : Data U Ψ W H vt q) (hδ : 0 < δ)
    (R : Ramps U Ψ S (1 + δ⁻¹) k γ r) {η : ℕ → (Fin n → ℂ) → ℝ}
    (hη_sm : ∀ m, ContDiff ℝ ∞ (η m)) (hη_01 : ∀ m z, 0 ≤ η m z ∧ η m z ≤ 1)
    (hη_one : ∀ m : ℕ, ∀ z ∈ {z ∈ U | Ψ z ≤ (m : ℝ)}, η m =ᶠ[𝓝 z] 1)
    (hη_cpt : ∀ m, HasCompactSupport (η m))
    (hη_ts : ∀ m, tsupport (η m) ⊆ {z ∈ U | Ψ z < ((m + 1 : ℕ) : ℝ)}) (hS0 : ∀ m, 0 ≤ S m)
    (hS : ∀ m z, ∑ j : Fin n, (‖dbarC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2 +
      ‖wderivC (fun w ↦ (η m w : ℂ)) j z‖ ^ 2) ≤ S m) (ψ : c2CompactFormsOn U (q + 1)) :
    ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-(W z + r (Ψ z))) ∂(piMeasure n)‖ ≤
      √((1 + δ) * ∫ z in U, H z * Real.exp (-W z) ∂(piMeasure n)) *
        √(∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖(Real.exp (-γ (Ψ z)) : ℂ) *
              weightedDelBarAdj (fun w ↦ W w + r (Ψ w)) ψ.val K z‖ ^ 2 *
            Real.exp (-(W z + r (Ψ z) - γ (Ψ z))) ∂(piMeasure n)) := by
  obtain ⟨h2, h1, hle, h20⟩ := weight_properties D R
  have hmem₂ := memLp_data D h2 h20
  obtain ⟨g, hg_mem, hpair, hg_cl, hg_adj⟩ :=
    exists_projected_closed_form D.isOpen h2 hmem₂ D.closed ψ
  obtain ⟨hQ_int, hQ_bound⟩ := compound_three_weight_curvature_est_of_nonneg D.isOpen D.smooth
    D.le_leviForm D.compact D.contDiffOn_weight hη_sm hη_01 hη_one hη_cpt hη_ts hS0 hS k
    R.γ_smooth R.γ_pos (fun j t ht ↦ R.γ_ge j t ht) R.r_smooth R.r_pos
    (by linarith : (0 : ℝ) ≤ 1 + δ) (by positivity : (0 : ℝ) ≤ 1 + δ⁻¹) (sq_norm_add_le hδ)
    R.grad (D.curv_nonneg g) hg_mem hg_cl hg_adj fun K hK ↦
      have h := theta_properties D.isOpen (R.γ_smooth.comp_contDiffOn D.smooth).continuousOn h2 ψ
        ⟨K, hK⟩
      ⟨h.1, h.2.1, h.2.2, memLp_theta D R ψ ⟨K, hK⟩⟩
  rw [hpair]
  refine (norm_pairing_le D (φ₃ := fun z ↦ W z + r (Ψ z) + γ (Ψ z)) h1.continuousOn hle
    (fun z ↦ by ring) g (fun I hI ↦ integrableOn_conj_mul D.isOpen h2.continuousOn (hmem₂ I hI)
      (hg_mem I hI)) hQ_int).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ_bound) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + δ),
    Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + δ)]
  ring

/-- The pairing with the data as a linear map on test forms. -/
private theorem exists_pairing_map (D : Data U Ψ W H vt q) (hφ : ContDiffOn ℝ 2 φ₂ U)
    (hφ0 : ∀ z ∈ U, 0 ≤ φ₂ z) :
    ∃ L : c2CompactFormsOn U (q + 1) →ₗ[ℂ] ℂ, ∀ ψ, L ψ =
      ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
        ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂(piMeasure n) := by
  have hUm := D.isOpen.measurableSet
  have hψ (ψ : c2CompactFormsOn U (q + 1)) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :=
    memLp_two_open_of_continuous_compact D.isOpen hφ.continuousOn (ψ.property I hI).1.continuous
      (ψ.property I hI).2.1 (ψ.property I hI).2.2
  refine ⟨{ toFun := fun ψ ↦ ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
              ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-φ₂ z) ∂(piMeasure n)
            map_add' := fun ψ₁ ψ₂ ↦ ?_, map_smul' := fun s ψ ↦ ?_ }, fun ψ ↦ rfl⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hi (ψ : c2CompactFormsOn U (q + 1)) :=
      integrableOn_conj_mul D.isOpen hφ.continuousOn (memLp_data D hφ hφ0 I hI) (hψ ψ I hI)
    rw [← integral_add (hi ψ₁) (hi ψ₂)]
    exact setIntegral_congr_fun hUm fun z _ ↦ by
      change conj (vt I z) * (ψ₁.val I z + ψ₂.val I z) * _ = _; ring
  · rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hUm fun z _ ↦ by
      change conj (vt I z) * (s * ψ.val I z) * _ = _; ring

/-- The Riesz representative of the pairing with the data. -/
private theorem exists_representative (D : Data U Ψ W H vt q)
    (R : Ramps U Ψ S (1 + δ⁻¹) k γ r) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : c2CompactFormsOn U (q + 1),
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-(W z + r (Ψ z))) ∂(piMeasure n)‖ ≤
        C * √(∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖(Real.exp (-γ (Ψ z)) : ℂ) *
              weightedDelBarAdj (fun w ↦ W w + r (Ψ w)) ψ.val K z‖ ^ 2 *
            Real.exp (-(W z + r (Ψ z) - γ (Ψ z))) ∂(piMeasure n))) :
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U)
          (U.indicator fun z ↦ W z + r (Ψ z) - γ (Ψ z)))) ∧
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-(W z + r (Ψ z) - γ (Ψ z))) ∂(piMeasure n) ≤ C ^ 2 ∧
      ∀ ψ : c2CompactFormsOn U (q + 1),
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (u K z) * weightedDelBarAdj (fun w ↦ W w + r (Ψ w)) ψ.val K z *
            Real.exp (-(W z + r (Ψ z))) ∂(piMeasure n) =
        ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (vt I z) * ψ.val I z * Real.exp (-(W z + r (Ψ z))) ∂(piMeasure n) := by
  obtain ⟨h2, h1, -, h20⟩ := weight_properties D R
  have hUm := D.isOpen.measurableSet
  have hm : Measurable (U.indicator fun z ↦ W z + r (Ψ z) - γ (Ψ z)) :=
    measurable_indicator_of_continuousOn_open D.isOpen h1.continuousOn
  obtain ⟨L, hL⟩ := exists_pairing_map D h2 h20
  let θ := theta (U := U) (q := q) (fun z ↦ γ (Ψ z)) (fun z ↦ W z + r (Ψ z))
  have hθ := memLp_theta D R
  have hnorm (ψ : c2CompactFormsOn U (q + 1)) :
      ∑ K, ‖(hθ ψ K).toLp (θ ψ K)‖ ^ 2 =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖(Real.exp (-γ (Ψ z)) : ℂ) *
              weightedDelBarAdj (fun w ↦ W w + r (Ψ w)) ψ.val K z‖ ^ 2 *
            Real.exp (-(W z + r (Ψ z) - γ (Ψ z))) ∂(piMeasure n) := by
    rw [← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [norm_toLp_expWeightMeasure_sq hm (hθ ψ K)]
    exact setIntegral_congr_fun hUm fun z hz ↦ by simp [Set.indicator_of_mem hz, theta]
  obtain ⟨x, hx, hxθ⟩ := exists_riesz_pi _ θ hθ L hC fun ψ ↦ by
    rw [hL, hnorm]; exact hbound ψ
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun K ↦
    if h : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (x ⟨K, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hux (K : Idx n q) : u K.val = x K := dite_eq_left K.property
  have humem (K : Idx n q) : MemLp (u K.val) 2 (expWeightMeasure ((piMeasure n).restrict U)
      (U.indicator fun z ↦ W z + r (Ψ z) - γ (Ψ z))) := hux K ▸ Lp.memLp (x K)
  have hxu (K : Idx n q) : x K = (humem K).toLp (u K.val) := by
    refine Lp.ext ?_
    filter_upwards [(humem K).coeFn_toLp] with z hz
    rw [hz, hux]
  refine ⟨u, fun K hK ↦ humem ⟨K, hK⟩, ?_, fun ψ ↦ ?_⟩
  · rw [← Finset.sum_attach (powersetCard q Finset.univ)]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun K _ ↦ ?_) hx
    rw [hxu K, norm_toLp_expWeightMeasure_sq hm (humem K)]
    exact setIntegral_congr_fun hUm fun z hz ↦ by simp [Set.indicator_of_mem hz]
  · rw [← hL, ← hxθ ψ, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hxu K, inner_toLp_expWeightMeasure hm]
    refine setIntegral_congr_fun hUm fun z hz ↦ ?_
    simp only [Set.indicator_of_mem hz, θ, theta, LinearMap.coe_mk, AddHom.coe_mk]
    have he : (Real.exp (-γ (Ψ z)) : ℂ) * (Real.exp (-(W z + r (Ψ z) - γ (Ψ z))) : ℂ) =
        (Real.exp (-(W z + r (Ψ z))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    linear_combination
      -(conj (u K.val z) * weightedDelBarAdj (fun w ↦ W w + r (Ψ w)) ψ.val K.val z * he)

/-- Solutions of `∂̄u = vt` for the weight `φ₁`, which is `W` on `{Ψ ≤ k}`. -/
theorem exists_weak_dbar_three_weight (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hΨ_levi : ∀ z ∈ U, ∀ w : Fin n → ℂ, ∑ j : Fin n, ‖w j‖ ^ 2 ≤ (leviForm Ψ z w w).re)
    (hΨ_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψ z ≤ (m : ℝ)})
    (hW : ContDiffOn ℝ 2 W U) (hW0 : ∀ z ∈ U, 0 ≤ W z) (hδ : 0 < δ)
    (hQ0 : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ U,
      0 ≤ ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        (leviForm W z (signedFormSlice g K z) (signedFormSlice g K z)).re)
    (hvt_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)),
      MemLp (vt I) 2 ((piMeasure n).restrict U))
    (hvt_cl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) vt 0)
    (hH0 : ∀ z ∈ U, 0 ≤ H z) (hHi : IntegrableOn H U (piMeasure n))
    (hH : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ U,
      ‖∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), conj (vt I z) * g I z‖ ^ 2 ≤
        H z * ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          (leviForm W z (signedFormSlice g K z) (signedFormSlice g K z)).re)
    (k : ℕ) :
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      (∀ z ∈ U, Ψ z ≤ (k : ℝ) → φ₁ z = W z) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u vt ∧
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (piMeasure n)) ∧
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(piMeasure n) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-W z) ∂(piMeasure n) := by
  have D : Data U Ψ W H vt q :=
    ⟨hU, hΨ, hΨ_levi, hΨ_cpt, hW, hW0, hQ0, hvt_mem, hvt_cl, hH0, hHi, hH⟩
  obtain ⟨η, S, hη_sm, hη_01, hη_one, hη_cpt, hη_ts, hS0, hS⟩ :=
    exists_cutoff_seq hU hΨ.continuousOn hΨ_cpt
  obtain ⟨γ, r, R⟩ := exists_ramps hU hΨ hΨ_cpt S (by positivity : (0 : ℝ) ≤ 1 + δ⁻¹) k
  obtain ⟨h2, h1, -, -⟩ := weight_properties D R
  have hI0 : 0 ≤ (1 + δ) * ∫ z in U, H z * Real.exp (-W z) ∂(piMeasure n) :=
    mul_nonneg (by linarith) (setIntegral_nonneg hU.measurableSet fun z hz ↦
      mul_nonneg (hH0 z hz) (Real.exp_nonneg _))
  obtain ⟨u, humem, hunorm, hpair⟩ := exists_representative D R (Real.sqrt_nonneg _)
    (norm_pairing_data_le D hδ R hη_sm hη_01 hη_one hη_cpt hη_ts hS0 hS)
  have hm : Measurable (U.indicator fun z ↦ W z + r (Ψ z) - γ (Ψ z)) :=
    measurable_indicator_of_continuousOn_open hU h1.continuousOn
  have huint (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-(W z + r (Ψ z) - γ (Ψ z)))) U (piMeasure n) :=
    (integrableOn_exp_neg_iff_indicator_open hU).2
      ((memLp_two_expWeightMeasure_iff hm).1 (humem K hK)).2
  refine ⟨fun z ↦ W z + r (Ψ z) - γ (Ψ z), u, fun z _ hz ↦ ?_, ?_, huint,
    hunorm.trans_eq (Real.sq_sqrt hI0)⟩
  · dsimp only
    rw [R.r_zero _ hz, R.γ_zero _ (by linarith)]; ring
  refine hasWeakDelBarFormOn_of_pairing hU h2 (fun K hK ↦
    locallyIntegrableOn_of_weighted_l2_open hU h1.continuousOn
      ((memLp_two_expWeightMeasure_iff hm).1 (humem K hK)).1 (huint K hK)) hvt_cl.1 hpair

end CH.ThreeWeight
