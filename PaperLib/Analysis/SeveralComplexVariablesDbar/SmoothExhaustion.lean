-- This file was modified for the formalization of MR1675972 (see VENDORED.md): the declarations that
-- need files not copied here are removed.
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Complex.PolynomialHull.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Pseudoconvex
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Convex Weight Ramps and Smooth Weights

Weight-approximation primitives on open subsets `D ⊆ EuclideanSpace ℂ (Fin n)` used in the proof of
the Demailly–Hörmander weighted `L²` `∂̄`-existence theorem:

* `Complex.tauRamp`: the smooth convex nondecreasing transition ramp
  `t ↦ ∫ s in (0 : ℝ)..t, expNegInvGlue (s - 1 / 4)`.
* `Complex.exists_smooth_convex_ramp_ge`: rapidly growing `C^∞` convex ramp vanishing on `(-∞, k₀]`
  whose value and first derivative dominate a prescribed sequence `M : ℕ → ℝ`.
* `Complex.exists_smooth_weight_between`: smooth `C^∞` approximation `φ` on an open set `D`
  sandwiching a continuous weight `ρ ≤ φ ≤ ρ + Real.log 2`.
-/

@[expose] public section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution NNReal Topology

namespace Complex

/-! ### Smooth Convex Transition Ramp -/

section SmoothConvexRamp

/-- Smooth convex nondecreasing ramp vanishing on `(-∞, 1 / 4]` and strictly positive with strictly
positive first and second derivatives on `(1 / 4, ∞)`. -/
noncomputable def tauRamp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, expNegInvGlue (s - 1 / 4)

/-- Derivative of `Complex.tauRamp`. -/
theorem hasDerivAt_tauRamp (t : ℝ) :
    HasDerivAt tauRamp (expNegInvGlue (t - 1 / 4)) t := by
  have hcont : Continuous (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- `deriv Complex.tauRamp t = expNegInvGlue (t - 1 / 4)`. -/
theorem deriv_tauRamp (t : ℝ) : deriv tauRamp t = expNegInvGlue (t - 1 / 4) :=
  (hasDerivAt_tauRamp t).deriv

/-- `Complex.tauRamp` is `C^∞` on `ℝ`. -/
theorem contDiff_tauRamp : ContDiff ℝ ∞ tauRamp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_tauRamp t).differentiableAt, ?_⟩
  rw [show deriv tauRamp = fun t : ℝ ↦ expNegInvGlue (t - 1 / 4) from funext deriv_tauRamp]
  exact ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const))

/-- `Complex.tauRamp` vanishes on `(-∞, 1 / 4]`. -/
theorem tauRamp_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : tauRamp t = 0 := by
  unfold tauRamp
  have hzero : EqOn (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := by
    intro s hs
    have hs_le : s ≤ max 0 t := (mem_uIcc.mp hs).elim (fun h ↦ h.2.trans (le_max_right _ _))
      (fun h ↦ h.2.trans (le_max_left _ _))
    exact expNegInvGlue.zero_of_nonpos
      (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 1 / 4) ht])
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- `Complex.tauRamp` is monotone nondecreasing on `ℝ`. -/
theorem monotone_tauRamp : Monotone tauRamp :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_tauRamp t).differentiableAt)
    fun t ↦ by rw [deriv_tauRamp]; exact expNegInvGlue.nonneg _

/-- `Complex.tauRamp` is nonnegative everywhere. -/
theorem tauRamp_nonneg (t : ℝ) : 0 ≤ tauRamp t := by
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [tauRamp_eq_zero_of_le ht]
  · rw [← tauRamp_eq_zero_of_le (le_refl (1 / 4))]
    exact monotone_tauRamp ht.le

/-- `Complex.tauRamp` is strictly positive on `(1 / 4, ∞)`. -/
theorem tauRamp_pos_of_gt {t : ℝ} (ht : 1 / 4 < t) : 0 < tauRamp t := by
  have hcont : Continuous (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_id.sub continuous_const)
  have hsplit : tauRamp t = ∫ s in (1 / 4 : ℝ)..t, expNegInvGlue (s - 1 / 4) := by
    unfold tauRamp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 4)) (hcont.intervalIntegrable (1 / 4) t)]
    have h0 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), expNegInvGlue (s - 1 / 4) = 0 :=
      tauRamp_eq_zero_of_le le_rfl
    linarith
  rw [hsplit]
  exact intervalIntegral.integral_pos ht hcont.continuousOn
    (fun s _ ↦ expNegInvGlue.nonneg _)
    ⟨t, ⟨ht.le, le_rfl⟩, expNegInvGlue.pos_of_pos (sub_pos.mpr ht)⟩

/-- Nonnegativity of `deriv Complex.tauRamp`. -/
theorem deriv_tauRamp_nonneg (t : ℝ) : 0 ≤ deriv tauRamp t := by
  rw [deriv_tauRamp]; exact expNegInvGlue.nonneg _

/-- Nonnegativity of `iteratedDeriv 2 Complex.tauRamp`. -/
theorem iteratedDeriv_two_tauRamp_nonneg (t : ℝ) : 0 ≤ iteratedDeriv 2 tauRamp t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv tauRamp = fun s : ℝ ↦ expNegInvGlue (s - 1 / 4) from funext deriv_tauRamp]
  have hmono : Monotone (fun s : ℝ ↦ expNegInvGlue (s - 1 / 4)) :=
    fun a b hab ↦ expNegInvGlue.monotone (sub_le_sub_right hab _)
  exact hmono.deriv_nonneg

/-- Given any threshold `k₀ : ℝ` and growth sequence `M : ℕ → ℝ`, there exists a `C^∞` convex
nondecreasing function `χ : ℝ → ℝ` vanishing on `(-∞, k₀]` whose value and derivative both
dominate `M k` on `[k₀ + k + 1, ∞)` for every `k : ℕ`. -/
theorem exists_smooth_convex_ramp_ge (k₀ : ℝ) (M : ℕ → ℝ) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ t ≤ k₀, χ t = 0) ∧
      (∀ t, 0 ≤ χ t ∧ 0 ≤ deriv χ t ∧ 0 ≤ iteratedDeriv 2 χ t) ∧
      ∀ k : ℕ, ∀ t, k₀ + (k : ℝ) + 1 ≤ t → M k ≤ χ t ∧ M k ≤ deriv χ t := by
  set c : ℝ := min (tauRamp 1) (expNegInvGlue (3 / 4))
  have hc_pos : 0 < c :=
    lt_min (tauRamp_pos_of_gt (by norm_num)) (expNegInvGlue.pos_of_pos (by norm_num))
  let a : ℕ → ℝ := fun k ↦ max 0 (M k / c)
  have ha_nonneg (k : ℕ) : 0 ≤ a k := le_max_left _ _
  let term : ℕ → ℝ → ℝ := fun k t ↦ a k * tauRamp (t - (k₀ + k))
  let χ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, term k t
  have hterm_zero {k : ℕ} {t : ℝ} (ht : t ≤ k₀ + k + 1 / 4) : term k t = 0 := by
    simp only [term, tauRamp_eq_zero_of_le (by linarith : t - (k₀ + k) ≤ 1 / 4), mul_zero]
  have hfin (N : ℕ) : ∀ t < k₀ + N + 1 / 4, ∀ k ∉ Finset.range N, term k t = 0 := by
    intro t ht k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hk))
    exact hterm_zero (by linarith)
  have hχ_eq_sum (N : ℕ) {t : ℝ} (ht : t < k₀ + N + 1 / 4) :
      χ t = ∑ k ∈ Finset.range N, term k t :=
    tsum_eq_sum (hfin N t ht)
  have hχ_ev (t : ℝ) (M₀ : ℕ) :
      ∃ N : ℕ, M₀ ≤ N ∧ χ =ᶠ[𝓝 t] fun s ↦ ∑ k ∈ Finset.range N, term k s := by
    let N : ℕ := max M₀ (Nat.floor (max 0 (t - k₀)) + 1)
    refine ⟨N, le_max_left _ _, ?_⟩
    have htN : t < k₀ + (N : ℝ) + 1 / 4 := by
      have hlt : max 0 (t - k₀) < (Nat.floor (max 0 (t - k₀)) + 1 : ℝ) := Nat.lt_floor_add_one _
      have hmax : t - k₀ ≤ max 0 (t - k₀) := le_max_right _ _
      have hle : (Nat.floor (max 0 (t - k₀)) + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_right M₀ _
      linarith
    filter_upwards [isOpen_Iio.mem_nhds htN] with s hs
    exact hχ_eq_sum N hs
  have hterm_cinf (k : ℕ) : ContDiff ℝ ∞ (term k) :=
    contDiff_const.mul (contDiff_tauRamp.comp (contDiff_id.sub contDiff_const))
  have hχ_cinf : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨N, _, hN⟩ := hχ_ev t 0
    exact (ContDiff.sum fun k _ ↦ hterm_cinf k).contDiffAt.congr_of_eventuallyEq hN
  have hderiv_tauRamp_cinf : ContDiff ℝ ∞ (deriv tauRamp) := by
    rw [show deriv tauRamp = fun s : ℝ ↦ expNegInvGlue (s - 1 / 4) from funext deriv_tauRamp]
    exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
  have hderiv_term (k : ℕ) (t : ℝ) :
      deriv (term k) t = a k * deriv tauRamp (t - (k₀ + k)) := by
    have hd : HasDerivAt (term k) (a k * deriv tauRamp (t - (k₀ + k))) t := by
      simpa only [term, Function.comp_def, id_eq, deriv_tauRamp, mul_one] using
        ((hasDerivAt_tauRamp (t - (k₀ + k))).comp t
          ((hasDerivAt_id t).sub_const (k₀ + k))).const_mul (a k)
    exact hd.deriv
  have hd2_term (k : ℕ) (t : ℝ) :
      iteratedDeriv 2 (term k) t = a k * iteratedDeriv 2 tauRamp (t - (k₀ + k)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (term k) = fun s ↦ a k * deriv tauRamp (s - (k₀ + k)) from funext (hderiv_term k)]
    have hd1 : DifferentiableAt ℝ (deriv tauRamp) (t - (k₀ + k)) :=
      hderiv_tauRamp_cinf.differentiable (by simp) _
    have hcomp : HasDerivAt (fun s ↦ a k * deriv tauRamp (s - (k₀ + k)))
        (a k * (deriv (deriv tauRamp) (t - (k₀ + k)) * 1)) t := by
      simpa only [Function.comp_def, id_eq] using
        (hd1.hasDerivAt.comp t ((hasDerivAt_id t).sub_const (k₀ + k))).const_mul (a k)
    rw [hcomp.deriv, mul_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hsum_d1_eq (N : ℕ) (t : ℝ) (hN : χ =ᶠ[𝓝 t] fun s ↦ ∑ j ∈ Finset.range N, term j s) :
      deriv χ t = ∑ j ∈ Finset.range N, deriv (term j) t := by
    rw [hN.deriv_eq, deriv_fun_sum fun j _ ↦ (hterm_cinf j).differentiable (by simp) t]
  refine ⟨χ, hχ_cinf, fun t ht ↦ ?_, fun t ↦ ?_, fun k t ht ↦ ?_⟩
  · rw [hχ_eq_sum 0 (by push_cast; linarith), Finset.sum_range_zero]
  · obtain ⟨N, _, hN⟩ := hχ_ev t 0
    have hsum_val : χ t = ∑ j ∈ Finset.range N, term j t := hN.self_of_nhds
    have hsum_d1 := hsum_d1_eq N t hN
    have hsum_d2 : iteratedDeriv 2 χ t = ∑ j ∈ Finset.range N, iteratedDeriv 2 (term j) t := by
      rw [hN.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1_eq : deriv (fun s ↦ ∑ j ∈ Finset.range N, term j s) =
          fun s ↦ ∑ j ∈ Finset.range N, deriv (term j) s := funext fun s ↦
        deriv_fun_sum fun j _ ↦ (hterm_cinf j).differentiable (by simp) s
      rw [hd1_eq, deriv_fun_sum fun j _ ↦ by
        rw [show deriv (term j) = fun s ↦ a j * deriv tauRamp (s - (k₀ + j)) from
          funext (hderiv_term j)]
        exact (contDiff_const.mul
          (hderiv_tauRamp_cinf.comp (contDiff_id.sub contDiff_const))).differentiable (by simp) t]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_val]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha_nonneg j) (tauRamp_nonneg _)
    · rw [hsum_d1]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [hderiv_term]; exact mul_nonneg (ha_nonneg j) (deriv_tauRamp_nonneg _)
    · rw [hsum_d2]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [hd2_term]; exact mul_nonneg (ha_nonneg j) (iteratedDeriv_two_tauRamp_nonneg _)
  · obtain ⟨N, hN_ge, hN⟩ := hχ_ev t (k + 1)
    have hk_mem : k ∈ Finset.range N :=
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN_ge)
    have h_akc : M k ≤ a k * c := by
      calc M k = (M k / c) * c := (div_mul_cancel₀ _ hc_pos.ne').symm
        _ ≤ a k * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc_pos.le
    refine ⟨?_, ?_⟩
    · rw [hN.self_of_nhds]
      have hterm_ge : M k ≤ term k t := by
        calc M k ≤ a k * c := h_akc
          _ ≤ a k * tauRamp 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (ha_nonneg k)
          _ ≤ a k * tauRamp (t - (k₀ + k)) :=
              mul_le_mul_of_nonneg_left (monotone_tauRamp (by linarith)) (ha_nonneg k)
      exact hterm_ge.trans (Finset.single_le_sum (f := fun j ↦ term j t)
        (fun j _ ↦ mul_nonneg (ha_nonneg j) (tauRamp_nonneg _)) hk_mem)
    · rw [hsum_d1_eq N t hN]
      have hterm_d_ge : M k ≤ deriv (term k) t := by
        rw [hderiv_term, deriv_tauRamp]
        calc M k ≤ a k * c := h_akc
          _ ≤ a k * expNegInvGlue (3 / 4) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (ha_nonneg k)
          _ ≤ a k * expNegInvGlue (t - (k₀ + k) - 1 / 4) :=
              mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (ha_nonneg k)
      exact hterm_d_ge.trans (Finset.single_le_sum (f := fun j ↦ deriv (term j) t)
        (fun j _ ↦ by rw [hderiv_term]; exact mul_nonneg (ha_nonneg j) (deriv_tauRamp_nonneg _))
        hk_mem)

end SmoothConvexRamp

/-! ### Smooth Approximation of Continuous Weights -/

section SmoothWeightBetween

/-- Every continuous real-valued weight `ρ` on an open set `D ⊆ EuclideanSpace ℂ (Fin n)` admits a
`C^∞` weight `φ` on `D` satisfying `ρ z ≤ φ z ≤ ρ z + Real.log 2` for all `z ∈ D`. -/
theorem exists_smooth_weight_between {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))} (hD : IsOpen D)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} (hρ : ContinuousOn ρ D) :
    ∃ φ : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ ∞ φ D ∧ ∀ z ∈ D, ρ z ≤ φ z ∧ φ z ≤ ρ z + Real.log 2 := by
  classical
  obtain ⟨ζ, χ, hζ_sm, hζ_nn, _, hχ_sm, hχ_one, hloc⟩ := hD.exists_contDiff_decomposition_cutoff
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have happrox (j : ℕ) : ∃ g : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiff ℝ ∞ g ∧ ∀ z ∈ tsupport (ζ j), ρ z ≤ g z ∧ g z ≤ ρ z + Real.log 2 := by
    let f : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ if z ∈ D then χ j z * ρ z else 0
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ D
      · refine (((hχ_sm j).1.continuous.continuousAt.mul
          (hρ.continuousAt (hD.mem_nhds hz)))).congr ?_
        filter_upwards [hD.mem_nhds hz] with y hy
        simp [f, hy]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hnot : z ∉ tsupport (χ j) := fun hm ↦ hz ((hχ_sm j).2.2 hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
        have hy0 : χ j y = 0 := hy
        by_cases hyD : y ∈ D <;> simp [f, hyD, hy0]
    have hf_cpt : HasCompactSupport f :=
      (hχ_sm j).2.1.of_isClosed_subset (isClosed_tsupport f) <|
        closure_minimal (fun z hz ↦ by
          by_contra hnot
          have h0 : χ j z = 0 := image_eq_zero_of_notMem_tsupport hnot
          apply hz; by_cases hzD : z ∈ D <;> simp [f, hzD, h0]) (isClosed_tsupport (χ j))
    have htend := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) (g := f)
      (ρ := fun m ↦ ContDiffBump.shrinking (c := (0 : EuclideanSpace ℂ (Fin n))) zero_lt_one m)
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (hf_cpt.uniformContinuous_of_continuous hf_cont)
    rw [Metric.tendstoUniformly_iff] at htend
    obtain ⟨m, hm⟩ := (htend (Real.log 2 / 4) (by positivity)).exists
    let bm := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℂ (Fin n))) zero_lt_one m
    let g : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun z ↦ (bm.normed volume ⋆[lsmul ℝ ℝ, volume] f) z + Real.log 2 / 2
    refine ⟨g, (bm.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bm.contDiff_normed (n := (⊤ : ℕ∞))) hf_cont.locallyIntegrable).add contDiff_const,
      fun z hz ↦ ?_⟩
    have hzD : z ∈ D := (hζ_sm j).2.2 hz
    have hfz : f z = ρ z := by simp [f, hzD, hχ_one j hz]
    have hdist : dist (f z) ((bm.normed volume ⋆[lsmul ℝ ℝ, volume] f) z) < Real.log 2 / 4 := hm z
    rw [hfz, Real.dist_eq, abs_lt] at hdist
    dsimp only [g]; constructor <;> linarith
  choose g hg_cinf hg_sand using happrox
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ∑' j : ℕ, ζ j z * g j z
  have hζ_zero_of_χ_zero {j : ℕ} {y : EuclideanSpace ℂ (Fin n)} (hχ0 : χ j y = 0) : ζ j y = 0 := by
    by_contra hne
    have h1 := hχ_one j (subset_tsupport (ζ j) hne)
    change χ j y = 1 at h1
    linarith
  refine ⟨φ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hloc z hz
    refine (Finset.contDiffAt_tsum_of_eventually_eq_zero (Finset.range m)
      (fun j _ ↦ ((hζ_sm j).1.mul (hg_cinf j)).contDiffAt) ?_).contDiffWithinAt
    filter_upwards [hm] with y hy j hj
    have hmj : m ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
    rw [hζ_zero_of_χ_zero (hy.1 j hmj), zero_mul]
  · obtain ⟨m, hm⟩ := hloc z hz
    have hzm := hm.self_of_nhds
    have hsum_eq : φ z = ∑ j ∈ Finset.range m, ζ j z * g j z :=
      tsum_eq_sum fun j hj ↦ by
        rw [hζ_zero_of_χ_zero (hzm.1 j (not_lt.mp (Finset.mem_range.not.mp hj))), zero_mul]
    have hsum_one : ∑ j ∈ Finset.range m, ζ j z = 1 := hzm.2 m le_rfl
    rw [hsum_eq]
    constructor
    · calc ρ z = (∑ j ∈ Finset.range m, ζ j z) * ρ z := by rw [hsum_one, one_mul]
        _ = ∑ j ∈ Finset.range m, ζ j z * ρ z := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.range m, ζ j z * g j z := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases h0 : ζ j z = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hg_sand j z (subset_tsupport (ζ j) h0)).1
                (hζ_nn j z)
    · calc ∑ j ∈ Finset.range m, ζ j z * g j z
          ≤ ∑ j ∈ Finset.range m, ζ j z * (ρ z + Real.log 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases h0 : ζ j z = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_left (hg_sand j z (subset_tsupport (ζ j) h0)).2
                (hζ_nn j z)
        _ = (∑ j ∈ Finset.range m, ζ j z) * (ρ z + Real.log 2) := (Finset.sum_mul _ _ _).symm
        _ = ρ z + Real.log 2 := by rw [hsum_one, one_mul]

end SmoothWeightBetween

end Complex
