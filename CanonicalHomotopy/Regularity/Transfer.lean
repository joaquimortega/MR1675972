/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Words
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.SmoothClosure

/-!
# Regularity in the ball: limits of smooth functions in `L²` with all derivatives

If smooth functions `u k` are a Cauchy sequence in `L²(dm)` of the ball together with all their
derivatives, they converge in the same sense to a function smooth on the closed ball
(`CH.exists_limit`). This is transferred from the theorem
`Convex.exists_contDiffOn_closure_ae_eq_of_forall_wkp` of Tau Ceti, on Euclidean spaces.
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff ENNReal

namespace CH

/-! ### Null jets -/

section Jets

variable {ι : Type*} {l : Filter ι} {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {μ : Measure V} {Ω : Set V}

/-- The `i`-th derivatives tend to zero in `L²(Ω)`. -/
def JetNull (l : Filter ι) (μ : Measure V) (Ω : Set V) (i : ℕ) (g : ι → V → W) : Prop :=
  Tendsto (fun a ↦ eLpNorm (iteratedFDeriv ℝ i (g a)) 2 (μ.restrict Ω)) l (𝓝 0)

theorem aestronglyMeasurable_iteratedFDeriv (hΩ : IsOpen Ω) {g : V → W}
    (hg : ContDiffOn ℝ ∞ g Ω) (i : ℕ) :
    AEStronglyMeasurable (iteratedFDeriv ℝ i g) (μ.restrict Ω) :=
  (ContinuousOn.continuousOn_iteratedFDeriv (hg.of_le (by exact_mod_cast le_top)) hΩ
    le_rfl).aestronglyMeasurable hΩ.measurableSet

theorem JetNull.of_le {i j : ℕ} {g : ι → V → W} {h : ι → V → W'} (hΩ : IsOpen Ω)
    (ch : ∀ a, ContDiffOn ℝ ∞ (h a) Ω) (C : ℝ) (hg : JetNull l μ Ω i g)
    (H : ∀ a, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (h a) x‖ ≤ C * ‖iteratedFDeriv ℝ i (g a) x‖) :
    JetNull l μ Ω j h := by
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hg (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun a ↦ ?_
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_iteratedFDeriv hΩ (ch a) j)
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ H a x hx) 2

theorem JetNull.clm {i : ℕ} {g : ι → V → W} (hΩ : IsOpen Ω) (cg : ∀ a, ContDiffOn ℝ ∞ (g a) Ω)
    (L : W →L[ℝ] W') (hg : JetNull l μ Ω i g) : JetNull l μ Ω i fun a x ↦ L (g a x) :=
  hg.of_le hΩ (fun a ↦ L.contDiff.comp_contDiffOn (cg a)) ‖L‖ fun a _ hx ↦
    L.norm_iteratedFDeriv_comp_left ((cg a).contDiffAt (hΩ.mem_nhds hx))
      (by exact_mod_cast le_top)

omit [FiniteDimensional ℝ V] in
theorem JetNull.congr {i : ℕ} {g h : ι → V → W} (hΩ : IsOpen Ω) (hg : JetNull l μ Ω i g)
    (e : ∀ a, EqOn (g a) (h a) Ω) : JetNull l μ Ω i h :=
  Tendsto.congr (fun a ↦ eLpNorm_congr_ae ((ae_restrict_mem hΩ.measurableSet).mono fun _ hx ↦
    (((e a).eventuallyEq_of_mem (hΩ.mem_nhds hx)).iteratedFDeriv ℝ i).eq_of_nhds)) hg

omit [FiniteDimensional ℝ V] in
theorem JetNull.add {i : ℕ} {g h : ι → V → W} (hΩ : IsOpen Ω)
    (cg : ∀ a, ContDiffOn ℝ ∞ (g a) Ω) (ch : ∀ a, ContDiffOn ℝ ∞ (h a) Ω)
    (hg : JetNull l μ Ω i g) (hh : JetNull l μ Ω i h) :
    JetNull l μ Ω i fun a x ↦ g a x + h a x := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add hg hh) (fun _ ↦ zero_le) fun a ↦ ?_
  refine (eLpNorm_congr_ae ((ae_restrict_mem hΩ.measurableSet).mono fun x hx ↦ ?_)).trans_le
    (eLpNorm_add_le (by norm_num))
  exact iteratedFDeriv_add_apply
    (((cg a).contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast le_top))
    (((ch a).contDiffAt (hΩ.mem_nhds hx)).of_le (by exact_mod_cast le_top))

theorem JetNull.sum {i : ℕ} {κ : Type*} (s : Finset κ) {g : κ → ι → V → W} (hΩ : IsOpen Ω)
    (cg : ∀ k a, ContDiffOn ℝ ∞ (g k a) Ω) (hg : ∀ k, JetNull l μ Ω i (g k)) :
    JetNull l μ Ω i fun a x ↦ ∑ k ∈ s, g k a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : iteratedFDeriv ℝ i (fun _ : V ↦ (0 : W)) = 0 := iteratedFDeriv_fun_zero
    have h (_ : ι) : 0 = eLpNorm (iteratedFDeriv ℝ i fun _ : V ↦ (0 : W)) 2 (μ.restrict Ω) :=
      (le_antisymm ((eLpNorm_le_of_ae_bound (C := 0) (aestronglyMeasurable_iteratedFDeriv hΩ
        contDiffOn_const i) (.of_forall fun x ↦ by simp [this])).trans (by simp)) zero_le).symm
    exact tendsto_const_nhds.congr h
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hg b).add hΩ (cg b) (fun a ↦ ContDiffOn.sum fun k _ ↦ cg k a) ih

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem JetNull.smul_measure {i : ℕ} {g : ι → V → W} (c : NNReal) (hg : JetNull l μ Ω i g) :
    JetNull l (c • μ) Ω i g := by
  have h0 := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal) hg
    (.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top))
  rw [mul_zero] at h0
  refine h0.congr fun a ↦ ?_
  have : (c • μ).restrict Ω = (c : ℝ≥0∞) • μ.restrict Ω := Measure.restrict_smul _ _ _
  rw [this, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num), smul_eq_mul]

/-- Change of variables by a linear isomorphism that preserves the measures. -/
theorem JetNull.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {ν : Measure E} (e : E ≃L[ℝ] V)
    (he : MeasurePreserving e ν μ) {i : ℕ} {g : ι → V → W} (hΩ : IsOpen Ω)
    (cg : ∀ a, ContDiffOn ℝ ∞ (g a) Ω) (hg : JetNull l μ Ω i g) :
    JetNull l ν (e ⁻¹' Ω) i fun a x ↦ g a (e x) := by
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖(e : E →L[ℝ] V)‖ ^ i)) hg
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun a ↦ ?_
  have hr := he.restrict_preimage hΩ.measurableSet
  have hm := aestronglyMeasurable_iteratedFDeriv (μ := μ) hΩ (cg a) i
  rw [← eLpNorm_comp_measurePreserving hm hr]
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have cg' : ContDiffOn ℝ ∞ (fun x ↦ g a (e x)) (e ⁻¹' Ω) :=
    (cg a).comp e.contDiff.contDiffOn fun _ h ↦ h
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (aestronglyMeasurable_iteratedFDeriv hΩ' cg' i) (.of_forall fun x ↦ ?_) 2
  have := e.iteratedFDerivWithin_comp_right (g a) uniqueDiffOn_univ (x := x) (mem_univ _) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at this
  change ‖iteratedFDeriv ℝ i (g a ∘ e) x‖ ≤ _
  rw [this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  rfl

end Jets

/-! ### The limit on a Euclidean space -/

section Euclid

open TauCeti TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

theorem exists_limit_euclid (hc : Convex ℝ (Ω : Set E)) (hb : IsCompact (closure (Ω : Set E)))
    {u : ℕ → E → ℝ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : ∀ i, JetNull atTop volume (Ω : Set E) i fun p : ℕ × ℕ ↦ fun x ↦ u p.1 x - u p.2 x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (closure (Ω : Set E)) ∧
      ∀ i, JetNull atTop volume (Ω : Set E) i fun k x ↦ u k x - g x := by
  have h2 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have cu' (k m : ℕ) : ContDiff ℝ m (u k) := contDiff_infty.1 (cu k) m
  choose w hw using fun m k ↦ Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := volume) (p := 2)
    hb m (cu' k m).contDiffOn
  -- the classes of `u k` in `W^{m,2}` form a Cauchy sequence
  have hdiff (m : ℕ) (k k' : ℕ) : (Wkp.value m (w m k - w m k') : E → ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u k x - u k' x := by
    filter_upwards [Wkp.value_sub_ae m (w m k) (w m k'), hw m k, hw m k'] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hca (m : ℕ) : CauchySeq (w m) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hsum : Tendsto (fun p : ℕ × ℕ ↦ ∑ i ∈ Finset.range (m + 1),
        lpNorm (iteratedFDeriv ℝ i fun x ↦ u p.1 x - u p.2 x) 2 (volume.restrict (Ω : Set E)))
          atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range (m + 1)) fun i _ ↦
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu i)
      simpa [lpNorm, Function.comp_def] using this
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) hsum
    rw [dist_eq_norm]
    exact Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m _
      ((cu' p.1 m).sub (cu' p.2 m)).contDiffOn (hdiff m p.1 p.2)
  choose U hU using fun m ↦ cauchySeq_tendsto_of_complete (hca m)
  -- all the limits have the same value
  have hval (m : ℕ) : Wkp.value m (U m) = Wkp.value 0 (U 0) := by
    have t1 : Tendsto (fun k ↦ Wkp.value m (w m k)) atTop (𝓝 (Wkp.value m (U m))) :=
      by simpa [Function.comp_def] using
        ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m).continuous.tendsto _).comp (hU m)
    have t2 : Tendsto (fun k ↦ Wkp.value 0 (w 0 k)) atTop (𝓝 (Wkp.value 0 (U 0))) :=
      by simpa using hU 0
    refine tendsto_nhds_unique t1 (t2.congr fun k ↦ ?_)
    exact Lp.ext ((hw 0 k).trans (hw m k).symm)
  obtain ⟨g, hg, hgU⟩ := hc.exists_contDiffOn_closure_ae_eq_of_forall_wkp
    (u := Wkp.value 0 (U 0)) fun m ↦ ⟨U m, by rw [hval m]⟩
  refine ⟨g, hg, fun i ↦ ?_⟩
  have hv (k : ℕ) : (Wkp.value i (w i k - U i) : E → ℝ)
      =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ u k x - g x := by
    filter_upwards [Wkp.value_sub_ae i (w i k) (U i), hw i k, hgU] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, hval i, h3]
  have hl : Tendsto (fun k ↦ ‖w i k - U i‖ₑ) atTop (𝓝 0) :=
    tendsto_iff_eNorm_sub_tendsto_zero.1 (hU i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ ↦ zero_le)
    fun k ↦ ?_
  exact Wkp.eLpNorm_iteratedFDeriv_le_of_contDiffOn i _ ((cu' k i).contDiffOn.sub
    ((hg.mono subset_closure).of_le (by exact_mod_cast le_top))) (hv k) i le_rfl

end Euclid

/-! ### Words and jets -/

variable {n : ℕ} {ι : Type*} {l : Filter ι}

/-- The differential in terms of `∂/∂z_j` and `∂/∂z̄_j`. -/
theorem fderiv_eq_sum (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    fderiv ℝ g z = ∑ j, (dz j g z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j +
      dzbar j g z • (Complex.conjCLE.toContinuousLinearMap ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)) := by
  ext w
  have h1 (j : Fin n) : (Pi.single j (w j) : Fin n → ℂ) =
      (w j).re • (Pi.single j 1 : Fin n → ℂ) + (w j).im • (Pi.single j Complex.I : Fin n → ℂ) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    simp [Complex.re_add_im]
  have h2 : w = ∑ j, Pi.single j (w j) := (Finset.univ_sum_single w).symm
  conv_lhs => rw [h2, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h1, map_add, map_smul, map_smul]
  have h3 : conj (w j) = (w j).re - (w j).im * Complex.I := RCLike.conj_eq_re_sub_im _
  have h4 : w j = (w j).re + (w j).im * Complex.I := (Complex.re_add_im _).symm
  change ((w j).re : ℂ) * _ + ((w j).im : ℂ) * _ = dz j g z * w j + dzbar j g z * conj (w j)
  rw [h3, show dz j g z * w j = dz j g z * ((w j).re + (w j).im * Complex.I) by rw [← h4],
    dz_def, dzbar_def]
  linear_combination ((w j).im * fderiv ℝ g z (Pi.single j Complex.I)) * Complex.I_sq

/-- Families null for all words are null for all jets. -/
theorem AllNull.jetNull {g : ι → (Fin n → ℂ) → ℂ} (hg : AllNull (L2Null l) g) (i : ℕ) :
    JetNull l volume (dom (rhoBall n)) i g := by
  induction i generalizing g with
  | zero =>
    refine Tendsto.congr (fun a ↦ ?_) (hg.null [])
    exact (eLpNorm_congr_norm_ae (((hg.smooth a).continuousOn.aestronglyMeasurable
      measurableSet_domBall)) (aestronglyMeasurable_iteratedFDeriv isOpen_domBall (hg.smooth a) 0)
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm))
  | succ i ih =>
    have key : JetNull l volume (dom (rhoBall n)) i fun a ↦ fderiv ℝ (g a) := by
      have e : (fun a ↦ fderiv ℝ (g a)) = fun a z ↦ _ :=
        funext fun a ↦ funext fun z ↦ fderiv_eq_sum (g a) z
      rw [e]
      let A (j : Fin n) : ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)
      let B (j : Fin n) : ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip
        (Complex.conjCLE.toContinuousLinearMap ∘L
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)
      have s1 (j : Fin n) (a : ι) := (hg.dz j).smooth a
      have s2 (j : Fin n) (a : ι) := (hg.dzbar j).smooth a
      exact JetNull.sum Finset.univ isOpen_domBall
        (fun j a ↦ ((A j).contDiff.comp_contDiffOn (s1 j a)).add
          ((B j).contDiff.comp_contDiffOn (s2 j a)))
        fun j ↦ ((ih (hg.dz j)).clm isOpen_domBall (s1 j) (A j)).add isOpen_domBall
          (fun a ↦ (A j).contDiff.comp_contDiffOn (s1 j a))
          (fun a ↦ (B j).contDiff.comp_contDiffOn (s2 j a))
          ((ih (hg.dzbar j)).clm isOpen_domBall (s2 j) (B j))
    refine key.of_le (W' := ℂ) isOpen_domBall hg.smooth 1 fun a x _ ↦ ?_
    rw [one_mul, norm_iteratedFDeriv_fderiv]

/-- Families null for all jets are null for all words. -/
theorem allNull_of_jetNull {g : ι → (Fin n → ℂ) → ℂ}
    (cg : ∀ a, ContDiffOn ℝ ∞ (g a) (dom (rhoBall n)))
    (hg : ∀ i, JetNull l volume (dom (rhoBall n)) i g) : AllNull (L2Null l) g := by
  refine ⟨cg, fun D ↦ ?_⟩
  induction D using List.reverseRecOn generalizing g with
  | nil =>
    refine Tendsto.congr (fun a ↦ ?_) (hg 0)
    exact (eLpNorm_congr_norm_ae (aestronglyMeasurable_iteratedFDeriv isOpen_domBall (cg a) 0)
      ((cg a).continuousOn.aestronglyMeasurable measurableSet_domBall)
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero))
  | append_singleton D d ih =>
    have cd (a : ι) : ContDiffOn ℝ ∞ (fderiv ℝ (g a)) (dom (rhoBall n)) :=
      (cg a).fderiv_of_isOpen isOpen_domBall (by simp)
    have key (i : ℕ) : JetNull l volume (dom (rhoBall n)) i fun a ↦ fderiv ℝ (g a) :=
      (hg (i + 1)).of_le isOpen_domBall cd 1 fun a x _ ↦ by
        rw [one_mul, norm_iteratedFDeriv_fderiv]
    simp only [wd_append]
    rcases d with j | j
    · let L : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
        (1 / 2 : ℂ) • ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1 : Fin n → ℂ) -
          (Complex.I / 2) • ContinuousLinearMap.apply ℝ ℂ (Pi.single j Complex.I : Fin n → ℂ)
      have e (a : ι) : (fun x ↦ L (fderiv ℝ (g a) x)) = dz j (g a) := by
        ext x
        change (1 / 2 : ℂ) * fderiv ℝ (g a) x (Pi.single j 1) -
          (Complex.I / 2) * fderiv ℝ (g a) x (Pi.single j Complex.I) = _
        rw [dz_def]; ring
      refine ih (fun a ↦ ContDiffOn.dz j isOpen_domBall (cg a)) fun i ↦ ?_
      have := (key i).clm isOpen_domBall cd L
      rw [show (fun a x ↦ L (fderiv ℝ (g a) x)) = _ from funext e] at this
      exact this
    · let L : ((Fin n → ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
        (1 / 2 : ℂ) • ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1 : Fin n → ℂ) +
          (Complex.I / 2) • ContinuousLinearMap.apply ℝ ℂ (Pi.single j Complex.I : Fin n → ℂ)
      have e (a : ι) : (fun x ↦ L (fderiv ℝ (g a) x)) = dzbar j (g a) := by
        ext x
        change (1 / 2 : ℂ) * fderiv ℝ (g a) x (Pi.single j 1) +
          (Complex.I / 2) * fderiv ℝ (g a) x (Pi.single j Complex.I) = _
        rw [dzbar_def]; ring
      refine ih (fun a ↦ ContDiffOn.dzbar j isOpen_domBall (cg a)) fun i ↦ ?_
      have := (key i).clm isOpen_domBall cd L
      rw [show (fun a x ↦ L (fderiv ℝ (g a) x)) = _ from funext e] at this
      exact this

/-! ### The limit on the ball -/

/-- The ball `{|z| < 1}` is convex. -/
theorem convex_domBall : Convex ℝ (dom (rhoBall n)) := by
  have h : ConvexOn ℝ univ (rhoBall n) := by
    have h1 (j : Fin n) : ConvexOn ℝ univ fun z : Fin n → ℂ ↦ ‖z j‖ ^ 2 :=
      ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)
    have h2 : ConvexOn ℝ univ fun z : Fin n → ℂ ↦ ∑ j, ‖z j‖ ^ 2 := by
      have := Finset.sum_induction (s := Finset.univ) (fun j (z : Fin n → ℂ) ↦ ‖z j‖ ^ 2)
        (ConvexOn ℝ univ) (fun _ _ ha hb ↦ ha.add hb) (convexOn_const 0 convex_univ)
        fun j _ ↦ h1 j
      convert this using 1
      ext z; simp
    exact h2.sub (concaveOn_const 1 convex_univ)
  have := h.convex_lt 0
  simpa [dom] using this

theorem isCompact_closure_domBall : IsCompact (closure (dom (rhoBall n))) :=
  isCompact_cball.of_isClosed_subset isClosed_closure
    (closure_minimal ball_subset isCompact_cball.isClosed)

/-- The limit of `L ∘ u k` for a real functional `L`, through `EuclideanSpace`. -/
private theorem exists_limit_clm {u : ℕ → (Fin n → ℂ) → ℂ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : AllNull (L2Null atTop) fun p : ℕ × ℕ ↦ fun z ↦ u p.1 z - u p.2 z) (L : ℂ →L[ℝ] ℝ) :
    ∃ g : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ g (closure (dom (rhoBall n))) ∧
      ∀ i, JetNull atTop volume (dom (rhoBall n)) i fun k z ↦ L (u k z) - g z := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℂ
  let μ : Measure (EuclideanSpace ℂ (Fin n)) := volume.map e.symm
  have hμ : MeasurePreserving e μ volume :=
    ⟨e.continuous.measurable, by
      rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]; simp⟩
  have hμ' : MeasurePreserving e.symm volume μ := ⟨e.symm.continuous.measurable, rfl⟩
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin n)) :=
    ⟨e ⁻¹' dom (rhoBall n), isOpen_domBall.preimage e.continuous⟩
  have hcl : closure (Ω : Set (EuclideanSpace ℂ (Fin n))) = e ⁻¹' closure (dom (rhoBall n)) :=
    (e.toHomeomorph.preimage_closure _).symm
  have hcv : Convex ℝ (Ω : Set (EuclideanSpace ℂ (Fin n))) :=
    convex_domBall.linear_preimage e.toLinearEquiv.toLinearMap
  have hcp : IsCompact (closure (Ω : Set (EuclideanSpace ℂ (Fin n)))) := by
    rw [hcl]; exact e.toHomeomorph.isCompact_preimage.2 isCompact_closure_domBall
  obtain ⟨c, hc⟩ : ∃ c : NNReal, volume = c • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  obtain ⟨c', hc'⟩ : ∃ c : NNReal, μ = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hj (i : ℕ) := (((hu.jetNull i).comp e hμ isOpen_domBall hu.smooth).smul_measure c)
  rw [← hc] at hj
  have sd (p : ℕ × ℕ) : ContDiffOn ℝ ∞ (fun x ↦ u p.1 (e x) - u p.2 (e x))
      (Ω : Set (EuclideanSpace ℂ (Fin n))) :=
    (((cu p.1).comp e.contDiff).sub ((cu p.2).comp e.contDiff)).contDiffOn
  obtain ⟨g, hg, hg'⟩ := exists_limit_euclid (Ω := Ω) hcv hcp
    (u := fun k x ↦ L (u k (e x))) (fun k ↦ L.contDiff.comp ((cu k).comp e.contDiff)) fun i ↦ by
      have := (hj i).clm Ω.isOpen sd L
      simpa only [map_sub] using this
  have hg2 : ContDiffOn ℝ ∞ (fun z ↦ g (e.symm z)) (closure (dom (rhoBall n))) :=
    hg.comp e.symm.contDiff.contDiffOn fun z hz ↦ by
      rw [hcl]; simpa using hz
  refine ⟨fun z ↦ g (e.symm z), hg2, fun i ↦ ?_⟩
  have h' := (hg' i).smul_measure c'
  rw [← hc'] at h'
  have := h'.comp e.symm hμ' Ω.isOpen fun k ↦
    (L.contDiff.comp ((cu k).comp e.contDiff)).contDiffOn.sub (hg.mono subset_closure)
  have hpre : e.symm ⁻¹' (Ω : Set (EuclideanSpace ℂ (Fin n))) = dom (rhoBall n) := by
    ext z; simp [Ω]
  rw [hpre] at this
  simpa using this

theorem exists_limit {u : ℕ → (Fin n → ℂ) → ℂ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : AllNull (L2Null atTop) fun p : ℕ × ℕ ↦ fun z ↦ u p.1 z - u p.2 z) :
    ∃ v, ContDiffOn ℝ ∞ v (closure (dom (rhoBall n))) ∧
      AllNull (L2Null atTop) fun k z ↦ u k z - v z := by
  obtain ⟨a, ha, ha'⟩ := exists_limit_clm cu hu Complex.reCLM
  obtain ⟨b, hb, hb'⟩ := exists_limit_clm cu hu Complex.imCLM
  have cv : ContDiffOn ℝ ∞ (fun z ↦ (a z : ℂ) + b z * Complex.I) (closure (dom (rhoBall n))) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hb).mul contDiffOn_const)
  refine ⟨_, cv, allNull_of_jetNull
    (fun k ↦ (cu k).contDiffOn.sub (cv.mono subset_closure)) fun i ↦ ?_⟩
  have ca (k : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ Complex.reCLM (u k z) - a z) (dom (rhoBall n)) :=
    (Complex.reCLM.contDiff.comp (cu k)).contDiffOn.sub (ha.mono subset_closure)
  have cb (k : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ Complex.imCLM (u k z) - b z) (dom (rhoBall n)) :=
    (Complex.imCLM.contDiff.comp (cu k)).contDiffOn.sub (hb.mono subset_closure)
  let I' : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  refine (((ha' i).clm isOpen_domBall ca Complex.ofRealCLM).add isOpen_domBall
    (fun k ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (ca k))
    (fun k ↦ I'.contDiff.comp_contDiffOn (cb k))
    ((hb' i).clm isOpen_domBall cb I')).congr isOpen_domBall fun k z _ ↦ ?_
  change (((u k z).re - a z : ℝ) : ℂ) + Complex.I * (((u k z).im - b z : ℝ) : ℂ) = _
  conv_rhs => rw [← Complex.re_add_im (u k z)]
  push_cast; ring

end CH
