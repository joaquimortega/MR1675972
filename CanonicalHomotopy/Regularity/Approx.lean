/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Estimate
public import CanonicalHomotopy.Regularity.Transfer

/-!
# Regularity in the ball: approximation by polynomials with all derivatives

A form smooth up to the boundary of the ball is the limit, uniformly on the ball together with all
derivatives, of forms with polynomial coefficients (`CH.exists_poly_approx_smooth`): dilate, cut
off and convolve with the Landau kernels `c_k (1 - |u|²/9)^k`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter Topology Convolution
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {ι : Type*} {l : Filter ι}

/-- The function `|z|²`. -/
def nsq (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

theorem contDiff_nsq {m : WithTop ℕ∞} : ContDiff ℝ m (nsq (n := n)) :=
  ContDiff.sum fun j _ ↦ (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ ↦ ℂ) j)

theorem nsq_nonneg (z : Fin n → ℂ) : 0 ≤ nsq z := Finset.sum_nonneg fun _ _ ↦ by positivity

theorem mem_domBall {z : Fin n → ℂ} : z ∈ dom (rhoBall n) ↔ nsq z < 1 := sub_neg

theorem norm_sq_le_nsq (z : Fin n → ℂ) : ‖z‖ ^ 2 ≤ nsq z := by
  have h : ‖z‖ ≤ √(nsq z) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun j ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  calc _ ≤ √(nsq z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (nsq_nonneg z)

theorem nsq_smul (t : ℝ) (z : Fin n → ℂ) : nsq (t • z) = t ^ 2 * nsq z := by
  simp [nsq, mul_pow, Finset.mul_sum]

theorem isCompact_nsq_le (R : ℝ) : IsCompact {z : Fin n → ℂ | nsq z ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_nsq (m := 0)).continuous continuous_const)
    ((Metric.isBounded_closedBall (x := 0) (r := √R)).subset fun z hz ↦ ?_)
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((norm_sq_le_nsq z).trans hz)

/-- `|u| < 3` if `|z| < 1` and `|z - u| < 2`. -/
theorem nsq_lt_nine {z u : Fin n → ℂ} (hz : nsq z < 1) (hu : nsq (z - u) < 4) : nsq u < 9 := by
  have : nsq u ≤ 3 * nsq z + 3 / 2 * nsq (z - u) := by
    simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h : ‖u j‖ ≤ ‖z j‖ + ‖(z - u) j‖ := by
      calc _ = ‖z j - (z - u) j‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    nlinarith [norm_nonneg (u j), sq_nonneg (2 * ‖z j‖ - ‖(z - u) j‖)]
  linarith

/-! ### Convolution with a polynomial -/

/-- `∫ h(w) q(z - w) dw`. -/
def conv (h q : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] q

theorem conv_apply (h q : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    conv h q z = ∫ w, h w * q (z - w) := rfl

theorem integrable_conv {h q : (Fin n → ℂ) → ℂ} (ch : Continuous h) (hh : HasCompactSupport h)
    (cq : Continuous q) (z : Fin n → ℂ) : Integrable fun w ↦ h w * q (z - w) :=
  (ch.mul (cq.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hh.mul_right

/-- The convolution with a polynomial is a polynomial. -/
theorem isPolyFun_conv {q : (Fin n → ℂ) → ℂ} (hq : IsPolyFun q) : ∀ {h : (Fin n → ℂ) → ℂ},
    Continuous h → HasCompactSupport h → IsPolyFun (conv h q) := by
  refine hq.induction (P := fun q ↦ ∀ {h : (Fin n → ℂ) → ℂ},
    Continuous h → HasCompactSupport h → IsPolyFun (conv h q)) ?_ ?_ ?_ ?_
  · intro c h _ _
    exact IsPolyFun.const (∫ w, h w * c)
  · intro p q hp hq ihp ihq h ch hh
    have : conv h (fun z ↦ p z + q z) = fun z ↦ conv h p z + conv h q z := by
      ext z
      simp only [conv_apply, mul_add]
      exact integral_add (integrable_conv ch hh hp.contDiff.continuous z)
        (integrable_conv ch hh hq.contDiff.continuous z)
    rw [this]; exact (ihp ch hh).add (ihq ch hh)
  · intro p j hp ihp h ch hh
    have cj : Continuous fun w : Fin n → ℂ ↦ h w * w j := ch.mul (continuous_apply j)
    have : conv h (fun z ↦ p z * z j) =
        fun z ↦ conv h p z * z j - conv (fun w ↦ h w * w j) p z := by
      ext z
      simp only [conv_apply]
      rw [← integral_mul_const, ← integral_sub
        ((integrable_conv ch hh hp.contDiff.continuous z).mul_const _)
        (integrable_conv cj hh.mul_right hp.contDiff.continuous z)]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [Pi.sub_apply]; ring
    rw [this]
    exact ((ihp ch hh).mul (.coord j)).sub (ihp cj hh.mul_right)
  · intro p j hp ihp h ch hh
    have cj : Continuous fun w : Fin n → ℂ ↦ h w * conj (w j) :=
      ch.mul (Complex.continuous_conj.comp (continuous_apply j))
    have : conv h (fun z ↦ p z * conj (z j)) =
        fun z ↦ conv h p z * conj (z j) - conv (fun w ↦ h w * conj (w j)) p z := by
      ext z
      simp only [conv_apply]
      rw [← integral_mul_const, ← integral_sub
        ((integrable_conv ch hh hp.contDiff.continuous z).mul_const _)
        (integrable_conv cj hh.mul_right hp.contDiff.continuous z)]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [Pi.sub_apply, map_sub]; ring
    rw [this]
    exact ((ihp ch hh).mul (.conj_coord j)).sub (ihp cj hh.mul_right)

theorem fderiv_conv {h q : (Fin n → ℂ) → ℂ} (ch : ContDiff ℝ ∞ h) (hh : HasCompactSupport h)
    (cq : Continuous q) (z v : Fin n → ℂ) :
    fderiv ℝ (conv h q) z v = conv (fun w ↦ fderiv ℝ h w v) q z := by
  have h1 := hh.hasFDerivAt_convolution_left (𝕜 := ℝ) (μ := volume)
    (ContinuousLinearMap.mul ℝ ℂ) (contDiff_infty.1 ch 1) (cq.locallyIntegrable (μ := volume)) z
  have h2 := (hh.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.mul ℝ ℂ).precompL (Fin n → ℂ)) (μ := volume)
    (contDiff_infty.1 ch 1 |>.continuous_fderiv (by simp)) (cq.locallyIntegrable (μ := volume)) z
  rw [conv, h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply h2]
  rfl

theorem hasCompactSupport_wd {h : (Fin n → ℂ) → ℂ} (hh : HasCompactSupport h)
    (D : List (Fin n ⊕ Fin n)) : HasCompactSupport (wd D h) ∧ tsupport (wd D h) ⊆ tsupport h := by
  have key (g : (Fin n → ℂ) → ℂ) (j : Fin n) : Function.support (dz j g) ⊆ tsupport g ∧
      Function.support (dzbar j g) ⊆ tsupport g := by
    constructor <;>
    · intro z hz
      by_contra h
      apply hz
      simp [dz_def, dzbar_def, fderiv_of_notMem_tsupport ℝ h]
  induction D with
  | nil => exact ⟨hh, subset_rfl⟩
  | cons d D ih =>
    have : Function.support (wd (d :: D) h) ⊆ tsupport (wd D h) := by
      rcases d with j | j
      · exact (key _ j).1
      · exact (key _ j).2
    exact ⟨ih.1.mono' this, (closure_minimal this (isClosed_tsupport _)).trans ih.2⟩

/-- All derivatives fall on the first factor. -/
theorem wd_conv {h q : (Fin n → ℂ) → ℂ} (ch : ContDiff ℝ ∞ h) (hh : HasCompactSupport h)
    (cq : Continuous q) (D : List (Fin n ⊕ Fin n)) : wd D (conv h q) = conv (wd D h) q := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    ext z
    have cH := contDiff_wd ch D
    have sH := (hasCompactSupport_wd hh D).1
    have i1 (v : Fin n → ℂ) := integrable_conv (h := fun w ↦ fderiv ℝ (wd D h) w v)
      ((cH.continuous_fderiv (by simp)).clm_apply continuous_const)
      (sH.fderiv_apply (𝕜 := ℝ) v) cq z
    rcases d with j | j
    · rw [wd_inl, ih, dz_def, fderiv_conv cH sH cq, fderiv_conv cH sH cq]
      simp only [conv_apply]
      rw [← integral_const_mul, ← integral_sub (i1 _) ((i1 _).const_mul _), ← integral_div]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [wd_inl, dz_def]; ring
    · rw [wd_inr, ih, dzbar_def, fderiv_conv cH sH cq, fderiv_conv cH sH cq]
      simp only [conv_apply]
      rw [← integral_const_mul, ← integral_add (i1 _) ((i1 _).const_mul _), ← integral_div]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp only [wd_inr, dzbar_def]; ring

/-! ### The Landau kernels -/

/-- `1 - |u|²/9`. -/
def landauBase (u : Fin n → ℂ) : ℝ := 1 - nsq u / 9

/-- `∫_{|u| ≤ 3} (1 - |u|²/9)^k`. -/
def landauMass (n k : ℕ) : ℝ := ∫ u in {u : Fin n → ℂ | nsq u ≤ 9}, landauBase u ^ k

/-- The Landau kernel, a polynomial. -/
def landau (k : ℕ) (u : Fin n → ℂ) : ℂ := (((landauMass n k)⁻¹ * landauBase u ^ k : ℝ) : ℂ)

theorem continuous_landauBase : Continuous (landauBase (n := n)) :=
  continuous_const.sub ((contDiff_nsq (m := 0)).continuous.div_const 9)

theorem isPolyFun_landau (k : ℕ) : IsPolyFun (landau (n := n) k) := by
  have hs (S : Finset (Fin n)) : IsPolyFun fun z : Fin n → ℂ ↦ ∑ j ∈ S, z j * conj (z j) := by
    induction S using Finset.induction_on with
    | empty => simpa using IsPolyFun.const (n := n) 0
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((IsPolyFun.coord a).mul (.conj_coord a)).add ih
  have hb : IsPolyFun fun z : Fin n → ℂ ↦ (landauBase z : ℂ) := by
    have := (IsPolyFun.const 1).add ((IsPolyFun.const (-1 / 9)).mul (hs Finset.univ))
    convert this using 2 with z
    simp only [landauBase, nsq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hp (k : ℕ) : IsPolyFun fun z : Fin n → ℂ ↦ (landauBase z : ℂ) ^ k := by
    induction k with
    | zero => simpa using IsPolyFun.const (n := n) 1
    | succ k ih => simpa only [pow_succ] using ih.mul hb
  have := (IsPolyFun.const ((landauMass n k)⁻¹ : ℂ)).mul (hp k)
  convert this using 2 with z
  simp [landau]

theorem landauMass_pos (k : ℕ) : 0 < landauMass n k := by
  have h0 : ∀ᵐ u ∂volume.restrict {u : Fin n → ℂ | nsq u ≤ 9}, 0 ≤ landauBase u ^ k := by
    filter_upwards [ae_restrict_mem (isCompact_nsq_le 9).measurableSet] with u hu
    have : nsq u ≤ 9 := hu
    exact pow_nonneg (by rw [landauBase]; linarith) k
  rw [landauMass, setIntegral_pos_iff_support_of_nonneg_ae h0
    ((continuous_landauBase.pow k).continuousOn.integrableOn_compact (isCompact_nsq_le 9))]
  have ho : IsOpen {u : Fin n → ℂ | nsq u < 9} :=
    isOpen_lt (contDiff_nsq (m := 0)).continuous continuous_const
  refine (ho.measure_pos volume ⟨0, by simp [nsq]⟩).trans_le (measure_mono fun u hu ↦ ?_)
  have hu : nsq u < 9 := hu
  exact ⟨pow_ne_zero _ (by rw [landauBase]; linarith), hu.le⟩

/-- The Landau kernels are an approximate identity at `0`. -/
theorem tendsto_landau {m : (Fin n → ℂ) → ℝ} (hm : Continuous m) :
    Tendsto (fun k ↦ (landauMass n k)⁻¹ * ∫ u in {u : Fin n → ℂ | nsq u ≤ 9},
      landauBase u ^ k * m u) atTop (𝓝 (m 0)) := by
  have h0 : nsq (0 : Fin n → ℂ) = 0 := by simp [nsq]
  have ho : IsOpen {u : Fin n → ℂ | nsq u < 9} :=
    isOpen_lt (contDiff_nsq (m := 0)).continuous continuous_const
  have := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := volume) (x₀ := (0 : Fin n → ℂ)) (c := landauBase) (g := m) (isCompact_nsq_le 9)
    continuous_landauBase.continuousOn (fun y _ hy ↦ ?_) (fun y hy ↦ ?_) ?_ ?_ hm.continuousOn
  · simpa only [smul_eq_mul, landauMass] using this
  · have h1 := norm_sq_le_nsq y
    have h2 : 0 < ‖y‖ := norm_pos_iff.2 hy
    simp only [landauBase, h0]; nlinarith
  · have : nsq y ≤ 9 := hy
    rw [landauBase]; linarith
  · rw [landauBase, h0]; norm_num
  · exact subset_closure (mem_interior.2 ⟨{u | nsq u < 9}, fun u (hu : nsq u < 9) ↦
      show nsq u ≤ 9 from hu.le, ho, by change nsq 0 < 9; rw [h0]; norm_num⟩)

/-- Uniform convergence on the ball for continuous functions supported in `|z| < 2`. -/
theorem unifNull_conv_landau {G : (Fin n → ℂ) → ℂ} (cG : Continuous G) (hG : HasCompactSupport G)
    (hs : tsupport G ⊆ {z | nsq z < 4}) :
    UnifNull atTop fun k z ↦ conv G (landau k) z - G z := by
  obtain ⟨M, hM⟩ := hG.exists_bound_of_continuous cG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have huc := hG.uniformContinuous_of_continuous cG
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (by positivity)
  set m : (Fin n → ℂ) → ℝ := fun u ↦ ε / 2 + 2 * M / δ ^ 2 * nsq u with hm
  have cm : Continuous m :=
    continuous_const.add (continuous_const.mul (contDiff_nsq (m := 0)).continuous)
  have hmb (z u : Fin n → ℂ) : ‖G (z - u) - G z‖ ≤ m u := by
    have h0 := nsq_nonneg u
    by_cases hu : ‖u‖ < δ
    · have := hd (a := z - u) (b := z) (by simpa [dist_eq_norm] using hu)
      rw [dist_eq_norm] at this
      have : 0 ≤ 2 * M / δ ^ 2 * nsq u := by positivity
      simp only [hm]; linarith
    · have h1 : δ ^ 2 ≤ nsq u :=
        (pow_le_pow_left₀ hδ.le (not_lt.1 hu) 2).trans (norm_sq_le_nsq u)
      have h2 : 2 * M ≤ 2 * M / δ ^ 2 * nsq u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 := (norm_sub_le (G (z - u)) (G z)).trans (add_le_add (hM _) (hM _))
      simp only [hm]; linarith
  have hlim := tendsto_landau cm
  have h0 : m 0 < ε := by simp [hm, nsq]; linarith
  filter_upwards [hlim.eventually_lt_const h0] with k hk z hz
  have hS := (isCompact_nsq_le (n := n) 9)
  have cL : Continuous (landau (n := n) k) := (isPolyFun_landau k).contDiff.continuous
  have e1 : conv G (landau k) z = ∫ u in {u : Fin n → ℂ | nsq u ≤ 9},
      G (z - u) * landau k u := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, conv_apply,
      ← integral_sub_left_eq_self _ volume z]
    · simp
    · intro u hu
      have : z - u ∉ tsupport G := fun h ↦
        hu (nsq_lt_nine (mem_domBall.1 hz) (hs h)).le
      rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  have e2 : ∫ u in {u : Fin n → ℂ | nsq u ≤ 9}, G z * landau k u = G z := by
    rw [integral_const_mul]
    simp only [landau]
    rw [integral_complex_ofReal, integral_const_mul, ← landauMass,
      inv_mul_cancel₀ (landauMass_pos k).ne', Complex.ofReal_one, mul_one]
  have i1 : IntegrableOn (fun u ↦ G (z - u) * landau k u) {u : Fin n → ℂ | nsq u ≤ 9} :=
    ((cG.comp (continuous_const.sub continuous_id)).mul cL).continuousOn.integrableOn_compact hS
  have i2 : IntegrableOn (fun u ↦ G z * landau k u) {u : Fin n → ℂ | nsq u ≤ 9} :=
    (continuous_const.mul cL).continuousOn.integrableOn_compact hS
  have i3 : IntegrableOn (fun u ↦ (landauMass n k)⁻¹ * (landauBase u ^ k * m u))
      {u : Fin n → ℂ | nsq u ≤ 9} :=
    (continuous_const.mul
      ((continuous_landauBase.pow k).mul cm)).continuousOn.integrableOn_compact hS
  rw [e1, ← e2, ← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le i3 ?_).trans ?_
  · filter_upwards [ae_restrict_mem hS.measurableSet] with u hu
    replace hu : nsq u ≤ 9 := hu
    have h1 : 0 ≤ landauBase u ^ k := pow_nonneg (by rw [landauBase]; linarith) k
    have h2 := (landauMass_pos (n := n) k)
    rw [← sub_mul, norm_mul, landau, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ m u * ((landauMass n k)⁻¹ * landauBase u ^ k) :=
          mul_le_mul_of_nonneg_right (hmb z u) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]; exact hk.le

/-- Approximation of test functions by polynomials with all derivatives. -/
theorem allNull_conv_landau {h : (Fin n → ℂ) → ℂ} (ch : ContDiff ℝ ∞ h)
    (hh : HasCompactSupport h) (hs : tsupport h ⊆ {z | nsq z < 4}) :
    AllNull (UnifNull atTop) fun k z ↦ conv h (landau k) z - h z := by
  have cp (k : ℕ) := (isPolyFun_conv (isPolyFun_landau (n := n) k) ch.continuous hh).contDiff
  refine ⟨fun k ↦ ((cp k).sub ch).contDiffOn, fun D ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hasCompactSupport_wd hh D
  refine (isNullClass_unif atTop).congr (fun k z hz ↦ ?_)
    (unifNull_conv_landau (contDiff_wd ch D).continuous h1 (h2.trans hs))
  have := wd_sub isOpen_domBall (cp k).contDiffOn ch.contDiffOn D hz
  rw [this, wd_conv ch hh (isPolyFun_landau k).contDiff.continuous]

/-! ### Dilation and cut-off -/

/-- The derivatives of a function smooth on the closed ball extend smoothly to the closed ball. -/
theorem exists_wd_ext {g : (Fin n → ℂ) → ℂ} (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n))))
    (D : List (Fin n ⊕ Fin n)) : ∃ G, ContDiffOn ℝ ∞ G (closure (dom (rhoBall n))) ∧
      EqOn G (wd D g) (dom (rhoBall n)) := by
  set K := closure (dom (rhoBall n))
  have hi : (interior K).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨_, subset_closure, isOpen_domBall, mem_domBall.2 ?_⟩⟩
    simp [nsq]
  have hU : UniqueDiffOn ℝ K := uniqueDiffOn_convex convex_domBall.closure hi
  have key (G : (Fin n → ℂ) → ℂ) (hG : ContDiffOn ℝ ∞ G K) (v : Fin n → ℂ) :
      ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ G K z v) K :=
    (hG.fderivWithin hU (by simp)).clm_apply contDiffOn_const
  have hK (z) (hz : z ∈ dom (rhoBall n)) : K ∈ 𝓝 z :=
    mem_of_superset (isOpen_domBall.mem_nhds hz) subset_closure
  induction D with
  | nil => exact ⟨g, hg, fun _ _ ↦ rfl⟩
  | cons d D ih =>
    obtain ⟨G, hG, e⟩ := ih
    have e' (z) (hz : z ∈ dom (rhoBall n)) : G =ᶠ[𝓝 z] wd D g :=
      e.eventuallyEq_of_mem (isOpen_domBall.mem_nhds hz)
    rcases d with j | j
    · refine ⟨fun z ↦ (fderivWithin ℝ G K z (Pi.single j 1) -
        Complex.I * fderivWithin ℝ G K z (Pi.single j Complex.I)) / 2,
        ((key G hG _).sub (contDiffOn_const.mul (key G hG _))).div_const _, fun z hz ↦ ?_⟩
      rw [wd_inl, ← dz_congr (e' z hz), dz_def, ← fderivWithin_of_mem_nhds (hK z hz)]
    · refine ⟨fun z ↦ (fderivWithin ℝ G K z (Pi.single j 1) +
        Complex.I * fderivWithin ℝ G K z (Pi.single j Complex.I)) / 2,
        ((key G hG _).add (contDiffOn_const.mul (key G hG _))).div_const _, fun z hz ↦ ?_⟩
      rw [wd_inr, ← dzbar_congr (e' z hz), dzbar_def, ← fderivWithin_of_mem_nhds (hK z hz)]

theorem smul_mem_domBall {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {z : Fin n → ℂ}
    (hz : z ∈ dom (rhoBall n)) : t • z ∈ dom (rhoBall n) := by
  rw [mem_domBall] at hz ⊢
  rw [nsq_smul]
  nlinarith [nsq_nonneg z, mul_pos h0 h0]

theorem wd_dilate {g : (Fin n → ℂ) → ℂ} (hg : ContDiffOn ℝ ∞ g (dom (rhoBall n))) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) (D : List (Fin n ⊕ Fin n)) :
    EqOn (wd D fun z ↦ g (t • z)) (fun z ↦ (t : ℂ) ^ D.length * wd D g (t • z))
      (dom (rhoBall n)) := by
  have fd (H : (Fin n → ℂ) → ℂ) (z v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ H (t • w)) z v = t * fderiv ℝ H (t • z) v := by
    rw [fderiv_comp_smul]; simp
  induction D with
  | nil => intro z _; simp
  | cons d D ih =>
    intro z hz
    have e := ih.eventuallyEq_of_mem (isOpen_domBall.mem_nhds hz)
    have dH : DifferentiableAt ℝ (fun w ↦ wd D g (t • w)) z := by
      have h2 := ((ContDiffOn.wd isOpen_domBall hg D).contDiffAt
        (isOpen_domBall.mem_nhds (smul_mem_domBall h0 h1 hz))).differentiableAt (by simp)
      exact h2.comp z (differentiableAt_id.const_smul t)
    rcases d with j | j
    · rw [wd_inl, dz_congr e, dz_const_mul _ dH, dz_def, fd, fd, List.length_cons, wd_inl]
      simp only [dz_def (g := wd D g)]; ring
    · rw [wd_inr, dzbar_congr e, dzbar_const_mul _ dH, dzbar_def, fd, fd, List.length_cons,
        wd_inr]
      simp only [dzbar_def (g := wd D g)]; ring

/-- `t_k = 1 - 1/(k+2)`. -/
def dil (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

theorem dil_mem (k : ℕ) : 1 / 2 ≤ dil k ∧ dil k < 1 := by
  have _h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> simp only [dil] <;> linarith

theorem tendsto_dil : Tendsto dil atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have h2 : Tendsto dil atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1
  simpa using h2

theorem allNull_dilate {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) :
    AllNull (UnifNull atTop) fun k z ↦ g (dil k • z) - g z := by
  have hg' := hg.mono subset_closure
  have h0 (k : ℕ) : 0 < dil k := by linarith [(dil_mem k).1]
  have hmem (k : ℕ) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :=
    smul_mem_domBall (h0 k) (dil_mem k).2 hz
  have cd (k : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ g (dil k • z)) (dom (rhoBall n)) :=
    hg'.comp (contDiff_const_smul (dil k)).contDiffOn fun z hz ↦ hmem k hz
  refine ⟨fun k ↦ (cd k).sub hg', fun D ↦ ?_⟩
  obtain ⟨G, hG, e⟩ := exists_wd_ext hg D
  obtain ⟨M, hM⟩ := isCompact_closure_domBall.exists_bound_of_continuousOn hG.continuousOn
  have huc := isCompact_closure_domBall.uniformContinuousOn_of_continuous hG.continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
  have t1 : Tendsto (fun k ↦ |dil k ^ D.length - 1| * M) atTop (𝓝 0) := by
    have := (((tendsto_dil.pow D.length).sub_const 1).abs).mul_const M
    simpa using this
  have t2 : Tendsto (fun k ↦ 1 - dil k) atTop (𝓝 0) := by
    simpa using tendsto_dil.const_sub 1
  filter_upwards [t1.eventually_lt_const (by positivity : 0 < ε / 2),
    t2.eventually_lt_const hδ] with k hk1 hk2 z hz
  have hz' := hmem k hz
  rw [wd_sub isOpen_domBall (cd k) hg' D hz]
  beta_reduce
  rw [wd_dilate hg' (h0 k) (dil_mem k).2 D hz, ← e hz]
  beta_reduce
  rw [← e hz']
  have hn : ‖z‖ ≤ 1 := by
    have := norm_sq_le_nsq z
    have := mem_domBall.1 hz
    nlinarith [norm_nonneg z]
  have h1 : ‖G (dil k • z) - G z‖ < ε / 2 := by
    rw [← dist_eq_norm]
    refine hd _ (subset_closure hz') _ (subset_closure hz) ?_
    have : dil k • z - z = (dil k - 1) • z := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [(dil_mem k).2])]
    nlinarith [(dil_mem k).2, norm_nonneg z]
  have h2 : ‖((dil k : ℂ) ^ D.length - 1) * G (dil k • z)‖ ≤ |dil k ^ D.length - 1| * M := by
    rw [norm_mul]
    refine mul_le_mul (le_of_eq ?_) (hM _ (subset_closure hz')) (norm_nonneg _) (abs_nonneg _)
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  calc _ = ‖((dil k : ℂ) ^ D.length - 1) * G (dil k • z) + (G (dil k • z) - G z)‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

/-- A test function supported in `|z| < 2` that agrees on the ball with the dilation of `g`. -/
theorem exists_test_eq {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) (k : ℕ) :
    ∃ h, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ {z | nsq z < 4} ∧
      EqOn h (fun z ↦ g (dil k • z)) (dom (rhoBall n)) := by
  obtain ⟨t1, t2⟩ := dil_mem k
  set t := dil k
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : 1 / 4 ≤ t ^ 2 := by nlinarith
  -- `1 < b < 1/t² ≤ 4`
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℝ, 1 < b ∧ t ^ 2 * b < 1 := by
    obtain ⟨b, h1, h2⟩ := exists_between ((one_lt_inv₀ (by positivity)).2 ht2)
    refine ⟨b, h1, ?_⟩
    calc _ < t ^ 2 * (t ^ 2)⁻¹ := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hb4 : b < 4 := by nlinarith
  set χ : (Fin n → ℂ) → ℝ := fun z ↦ Real.smoothTransition ((b - nsq z) / (b - 1))
  have cχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_nsq).div_const _)
  have χ0 (z) (hz : b ≤ nsq z) : χ z = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have χ1 (z) (hz : nsq z ≤ 1) : χ z = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have cn := (contDiff_nsq (n := n) (m := 0)).continuous
  have hsupp : tsupport (fun z ↦ (χ z : ℂ) * g (t • z)) ⊆ {z | nsq z ≤ b} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le cn continuous_const)
    by_contra h
    exact hz (by simp [χ0 z (not_le.1 h).le])
  refine ⟨fun z ↦ (χ z : ℂ) * g (t • z), contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    (isCompact_nsq_le b).of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans fun z (hz : nsq z ≤ b) ↦ hz.trans_lt hb4, fun z hz ↦ ?_⟩
  · by_cases hz : t ^ 2 * nsq z < 1
    · have hm : t • z ∈ dom (rhoBall n) := by rw [mem_domBall, nsq_smul]; exact hz
      have h1 : ContDiffAt ℝ ∞ g (t • z) :=
        (hg.mono subset_closure).contDiffAt (isOpen_domBall.mem_nhds hm)
      exact (Complex.ofRealCLM.contDiff.comp cχ).contDiffAt.mul
        (h1.comp z (contDiff_const_smul t).contDiffAt)
    · have hbz : b < nsq z := by nlinarith
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const cn).mem_nhds hbz] with w hw
      rw [χ0 w (le_of_lt hw)]; simp
  · simp [χ1 z (mem_domBall.1 hz).le]

/-! ### The approximation theorem -/

theorem exists_polyFun_approx {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) :
    ∃ p : ℕ → (Fin n → ℂ) → ℂ, (∀ k, IsPolyFun (p k)) ∧
      AllNull (UnifNull atTop) fun k z ↦ p k z - g z := by
  choose h ch hh hs he using exists_test_eq hg
  have H (k : ℕ) : ∃ m, ∀ D ∈ (List.finite_length_le (Fin n ⊕ Fin n) k).toFinset,
      ∀ z ∈ dom (rhoBall n),
        ‖wd D (fun z ↦ conv (h k) (landau m) z - h k z) z‖ ≤ 1 / ((k : ℝ) + 1) :=
    ((Filter.eventually_all_finset _).2 fun D _ ↦
      (allNull_conv_landau (ch k) (hh k) (hs k)).null D _ Nat.one_div_pos_of_nat).exists
  choose m hm using H
  have hp (k : ℕ) : IsPolyFun (conv (h k) (landau (m k))) :=
    isPolyFun_conv (isPolyFun_landau _) (ch k).continuous (hh k)
  refine ⟨fun k ↦ conv (h k) (landau (m k)), hp, ?_⟩
  have hQ := isNullClass_unif (n := n) (atTop : Filter ℕ)
  have h1 : AllNull (UnifNull atTop) fun k z ↦ conv (h k) (landau (m k)) z - h k z := by
    refine ⟨fun k ↦ ((hp k).contDiff.sub (ch k)).contDiffOn, fun D ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop D.length,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with k hk1 hk2 z hz
    exact (hm k D (by simpa using hk1) z hz).trans hk2.le
  exact (h1.add hQ (allNull_dilate hg)).congr hQ fun k z hz ↦ by
    simp only [he k hz]; ring

/-- **(R5)**: a form smooth on the closed ball is the limit of polynomial forms, uniformly on the
ball with all derivatives. -/
theorem exists_poly_approx_smooth {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p : ℕ → Form n, (∀ k, IsPoly (p k)) ∧ (∀ J, f J = 0 → ∀ k, p k J = 0) ∧
      ∀ J, AllNull (UnifNull atTop) fun k z ↦ p k J z - f J z := by
  classical
  have H (J : Finset (Fin n)) : ∃ p : ℕ → (Fin n → ℂ) → ℂ, (∀ k, IsPolyFun (p k)) ∧
      (f J = 0 → ∀ k, p k = 0) ∧ AllNull (UnifNull atTop) fun k z ↦ p k z - f J z := by
    by_cases h : f J = 0
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ .const 0, fun _ _ ↦ rfl, ?_⟩
      obtain ⟨p, -, hp⟩ := exists_polyFun_approx (hf J)
      exact (hp.zero (isNullClass_unif _)).congr (isNullClass_unif _) fun k z _ ↦ by simp [h]
    · obtain ⟨p, h1, h2⟩ := exists_polyFun_approx (hf J)
      exact ⟨p, h1, fun h' ↦ absurd h' h, h2⟩
  choose p h1 h2 h3 using H
  exact ⟨fun k J ↦ p J k, fun k ↦ isPoly_iff.2 fun J ↦ h1 J k, fun J hJ k ↦ h2 J hJ k, h3⟩

/-- For functions continuous on the closed ball, `UnifNull` gives the bound on the closed ball. -/
theorem UnifNull.eventually_closure {ι : Type*} {l : Filter ι} {a : ι → (Fin n → ℂ) → ℂ}
    (ha : UnifNull l a) (ca : ∀ i, ContinuousOn (a i) (closure (dom (rhoBall n)))) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in l, ∀ z ∈ closure (dom (rhoBall n)), ‖a i z‖ ≤ ε :=
  (ha ε hε).mono fun i hi _ hz ↦ le_on_closure hi (ca i).norm continuousOn_const hz

end CH
