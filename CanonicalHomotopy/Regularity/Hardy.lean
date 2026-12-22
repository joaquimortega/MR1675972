/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Calculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Regularity in the ball: two weighted integral identities

With `r = 1 - |z|²` and `s > 1`, integration by parts gives
`∫ r^s |∂̄_j v|² = ∫ r^s |∂_j v|² - s ∫ r^{s-1} (z_j∂_j v - z̄_j∂̄_j v) v̄`, and Hardy's inequality
`∫ r^{s-2} |v|² ≤ C ∫ r^s (|v|² + |(E + Ē) v|²)` for `s ≥ 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {g h v : (Fin n → ℂ) → ℂ} {s : ℝ}

/-! ### The weight -/

/-- The function `max (1 - |z|²) 0`. -/
def rp (z : Fin n → ℂ) : ℝ := max (-rhoBall n z) 0

theorem continuous_rp : Continuous (rp (n := n)) :=
  (contDiff_rhoBall n).continuous.neg.max continuous_const

theorem rp_nonneg (z : Fin n → ℂ) : 0 ≤ rp z := le_max_right _ _

theorem rp_of_mem {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) : rp z = -rhoBall n z :=
  max_eq_left (by have : rhoBall n z < 0 := hz; linarith)

theorem rp_of_notMem {z : Fin n → ℂ} (hz : z ∉ dom (rhoBall n)) : rp z = 0 :=
  max_eq_right (by have : ¬ rhoBall n z < 0 := hz; linarith)

theorem rp_pos {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) : 0 < rp z := by
  rw [rp_of_mem hz]; have : rhoBall n z < 0 := hz; linarith

theorem rp_le_one (z : Fin n → ℂ) : rp z ≤ 1 := by
  refine max_le ?_ zero_le_one
  have : 0 ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [rhoBall]; linarith

/-- The function `|z|²`. -/
def nsq (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

/-- `|z|²` is nonnegative. -/
theorem nsq_nonneg (z : Fin n → ℂ) : 0 ≤ nsq z := Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `‖z‖² ≤ |z|²`: the sup norm is at most the Euclidean norm. -/
theorem norm_sq_le_nsq (z : Fin n → ℂ) : ‖z‖ ^ 2 ≤ nsq z := by
  have h : ‖z‖ ≤ √(nsq z) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun j ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  calc _ ≤ √(nsq z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (nsq_nonneg z)

/-- The closed balls `{|z|² ≤ R}` are compact. -/
theorem isCompact_nsq_le (R : ℝ) : IsCompact {z : Fin n → ℂ | nsq z ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by unfold nsq; fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := 0) (r := √R)).subset fun z hz ↦ ?_)
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((norm_sq_le_nsq z).trans hz)

/-- The closed ball, `{|z|² ≤ 1}`. -/
def cball (n : ℕ) : Set (Fin n → ℂ) := {z | rhoBall n z ≤ 0}

theorem isCompact_cball : IsCompact (cball n) := by
  have : cball n = {z | nsq z ≤ 1} := Set.ext fun _ ↦ sub_nonpos
  rw [this]; exact isCompact_nsq_le 1

theorem ball_subset : dom (rhoBall n) ⊆ cball n :=
  fun z (hz : rhoBall n z < 0) ↦ show rhoBall n z ≤ 0 from hz.le

theorem volume_ball_lt_top : volume (dom (rhoBall n)) < ⊤ :=
  (measure_mono ball_subset).trans_lt isCompact_cball.measure_lt_top

/-- A continuous function is integrable on the ball with a nonnegative power of the weight. -/
theorem integrableOn_rp_mul (hs : 0 ≤ s) (hg : Continuous g) :
    IntegrableOn (fun z ↦ ((rp z ^ s : ℝ) : ℂ) * g z) (dom (rhoBall n)) :=
  (((Complex.continuous_ofReal.comp (continuous_rp.rpow_const fun _ ↦ .inr hs)).mul
    hg).continuousOn.integrableOn_compact isCompact_cball).mono_set ball_subset

/-! ### Weighted `L²` integrals -/

/-- `∫ r^s |g|²` over the ball. -/
def E2 (s : ℝ) (g : (Fin n → ℂ) → ℂ) : ℝ := ∫ z in dom (rhoBall n), rp z ^ s * ‖g z‖ ^ 2

theorem integrableOn_E2 (hs : 0 ≤ s) (hg : Continuous g) :
    IntegrableOn (fun z ↦ rp z ^ s * ‖g z‖ ^ 2) (dom (rhoBall n)) :=
  (((continuous_rp.rpow_const fun _ ↦ .inr hs).mul
    (hg.norm.pow 2)).continuousOn.integrableOn_compact isCompact_cball).mono_set ball_subset

theorem E2_nonneg (s : ℝ) (g : (Fin n → ℂ) → ℂ) : 0 ≤ E2 s g :=
  integral_nonneg fun z ↦ mul_nonneg (Real.rpow_nonneg (rp_nonneg z) _) (by positivity)

theorem E2_mono {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hg : Continuous g) : E2 t g ≤ E2 s g :=
  setIntegral_mono_on (integrableOn_E2 (hs.trans hst) hg) (integrableOn_E2 hs hg)
    measurableSet_domBall fun z hz ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (rp_pos hz) (rp_le_one z) hst) (by positivity)

theorem E2_add_le (hs : 0 ≤ s) (hg : Continuous g) (hh : Continuous h) :
    E2 s (fun z ↦ g z + h z) ≤ 2 * E2 s g + 2 * E2 s h := by
  simp only [E2, ← integral_const_mul]
  rw [← integral_add ((integrableOn_E2 hs hg).const_mul 2) ((integrableOn_E2 hs hh).const_mul 2)]
  refine setIntegral_mono_on (integrableOn_E2 hs (hg.add hh))
    (((integrableOn_E2 hs hg).const_mul 2).add ((integrableOn_E2 hs hh).const_mul 2))
    measurableSet_domBall fun z _ ↦ ?_
  have h1 : ‖g z + h z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖h z‖ ^ 2 := by
    nlinarith [norm_add_le (g z) (h z), norm_nonneg (g z + h z), sq_nonneg (‖g z‖ - ‖h z‖)]
  have h2 := Real.rpow_nonneg (rp_nonneg z) s
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem E2_const_mul (c : ℂ) (g : (Fin n → ℂ) → ℂ) :
    E2 s (fun z ↦ c * g z) = ‖c‖ ^ 2 * E2 s g := by
  rw [E2, E2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [norm_mul]; ring

/-- `∫ r^s |a g|² ≤ ∫ r^s |g|²` when `|a| ≤ 1` on the ball. -/
theorem E2_mul_le {a : (Fin n → ℂ) → ℂ} (hs : 0 ≤ s) (ha : Continuous a) (hg : Continuous g)
    (h1 : ∀ z ∈ dom (rhoBall n), ‖a z‖ ≤ 1) : E2 s (fun z ↦ a z * g z) ≤ E2 s g := by
  refine setIntegral_mono_on (integrableOn_E2 hs (ha.mul hg)) (integrableOn_E2 hs hg)
    measurableSet_domBall fun z hz ↦
      mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (rp_nonneg z) _)
  rw [norm_mul, mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (h1 z hz))

/-! ### Integration by parts -/

theorem fderiv_rhoBall (z w : Fin n → ℂ) :
    fderiv ℝ (rhoBall n) z w = ∑ j, 2 * (conj (z j) * w j).re := by
  have h (j : Fin n) : HasFDerivAt (fun z : Fin n → ℂ ↦ ‖z j‖ ^ 2) _ z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).hasFDerivAt).norm_sq
  have := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h j).sub_const 1
  change fderiv ℝ (fun z ↦ ∑ j, ‖z j‖ ^ 2 - 1) z w = _
  rw [this.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.inner]; ring

theorem fderiv_rhoBall_one (z : Fin n → ℂ) (j : Fin n) :
    fderiv ℝ (rhoBall n) z (Pi.single j 1) = 2 * (z j).re := by
  rw [fderiv_rhoBall, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

theorem fderiv_rhoBall_I (z : Fin n → ℂ) (j : Fin n) :
    fderiv ℝ (rhoBall n) z (Pi.single j Complex.I) = 2 * (z j).im := by
  rw [fderiv_rhoBall, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

theorem hasDerivAt_max_rpow (hs : 1 < s) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ s) (s * max x 0 ^ (s - 1)) x := by
  have h0 : (0 : ℝ) ^ (s - 1) = 0 := Real.zero_rpow (by linarith)
  have h0' : (0 : ℝ) ^ s = 0 := Real.zero_rpow (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, h0, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_right (le_of_lt hy), h0']
  · rw [max_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · rw [h0, mul_zero]
      refine (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr (fun y hy ↦ ?_) ?_
      · rw [max_eq_right hy, h0']
      · rw [max_self, h0']
    · refine (Real.hasDerivAt_rpow_const (.inr hs.le)).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · rw [max_eq_left hy]
      · rw [max_self]
  · rw [max_eq_left hx.le]
    refine (Real.hasDerivAt_rpow_const (.inl hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- The weight `r^s` is `C¹` for `s > 1`. -/
theorem hasFDerivAt_rp_rpow (hs : 1 < s) (z : Fin n → ℂ) :
    HasFDerivAt (fun w ↦ rp w ^ s) (-(s * rp z ^ (s - 1)) • fderiv ℝ (rhoBall n) z) z := by
  have h0 := ((contDiff_rhoBall n).differentiable (by simp) z).hasFDerivAt
  refine ((hasDerivAt_max_rpow hs (-rhoBall n z)).comp_hasFDerivAt z h0.neg).congr_fderiv ?_
  ext w; simp [rp]

theorem contDiff_rp_rpow (hs : 1 < s) : ContDiff ℝ 1 (fun w : Fin n → ℂ ↦ rp w ^ s) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_rp_rpow hs z).differentiableAt, ?_⟩
  have : fderiv ℝ (fun w : Fin n → ℂ ↦ rp w ^ s) =
      fun z ↦ -(s * rp z ^ (s - 1)) • fderiv ℝ (rhoBall n) z :=
    funext fun z ↦ (hasFDerivAt_rp_rpow hs z).fderiv
  rw [this]
  exact ((continuous_const.mul (continuous_rp.rpow_const fun _ ↦ .inr (by linarith))).neg).smul
    ((contDiff_rhoBall n).continuous_fderiv (by simp))

/-- The integral of a derivative of `r^s h` vanishes. -/
theorem integral_fderiv_rp_mul (hs : 1 < s) (hh : ContDiff ℝ 1 h) (w : Fin n → ℂ) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * fderiv ℝ h z w =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) *
        (fderiv ℝ (rhoBall n) z w * h z) := by
  have hw := contDiff_rp_rpow (n := n) hs
  have hF : ContDiff ℝ 1 (fun z ↦ ((rp z ^ s : ℝ) : ℂ) * h z) :=
    (Complex.ofRealCLM.contDiff.comp hw).mul hh
  have hz0 {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) (hz : z ∉ dom (rhoBall n)) : rp z ^ t = 0 := by
    rw [rp_of_notMem hz, Real.zero_rpow ht.ne']
  have hc : HasCompactSupport (fun z ↦ ((rp z ^ s : ℝ) : ℂ) * h z) :=
    HasCompactSupport.intro isCompact_cball fun z hz ↦ by
      rw [hz0 (by linarith) z fun h ↦ hz (ball_subset h)]; simp
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hF hc w
  have hd (z : Fin n → ℂ) : fderiv ℝ (fun z ↦ ((rp z ^ s : ℝ) : ℂ) * h z) z w =
      ((rp z ^ s : ℝ) : ℂ) * fderiv ℝ h z w -
        s * (((rp z ^ (s - 1) : ℝ) : ℂ) * (fderiv ℝ (rhoBall n) z w * h z)) := by
    have e := (Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_rp_rpow hs z)).mul
      (hh.differentiable (by simp) z).hasFDerivAt
    have e' : HasFDerivAt (fun z ↦ ((rp z ^ s : ℝ) : ℂ) * h z) _ z := e
    rw [e'.fderiv]
    simp; ring
  have i1 : Continuous fun z ↦ fderiv ℝ h z w :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have i2 : Continuous fun z ↦ ((fderiv ℝ (rhoBall n) z w : ℝ) : ℂ) * h z :=
    (Complex.continuous_ofReal.comp (((contDiff_rhoBall n).continuous_fderiv
      (by simp)).clm_apply continuous_const)).mul hh.continuous
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := dom (rhoBall n))] at h0
  · simp only [hd] at h0
    rw [integral_sub (integrableOn_rp_mul (by linarith) i1)
      ((integrableOn_rp_mul (by linarith) i2).const_mul _), integral_const_mul] at h0
    exact sub_eq_zero.1 h0
  · intro z hz
    rw [hd, hz0 (by linarith) z hz, hz0 (by linarith) z hz]; simp

theorem integral_rp_dz (hs : 1 < s) (hh : ContDiff ℝ 1 h) (j : Fin n) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * dz j h z =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (conj (z j) * h z) := by
  have c (w : Fin n → ℂ) : Continuous fun z ↦ fderiv ℝ h z w :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have d (w : Fin n → ℂ) : Continuous fun z ↦ ((fderiv ℝ (rhoBall n) z w : ℝ) : ℂ) * h z :=
    (Complex.continuous_ofReal.comp (((contDiff_rhoBall n).continuous_fderiv
      (by simp)).clm_apply continuous_const)).mul hh.continuous
  have a1 := integral_fderiv_rp_mul hs hh (Pi.single j 1)
  have a2 := integral_fderiv_rp_mul hs hh (Pi.single j Complex.I)
  have e1 : ∀ z : Fin n → ℂ, ((rp z ^ s : ℝ) : ℂ) * dz j h z =
      2⁻¹ * (((rp z ^ s : ℝ) : ℂ) * fderiv ℝ h z (Pi.single j 1)) -
        Complex.I / 2 * (((rp z ^ s : ℝ) : ℂ) * fderiv ℝ h z (Pi.single j Complex.I)) :=
    fun z ↦ by rw [dz_def]; ring
  have e2 : ∀ z : Fin n → ℂ, ((rp z ^ (s - 1) : ℝ) : ℂ) * (conj (z j) * h z) =
      2⁻¹ * (((rp z ^ (s - 1) : ℝ) : ℂ) * (fderiv ℝ (rhoBall n) z (Pi.single j 1) * h z)) -
        Complex.I / 2 * (((rp z ^ (s - 1) : ℝ) : ℂ) *
          (fderiv ℝ (rhoBall n) z (Pi.single j Complex.I) * h z)) := fun z ↦ by
    rw [fderiv_rhoBall_one, fderiv_rhoBall_I, RCLike.conj_eq_re_sub_im]; simp; ring
  simp only [e1, e2]
  rw [integral_sub ((integrableOn_rp_mul (by linarith) (c _)).const_mul _)
      ((integrableOn_rp_mul (by linarith) (c _)).const_mul _),
    integral_sub ((integrableOn_rp_mul (by linarith) (d _)).const_mul _)
      ((integrableOn_rp_mul (by linarith) (d _)).const_mul _)]
  simp only [integral_const_mul, a1, a2]
  ring

theorem integral_rp_dzbar (hs : 1 < s) (hh : ContDiff ℝ 1 h) (j : Fin n) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * dzbar j h z =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (z j * h z) := by
  have hc : ContDiff ℝ 1 (fun z ↦ conj (h z)) := Complex.conjCLE.contDiff.comp hh
  have := congrArg conj (integral_rp_dz hs hc j)
  rw [map_mul, ← integral_conj, ← integral_conj, Complex.conj_ofReal] at this
  simpa only [map_mul, Complex.conj_ofReal, Complex.conj_conj,
    dz_conj] using this

/-! ### Comparison of `∂̄_j` and `∂_j` -/

/-- **(R2)**: `∫ r^s |∂̄_j v|² = ∫ r^s |∂_j v|² - s ∫ r^{s-1} (z_j∂_j v - z̄_j∂̄_j v) v̄`. -/
theorem integral_dzbar_sq (hs : 1 < s) (hv : ContDiff ℝ ∞ v) (j : Fin n) :
    ((E2 s (dzbar j v) : ℝ) : ℂ) = (E2 s (dz j v) : ℝ) -
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (rot j v z * conj (v z)) := by
  have hv1 : ContDiff ℝ 1 fun z ↦ conj (v z) :=
    Complex.conjCLE.contDiff.comp (contDiff_infty.1 hv 1)
  have dv1 := hv1.differentiable (by simp)
  have h1 := contDiff_infty_dz j hv
  have h2 := contDiff_infty_dzbar j hv
  have k1 : ContDiff ℝ 1 fun z ↦ dzbar j v z * conj (v z) := (contDiff_infty.1 h2 1).mul hv1
  have k2 : ContDiff ℝ 1 fun z ↦ dz j v z * conj (v z) := (contDiff_infty.1 h1 1).mul hv1
  have a1 := integral_rp_dz hs k1 j
  have a2 := integral_rp_dzbar hs k2 j
  have c1 : Continuous fun z ↦ dz j (dzbar j v) z * conj (v z) :=
    (contDiff_infty_dz j h2).continuous.mul hv1.continuous
  have c2 : Continuous fun z ↦ dzbar j v z * conj (dzbar j v z) :=
    h2.continuous.mul (Complex.continuous_conj.comp h2.continuous)
  have c3 : Continuous fun z ↦ dz j v z * conj (dz j v z) :=
    h1.continuous.mul (Complex.continuous_conj.comp h1.continuous)
  have hs0 : 0 ≤ s := by linarith
  have e1 : ∀ z, ((rp z ^ s : ℝ) : ℂ) * dz j (fun z ↦ dzbar j v z * conj (v z)) z =
      ((rp z ^ s : ℝ) : ℂ) * (dz j (dzbar j v) z * conj (v z)) +
        ((rp z ^ s : ℝ) : ℂ) * (dzbar j v z * conj (dzbar j v z)) := fun z ↦ by
    rw [dz_mul (h2.differentiable (by simp) z) (dv1 z), dz_conj]; ring
  have e2 : ∀ z, ((rp z ^ s : ℝ) : ℂ) * dzbar j (fun z ↦ dz j v z * conj (v z)) z =
      ((rp z ^ s : ℝ) : ℂ) * (dz j (dzbar j v) z * conj (v z)) +
        ((rp z ^ s : ℝ) : ℂ) * (dz j v z * conj (dz j v z)) := fun z ↦ by
    rw [dzbar_mul (h1.differentiable (by simp) z) (dv1 z), dzbar_conj,
      dz_dzbar_comm (contDiffAt_two hv z)]; ring
  have E (g : (Fin n → ℂ) → ℂ) : ((E2 s g : ℝ) : ℂ) =
      ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * (g z * conj (g z)) := by
    rw [E2, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp only [e1, e2] at a1 a2
  rw [integral_add (integrableOn_rp_mul hs0 c1) (integrableOn_rp_mul hs0 c2), ← E] at a1
  rw [integral_add (integrableOn_rp_mul hs0 c1) (integrableOn_rp_mul hs0 c3), ← E] at a2
  have c4 : Continuous fun z ↦ z j * (dz j v z * conj (v z)) :=
    (continuous_apply j).mul k2.continuous
  have c5 : Continuous fun z : Fin n → ℂ ↦ conj (z j) * (dzbar j v z * conj (v z)) :=
    (Complex.continuous_conj.comp (continuous_apply j)).mul k1.continuous
  have e3 : ∀ z, ((rp z ^ (s - 1) : ℝ) : ℂ) * (rot j v z * conj (v z)) =
      ((rp z ^ (s - 1) : ℝ) : ℂ) * (z j * (dz j v z * conj (v z))) -
        ((rp z ^ (s - 1) : ℝ) : ℂ) * (conj (z j) * (dzbar j v z * conj (v z))) := fun z ↦ by
    simp only [rot]; ring
  simp only [e3]
  rw [integral_sub (integrableOn_rp_mul (by linarith) c4) (integrableOn_rp_mul (by linarith) c5)]
  linear_combination a1 - a2

/-- `∫ r^s |∂̄_j v|² ≤ ∫ r^s |∂_j v|² + s/2 ∫ r^{s-1} (|L_j v|² + |v|²)`. -/
theorem E2_dzbar_le (hs : 1 < s) (hv : ContDiff ℝ ∞ v) (j : Fin n) :
    E2 s (dzbar j v) ≤ E2 s (dz j v) + s / 2 * (E2 (s - 1) (rot j v) + E2 (s - 1) v) := by
  have h := integral_dzbar_sq hs hv j
  have hr := (contDiff_rot j hv).continuous
  have i1 := integrableOn_E2 (s := s - 1) (by linarith) hr
  have i2 := integrableOn_E2 (s := s - 1) (by linarith) hv.continuous
  have b : ‖∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (rot j v z * conj (v z))‖ ≤
      1 / 2 * (E2 (s - 1) (rot j v) + E2 (s - 1) v) := by
    rw [E2, E2, ← integral_add i1 i2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((i1.add i2).const_mul _) (.of_forall fun z ↦ ?_)
    have hr := Real.rpow_nonneg (rp_nonneg z) (s - 1)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, RCLike.norm_conj]
    nlinarith [mul_nonneg hr (sq_nonneg (‖rot j v z‖ - ‖v z‖))]
  have h' : E2 s (dzbar j v) - E2 s (dz j v) ≤ s * (1 / 2 * (E2 (s - 1) (rot j v) +
      E2 (s - 1) v)) := by
    calc _ ≤ ‖((E2 s (dzbar j v) - E2 s (dz j v) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real]; exact le_abs_self _
      _ = s * ‖∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) *
            (rot j v z * conj (v z))‖ := by
          rw [Complex.ofReal_sub, h, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by linarith)
  linarith

/-! ### The Hardy inequality -/

/-- The radial derivative `(E + Ē)v = x·∇v`. -/
def radial (v : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j, (z j * dz j v z + conj (z j) * dzbar j v z)

theorem contDiff_radial (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (radial v) :=
  ContDiff.sum fun j _ ↦ ((contDiff_apply ℝ (fun _ ↦ ℂ) j).mul (contDiff_infty_dz j hv)).add
    ((contDiff_conj_coord j).mul (contDiff_infty_dzbar j hv))

/-- `s ∫ r^{s-1} |z|² h = ∫ r^s (n h + ½ (E + Ē)h)`. -/
theorem integral_radial (hs : 1 < s) (hh : ContDiff ℝ ∞ h) :
    2 * s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * ((∑ j, ‖z j‖ ^ 2 : ℝ) * h z) =
      ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * (2 * n * h z + radial h z) := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 ≤ s - 1 := by linarith
  have k1 (j : Fin n) : ContDiff ℝ ∞ fun z : Fin n → ℂ ↦ z j * h z :=
    (contDiff_apply ℝ (fun _ ↦ ℂ) j).mul hh
  have k2 (j : Fin n) : ContDiff ℝ ∞ fun z : Fin n → ℂ ↦ conj (z j) * h z :=
    (contDiff_conj_coord j).mul hh
  have a (j : Fin n) := congrArg₂ (· + ·) (integral_rp_dz hs (contDiff_infty.1 (k1 j) 1) j)
    (integral_rp_dzbar hs (contDiff_infty.1 (k2 j) 1) j)
  have b (j : Fin n) : ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) *
        (dz j (fun z ↦ z j * h z) z + dzbar j (fun z ↦ conj (z j) * h z) z) =
      ∫ z in dom (rhoBall n), 2 * s * (((rp z ^ (s - 1) : ℝ) : ℂ) *
        (z j * conj (z j) * h z)) := by
    have := a j
    rw [← integral_add (integrableOn_rp_mul hs0 (contDiff_infty_dz j (k1 j)).continuous)
      (integrableOn_rp_mul hs0 (contDiff_infty_dzbar j (k2 j)).continuous)] at this
    simp only [← mul_add] at this
    rw [this, integral_const_mul, mul_assoc 2, two_mul, mul_add]
    congr 3
    all_goals ext z; ring
  have c : ∑ j, ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) *
        (dz j (fun z ↦ z j * h z) z + dzbar j (fun z ↦ conj (z j) * h z) z) =
      ∑ j, ∫ z in dom (rhoBall n), 2 * s * (((rp z ^ (s - 1) : ℝ) : ℂ) *
        (z j * conj (z j) * h z)) := Finset.sum_congr rfl fun j _ ↦ b j
  rw [← integral_finsetSum _ fun j _ ↦ integrableOn_rp_mul hs0
      ((contDiff_infty_dz j (k1 j)).add (contDiff_infty_dzbar j (k2 j))).continuous,
    ← integral_finsetSum _ fun j _ ↦ (integrableOn_rp_mul hs1
      (((contDiff_apply ℝ (fun _ ↦ ℂ) j).mul
        (contDiff_conj_coord j)).mul hh).continuous).const_mul _] at c
  rw [← integral_const_mul]
  refine Eq.trans (integral_congr_ae (.of_forall fun z ↦ ?_))
    (c.symm.trans (integral_congr_ae (.of_forall fun z ↦ ?_)))
  · simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Finset.mul_sum, ← Finset.sum_mul]
    push_cast; ring
  · have d := hh.differentiable (by simp) z
    have d1 (j : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w j) z :=
      differentiableAt_apply j z
    have d2 (j : Fin n) := (contDiff_conj_coord (m := 1) j).differentiable (by simp) z
    simp only [dz_mul (d1 _) d, dzbar_mul (d2 _) d, dz_coord, dzbar_conj_coord, ite_true,
      ← Finset.mul_sum, radial]
    congr 1
    simp only [one_mul, add_add_add_comm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem radial_normSq (hv : ContDiff ℝ ∞ v) (z : Fin n → ℂ) :
    radial (fun z ↦ v z * conj (v z)) z = (2 * (radial v z * conj (v z)).re : ℝ) := by
  have d := hv.differentiable (by simp) z
  have d' : DifferentiableAt ℝ (fun z ↦ conj (v z)) z :=
    (Complex.conjCLE.contDiff.comp hv).differentiable (by simp) z
  have : radial (fun z ↦ v z * conj (v z)) z =
      radial v z * conj (v z) + conj (radial v z * conj (v z)) := by
    simp only [radial, map_mul, map_sum, map_add, Complex.conj_conj, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dz_mul d d', dzbar_mul d d', dz_conj, dzbar_conj]; ring
  rw [this, Complex.add_conj]

/-- `r^t Re((E + Ē)v · v̄)` is integrable on the ball. -/
theorem integrableOn_rp_mul_radial {t : ℝ} (ht : 0 ≤ t) (hv : ContDiff ℝ ∞ v) :
    IntegrableOn (fun z ↦ rp z ^ t * (radial v z * conj (v z)).re) (dom (rhoBall n)) := by
  have := (integrableOn_rp_mul ht ((contDiff_radial hv).continuous.mul
    (Complex.continuous_conj.comp hv.continuous))).re
  refine this.congr (.of_forall fun z ↦ ?_)
  simp

/-- The Hardy identity `t ∫ r^{t-1}|v|² = (n + t) ∫ r^t |v|² + Re ∫ r^t v̄ (E + Ē)v`. -/
theorem hardy_identity {t : ℝ} (ht : 1 < t) (hv : ContDiff ℝ ∞ v) :
    t * E2 (t - 1) v = (n + t) * E2 t v +
      ∫ z in dom (rhoBall n), rp z ^ t * (radial v z * conj (v z)).re := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ t - 1 := by linarith
  have hc : ContDiff ℝ ∞ fun z ↦ v z * conj (v z) := hv.mul (Complex.conjCLE.contDiff.comp hv)
  have h := integral_radial ht hc
  have i3 := integrableOn_rp_mul_radial ht0 hv
  have e1 : ∀ z ∈ dom (rhoBall n), ((rp z ^ (t - 1) : ℝ) : ℂ) *
      ((∑ j, ‖z j‖ ^ 2 : ℝ) * (v z * conj (v z))) =
        ((rp z ^ (t - 1) * ‖v z‖ ^ 2 - rp z ^ t * ‖v z‖ ^ 2 : ℝ) : ℂ) := fun z hz ↦ by
    have hr : rp z ^ t = rp z ^ (t - 1) * rp z := by
      rw [← Real.rpow_add_one (rp_pos hz).ne', sub_add_cancel]
    have : ∑ j, ‖z j‖ ^ 2 = 1 - rp z := by rw [rp_of_mem hz, rhoBall]; ring
    rw [this, hr, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have e2 : ∀ z, ((rp z ^ t : ℝ) : ℂ) * (2 * n * (v z * conj (v z)) +
      radial (fun z ↦ v z * conj (v z)) z) = ((2 * n * (rp z ^ t * ‖v z‖ ^ 2) +
        2 * (rp z ^ t * (radial v z * conj (v z)).re) : ℝ) : ℂ) := fun z ↦ by
    rw [radial_normSq hv, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_domBall e1] at h
  simp only [e2] at h
  rw [integral_complex_ofReal, integral_complex_ofReal,
    integral_sub (integrableOn_E2 ht1 hv.continuous) (integrableOn_E2 ht0 hv.continuous),
    integral_add ((integrableOn_E2 ht0 hv.continuous).const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul] at h
  have h' : 2 * t * (E2 (t - 1) v - E2 t v) = 2 * n * E2 t v +
      2 * ∫ z in dom (rhoBall n), rp z ^ t * (radial v z * conj (v z)).re := by
    exact_mod_cast h
  linarith

/-- The pointwise inequality behind Hardy's, with `a = s - 1`, `x = r^{s-2}`, `ρ = r`,
`R = |(E + Ē)v|`, `V = |v|` and `P = Re((E + Ē)v · v̄)`. -/
private theorem hardy_pointwise {a m x ρ R V P : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hρ : 0 ≤ ρ)
    (hP : P ≤ R * V) :
    a * ((m + a) * (x * ρ * V ^ 2) + x * ρ * P) ≤
      a ^ 2 / 2 * (x * V ^ 2) + ((m + a) ^ 2 * (x * ρ ^ 2 * V ^ 2) + x * ρ ^ 2 * R ^ 2) := by
  have b' := mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg ha hx) hρ)
  nlinarith [mul_nonneg hx (sq_nonneg (a / 2 * V - (m + a) * ρ * V)),
    mul_nonneg hx (sq_nonneg (a / 2 * V - ρ * R))]

/-- Hardy's inequality for `s > 2`, with a constant independent of `s`. -/
theorem hardy_aux (hs : 2 < s) (hv : ContDiff ℝ ∞ v) :
    E2 (s - 2) v ≤ 2 * (n + 1) ^ 2 * E2 s v + 2 * E2 s (radial v) := by
  have hR := contDiff_radial hv
  have ht : 1 < s - 1 := by linarith
  have h := hardy_identity ht hv
  rw [show s - 1 - 1 = s - 2 by ring] at h
  have i0 := integrableOn_E2 (s := s - 2) (by linarith) hv.continuous
  have i1 := integrableOn_E2 (s := s - 1) (by linarith) hv.continuous
  have i2 := integrableOn_E2 (s := s) (by linarith) hv.continuous
  have i3 := integrableOn_E2 (s := s) (by linarith) hR.continuous
  have i4 := integrableOn_rp_mul_radial (t := s - 1) (by linarith) hv
  have i5 : IntegrableOn (fun z ↦ (n + (s - 1)) ^ 2 * (rp z ^ s * ‖v z‖ ^ 2) +
      rp z ^ s * ‖radial v z‖ ^ 2) (dom (rhoBall n)) := (i2.const_mul _).add i3
  have key : (s - 1) * ((n + (s - 1)) * E2 (s - 1) v +
      ∫ z in dom (rhoBall n), rp z ^ (s - 1) * (radial v z * conj (v z)).re) ≤
      (s - 1) ^ 2 / 2 * E2 (s - 2) v + ((n + (s - 1)) ^ 2 * E2 s v + E2 s (radial v)) := by
    simp only [E2, ← integral_const_mul]
    rw [← integral_add (i1.const_mul _) i4, ← integral_const_mul,
      ← integral_add (i2.const_mul _) i3,
      ← integral_add (i0.const_mul _) i5]
    refine setIntegral_mono_on (((i1.const_mul _).add i4).const_mul _)
      ((i0.const_mul _).add i5) measurableSet_domBall fun z hz ↦ ?_
    have x1 : rp z ^ (s - 1) = rp z ^ (s - 2) * rp z := by
      rw [← Real.rpow_add_one (rp_pos hz).ne']; ring_nf
    have x2 : rp z ^ s = rp z ^ (s - 2) * rp z ^ 2 := by
      rw [← Real.rpow_add_natCast (rp_pos hz).ne']; norm_num
    have b : (radial v z * conj (v z)).re ≤ ‖radial v z‖ * ‖v z‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    simp only [x1, x2]
    exact hardy_pointwise (by linarith) (Real.rpow_nonneg (rp_pos hz).le _) (rp_pos hz).le b
  rw [← h] at key
  have _n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 := E2_nonneg s v
  have p2 := E2_nonneg s (radial v)
  have t0 : 0 < (s - 1) ^ 2 := by nlinarith
  have q1 : (n + (s - 1)) ^ 2 ≤ (s - 1) ^ 2 * (n + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  have q2 : E2 s (radial v) ≤ (s - 1) ^ 2 * E2 s (radial v) :=
    le_mul_of_one_le_left p2 (by nlinarith)
  have q3 := mul_le_mul_of_nonneg_right q1 p1
  refine le_of_mul_le_mul_left ?_ t0
  nlinarith

/-- **(R4), Hardy's inequality**: two powers of the weight are gained for one derivative. -/
theorem hardy (hs : 2 ≤ s) (hv : ContDiff ℝ ∞ v) :
    E2 (s - 2) v ≤ 2 * (n + 1) ^ 2 * E2 s v + 2 * E2 s (radial v) := by
  rcases hs.lt_or_eq with hs | rfl
  · exact hardy_aux hs hv
  rw [sub_self]
  have hR := contDiff_radial hv
  let e (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have e0 (k : ℕ) : 0 < e k := Nat.one_div_pos_of_nat
  have lim : Tendsto (fun k ↦ E2 (e k) v) atTop (𝓝 (E2 0 v)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖v z‖ ^ 2)
      (fun k ↦ (integrableOn_E2 (e0 k).le hv.continuous).aestronglyMeasurable) ?_ ?_ ?_
    · exact (integrableOn_E2 (s := 0) le_rfl hv.continuous).congr (.of_forall fun z ↦ by simp)
    · refine fun k ↦ .of_forall fun z ↦ ?_
      have := Real.rpow_nonneg (rp_nonneg z) (e k)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (rp_nonneg z) (rp_le_one z) (e0 k).le)
    · filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
      exact ((Real.continuousAt_const_rpow (rp_pos hz).ne').tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  refine le_of_tendsto' lim fun k ↦ ?_
  have := hardy_aux (s := 2 + e k) (by linarith [e0 k]) hv
  rw [add_sub_cancel_left] at this
  have m1 := E2_mono (t := 2 + e k) zero_le_two (by linarith [e0 k]) hv.continuous
  have m2 := E2_mono (t := 2 + e k) zero_le_two (by linarith [e0 k]) hR.continuous
  have := mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 2 * (n + 1) ^ 2)
  linarith

end CH
