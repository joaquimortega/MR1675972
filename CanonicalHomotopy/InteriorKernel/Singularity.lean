/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.InteriorKernel.Fibre
public import CanonicalHomotopy.InteriorKernel.Parameter
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The singularity of the kernel (5.3) on the diagonal

`1 - |a|²` is comparable with `|ζ - z|²` and the numerator of the kernel vanishes for `ζ = z`, so
the kernel is `O(|ζ - z|^{1-2n})`, uniformly up to the weight.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH.Kernel

variable {n q : ℕ} {z ζ : Fin n → ℂ}

/-! ### Linearity of `ballInner` -/

theorem ballInner_add (ζ : Fin n → ℂ) (v w w' : Finset (Fin n) → ℂ) :
    ballInner ζ v (w + w') = ballInner ζ v w + ballInner ζ v w' := by
  simp only [ballInner, wedge_add, Pi.add_apply, map_add, mul_add, sum_add_distrib]
  ring

theorem ballInner_add_left (ζ : Fin n → ℂ) (v v' w : Finset (Fin n) → ℂ) :
    ballInner ζ (v + v') w = ballInner ζ v w + ballInner ζ v' w := by
  simp only [ballInner, wedge_add, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  ring

theorem ballInner_smul_left (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) (c : ℂ) :
    ballInner ζ (c • v) w = c * ballInner ζ v w := by
  simp only [ballInner, wedge_smul, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun J _ ↦ by ring

theorem norm_ballInner_le {v w : Finset (Fin n) → ℂ} {M N : ℝ} (hζ : nsq ζ ≤ 1)
    (hv : ∀ J, ‖v J‖ ≤ M) (hw : ∀ J, ‖w J‖ ≤ N) :
    ‖ballInner ζ v w‖ ≤ 2 ^ n * (M * N) + 2 ^ n * (n * M * (n * N)) := by
  have h1 : ∀ j, ‖ζ j‖ ≤ 1 := fun j ↦ (norm_apply_le_sqrt ζ j).trans (Real.sqrt_le_one.2 hζ)
  have h2 : ∀ J, ‖wedge ζ v J‖ ≤ n * M := fun J ↦ by
    simpa using norm_wedge_le zero_le_one h1 hv J
  have h3 : ∀ J, ‖wedge ζ w J‖ ≤ n * N := fun J ↦ by
    simpa using norm_wedge_le zero_le_one h1 hw J
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_mul_conj_le h2 h3))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [nsq_nonneg ζ])).trans
    (norm_sum_mul_conj_le hv hw)

/-! ### The size of `1 - |a|²` -/

theorem norm_sq_le_nsq (d : Fin n → ℂ) : ‖d‖ ^ 2 ≤ nsq d := by
  have h : ‖d‖ ≤ √(nsq d) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    (norm_apply_le_sqrt d)
  calc ‖d‖ ^ 2 ≤ √(nsq d) ^ 2 := by gcongr
    _ = nsq d := Real.sq_sqrt (nsq_nonneg d)

theorem nsq_le_norm_sq (d : Fin n → ℂ) : nsq d ≤ n * ‖d‖ ^ 2 := by
  refine (sum_le_card_nsmul _ _ (‖d‖ ^ 2) fun j _ ↦ ?_).trans_eq (by simp)
  have := norm_le_pi_norm d j
  gcongr

/-- The distance from `1 - ζ̄·z` to `0`. -/
noncomputable def dlt (z : Fin n → ℂ) : ℝ := 1 - √(nsq z)

theorem dlt_pos (hz : nsq z < 1) : 0 < dlt z := by
  have : √(nsq z) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hz
  unfold dlt
  linarith

theorem dlt_le (hζ : nsq ζ ≤ 1) : dlt z ≤ ‖1 - bdot ζ z‖ := by
  have h1 : ‖bdot ζ z‖ ≤ √(nsq z) := by
    refine Real.le_sqrt_of_sq_le ((norm_bdot_sq_le ζ z).trans ?_)
    nlinarith [nsq_nonneg z, nsq_nonneg ζ]
  have h2 := norm_sub_norm_le (1 : ℂ) (bdot ζ z)
  rw [norm_one] at h2
  unfold dlt
  linarith

/-- `1 - |a|² ≥ (1 - |z|²)/4 |ζ - z|²`. -/
theorem one_sub_absASq_ge (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    (1 - nsq z) / 4 * ‖ζ - z‖ ^ 2 ≤ 1 - absASq ζ z := by
  have h0 := (dlt_pos hz).trans_le (dlt_le (z := z) hζ)
  have h2 : ‖1 - bdot ζ z‖ ^ 2 ≤ 4 := by
    have h1 : ‖1 - bdot ζ z‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith [norm_bdot_le_one hζ hz.le]
    nlinarith
  rw [one_sub_absASq (norm_pos_iff.1 h0), le_div_iff₀ (by positivity)]
  have h3 := norm_sq_le_nsq (ζ - z)
  have _ : 0 ≤ 1 - nsq z := by linarith
  calc _ ≤ (1 - nsq z) / 4 * ‖ζ - z‖ ^ 2 * 4 := by gcongr
    _ = (1 - nsq z) * ‖ζ - z‖ ^ 2 := by ring
    _ ≤ (1 - nsq z) * nsq (ζ - z) := by gcongr
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- `1 - |a|² ≤ C |ζ - z|`. -/
theorem one_sub_absASq_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) :
    1 - absASq ζ z ≤ 4 * n / dlt z ^ 2 * ‖ζ - z‖ := by
  have h0 := dlt_pos hz
  have h1 := dlt_le (z := z) hζ
  rw [one_sub_absASq (norm_pos_iff.1 (h0.trans_le h1))]
  have h2 := norm_bdot_sq_le (ζ - z) z
  have h3 := nsq_le_norm_sq (ζ - z)
  have h4 : ‖ζ - z‖ ≤ 2 := by
    have h5 : ∀ w : Fin n → ℂ, nsq w ≤ 1 → ‖w‖ ≤ 1 := fun w hw ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦
        (norm_apply_le_sqrt w j).trans (Real.sqrt_le_one.2 hw)
    exact (norm_sub_le _ _).trans (by linarith [h5 ζ hζ, h5 z hz.le])
  have h6 : (1 - nsq z) * nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2 ≤ 4 * n * ‖ζ - z‖ := by
    have h7 : (n : ℝ) * ‖ζ - z‖ ^ 2 ≤ n * (2 * ‖ζ - z‖) := by
      have := norm_nonneg (ζ - z)
      gcongr
      nlinarith
    nlinarith [nsq_nonneg z, nsq_nonneg (ζ - z)]
  calc _ ≤ 4 * n * ‖ζ - z‖ / dlt z ^ 2 := by
        have := norm_nonneg (ζ - z)
        gcongr
    _ = _ := by ring

/-! ### The numerator vanishes on the diagonal -/

theorem norm_contract_le {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ δ) (hv : ∀ J, ‖v J‖ ≤ M) (J : Finset (Fin n)) :
    ‖contract a v J‖ ≤ n * (δ * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv ∅)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (δ * M) fun j _ ↦ ?_).trans ?_)
  · rw [norm_mul, norm_mul, sgn, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (ha j) (hv _) (norm_nonneg _) hδ
  · rw [nsmul_eq_mul]
    have : (#Jᶜ : ℝ) ≤ n := by exact_mod_cast (card_le_univ Jᶜ).trans_eq (Fintype.card_fin n)
    gcongr

/-- The leading numerator. -/
noncomputable def numV (z : Fin n → ℂ) (J : Finset (Fin n)) (ζ : Fin n → ℂ) :
    Finset (Fin n) → ℂ :=
  wedge z (basisForm J) + (-(1 - bdot z ζ)⁻¹) • wedge ζ (topV z J)

theorem numV_eq (h : 1 - bdot z ζ ≠ 0) (J : Finset (Fin n)) : numV z J ζ =
    (1 - bdot z ζ)⁻¹ • ((-bdot z (ζ - z)) • wedge z (basisForm J) +
      (-1 : ℂ) • wedge (ζ - z) (topV z J)) := by
  have h1 : 1 - bdot z ζ = ((1 - nsq z : ℝ) : ℂ) - bdot z (ζ - z) := by
    have : bdot z (ζ - z) = bdot z ζ - bdot z z := by
      simp only [bdot, Pi.sub_apply, mul_sub, sum_sub_distrib]
    rw [this, bdot_self]; push_cast; ring
  have h2 : wedge ζ (topV z J) = wedge (ζ - z) (topV z J) +
      ((1 - nsq z : ℝ) : ℂ) • wedge z (basisForm J) := by
    conv_lhs => rw [← sub_add_cancel ζ z, add_wedge]
    congr 1
    rw [topV, wedge_add, wedge_smul, wedge_self, add_zero]
  have h3 : (1 - bdot z ζ)⁻¹ * (1 - bdot z ζ) = 1 := inv_mul_cancel₀ h
  ext I
  rw [numV, h2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(wedge z (basisForm J) I)) * h3 +
    ((1 - bdot z ζ)⁻¹ * wedge z (basisForm J) I) * h1

theorem norm_basisForm_le (J I : Finset (Fin n)) : ‖basisForm J I‖ ≤ 1 := by
  by_cases h : I = J <;> simp [basisForm, h]

theorem norm_topV_le (hz : nsq z ≤ 1) (J I : Finset (Fin n)) : ‖topV z J I‖ ≤ 1 + n * n := by
  have h1 : ∀ j, ‖z j‖ ≤ 1 := fun j ↦ (norm_apply_le_sqrt z j).trans (Real.sqrt_le_one.2 hz)
  have h2 : ∀ K, ‖contract (fun j ↦ conj (z j)) (basisForm J) K‖ ≤ n := fun K ↦ by
    simpa using norm_contract_le zero_le_one (a := fun j ↦ conj (z j)) (by simpa using h1)
      (norm_basisForm_le J) K
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [nsq_nonneg z])).trans
      (norm_basisForm_le J I)
  · simpa using norm_wedge_le zero_le_one h1 h2 I

theorem norm_numV_le (hz : nsq z < 1) (hζ : nsq ζ ≤ 1) (J I : Finset (Fin n)) :
    ‖numV z J ζ I‖ ≤ (dlt z)⁻¹ * (n * n + n * (1 + n * n)) * ‖ζ - z‖ := by
  have h0 := dlt_pos hz
  have h1 : dlt z ≤ ‖1 - bdot z ζ‖ := by rw [norm_one_sub_comm]; exact dlt_le hζ
  have h2 : ∀ j, ‖z j‖ ≤ 1 := fun j ↦ (norm_apply_le_sqrt z j).trans (Real.sqrt_le_one.2 hz.le)
  have h3 : ‖bdot z (ζ - z)‖ ≤ n * ‖ζ - z‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖ζ - z‖ fun j _ ↦ ?_).trans_eq
      (by simp))
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h2 j)).trans (norm_le_pi_norm (ζ - z) j)
  have h4 : ‖wedge z (basisForm J) I‖ ≤ n := by
    simpa using norm_wedge_le zero_le_one h2 (norm_basisForm_le J) I
  have h5 := norm_wedge_le (norm_nonneg _) (norm_le_pi_norm (ζ - z)) (norm_topV_le hz.le J) I
  rw [numV_eq (norm_pos_iff.1 (h0.trans_le h1)), Pi.smul_apply, norm_smul, norm_inv, mul_assoc]
  refine mul_le_mul (inv_anti₀ h0 h1) ?_ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, norm_neg, norm_neg, norm_one, one_mul]
  calc _ ≤ n * ‖ζ - z‖ * n + n * (‖ζ - z‖ * (1 + n * n)) := by gcongr
    _ = _ := by ring

/-! ### Integrability -/

theorem mul_inv_pow_le {κ d t C : ℝ} {H : ℂ} (hκ : 0 < κ) (hd : 0 < d) (ht : κ * d ^ 2 ≤ t)
    (hH : ‖H‖ ≤ C * d) (n : ℕ) :
    ‖(((t ^ n)⁻¹ : ℝ) : ℂ) * H‖ ≤ C * (κ ^ n)⁻¹ * d ^ (1 - 2 * n : ℝ) := by
  have h0 : 0 < κ * d ^ 2 := by positivity
  have h1 : (t ^ n)⁻¹ ≤ ((κ * d ^ 2) ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le ht n)
  have h2 : d ^ (1 - 2 * n : ℝ) = d * (d ^ (2 * n))⁻¹ := by
    rw [Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_natCast]
    push_cast
    rfl
  have h3 : 0 ≤ (t ^ n)⁻¹ := by have := h0.le.trans ht; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3, h2]
  calc _ ≤ ((κ * d ^ 2) ^ n)⁻¹ * (C * d) := mul_le_mul h1 hH (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_inv]; ring

/-- The bound behind `integrable_sing`: near the singularity `r` is bounded below, and away from
it `d ^ e` is bounded. -/
private theorem rpow_mul_le_add {r d δ c ε e H K : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d)
    (hδ : 0 < δ) (hc : 0 < c) (he : e ≤ 0) (hK : 0 ≤ K) (hH0 : 0 ≤ H) (hH : H ≤ K * d ^ e)
    (hrc : d < δ → c < r) :
    r ^ (ε - 1) * H ≤ (1 + c ^ (ε - 1)) * K * d ^ e + K * δ ^ e * r ^ (ε - 1) := by
  have _ := Real.rpow_nonneg hr.le (ε - 1)
  have h5 := Real.rpow_nonneg hc.le (ε - 1)
  have _ := Real.rpow_nonneg hd.le e
  rcases lt_or_ge d δ with h6 | h6
  · have h7 : r ^ (ε - 1) ≤ 1 + c ^ (ε - 1) := by
      rcases le_total 0 (ε - 1) with h8 | h8
      · linarith [Real.rpow_le_one hr.le hr1 h8]
      · linarith [Real.rpow_le_rpow_of_nonpos hc (hrc h6).le h8]
    have h9 : 0 ≤ K * δ ^ e * r ^ (ε - 1) := by positivity
    calc _ ≤ (1 + c ^ (ε - 1)) * (K * d ^ e) := by gcongr
      _ ≤ _ := by linarith
  · have h7 : d ^ e ≤ δ ^ e := Real.rpow_le_rpow_of_nonpos hδ h6 he
    have h9 : 0 ≤ (1 + c ^ (ε - 1)) * K * d ^ e := by positivity
    calc _ ≤ r ^ (ε - 1) * (K * δ ^ e) := by gcongr; exact hH.trans (by gcongr)
      _ ≤ _ := by linarith

theorem integrable_sing (hz : nsq z < 1) {h : (Fin n → ℂ) → ℂ} {C : ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (dom (rhoBall n))))
    (hC : ∀ ζ ∈ dom (rhoBall n), ζ ≠ z → ‖h ζ‖ ≤ C * ‖ζ - z‖ ^ (1 - 2 * n : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun ζ ↦ (1 - nsq ζ) ^ (ε - 1) * ‖h ζ‖) (dom (rhoBall n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : (fun ζ : Fin 0 → ℂ ↦ (1 - nsq ζ) ^ (ε - 1) * ‖h ζ‖) =
        fun _ ↦ (1 - nsq (0 : Fin 0 → ℂ)) ^ (ε - 1) * ‖h 0‖ :=
      funext fun ζ ↦ by rw [Subsingleton.elim ζ 0]
    rw [e]
    exact integrableOn_const (isDefining_rhoBall 0).isBounded.measure_lt_top.ne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e : ℝ := 1 - 2 * n with he
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : Bornology.IsBounded (dom (rhoBall n)) := (isDefining_rhoBall n).isBounded
  have hfin : (Module.finrank ℝ (Fin n → ℂ) : ℝ) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have i1 : IntegrableOn (fun ζ : Fin n → ℂ ↦ ‖z - ζ‖ ^ e) (dom (rhoBall n)) :=
    TauCeti.integrableOn_norm_sub_rpow_of_isBounded (by rw [hfin, he]; linarith) hb z
  have i2 : IntegrableOn (fun ζ ↦ (1 - nsq ζ) ^ (ε - 1)) (dom (rhoBall n)) := by
    refine (integrableOn_rpow (isDefining_rhoBall n) hε).congr (.of_forall fun ζ ↦ ?_)
    simp only [rhoBall_eq]; congr 1; ring
  set c := (1 - nsq z) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ ζ : Fin n → ℂ, ‖ζ - z‖ < δ → c < 1 - nsq ζ := by
    have h0 : Continuous fun ζ : Fin n → ℂ ↦ 1 - nsq ζ := continuous_const.sub continuous_nsq
    have h1 : ∀ᶠ ζ in 𝓝 z, c < 1 - nsq ζ :=
      h0.continuousAt.eventually_const_lt (by rw [hc]; linarith)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun ζ hζ ↦ h2 (by rwa [dist_eq_norm])⟩
  refine ((i1.const_mul ((1 + c ^ (ε - 1)) * |C|)).add (i2.const_mul (|C| * δ ^ e))).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_) hm.norm
    exact (measurable_const.sub continuous_nsq.measurable).pow_const _
  · filter_upwards [ae_restrict_mem measurableSet_domBall,
      ae_restrict_of_ae (Measure.ae_ne volume z)] with ζ hζ hζz
    have hr : 0 < 1 - nsq ζ := by linarith [mem_dom_iff.1 hζ]
    have hr1 : 1 - nsq ζ ≤ 1 := by linarith [nsq_nonneg ζ]
    have h2 : 0 < ‖ζ - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hζz)
    have h3 : ‖h ζ‖ ≤ |C| * ‖ζ - z‖ ^ e :=
      (hC ζ hζ hζz).trans (by gcongr; exact le_abs_self C)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg hr.le (ε - 1))]
    simp only [Pi.add_apply]
    rw [norm_sub_rev z ζ]
    exact rpow_mul_le_add hr hr1 h2 hδ hc0 (by rw [he]; linarith) (abs_nonneg C)
      (norm_nonneg _) h3 (hball ζ)

end CH.Kernel
