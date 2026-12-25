/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Compare
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Regularization of forms

Convolution with a bump function whose centre need not be `0`: derivatives, the bound in the norm of
`L²_α` at a point, weak convergence (module M02, part 6; see `blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}

/-- The convolution of `U` with the normalized bump function `b`. -/
noncomputable def moll {c : Fin n → ℂ} (b : ContDiffBump c) (U : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ w, U w * ((b.normed volume (z - w) : ℝ) : ℂ)

section Moll

variable {c : Fin n → ℂ} (b : ContDiffBump c) {U : (Fin n → ℂ) → ℂ}

theorem contDiff_bump : ContDiff ℝ ∞ fun y ↦ ((b.normed volume y : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff_normed

theorem tsupport_bump_subset :
    tsupport (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) ⊆ Metric.closedBall c b.rOut := by
  rw [← b.tsupport_normed_eq (μ := volume)]
  exact closure_mono fun y hy h ↦ hy (by simp [h])

theorem hasCompactSupport_bump :
    HasCompactSupport fun y ↦ ((b.normed volume y : ℝ) : ℂ) :=
  (isCompact_closedBall c b.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_bump_subset b)

theorem bump_eq_zero {y : Fin n → ℂ} (hy : y ∉ Metric.closedBall c b.rOut) :
    ((b.normed volume y : ℝ) : ℂ) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y ↦ ((b.normed volume y : ℝ) : ℂ))
    fun h ↦ hy (tsupport_bump_subset b h)

theorem dzbar_bump_eq_zero (j : Fin n) {y : Fin n → ℂ} (hy : y ∉ Metric.closedBall c b.rOut) :
    dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦
    hy (tsupport_bump_subset b (tsupport_dzbar_subset _ j h))

theorem moll_eq_convolution (U : (Fin n → ℂ) → ℂ) : moll b U =
    convolution U (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (ContinuousLinearMap.mul ℝ ℂ) volume :=
  rfl

theorem contDiff_moll (hU : LocallyIntegrable U) : ContDiff ℝ ∞ (moll b U) := by
  rw [moll_eq_convolution]
  exact (hasCompactSupport_bump b).contDiff_convolution_right _ hU (contDiff_bump b)

theorem fderiv_moll_apply (hU : LocallyIntegrable U) (z v : Fin n → ℂ) :
    fderiv ℝ (moll b U) z v =
      ∫ w, U w * fderiv ℝ (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) v := by
  have h1 : ContDiff ℝ 1 fun y ↦ ((b.normed volume y : ℝ) : ℂ) :=
    (contDiff_bump b).of_le (by simp)
  rw [moll_eq_convolution, ((hasCompactSupport_bump b).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hU h1 z).fderiv, convolution_precompR_apply _ hU
      ((hasCompactSupport_bump b).fderiv ℝ) (h1.continuous_fderiv one_ne_zero)]
  rfl

theorem dzbar_moll (hU : LocallyIntegrable U) (j : Fin n) (z : Fin n → ℂ) :
    dzbar j (moll b U) z =
      ∫ w, U w * dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) := by
  have h1 : ContDiff ℝ 1 fun y ↦ ((b.normed volume y : ℝ) : ℂ) :=
    (contDiff_bump b).of_le (by simp)
  have hi (v : Fin n → ℂ) : Integrable fun w ↦
      U w * fderiv ℝ (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) v :=
    ((hasCompactSupport_bump b).fderiv_apply (𝕜 := ℝ) v).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℂ) hU
      ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const) z
  simp only [dzbar, fderiv_moll_apply b hU]
  rw [← integral_const_mul, ← integral_add (hi _) ((hi _).const_mul _), ← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)

/-- Derivative of `w ↦ g(z - w)`. -/
theorem dzbar_comp_sub {g : (Fin n → ℂ) → ℂ} (hg : Differentiable ℝ g) (j : Fin n)
    (z w : Fin n → ℂ) : dzbar j (fun w ↦ g (z - w)) w = -dzbar j g (z - w) := by
  have h : HasFDerivAt (fun w ↦ g (z - w)) (-(fderiv ℝ g (z - w))) w := by
    have h1 := (hg (z - w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_sub z)
    refine h1.congr_fderiv ?_
    ext v; simp
  simp only [dzbar, h.fderiv, _root_.neg_apply]
  ring

end Moll

/-- Jensen's inequality for the square of the norm. -/
theorem norm_integral_smul_sq_le {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Φ : E → ℝ} {X : E → H} (h0 : ∀ w, 0 ≤ Φ w)
    (h1 : ∫ w, Φ w ∂μ = 1) (hX2 : Integrable (fun w ↦ Φ w * ‖X w‖ ^ 2) μ) :
    ‖∫ w, Φ w • X w ∂μ‖ ^ 2 ≤ ∫ w, Φ w * ‖X w‖ ^ 2 ∂μ := by
  have hpos : 0 ≤ ∫ w, Φ w * ‖X w‖ ^ 2 ∂μ :=
    integral_nonneg fun w ↦ mul_nonneg (h0 w) (by positivity)
  by_cases hH : CompleteSpace H
  swap
  · simpa [integral_of_not_completeSpace hH] using hpos
  by_cases hX : Integrable (fun w ↦ Φ w • X w) μ
  swap
  · simpa [integral_undef hX] using hpos
  have hΦ : Integrable Φ μ := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  set m := ∫ w, Φ w • X w ∂μ
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have h2 : ∫ w, inner ℝ m (Φ w • X w) ∂μ = ‖m‖ ^ 2 := by
    rw [integral_inner hX m, real_inner_self_eq_norm_sq]
  have h3 : ∫ w, (2 * inner ℝ m (Φ w • X w) - Φ w * ‖m‖ ^ 2) ∂μ = ‖m‖ ^ 2 := by
    rw [integral_sub ((hX.const_inner m).const_mul 2) (hΦ.mul_const _), integral_const_mul, h2,
      integral_mul_const, h1]
    ring
  rw [← h3]
  refine integral_mono (((hX.const_inner m).const_mul 2).sub (hΦ.mul_const _)) hX2 fun w ↦ ?_
  have h4 : 0 ≤ ‖X w - m‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at h4
  have h5 : inner ℝ m (Φ w • X w) = Φ w * inner ℝ (X w) m := by
    rw [inner_smul_right, real_inner_comm]
  simp only [h5]
  nlinarith [mul_nonneg (h0 w) h4]

/-- The norm of `L²_α` at the point `z` of a mean of `U`. -/
theorem norm_density_moll_le (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ dom ρ)
    {c : Fin n → ℂ} (b : ContDiffBump c) {U : Form n} (hU : ∀ J, Integrable (U J))
    {H : (Fin n → ℂ) → ℝ} (hH : Integrable H)
    (h : ∀ w, z - w ∈ Metric.closedBall c b.rOut → ∀ F : Form n, (∀ J, F J z = U J w) →
      ‖density ρ α F F z‖ ≤ H w) (G : Form n) (hG : ∀ J, G J z = moll b (U J) z) :
    ‖density ρ α G G z‖ ≤ ∫ w, b.normed volume (z - w) * H w := by
  set T := trivMatrix ρ α z with hT
  set X : (Fin n → ℂ) → EuclideanSpace ℂ (Finset (Fin n)) := fun w ↦
    WithLp.toLp 2 ((U · w) ᵥ* T) with hXdef
  have hsq (F : Form n) : ‖density ρ α F F z‖ = ‖WithLp.toLp 2 ((F · z) ᵥ* T)‖ ^ 2 := by
    rw [← inner_matMul_trivMatrix hρ α F F hz, inner_self_eq_norm_sq_to_K]
    simp [matMul, hT]
  have hXK (K) : Integrable fun w ↦ X w K := by
    simp only [hXdef, vecMul, dotProduct]
    exact integrable_finsetSum _ fun J _ ↦ (hU J).mul_const _
  have hX : Integrable X := integrable_piLp_iff.2 hXK
  have hΦc : Continuous fun w ↦ b.normed volume (z - w) :=
    b.continuous_normed.comp (continuous_const.sub continuous_id)
  have hΦ1 : ∫ w, b.normed volume (z - w) = 1 := by
    rw [integral_sub_left_eq_self (fun y ↦ b.normed volume y) volume z, b.integral_normed]
  obtain ⟨B, hB⟩ := b.hasCompactSupport_normed (μ := volume) |>.exists_bound_of_continuous
    b.continuous_normed
  have hΦB (w) : ‖b.normed volume (z - w)‖ ≤ B := hB _
  have hle (w) : b.normed volume (z - w) * ‖X w‖ ^ 2 ≤ b.normed volume (z - w) * H w := by
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed _)
      rw [← hsq fun J _ ↦ U J w]
      exact h w hw _ fun J ↦ rfl
    · have h1 : b.normed volume (z - w) = 0 := by exact_mod_cast bump_eq_zero b hw
      rw [h1, zero_mul, zero_mul]
  have hHi : Integrable fun w ↦ b.normed volume (z - w) * H w :=
    hH.bdd_mul hΦc.aestronglyMeasurable (Filter.Eventually.of_forall hΦB)
  have hX1 : Integrable fun w ↦ b.normed volume (z - w) • X w :=
    hX.bdd_smul B hΦc.aestronglyMeasurable (Filter.Eventually.of_forall hΦB)
  have hX2 : Integrable fun w ↦ b.normed volume (z - w) * ‖X w‖ ^ 2 := by
    refine hHi.mono' (hΦc.aestronglyMeasurable.mul (hX.aestronglyMeasurable.norm.pow 2))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (b.nonneg_normed _) (by positivity))]
    exact hle w
  have hGX : WithLp.toLp 2 ((G · z) ᵥ* T) = ∫ w, b.normed volume (z - w) • X w := by
    ext K
    have h1 := (EuclideanSpace.proj (𝕜 := ℂ) K).integral_comp_comm hX1
    change _ = EuclideanSpace.proj (𝕜 := ℂ) K (∫ w, b.normed volume (z - w) • X w)
    rw [← h1]
    change _ = ∫ w, (b.normed volume (z - w) • X w) K
    simp only [vecMul, dotProduct, hG, moll, hXdef, PiLp.smul_apply]
    simp only [← integral_mul_const, smul_sum]
    rw [integral_finsetSum _ fun J _ ↦ ?_]
    · refine sum_congr rfl fun J _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [Complex.real_smul]; ring
    · have h2 : Integrable fun w ↦ b.normed volume (z - w) • (U J w * T J K) :=
        ((hU J).mul_const _).bdd_smul B hΦc.aestronglyMeasurable
          (Filter.Eventually.of_forall hΦB)
      exact h2
  rw [hsq G, hGX]
  exact (norm_integral_smul_sq_le (fun w ↦ b.nonneg_normed _) hΦ1 hX2).trans
    (integral_mono hX2 hHi hle)

/-! ### Weak convergence -/

section Limit

variable {c : ℕ → Fin n → ℂ} {b : ∀ k, ContDiffBump (c k)} {p : (Fin n → ℂ) → ℂ}

/-- Fubini: `∫ (U * Φ) p = ∫ U (Φ(-·) * p)`. -/
theorem integral_moll_mul {c : Fin n → ℂ} (b : ContDiffBump c) {U : (Fin n → ℂ) → ℂ}
    (hU : Integrable U) (hp : Continuous p) (hpc : HasCompactSupport p) :
    ∫ z, moll b U z * p z = ∫ w, U w * ∫ y, ((b.normed volume y : ℝ) : ℂ) * p (y + w) := by
  obtain ⟨S, hS⟩ := hpc.exists_bound_of_continuous hp
  have hΦ : Integrable fun y ↦ ((b.normed volume y : ℝ) : ℂ) := b.integrable_normed.ofReal
  have h1 : Integrable (fun q : (Fin n → ℂ) × (Fin n → ℂ) ↦
      U q.2 * ((b.normed volume (q.1 - q.2) : ℝ) : ℂ) * p q.1) (volume.prod volume) :=
    (hU.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hΦ).mul_bdd (c := S)
      (hp.comp continuous_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ hS _)
  calc ∫ z, moll b U z * p z
      = ∫ z, ∫ w, U w * ((b.normed volume (z - w) : ℝ) : ℂ) * p z := by
        simp only [moll, integral_mul_const]
    _ = ∫ w, ∫ z, U w * ((b.normed volume (z - w) : ℝ) : ℂ) * p z := integral_integral_swap h1
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        simp only [mul_assoc, integral_const_mul]
        congr 1
        rw [← integral_add_right_eq_self _ w]
        simp only [add_sub_cancel_right]

theorem norm_mean_le {c : Fin n → ℂ} (b : ContDiffBump c) {q : (Fin n → ℂ) → ℂ} {S : ℝ}
    (h : ∀ y ∈ Metric.closedBall c b.rOut, ‖q y‖ ≤ S) :
    ‖∫ y, ((b.normed volume y : ℝ) : ℂ) * q y‖ ≤ S := by
  have h1 : ∫ y, b.normed volume y * S = S := by
    rw [integral_mul_const, b.integral_normed, one_mul]
  rw [← h1]
  refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const S)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
  by_cases hy : y ∈ Metric.closedBall c b.rOut
  · exact mul_le_mul_of_nonneg_left (h y hy) (b.nonneg_normed _)
  · have h2 : b.normed volume y = 0 := by exact_mod_cast bump_eq_zero b hy
    rw [h2, zero_mul, zero_mul]

theorem mean_sub_const {c : Fin n → ℂ} (b : ContDiffBump c) {q : (Fin n → ℂ) → ℂ}
    (hq : Continuous q) (a : ℂ) : (∫ y, ((b.normed volume y : ℝ) : ℂ) * q y) - a =
      ∫ y, ((b.normed volume y : ℝ) : ℂ) * (q y - a) := by
  have hc : Continuous fun y ↦ ((b.normed volume y : ℝ) : ℂ) := (contDiff_bump b).continuous
  have h1 : ∫ y, ((b.normed volume y : ℝ) : ℂ) * a = a := by
    rw [integral_mul_const, integral_complex_ofReal, b.integral_normed, Complex.ofReal_one, one_mul]
  have i1 : Integrable fun y ↦ ((b.normed volume y : ℝ) : ℂ) * q y :=
    (hc.mul hq).integrable_of_hasCompactSupport (hasCompactSupport_bump b).mul_right
  have i2 : Integrable fun y ↦ ((b.normed volume y : ℝ) : ℂ) * a :=
    (hc.mul continuous_const).integrable_of_hasCompactSupport (hasCompactSupport_bump b).mul_right
  simp only [mul_sub]
  rw [integral_sub i1 i2, h1]

theorem tendsto_mean (hb : Filter.Tendsto (fun k ↦ ‖c k‖ + (b k).rOut) Filter.atTop (𝓝 0))
    (hp : Continuous p) (w : Fin n → ℂ) :
    Filter.Tendsto (fun k ↦ ∫ y, (((b k).normed volume y : ℝ) : ℂ) * p (y + w)) Filter.atTop
      (𝓝 (p w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hp.continuousAt (x := w)) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hb.eventually (Iio_mem_nhds hδ))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hq : Continuous fun y ↦ p (y + w) := hp.comp (continuous_id.add continuous_const)
  rw [dist_eq_norm, mean_sub_const _ hq]
  refine lt_of_le_of_lt (norm_mean_le _ (S := ε / 2) fun y hy ↦ ?_) (by linarith)
  rw [← dist_eq_norm]
  refine (h1 ?_).le
  rw [dist_eq_norm, add_sub_cancel_right]
  have h2 : ‖y - c k‖ ≤ (b k).rOut := by simpa [dist_eq_norm] using hy
  have h3 : ‖c k‖ + (b k).rOut < δ := hN k hk
  calc ‖y‖ = ‖c k + (y - c k)‖ := by rw [add_sub_cancel]
    _ ≤ ‖c k‖ + ‖y - c k‖ := norm_add_le _ _
    _ < δ := by linarith

/-- The mollified functions converge weakly, on test functions in `D`. -/
theorem tendsto_integral_moll (hD : IsOpen D)
    (hb : Filter.Tendsto (fun k ↦ ‖c k‖ + (b k).rOut) Filter.atTop (𝓝 0)) (hp : IsTest D p)
    {a : (Fin n → ℂ) → ℂ} (ha : LocallyIntegrableOn a D) {U : ℕ → (Fin n → ℂ) → ℂ}
    (hU : ∀ k, Integrable (U k)) (hUa : ∀ k w, ‖U k w‖ ≤ ‖a w‖)
    (hlim : ∀ w ∈ D, ∀ᶠ k in Filter.atTop, U k w = a w) :
    Filter.Tendsto (fun k ↦ ∫ z, moll (b k) (U k) z * p z) Filter.atTop
      (𝓝 (∫ z, a z * p z)) := by
  have hpc := hp.1.continuous
  obtain ⟨S, hS⟩ := hp.2.1.exists_bound_of_continuous hpc
  obtain ⟨δ, hδ, hK⟩ := hp.2.1.isCompact.exists_cthickening_subset_open hD hp.2.2
  set K := Metric.cthickening δ (tsupport p)
  have hKc : IsCompact K := hp.2.1.isCompact.cthickening
  simp only [fun k ↦ integral_moll_mul (b k) (hU k) hpc hp.2.1]
  have hz : ∀ᶠ k in Filter.atTop, ∀ w ∉ K,
      ∫ y, (((b k).normed volume y : ℝ) : ℂ) * p (y + w) = 0 := by
    filter_upwards [hb.eventually (Iio_mem_nhds hδ)] with k hk w hw
    refine norm_le_zero_iff.1 (norm_mean_le (b k) fun y hy ↦ ?_)
    rw [norm_le_zero_iff]
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hw ?_
    refine Metric.mem_cthickening_of_dist_le w (y + w) δ _ h ?_
    have h2 : ‖y - c k‖ ≤ (b k).rOut := by simpa [dist_eq_norm] using hy
    have h3 : ‖c k‖ + (b k).rOut < δ := hk
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
    calc ‖y‖ = ‖c k + (y - c k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c k‖ + ‖y - c k‖ := norm_add_le _ _
      _ ≤ δ := (add_le_add le_rfl h2).trans h3.le
  have haK : IntegrableOn a K := (locallyIntegrableOn_iff hD.isLocallyClosed).1 ha K hK hKc
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun w ↦ ‖a w‖ * S)
    (Filter.Eventually.of_forall fun k ↦ ?_) ?_
    ((integrable_indicator_iff hKc.measurableSet).2 (haK.norm.mul_const S))
    (Filter.Eventually.of_forall fun w ↦ ?_)
  · refine (hU k).aestronglyMeasurable.mul ?_
    have h1 : Continuous fun q : (Fin n → ℂ) × (Fin n → ℂ) ↦
        (((b k).normed volume q.2 : ℝ) : ℂ) * p (q.2 + q.1) :=
      ((contDiff_bump (b k)).continuous.comp continuous_snd).mul
        (hpc.comp (continuous_snd.add continuous_fst))
    exact (h1.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  · filter_upwards [hz] with k hk
    refine Filter.Eventually.of_forall fun w ↦ ?_
    by_cases hw : w ∈ K
    · rw [indicator_of_mem hw, norm_mul]
      exact mul_le_mul (hUa k w) (norm_mean_le _ fun y _ ↦ hS _) (norm_nonneg _)
        (norm_nonneg _)
    · rw [indicator_of_notMem hw, hk w hw, mul_zero, norm_zero]
  · by_cases hw : w ∈ D
    · refine Filter.Tendsto.mul (tendsto_const_nhds.congr' ?_) (tendsto_mean hb hpc w)
      filter_upwards [hlim w hw] with k hk using hk.symm
    · rw [hp.eq_zero hw, mul_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with k hk
      rw [hk w fun h ↦ hw (hK h), mul_zero]

end Limit

/-! ### The regularization of a truncated form -/

/-- `∂̄` commutes with the regularization of the restriction to a set `S`, at the points whose
kernel is supported in `U ∩ S`. -/
theorem dbar_moll_indicator_of_mem {U S : Set (Fin n → ℂ)} {u v : Form n}
    (h : IsWeakDbar U u v) (hu : ∀ J, Integrable (S.indicator (u J)))
    {c : Fin n → ℂ} (b : ContDiffBump c) {z : Fin n → ℂ}
    (hz : ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ U ∧ w ∈ S) (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (S.indicator (u K))) J z = moll b (S.indicator (v J)) z := by
  simp only [dbar, fun K j ↦ dzbar_moll b (hu K).locallyIntegrable j z]
  set ψ : (Fin n → ℂ) → ℂ := fun w ↦ ((b.normed volume (z - w) : ℝ) : ℂ) with hψdef
  have hψs : tsupport ψ ⊆ {w | z - w ∈ Metric.closedBall c b.rOut} := by
    refine closure_minimal (fun w hw ↦ ?_)
      (Metric.isClosed_closedBall.preimage (continuous_const.sub continuous_id))
    by_contra hw'
    exact hw (bump_eq_zero b hw')
  have hψ : IsTest U ψ := by
    refine ⟨(contDiff_bump b).comp (contDiff_const.sub contDiff_id), ?_,
      hψs.trans fun w hw ↦ (hz w hw).1⟩
    refine (isCompact_closedBall (z - c) b.rOut).of_isClosed_subset (isClosed_tsupport _)
      (hψs.trans fun w hw ↦ ?_)
    have h1 : dist (z - w) c ≤ b.rOut := hw
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at h1
    convert h1 using 2; abel
  have hd (j : Fin n) (w) : dzbar j ψ w =
      -dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) :=
    dzbar_comp_sub ((contDiff_bump b).differentiable (by simp)) j z w
  have e1 : moll b (S.indicator (v J)) z = ∫ w in U, v J w * ψ w := by
    rw [setIntegral_mul_isTest hψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · simp only [hψdef]
      rw [indicator_of_mem (hz w hw).2]
    · simp only [hψdef]
      rw [bump_eq_zero b hw, mul_zero, mul_zero]
  have e2 (j : Fin n) (K) : ∫ w, S.indicator (u K) w *
      dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) =
        -∫ w in U, u K w * dzbar j ψ w := by
    rw [setIntegral_mul_isTest (hψ.dzbar j), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [hd, mul_neg, neg_neg]
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · rw [indicator_of_mem (hz w hw).2]
    · rw [dzbar_bump_eq_zero b j hw, mul_zero, mul_zero]
  simp only [e2]
  rw [e1, h ψ hψ J, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

end CH
