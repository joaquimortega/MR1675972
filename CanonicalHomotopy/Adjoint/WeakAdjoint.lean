/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Mollify
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The weak and the von Neumann adjoint

Regularization up to the boundary and Proposition 3.4 (module M02, part 6; see
`blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}

/-! ### Translations into the domain -/

/-- The inward direction at a point of `D`. -/
private theorem exists_inward_of_mem (hρ : IsDefining ρ) {p : Fin n → ℂ} (hpD : p ∈ dom ρ) :
    ∃ (ν : Fin n → ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧ ∀ z ∈ closure (dom ρ), dist z p < r →
      ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r → z - ε • s ∈ dom ρ ∧
        -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s) := by
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  have hp0 : 0 < -ρ p := neg_pos.2 hpD
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1
    (hρ.contDiff.continuous.neg.continuousAt (x := p)) (-ρ p / 2) (by positivity)
  have key (w) (hw : dist w p < δ) : -ρ p / 2 < -ρ w := by
    have h2 := h1 hw
    rw [Real.dist_eq, abs_lt] at h2
    have h3 : -(-ρ p / 2) < -ρ w - -ρ p := h2.1
    linarith
  refine ⟨0, min 1 (δ / 2), max T 1 / (-ρ p / 2), by positivity, by positivity,
    fun z hz hzp s hs ε hε hεr ↦ ?_⟩
  have hr1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
  have hr2 : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hs1 : ‖s‖ < 1 := by rw [dist_zero_right] at hs; linarith
  have hw : dist (z - ε • s) p < δ := by
    calc dist (z - ε • s) p ≤ dist (z - ε • s) z + dist z p := dist_triangle _ _ _
      _ = ε * ‖s‖ + dist z p := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      _ < δ := by nlinarith [norm_nonneg s]
  have h3 := key _ hw
  have h4 : max T 1 ≤ max T 1 / (-ρ p / 2) * -ρ (z - ε • s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3.le (by positivity)
  exact ⟨neg_pos.1 (lt_trans (by positivity) h3), ((hT z hz).trans (le_max_left _ _)).trans h4,
    ((hεr.le.trans hr1).trans (le_max_right _ _)).trans h4⟩

/-- The inward direction at a point of `∂D`. -/
private theorem exists_inward_of_mem_frontier (hρ : IsDefining ρ) {p : Fin n → ℂ}
    (hf : p ∈ frontier (dom ρ)) :
    ∃ (ν : Fin n → ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧ ∀ z ∈ closure (dom ρ), dist z p < r →
      ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r → z - ε • s ∈ dom ρ ∧
        -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s) := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hρ.fderiv_ne_zero p hf)
  have hv' : fderiv ℝ ρ p v ≠ 0 := hv
  set ν := (2 / fderiv ℝ ρ p v) • v
  have hν : fderiv ℝ ρ p ν = 2 := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']
  have hc : Continuous fun q : (Fin n → ℂ) × (Fin n → ℂ) ↦ fderiv ℝ ρ q.1 q.2 :=
    ((hρ.contDiff.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := (p, ν))) 1 one_pos
  have key (z s) (hz : dist z p < δ) (hs : dist s ν < δ) : 1 < fderiv ℝ ρ z s := by
    have h2 := h1 (show dist (z, s) (p, ν) < δ from max_lt hz hs)
    rw [hν, Real.dist_eq, abs_lt] at h2
    linarith [h2.1]
  have hN : 0 < ‖ν‖ + 2 := by positivity
  refine ⟨ν, min (min 1 δ) (δ / (‖ν‖ + 2)), 1, by positivity, one_pos,
    fun z hz hzp s hs ε hε hεr ↦ ?_⟩
  set r := min (min 1 δ) (δ / (‖ν‖ + 2))
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r * (‖ν‖ + 2) ≤ δ := by
    rw [← le_div_iff₀ hN]; exact min_le_right _ _
  have hr0 : 0 < r := hε.trans hεr
  have hs1 : ‖s‖ ≤ ‖ν‖ + 1 := by
    have h2 := norm_le_norm_add_norm_sub' s ν
    rw [dist_eq_norm] at hs
    linarith
  have hseg (θ) (h0 : 0 ≤ θ) (hθ : θ ≤ ε) : dist (z - θ • s) p < δ := by
    calc dist (z - θ • s) p ≤ dist (z - θ • s) z + dist z p := dist_triangle _ _ _
      _ = θ * ‖s‖ + dist z p := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h0]
      _ < r * (‖ν‖ + 1) + r := by
          refine add_lt_add_of_le_of_lt ?_ hzp
          exact mul_le_mul (hθ.trans hεr.le) hs1 (norm_nonneg _) hr0.le
      _ ≤ δ := by linarith
  have hd (θ : ℝ) : HasDerivAt (fun θ : ℝ ↦ ρ (z - θ • s)) (-(fderiv ℝ ρ (z - θ • s) s)) θ := by
    have h2 : HasDerivAt (fun θ : ℝ ↦ z - θ • s) (-s) θ := by
      simpa using ((hasDerivAt_id θ).smul_const s).const_sub z
    have h3 := (hρ.contDiff.differentiable (by simp)
      (z - θ • s)).hasFDerivAt.comp_hasDerivAt θ h2
    rw [map_neg] at h3
    exact h3
  obtain ⟨θ, hθ, h2⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ ↦ ρ (z - θ • s)) _ hε
    (fun θ _ ↦ (hd θ).continuousAt.continuousWithinAt) (fun θ _ ↦ hd θ)
  have h3 := key (z - θ • s) s (hseg θ hθ.1.le hθ.2.le) (hs.trans_le hr2)
  simp only [zero_smul, sub_zero] at h2
  rw [eq_div_iff hε.ne'] at h2
  have h4 : ρ (z - ε • s) < ρ z - ε := by nlinarith
  have h5 := rho_nonpos hρ hz
  refine ⟨show ρ (z - ε • s) < 0 by linarith, by linarith, by linarith⟩

/-- Near every point of the closure there is a direction pointing into `D`. -/
theorem exists_inward (hρ : IsDefining ρ) {p : Fin n → ℂ} (hp : p ∈ closure (dom ρ)) :
    ∃ (ν : Fin n → ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧ ∀ z ∈ closure (dom ρ), dist z p < r →
      ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r → z - ε • s ∈ dom ρ ∧
        -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s) := by
  by_cases hpD : p ∈ dom ρ
  · exact exists_inward_of_mem hρ hpD
  · exact exists_inward_of_mem_frontier hρ ⟨hp, fun hi ↦ hpD (interior_subset hi)⟩

/-! ### The regularization of a localized form -/

/-- Truncation at the distance `ε / C` from the boundary. -/
noncomputable def cutBy (ρ : (Fin n → ℂ) → ℝ) (C ε : ℝ) (a : Form n) : Form n := fun J ↦
  {w | ε ≤ C * -ρ w}.indicator (a J)

theorem subset_dom_of_pos {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    {w | ε ≤ C * -ρ w} ⊆ dom ρ := fun w hw ↦ by
  have h1 : 0 < C * -ρ w := hε.trans_le hw
  exact neg_pos.1 (pos_of_mul_pos_right h1 hC.le)

theorem integrable_cutBy (hρ : IsDefining ρ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {a : Form n}
    (ha : ∀ J, LocallyIntegrableOn (a J) (dom ρ)) (J : Finset (Fin n)) :
    Integrable (cutBy ρ C ε a J) := by
  have hcl : IsClosed {w | ε ≤ C * -ρ w} :=
    isClosed_le continuous_const (continuous_const.mul hρ.contDiff.continuous.neg)
  have hs := subset_dom_of_pos (ρ := ρ) hC hε
  exact (integrable_indicator_iff hcl.measurableSet).2 ((locallyIntegrableOn_iff
    (isOpen_dom hρ).isLocallyClosed).1 (ha J) _ hs
      ((isCompact_closure_dom hρ).of_isClosed_subset hcl (hs.trans subset_closure)))

/-- `dbar_moll_eq` at a point whose kernel is in `D`. -/
private theorem dbar_moll_eq_of_mem (hρ : IsDefining ρ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (huv : IsWeakDbar (dom ρ) u v) (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ))
    {c : Fin n → ℂ} (b : ContDiffBump c) {z : Fin n → ℂ}
    (h : ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ ∧ ε ≤ C * -ρ w)
    (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (cutBy ρ C ε u K)) J z = moll b (cutBy ρ C ε v J) z := by
  have hUi := integrable_cutBy hρ hC hε hu
  simp only [dbar, fun K j ↦ dzbar_moll b (hUi K).locallyIntegrable j z]
  set ψ : (Fin n → ℂ) → ℂ := fun w ↦ ((b.normed volume (z - w) : ℝ) : ℂ) with hψdef
  have hψs : tsupport ψ ⊆ {w | z - w ∈ Metric.closedBall c b.rOut} := by
    refine closure_minimal (fun w hw ↦ ?_)
      (Metric.isClosed_closedBall.preimage (continuous_const.sub continuous_id))
    by_contra hw'
    exact hw (bump_eq_zero b hw')
  have hψ : IsTest (dom ρ) ψ := by
    refine ⟨(contDiff_bump b).comp (contDiff_const.sub contDiff_id), ?_,
      hψs.trans fun w hw ↦ (h w hw).1⟩
    refine (isCompact_closedBall (z - c) b.rOut).of_isClosed_subset (isClosed_tsupport _)
      (hψs.trans fun w hw ↦ ?_)
    have h1 : dist (z - w) c ≤ b.rOut := hw
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at h1
    convert h1 using 2; abel
  have hd (j : Fin n) (w) : dzbar j ψ w =
      -dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) :=
    dzbar_comp_sub ((contDiff_bump b).differentiable (by simp)) j z w
  have e1 : moll b (cutBy ρ C ε v J) z = ∫ w in dom ρ, v J w * ψ w := by
    rw [setIntegral_mul_isTest hψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · simp only [cutBy, hψdef]
      rw [indicator_of_mem (show w ∈ {w | ε ≤ C * -ρ w} from (h w hw).2)]
    · simp only [hψdef]
      rw [bump_eq_zero b hw, mul_zero, mul_zero]
  have e2 (j : Fin n) (K) : ∫ w, cutBy ρ C ε u K w *
      dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w) =
        -∫ w in dom ρ, u K w * dzbar j ψ w := by
    rw [setIntegral_mul_isTest (hψ.dzbar j), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [hd, mul_neg, neg_neg]
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · rw [cutBy, indicator_of_mem (show w ∈ {w | ε ≤ C * -ρ w} from (h w hw).2)]
    · rw [dzbar_bump_eq_zero b j hw, mul_zero, mul_zero]
  simp only [e2]
  rw [e1, huv ψ hψ J, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- `dbar_moll_eq` where the form vanishes on the kernel. -/
private theorem dbar_moll_eq_of_vanish (hρ : IsDefining ρ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ))
    {c : Fin n → ℂ} (b : ContDiffBump c) {z : Fin n → ℂ}
    (h : ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ → ∀ J, u J w = 0 ∧ v J w = 0)
    (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (cutBy ρ C ε u K)) J z = moll b (cutBy ρ C ε v J) z := by
  simp only [dbar, fun K j ↦ dzbar_moll b ((integrable_cutBy hρ hC hε hu K).locallyIntegrable)
    j z]
  have hz0 (a : Form n) (ha : ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ →
      ∀ J, a J w = 0) (K) (w) (hw : z - w ∈ Metric.closedBall c b.rOut) :
      cutBy ρ C ε a K w = 0 := by
    by_cases hwS : w ∈ {w | ε ≤ C * -ρ w}
    · rw [cutBy, indicator_of_mem hwS, ha w hw (subset_dom_of_pos hC hε hwS)]
    · rw [cutBy, indicator_of_notMem hwS]
  have e1 : moll b (cutBy ρ C ε v J) z = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    by_cases hw : z - w ∈ Metric.closedBall c b.rOut
    · simp [hz0 v (fun w hw hwD J ↦ (h w hw hwD J).2) J w hw]
    · simp only [Pi.zero_apply]; rw [bump_eq_zero b hw, mul_zero]
  rw [e1]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_), mul_zero]
  by_cases hw : z - w ∈ Metric.closedBall c b.rOut
  · simp [hz0 u (fun w hw hwD J ↦ (h w hw hwD J).1) _ w hw]
  · simp only [Pi.zero_apply]; rw [dzbar_bump_eq_zero b j hw, mul_zero]

/-- `∂̄` commutes with the regularization, at points whose kernel is in `D`, or where the form
vanishes on the kernel. -/
theorem dbar_moll_eq (hρ : IsDefining ρ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (huv : IsWeakDbar (dom ρ) u v) (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ))
    {c : Fin n → ℂ} (b : ContDiffBump c) {z : Fin n → ℂ}
    (h : (∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ ∧ ε ≤ C * -ρ w) ∨
      ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ → ∀ J, u J w = 0 ∧ v J w = 0)
    (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (cutBy ρ C ε u K)) J z = moll b (cutBy ρ C ε v J) z := by
  rcases h with h | h
  · exact dbar_moll_eq_of_mem hρ hC hε huv hu b h J
  · exact dbar_moll_eq_of_vanish hρ hC hε hu b h J

/-- The regularization is bounded in `L²_α`. -/
theorem ip_moll_le (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) {C ε K : ℝ} (hC : 0 < C)
    (hε : 0 < ε) (hK : 0 ≤ K) {c : Fin n → ℂ} (b : ContDiffBump c)
    (h : ∀ z ∈ dom ρ, ∀ w, z - w ∈ Metric.closedBall c b.rOut →
      (w ∈ dom ρ ∧ ∀ F : Form n, (∀ J, F J z = u J w) →
        ‖density ρ α F F z‖ ≤ K * ‖density ρ α u u w‖) ∨ ∀ J, cutBy ρ C ε u J w = 0) :
    (ip ρ α (fun J ↦ moll b (cutBy ρ C ε u J)) (fun J ↦ moll b (cutBy ρ C ε u J))).re ≤
      ipConst n α * ∫ w in dom ρ, K * ‖density ρ α u u w‖ := by
  have hD := measurableSet_dom hρ
  refine (ip_self_re_le α hα _).trans (mul_le_mul_of_nonneg_left ?_ (ipConst_pos n hα).le)
  set H : (Fin n → ℂ) → ℝ := (dom ρ).indicator fun w ↦ K * ‖density ρ α u u w‖ with hHdef
  have hH : Integrable H := (integrable_indicator_iff hD).2 (hu.integrable.norm.const_mul K)
  have hH0 (w) : 0 ≤ H w := indicator_nonneg (fun w _ ↦ by positivity) w
  have hUi := integrable_cutBy hρ hC hε (hu.locallyIntegrableOn hρ)
  have hpt (z) (hz : z ∈ dom ρ) : ‖density ρ α (fun J ↦ moll b (cutBy ρ C ε u J))
      (fun J ↦ moll b (cutBy ρ C ε u J)) z‖ ≤ ∫ w, b.normed volume (z - w) * H w := by
    refine norm_density_moll_le hρ hz b hUi hH (fun w hw F hF ↦ ?_) _ fun J ↦ rfl
    by_cases h0 : ∀ J, cutBy ρ C ε u J w = 0
    · have : density ρ α F F z = 0 := by simp [density_eq_sum, hF, h0]
      rw [this, norm_zero]; exact hH0 w
    · rcases h z hz w hw with ⟨hwD, h1⟩ | h1
      · have hwS : w ∈ {w | ε ≤ C * -ρ w} := by
          by_contra hwS
          exact h0 fun J ↦ by rw [cutBy, indicator_of_notMem hwS]
        rw [hHdef, indicator_of_mem hwD]
        exact h1 F fun J ↦ by rw [hF, cutBy, indicator_of_mem hwS]
      · exact absurd h1 h0
  have hconv : (fun z ↦ ∫ w, b.normed volume (z - w) * H w) =
      convolution H (b.normed volume) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    ext z
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)
  have hint : Integrable fun z ↦ ∫ w, b.normed volume (z - w) * H w := by
    rw [hconv]
    exact hH.integrable_convolution _ b.integrable_normed
  have hval : ∫ z, ∫ w, b.normed volume (z - w) * H w = ∫ w in dom ρ,
      K * ‖density ρ α u u w‖ := by
    rw [hconv, integral_convolution _ hH b.integrable_normed, b.integral_normed,
      ← integral_indicator hD]
    simp [hHdef]
  refine (norm_integral_le_of_norm_le hint.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem hD] with z hz using hpt z hz
  · rw [← hval]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun z ↦
      integral_nonneg fun w ↦ mul_nonneg (b.nonneg_normed _) (hH0 w))

/-- Convergence of the regularizations on test forms. -/
theorem tendsto_ip_moll (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {C : ℝ}
    (hC : 0 < C) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {c : ℕ → Fin n → ℂ} {b : ∀ k, ContDiffBump (c k)}
    (hb : Filter.Tendsto (fun k ↦ ‖c k‖ + (b k).rOut) Filter.atTop (𝓝 0)) {φ : Form n}
    (hφ : ∀ J, IsTest (dom ρ) (φ J)) :
    Filter.Tendsto (fun k ↦ ip ρ α (fun J ↦ moll (b k) (cutBy ρ C (ε k) u J)) φ) Filter.atTop
      (𝓝 (ip ρ α u φ)) := by
  have hD := isOpen_dom hρ
  have hu' := hu.locallyIntegrableOn hρ
  have hUi (k) := integrable_cutBy hρ hC (hε k) hu'
  have hm (k J) : LocallyIntegrableOn (moll (b k) (cutBy ρ C (ε k) u J)) (dom ρ) :=
    ((contDiff_moll (b k) (hUi k J).locallyIntegrable).continuous.locallyIntegrable
      (μ := volume)).locallyIntegrableOn _
  simp only [ip_eq, fun k ↦ setIntegral_density_right (α := α) hρ (hm k) hφ,
    setIntegral_density_right (α := α) hρ hu' hφ]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun J _ ↦ ?_)
  have hp := isTest_pairCoef (α := α) hρ hφ J
  simp only [setIntegral_mul_isTest hp]
  refine tendsto_integral_moll hD hb hp (hu' J) (fun k ↦ hUi k J) (fun k w ↦ ?_) fun w hw ↦ ?_
  · exact norm_indicator_le_norm_self _ _
  · have hw0 : 0 < C * -ρ w := mul_pos hC (neg_pos.2 hw)
    filter_upwards [hε0.eventually (Iio_mem_nhds hw0)] with k hk
    exact indicator_of_mem (show w ∈ {w | ε k ≤ C * -ρ w} from le_of_lt hk) _

/-- The points of the kernel are `ε • s` with `s` near `ν`. -/
theorem exists_smul_eq {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {ν y : Fin n → ℂ}
    (hy : ‖y - ε • ν‖ ≤ ε * r / 2) :
    ∃ s, y = ε • s ∧ dist s ν < r ∧ ‖y‖ ≤ (‖ν‖ + r) * ε := by
  have hs : y = ε • (ε⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  refine ⟨_, hs, ?_, ?_⟩
  · have h2 : ‖y - ε • ν‖ = ε * ‖ε⁻¹ • y - ν‖ := by
      conv_lhs => rw [hs]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
    rw [h2] at hy
    have h3 : ε * ‖ε⁻¹ • y - ν‖ ≤ ε * (r / 2) := by linarith
    rw [dist_eq_norm]
    linarith [le_of_mul_le_mul_left h3 hε]
  · have h4 := norm_le_norm_add_norm_sub' y (ε • ν)
    rw [norm_smul, Real.norm_of_nonneg hε.le] at h4
    have := mul_pos hε hr
    linarith

/-- A scale `e` small in terms of `r` and `R`. -/
private theorem exists_scale {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ e, 0 < e ∧ 4 * e ≤ r ∧ 4 * e ≤ 1 ∧ 4 * e * R ≤ r := by
  set e := min (min r 1) (r / R) / 4 with hedef
  have he : 0 < e := by positivity
  have he1 : 4 * e ≤ r := by
    have : min (min r 1) (r / R) ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    rw [hedef]; linarith
  have he2 : 4 * e ≤ 1 := by
    have : min (min r 1) (r / R) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    rw [hedef]; linarith
  have he3 : 4 * e * R ≤ r := by
    have : min (min r 1) (r / R) ≤ r / R := min_le_right _ _
    rw [← le_div_iff₀ hR, hedef]; linarith
  exact ⟨e, he, he1, he2, he3⟩

/-- Near `p`, the points of the kernel are in `D`, and not closer to `∂D` than the centre. -/
private theorem mem_dom_of_mem_kernel {p ν : Fin n → ℂ} {r C ε : ℝ}
    (hin : ∀ z ∈ closure (dom ρ), dist z p < r → ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r →
      z - ε • s ∈ dom ρ ∧ -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s))
    (hr : 0 < r) (hε : 0 < ε) (hεr : ε < r) {z w : Fin n → ℂ} (hz : z ∈ dom ρ) (hzp : dist z p < r)
    (hw : ‖z - w - ε • ν‖ ≤ ε * r / 2) :
    w ∈ dom ρ ∧ -ρ z ≤ C * -ρ w ∧ ε ≤ C * -ρ w := by
  obtain ⟨s, hs, hsν, -⟩ := exists_smul_eq hε hr hw
  have h1 := hin z (subset_closure hz) hzp s hsν ε hε hεr
  have h2 : z - ε • s = w := by rw [← hs, sub_sub_cancel]
  rwa [h2] at h1

/-- Away from `p`, the points of the kernel stay away from `p`. -/
private theorem le_dist_of_mem_kernel {p ν z w : Fin n → ℂ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hR : (‖ν‖ + r) * ε ≤ r / 2) (hzp : ¬dist z p < r) (hw : ‖z - w - ε • ν‖ ≤ ε * r / 2) :
    r / 2 ≤ dist w p := by
  obtain ⟨s, -, -, h1⟩ := exists_smul_eq hε hr hw
  have h2 := dist_triangle z w p
  rw [dist_eq_norm z w] at h2
  linarith [not_lt.1 hzp]

/-- The identity of Proposition 3.4 for forms supported near one point. -/
theorem ip_eq_of_local (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (h : ∀ w : Form n, SmoothUpTo ρ w → ip ρ α w g = ip ρ α (dbar w) f)
    {p ν : Fin n → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hin : ∀ z ∈ closure (dom ρ), dist z p < r → ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r →
      z - ε • s ∈ dom ρ ∧ -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s))
    (hu : MemL2 ρ α u) (hv : MemL2 ρ α v) (huv : IsWeakDbar (dom ρ) u v)
    (h0 : ∀ z ∈ dom ρ, r / 2 ≤ dist z p → ∀ J, u J z = 0 ∧ v J z = 0) :
    ip ρ α u g = ip ρ α v f := by
  have hα0 : 0 < α := by linarith
  set R := ‖ν‖ + r
  have hR : 0 < R := by positivity
  obtain ⟨e, he, he1, he2, he3⟩ := exists_scale hr hR
  set ε : ℕ → ℝ := fun k ↦ e / (k + 1) with hεdef
  have hε (k) : 0 < ε k := by positivity
  have hεe (k) : ε k ≤ e := div_le_self he.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul e
    simpa [hεdef, div_eq_mul_inv] using this
  set b : ∀ k, ContDiffBump (ε k • ν) := fun k ↦ ⟨ε k * r / 4, ε k * r / 2,
    by have := hε k; positivity, by have := mul_pos (hε k) hr; linarith⟩
  have hrO (k) : (b k).rOut = ε k * r / 2 := rfl
  have hb0 : Filter.Tendsto (fun k ↦ ‖ε k • ν‖ + (b k).rOut) Filter.atTop (𝓝 0) := by
    have := hε0.mul_const (‖ν‖ + r / 2)
    rw [zero_mul] at this
    refine this.congr fun k ↦ ?_
    rw [hrO, norm_smul, Real.norm_of_nonneg (hε k).le]; ring
  have hker (k y) (hy : y ∈ Metric.closedBall (ε k • ν) (b k).rOut) :
      ∃ s, y = ε k • s ∧ dist s ν < r ∧ ‖y‖ ≤ R * ε k :=
    exists_smul_eq (hε k) hr (by rwa [Metric.mem_closedBall, hrO, dist_eq_norm] at hy)
  have hmem (k z w) (hw : z - w ∈ Metric.closedBall (ε k • ν) (b k).rOut) :
      ‖z - w - ε k • ν‖ ≤ ε k * r / 2 := by
    rwa [Metric.mem_closedBall, hrO, dist_eq_norm] at hw
  have hgood (k z) (hz : z ∈ dom ρ) (hzp : dist z p < r) (w)
      (hw : z - w ∈ Metric.closedBall (ε k • ν) (b k).rOut) :
      w ∈ dom ρ ∧ -ρ z ≤ C * -ρ w ∧ ε k ≤ C * -ρ w :=
    mem_dom_of_mem_kernel hin hr (hε k) (by linarith [hεe k]) hz hzp (hmem k z w hw)
  have hbad (k z) (hzp : ¬dist z p < r) (w)
      (hw : z - w ∈ Metric.closedBall (ε k • ν) (b k).rOut) : r / 2 ≤ dist w p := by
    have h3 : R * ε k ≤ R * e := mul_le_mul_of_nonneg_left (hεe k) hR.le
    exact le_dist_of_mem_kernel hr (hε k) (by linarith) hzp (hmem k z w hw)
  obtain ⟨K, hK, hKle⟩ := exists_density_translate_le hρ hα hC.le hR.le
  have hbound (a : Form n) (ha : MemL2 ρ α a)
      (ha0 : ∀ z ∈ dom ρ, r / 2 ≤ dist z p → ∀ J, a J z = 0) (k) :=
    ip_moll_le hρ hα0 ha hC (hε k) hK (b k) (fun z hz w hw ↦ by
      by_cases hzp : dist z p < r
      · obtain ⟨h1, h2, h3⟩ := hgood k z hz hzp w hw
        obtain ⟨s, -, -, h4⟩ := hker k _ hw
        exact Or.inl ⟨h1, fun F hF ↦ hKle z hz w h1 (ε k) (hε k).le (by linarith [hεe k]) h4 h2 h3
          F a hF⟩
      · refine Or.inr fun J ↦ ?_
        by_cases hwS : w ∈ {w | ε k ≤ C * -ρ w}
        · rw [cutBy, indicator_of_mem hwS]
          exact ha0 w (subset_dom_of_pos hC (hε k) hwS) (hbad k z hzp w hw) J
        · rw [cutBy, indicator_of_notMem hwS])
  have hsm (a : Form n) (ha : MemL2 ρ α a) (k) :
      SmoothUpTo ρ fun J ↦ moll (b k) (cutBy ρ C (ε k) a J) := fun J ↦
    (contDiff_moll (b k) (integrable_cutBy hρ hC (hε k)
      (ha.locallyIntegrableOn hρ) J).locallyIntegrable).contDiffOn
  have hlim (a : Form n) (ha : MemL2 ρ α a)
      (ha0 : ∀ z ∈ dom ρ, r / 2 ≤ dist z p → ∀ J, a J z = 0) (G : Form n) (hG : MemL2 ρ α G) :
      Filter.Tendsto (fun k ↦ ip ρ α (fun J ↦ moll (b k) (cutBy ρ C (ε k) a J)) G) Filter.atTop
        (𝓝 (ip ρ α a G)) :=
    tendsto_ip_of_bounded hρ hα0 (fun k ↦ MemL2.of_smoothUpTo hρ hα0 (hsm a ha k)) ha
      (hbound a ha ha0) (fun φ hφ ↦ tendsto_ip_moll hρ ha hC hε hε0 hb0 hφ) hG
  have hdb (k) : ip ρ α (dbar fun J ↦ moll (b k) (cutBy ρ C (ε k) u J)) f =
      ip ρ α (fun J ↦ moll (b k) (cutBy ρ C (ε k) v J)) f := by
    refine ip_congr_ae (fun J ↦ ?_) fun _ ↦ Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    refine dbar_moll_eq hρ hC (hε k) huv (hu.locallyIntegrableOn hρ) (b k) ?_ J
    by_cases hzp : dist z p < r
    · exact Or.inl fun w hw ↦ ⟨(hgood k z hz hzp w hw).1, (hgood k z hz hzp w hw).2.2⟩
    · exact Or.inr fun w hw hwD ↦ h0 w hwD (hbad k z hzp w hw)
  refine tendsto_nhds_unique (hlim u hu (fun z hz h1 J ↦ (h0 z hz h1 J).1) g hg) ?_
  refine (hlim v hv (fun z hz h1 J ↦ (h0 z hz h1 J).2) f hf).congr fun k ↦ ?_
  rw [h _ (hsm u hu k), hdb]

/-! ### Proposition 3.4 -/

theorem ip_sum_left (hρ : IsDefining ρ) {ι : Type*} (s : Finset ι) {F : ι → Form n}
    (hF : ∀ i, MemL2 ρ α (F i)) (hg : MemL2 ρ α g) :
    MemL2 ρ α (∑ i ∈ s, F i) ∧ ip ρ α (∑ i ∈ s, F i) g = ∑ i ∈ s, ip ρ α (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨MemL2.zero, zero_ip g⟩
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ⟨(hF i).add hρ ih.1, by rw [ip_add_left hρ (hF i) ih.1 hg, ih.2]⟩

/-- A finite smooth partition of unity on the closure of `D`. -/
theorem exists_partition (hρ : IsDefining ρ) {r : (Fin n → ℂ) → ℝ}
    (hr : ∀ p ∈ closure (dom ρ), 0 < r p) :
    ∃ (t : Finset (Fin n → ℂ)) (ζ : t → (Fin n → ℂ) → ℝ), (∀ i : t, ↑i ∈ closure (dom ρ)) ∧
      (∀ i, ContDiff ℝ ∞ (ζ i)) ∧ (∀ i : t, tsupport (ζ i) ⊆ Metric.ball ↑i (r i)) ∧
        ∀ z ∈ closure (dom ρ), ∑ i, ζ i z = 1 := by
  obtain ⟨t, ht, hcov⟩ := (isCompact_closure_dom hρ).elim_nhds_subcover
    (fun p ↦ Metric.ball p (r p)) fun p hp ↦ Metric.ball_mem_nhds p (hr p hp)
  obtain ⟨ζ, hζ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (Fin n → ℂ))
    (isClosed_closure (s := dom ρ)) (fun i : t ↦ Metric.ball (i : Fin n → ℂ) (r i))
    (fun _ ↦ Metric.isOpen_ball) (fun z hz ↦ by simpa using hcov hz)
  refine ⟨t, fun i ↦ ζ i, fun i ↦ ht i i.property, fun i ↦ (ζ i).contMDiff.contDiff, fun i ↦ hζ i,
    fun z hz ↦ ?_⟩
  have h1 := ζ.sum_eq_one hz
  rwa [finsum_eq_sum_of_fintype] at h1

/-- Multiplication of a pair `(u, ∂̄u)` in `L²_α` by a smooth function. -/
theorem MemL2.leibniz (hρ : IsDefining ρ) (hu : MemL2 ρ α u) (hv : MemL2 ρ α v)
    {ζ : (Fin n → ℂ) → ℂ} (hζ : ContDiff ℝ ∞ ζ) :
    MemL2 ρ α (fun J z ↦ ζ z * u J z) ∧
      MemL2 ρ α (fun J z ↦ ζ z * v J z + wedge (dzbar · ζ z) (u · z) J) := by
  have hK := isCompact_closure_dom hρ
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hζ.continuous.continuousOn
  have hd (j : Fin n) : Continuous (dzbar j ζ) :=
    (contDiff_dzbar (m := ∞) hζ le_rfl).continuous
  choose B hB using fun j ↦ hK.exists_bound_of_continuousOn (hd j).continuousOn
  refine ⟨hu.mul_bounded hρ hζ.continuous.aestronglyMeasurable
    fun z hz ↦ hA z (subset_closure hz), ?_⟩
  refine (hv.mul_bounded hρ hζ.continuous.aestronglyMeasurable
    fun z hz ↦ hA z (subset_closure hz)).add hρ (hu.wedge_bounded hρ
      (fun j ↦ (hd j).aestronglyMeasurable) (C := ∑ j, max (B j) 0)
        (sum_nonneg fun _ _ ↦ le_max_right _ _) fun j z hz ↦ ?_)
  exact ((hB j z (subset_closure hz)).trans (le_max_left _ 0)).trans (single_le_sum
    (f := fun j ↦ max (B j) 0) (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j))

/-- **Proposition 3.4**: for `α ≥ 1` the weak and the von Neumann adjoint coincide. -/
theorem prop34 (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f) :
    IsAdjointDbar ρ α f g := by
  classical
  refine ⟨hf, hg, fun u v hu hv huv ↦ ?_⟩
  have hD := isOpen_dom hρ
  choose! ν r C hr hC hin using fun p (hp : p ∈ closure (dom ρ)) ↦ exists_inward hρ hp
  obtain ⟨t, ζ, ht, hζ, hζs, hζ1⟩ := exists_partition hρ (r := fun p ↦ r p / 2)
    fun p hp ↦ half_pos (hr p hp)
  have hζc (i) : ContDiff ℝ ∞ fun z ↦ ((ζ i z : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (hζ i)
  set U : t → Form n := fun i J z ↦ ((ζ i z : ℝ) : ℂ) * u J z with hU
  set V : t → Form n := fun i J z ↦ ((ζ i z : ℝ) : ℂ) * v J z +
    wedge (dzbar · (fun z ↦ ((ζ i z : ℝ) : ℂ)) z) (u · z) J with hV
  have hUV (i) := MemL2.leibniz hρ hu hv (hζc i)
  have hloc (i : t) : ip ρ α (U i) g = ip ρ α (V i) f := by
    refine ip_eq_of_local hρ hα hf hg (fun w hw ↦ ip_eq_ip_dbar_of_smoothUpTo hρ hα hf hg h hw)
      (hr i (ht i)) (hC i (ht i)) (hin i (ht i)) (hUV i).1 (hUV i).2
      (huv.smooth_mul hD (hu.locallyIntegrableOn hρ) (hv.locallyIntegrableOn hρ) (hζc i))
      fun z _ hz J ↦ ?_
    have hz' : z ∉ tsupport (ζ i) := fun h1 ↦ not_lt.2 hz (hζs i h1)
    have h2 : (fun z ↦ ((ζ i z : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp [hw]
    have h3 (j : Fin n) : dzbar j (fun z ↦ ((ζ i z : ℝ) : ℂ)) z = 0 := by
      rw [dzbar_congr h2, dzbar_const]
    have h4 : ((ζ i z : ℝ) : ℂ) = 0 := h2.eq_of_nhds
    simp [hU, hV, h3, h4, wedge]
  have eU : ip ρ α u g = ip ρ α (∑ i, U i) g := by
    refine ip_congr_ae (fun J ↦ ?_) fun _ ↦ Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have h1 : ∑ i, ((ζ i z : ℝ) : ℂ) = 1 := by exact_mod_cast hζ1 z (subset_closure hz)
    simp only [Finset.sum_apply, hU]
    rw [← sum_mul, h1, one_mul]
  have eV : ip ρ α v f = ip ρ α (∑ i, V i) f := by
    refine ip_congr_ae (fun J ↦ ?_) fun _ ↦ Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have h1 : ∑ i, ((ζ i z : ℝ) : ℂ) = 1 := by exact_mod_cast hζ1 z (subset_closure hz)
    have h2 (j : Fin n) : ∑ i, dzbar j (fun z ↦ ((ζ i z : ℝ) : ℂ)) z = 0 := by
      rw [← dzbar_sum _ fun i _ ↦ (hζc i).differentiable (by simp) z]
      have h3 : (fun w ↦ ∑ i, ((ζ i w : ℝ) : ℂ)) =ᶠ[𝓝 z] fun _ ↦ 1 := by
        filter_upwards [hD.mem_nhds hz] with w hw
        exact_mod_cast hζ1 w (subset_closure hw)
      rw [dzbar_congr h3, dzbar_const]
    simp only [Finset.sum_apply, hV, wedge]
    rw [sum_add_distrib, ← sum_mul, h1, one_mul, sum_comm, sum_eq_zero, add_zero]
    intro j _
    simp only [mul_assoc, ← mul_sum]
    rw [← sum_mul, h2, zero_mul, mul_zero]
  rw [eU, eV, (ip_sum_left hρ _ (fun i ↦ (hUV i).1) hg).2,
    (ip_sum_left hρ _ (fun i ↦ (hUV i).2) hf).2]
  exact sum_congr rfl fun i _ ↦ hloc i

/-- **Proposition 3.4** as an equivalence: for `α ≥ 1` the von Neumann adjoint is the adjoint in the
sense of distributions, that is, tested on test forms. -/
theorem prop34_iff (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IsAdjointDbar ρ α f g ↔
      ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f := by
  have hD := isOpen_dom hρ
  exact ⟨fun h φ hφ ↦ h.2.2 φ (dbar φ) (MemL2.of_isTest hρ hφ)
    (MemL2.of_isTest hρ (isTest_dbar hφ))
    (.of_contDiffOn hD fun J ↦ ((hφ J).1.of_le (by simp)).contDiffOn), prop34 hρ hα hf hg⟩

end CH
