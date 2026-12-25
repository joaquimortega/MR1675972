/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Solvability
import CanonicalHomotopy.SolvabilityB.Shell

/-!
# Neighbourhoods of the closure of the domain

`IsDefining ρ` says nothing about `ρ` outside `closure D`. This file finds a bounded open set `N`
that contains `closure D`, on which `ρ` is strictly plurisubharmonic and positive outside `closure
D`. The sets `U_s = {z ∈ N | ρ z < s}`, for small `s > 0`, are the pseudoconvex neighbourhoods of
`closure D` on which the equation `∂̄u = f` is solved; `U_0 = D` (module M15, part B; see
`blueprint/M15_SolvabilityB.md`, section 1).

## Main statements

* `exists_isCollar`: the neighbourhood `N`.
* `IsCollar.exists_isPshExhaustion`: `U_s` has a smooth strictly plurisubharmonic exhaustion.
* `IsCollar.exists_isWeakDbar`, `exists_isWeakDbar_dom_shell`: the estimate `E(q)` on `U_s` and on
  `D`.
* `volume_frontier_dom`: `∂D` is a null set.
* `IsCollar.tendsto_integral_collar`: `∫_{U_s} g → ∫_D g` as `s → 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n q : ℕ} {ρ g : (Fin n → ℂ) → ℝ} {N : Set (Fin n → ℂ)} {c s s₀ : ℝ} {f : Form n}
  {z : Fin n → ℂ}

/-! ## The neighbourhood `N` -/

/-- `N` is a bounded open neighbourhood of `closure D` on which `i∂∂̄ρ ≥ c i∂∂̄|z|²` and `ρ > 0`
outside `closure D`, and the sets `{z ∈ N | ρ z ≤ s}` are compact for `s < s₀`. -/
structure IsCollar (ρ : (Fin n → ℂ) → ℝ) (N : Set (Fin n → ℂ)) (c s₀ : ℝ) : Prop where
  isOpen : IsOpen N
  isBounded : Bornology.IsBounded N
  closure_subset : closure (dom ρ) ⊆ N
  pos : ∀ z ∈ N, z ∉ closure (dom ρ) → 0 < ρ z
  c_pos : 0 < c
  le_levi : ∀ z ∈ N, ∀ v, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi ρ z v
  s₀_pos : 0 < s₀
  isCompact : ∀ s < s₀, IsCompact {z ∈ N | ρ z ≤ s}

/-- The set `U_s = {z ∈ N | ρ z < s}`. -/
def collar (ρ : (Fin n → ℂ) → ℝ) (N : Set (Fin n → ℂ)) (s : ℝ) : Set (Fin n → ℂ) :=
  {z ∈ N | ρ z < s}

theorem rho_eq_zero_of_mem_frontier (hρ : IsDefining ρ) (hz : z ∈ frontier (dom ρ)) : ρ z = 0 := by
  rw [(isOpen_dom hρ).frontier_eq] at hz
  exact le_antisymm (rho_nonpos hρ hz.1) (not_lt.1 hz.2)

/-- `∂∂̄ρ` is uniformly positive on a neighbourhood of `closure D`. -/
theorem exists_isOpen_le_levi (hρ : IsDefining ρ) : ∃ c, 0 < c ∧ ∃ N, IsOpen N ∧
    closure (dom ρ) ⊆ N ∧ ∀ z ∈ N, ∀ v, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi ρ z v := by
  obtain ⟨c, hc, hle⟩ := exists_le_re_betaMatrix hρ
  set δ : (Fin n → ℂ) → (Fin n → ℂ) → ℝ :=
    fun z p ↦ ∑ j, ∑ k, ‖betaMatrix ρ z j k - betaMatrix ρ p j k‖
  refine ⟨c / 2, half_pos hc, ⋃ p ∈ closure (dom ρ), {z | δ z p < c / 2}, ?_,
    fun p hp ↦ mem_biUnion hp (show δ p p < c / 2 by simpa [δ] using half_pos hc),
    fun z hz v ↦ ?_⟩
  · refine isOpen_biUnion fun p _ ↦ isOpen_lt ?_ continuous_const
    exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
      ((contDiff_betaMatrix hρ.contDiff j k).continuous.sub continuous_const).norm
  obtain ⟨p, hp, hz⟩ := mem_iUnion₂.1 hz
  have key (w : Fin n → ℂ) : c / 2 * ∑ j, ‖w j‖ ^ 2 ≤
      (∑ j, ∑ k, betaMatrix ρ z j k * w j * conj (w k)).re := by
    set S : ℝ := ∑ j, ‖w j‖ ^ 2 with hS
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
    have hw (j k : Fin n) : ‖w j‖ * ‖w k‖ ≤ S := by
      have h1 (i : Fin n) : ‖w i‖ ^ 2 ≤ S :=
        single_le_sum (f := fun i ↦ ‖w i‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      nlinarith [h1 j, h1 k, sq_nonneg (‖w j‖ - ‖w k‖)]
    set E : ℂ := ∑ j, ∑ k, (betaMatrix ρ z j k - betaMatrix ρ p j k) * w j * conj (w k)
    have hE : ‖E‖ ≤ δ z p * S := by
      simp only [δ, sum_mul]
      refine norm_sum_le_of_le _ fun j _ ↦ norm_sum_le_of_le _ fun k _ ↦ ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw j k) (norm_nonneg _)
    have e : ∑ j, ∑ k, betaMatrix ρ z j k * w j * conj (w k) =
        (∑ j, ∑ k, betaMatrix ρ p j k * w j * conj (w k)) + E := by
      simp only [E, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    rw [e, Complex.add_re]
    have h1 := hle p hp w
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm E).trans hE)).1
    have h3 : δ z p * S ≤ c / 2 * S := mul_le_mul_of_nonneg_right hz.le hS0
    rw [← hS] at h1
    linarith
  rw [← sum_normSq_slice, mul_sum, levi, Complex.re_sum]
  exact sum_le_sum fun K _ ↦ key (slice v K)

/-- A non-zero real functional takes a negative value. -/
private theorem exists_apply_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : ∃ v, L v < 0 := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (ContinuousLinearMap.ext fun v ↦ by simpa using h v)
  rcases hv.lt_or_gt with h | h
  · exact ⟨v, h⟩
  · exact ⟨-v, by simpa using h⟩

/-- A point with `ρ z ≤ 0` where `dρ ≠ 0` belongs to `closure D`. -/
theorem mem_closure_dom_of_fderiv_ne_zero (hρ : DifferentiableAt ℝ ρ z) (hz : ρ z ≤ 0)
    (hd : fderiv ℝ ρ z ≠ 0) : z ∈ closure (dom ρ) := by
  obtain ⟨v, hv⟩ := exists_apply_neg hd
  have hl : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg : HasDerivAt (fun t : ℝ ↦ ρ (z + t • v)) (fderiv ℝ ρ z v) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (by simpa using hρ.hasFDerivAt) hl
  have ht : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝[>] 0) (𝓝 z) := by
    simpa using hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [hg.tendsto_slope_zero_right.eventually_lt_const hv, self_mem_nhdsWithin]
    with t h1 (h2 : 0 < t)
  have h3 : ρ (z + t • v) - ρ z < 0 := by
    have h4 := mul_neg_of_pos_of_neg h2 h1
    simpa [h2.ne'] using h4
  change ρ (z + t • v) < 0
  linarith

/-- `ρ` is positive outside `closure D`, near `closure D`. -/
theorem exists_isOpen_pos (hρ : IsDefining ρ) : ∃ N, IsOpen N ∧ closure (dom ρ) ⊆ N ∧
    ∀ z ∈ N, z ∉ closure (dom ρ) → 0 < ρ z := by
  have hopen : IsOpen ({z | ρ z < 0} ∪ {z | fderiv ℝ ρ z ≠ 0}) :=
    (isOpen_lt hρ.contDiff.continuous continuous_const).union
      (isOpen_ne_fun (hρ.contDiff.continuous_fderiv (by simp)) continuous_const)
  refine ⟨_, hopen, fun z hz ↦ ?_, fun z hz hzc ↦ ?_⟩
  · by_cases h : ρ z < 0
    · exact Or.inl h
    refine Or.inr (hρ.fderiv_ne_zero z ?_)
    change z ∈ frontier (dom ρ)
    rw [(isOpen_dom hρ).frontier_eq]
    exact ⟨hz, h⟩
  · have h0 : ¬ρ z < 0 := fun h ↦ hzc (subset_closure h)
    have hd : fderiv ℝ ρ z ≠ 0 := hz.resolve_left h0
    by_contra h
    exact hzc (mem_closure_dom_of_fderiv_ne_zero
      ((hρ.contDiff.differentiable (by simp)) z) (not_lt.1 h) hd)

/-- The neighbourhood `N` exists. -/
theorem exists_isCollar (hρ : IsDefining ρ) : ∃ N c s₀, IsCollar ρ N c s₀ := by
  obtain ⟨c, hc, N₁, hN₁, hD₁, hlevi⟩ := exists_isOpen_le_levi hρ
  obtain ⟨N₂, hN₂, hD₂, hpos⟩ := exists_isOpen_pos hρ
  obtain ⟨N, hN, hDN, hNO, hNc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_closure_dom hρ) (hN₁.inter hN₂) (subset_inter hD₁ hD₂)
  obtain ⟨s₀, hs₀, hfr⟩ : ∃ s₀, 0 < s₀ ∧ ∀ z ∈ frontier N, s₀ ≤ ρ z := by
    have hfc : IsCompact (frontier N) :=
      hNc.of_isClosed_subset isClosed_frontier frontier_subset_closure
    rcases (frontier N).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hfc.exists_isMinOn hne hρ.contDiff.continuous.continuousOn
    refine ⟨ρ z₀, ?_, fun z hz ↦ isMinOn_iff.1 hmin z hz⟩
    rw [hN.frontier_eq] at hz₀
    exact hpos z₀ (hNO hz₀.1).2 fun h ↦ hz₀.2 (hDN h)
  refine ⟨N, c, s₀, hN, hNc.isBounded.subset subset_closure, hDN,
    fun z hz hzc ↦ hpos z (hNO (subset_closure hz)).2 hzc, hc,
    fun z hz v ↦ hlevi z (hNO (subset_closure hz)).1 v, hs₀, fun s hs ↦ ?_⟩
  have e : {z ∈ N | ρ z ≤ s} = closure N ∩ {z | ρ z ≤ s} := by
    refine Subset.antisymm (fun z hz ↦ ⟨subset_closure hz.1, hz.2⟩) fun z hz ↦ ⟨?_, hz.2⟩
    by_contra h
    have h1 := hfr z (by rw [hN.frontier_eq]; exact ⟨hz.1, h⟩)
    have h2 : ρ z ≤ s := hz.2
    linarith
  rw [e]
  exact hNc.inter_right (isClosed_le hρ.contDiff.continuous continuous_const)

theorem IsCollar.collar_zero (h : IsCollar ρ N c s₀) : collar ρ N 0 = dom ρ := by
  ext z
  refine ⟨fun hz ↦ hz.2, fun hz ↦ ⟨h.closure_subset (subset_closure hz), hz⟩⟩

theorem IsCollar.isOpen_collar (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀) (s : ℝ) :
    IsOpen (collar ρ N s) := by
  exact h.isOpen.inter (isOpen_lt hρ.contDiff.continuous continuous_const)

theorem IsCollar.closure_dom_subset_collar (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀)
    (hs : 0 < s) : closure (dom ρ) ⊆ collar ρ N s := by
  exact fun z hz ↦ ⟨h.closure_subset hz, (rho_nonpos hρ hz).trans_lt hs⟩

theorem IsCollar.volume_collar_lt_top (h : IsCollar ρ N c s₀) (s : ℝ) :
    volume (collar ρ N s) < ⊤ := by
  exact (h.isBounded.subset fun _ (hz : _ ∈ collar ρ N s) ↦ hz.1).measure_lt_top

/-- A continuous function is in `L²` of a bounded set. -/
private theorem memLp_of_isBounded {S : Set (Fin n → ℂ)} (hS : Bornology.IsBounded S)
    {a : (Fin n → ℂ) → ℂ} (ha : Continuous a) : MemLp a 2 (volume.restrict S) := by
  have hK := hS.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (closure S)) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact (MemLp.of_bound ha.aestronglyMeasurable C
    ((ae_restrict_mem isClosed_closure.measurableSet).mono hC)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)

/-- A continuous function is in `L²(U_s)`. -/
theorem IsCollar.memLp_of_continuous (h : IsCollar ρ N c s₀) (s : ℝ) {a : (Fin n → ℂ) → ℂ}
    (ha : Continuous a) : MemLp a 2 (volume.restrict (collar ρ N s)) := by
  exact memLp_of_isBounded (h.isBounded.subset fun _ (hz : _ ∈ collar ρ N s) ↦ hz.1) ha

theorem memLp_dom_of_continuous (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ} (ha : Continuous a) :
    MemLp a 2 (volume.restrict (dom ρ)) := by
  exact memLp_of_isBounded hρ.isBounded ha

/-- `ρ` varies by less than `s` on the balls of radius `κ s` with centre in `closure D`. -/
theorem IsCollar.exists_radius (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀) :
    ∃ κ, 0 < κ ∧ κ * s₀ ≤ 1 ∧ ∀ s, 0 < s → s < s₀ → ∀ x ∈ closure (dom ρ),
      ∀ w ∈ Metric.closedBall x (κ * s), w ∈ N ∧ |ρ w - ρ x| < s := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closure_dom hρ).exists_cthickening_subset_open h.isOpen h.closure_subset
  obtain ⟨R, hR⟩ := (h.isBounded.subset hsub).subset_closedBall (0 : Fin n → ℂ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R).exists_bound_of_continuousOn
    (hρ.contDiff.continuous_fderiv (by simp)).continuousOn
  set L : ℝ := max M 0
  have hL : 0 < L + 1 := by positivity
  have hs₀ := h.s₀_pos
  set κ : ℝ := min (δ / s₀) (min (1 / s₀) (1 / (L + 1)))
  have hκ0 : 0 < κ := lt_min (div_pos hδ hs₀) (lt_min (one_div_pos.2 hs₀) (one_div_pos.2 hL))
  have h1 : κ ≤ δ / s₀ := min_le_left _ _
  have h2 : κ ≤ 1 / s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : κ ≤ 1 / (L + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, hκ0, (le_div_iff₀ hs₀).1 h2, fun s hs hs' x hx w hw ↦ ?_⟩
  have hκs : κ * s ≤ δ :=
    (mul_le_mul_of_nonneg_left hs'.le hκ0.le).trans ((le_div_iff₀ hs₀).1 h1)
  have hwc : w ∈ Metric.cthickening δ (closure (dom ρ)) :=
    Metric.cthickening_mono hκs _ (Metric.closedBall_subset_cthickening hx _ hw)
  have hxc : x ∈ Metric.cthickening δ (closure (dom ρ)) := Metric.self_subset_cthickening _ hx
  refine ⟨hsub hwc, ?_⟩
  have h4 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ρ) (C := L)
    (fun y _ ↦ (hρ.contDiff.differentiable (by simp)) y)
    (fun y hy ↦ (hM y hy).trans (le_max_left _ _))
    (convex_closedBall (0 : Fin n → ℂ) R) (hR hxc) (hR hwc)
  rw [Real.norm_eq_abs] at h4
  have h5 : ‖w - x‖ ≤ κ * s := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
  have h6 : L * κ < 1 := by
    have h7 : κ * (L + 1) ≤ 1 := (le_div_iff₀ hL).1 h3
    nlinarith
  calc |ρ w - ρ x| ≤ L * (κ * s) := h4.trans (mul_le_mul_of_nonneg_left h5 (le_max_right _ _))
    _ = L * κ * s := by ring
    _ < 1 * s := mul_lt_mul_of_pos_right h6 hs
    _ = s := one_mul s

/-! ## The equation `∂̄u = f` on `U_s` -/

/-- `s - ρ` is bounded above on `N`. -/
private theorem IsCollar.exists_neg_add_le (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀) (s : ℝ) :
    ∃ T, 0 < T ∧ ∀ z ∈ N, -(ρ z + -s) ≤ T := by
  obtain ⟨M, hM⟩ := h.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hρ.contDiff.continuous.continuousOn
  refine ⟨|M| + |s| + 1, by positivity, fun z hz ↦ ?_⟩
  have h1 := (abs_le.1 (hM z (subset_closure hz))).1
  linarith [le_abs_self M, le_abs_self s]

/-- `-A log(s - ρ)` is an exhaustion of `U_s`, for `A` large. -/
theorem IsCollar.exists_isPshExhaustion (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀) (hs : s < s₀) :
    ∃ Ψ, IsPshExhaustion (collar ρ N s) Ψ := by
  obtain ⟨T, hT0, hT⟩ := h.exists_neg_add_le hρ s
  set A : ℝ := T / c
  have hA : 0 < A := div_pos hT0 h.c_pos
  set r : (Fin n → ℂ) → ℝ := fun z ↦ ρ z + -s with hr
  have hr0 (z) (hz : z ∈ collar ρ N s) : r z < 0 := by
    have : ρ z < s := hz.2
    simp only [hr]
    linarith
  have hrc : ContDiff ℝ ∞ r := hρ.contDiff.add contDiff_const
  refine ⟨logWeight r A, h.isOpen_collar hρ s, contDiffOn_logWeight hrc A hr0,
    fun z hz w ↦ ?_, fun a ↦ ?_⟩
  · have hz0 := hr0 z hz
    have hcd : ContDiffAt ℝ 2 r z := (hrc.of_le (by exact WithTop.coe_le_coe.2 le_top)).contDiffAt
    have e : levi r z (oneForm w) = levi ρ z (oneForm w) := by
      simp only [hr, levi, betaMatrix_add_const]
    have h1 : c * ∑ j, ‖w j‖ ^ 2 ≤ levi ρ z (oneForm w) := by
      have h2 := h.le_levi z hz.1 (oneForm w)
      rw [← sum_normSq_slice, sum_eq_single (∅ : Finset (Fin n))
        (fun K _ hK ↦ by simp [slice_oneForm_of_ne w hK]) (by simp)] at h2
      simpa only [slice_oneForm_empty] using h2
    rw [← levi_oneForm, levi_logWeight hcd hz0, e]
    have hi : T⁻¹ ≤ (-r z)⁻¹ := inv_anti₀ (by linarith) (hT z hz.1)
    have hc := h.c_pos
    calc ∑ j, ‖w j‖ ^ 2 = A * (T⁻¹ * (c * ∑ j, ‖w j‖ ^ 2)) := by
          simp only [A]
          field_simp
      _ ≤ A * ((-r z)⁻¹ * levi ρ z (oneForm w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hi h1
          (mul_nonneg hc.le (sum_nonneg fun _ _ ↦ by positivity)) (inv_nonneg.2 (by linarith)))
          hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (normSum_nonneg _))) hA.le
  have key (z : Fin n → ℂ) (hz : r z < 0) :
      logWeight r A z ≤ a ↔ Real.exp (-a / A) ≤ -r z := by
    rw [← Real.le_log_iff_exp_le (neg_pos.2 hz), div_le_iff₀ hA, logWeight, neg_le, mul_comm]
  have e : {z ∈ collar ρ N s | logWeight r A z ≤ a} =
      {z ∈ N | ρ z ≤ s - Real.exp (-a / A)} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (key z (hr0 z h1)).1 h2
      simp only [hr] at h3
      exact ⟨h1.1, by linarith⟩
    · rintro ⟨h1, h2⟩
      have h3 := Real.exp_pos (-a / A)
      have h4 : z ∈ collar ρ N s := ⟨h1, by linarith⟩
      refine ⟨h4, (key z (hr0 z h4)).2 ?_⟩
      simp only [hr]
      linarith
  rw [e]
  exact h.isCompact _ (by linarith [Real.exp_pos (-a / A)])

/-- The estimate `E(q)` on `U_s`. The constant does not depend on `s`. -/
theorem IsCollar.exists_isWeakDbar (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀) (hs : s < s₀)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict (collar ρ N s)))
    (hfc : IsWeakDbar (collar ρ N s) f 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict (collar ρ N s))) ∧
      IsWeakDbar (collar ρ N s) u f ∧
      ∫ z in {z ∈ collar ρ N s | s - ε < ρ z}, normSum (u · z) ≤
        50 / c * ε * ∫ z in collar ρ N s, normSum (f · z) := by
  obtain ⟨Ψ, hΨ⟩ := h.exists_isPshExhaustion hρ hs
  obtain ⟨T, -, hT⟩ := h.exists_neg_add_le hρ s
  have hr : ContDiff ℝ ∞ fun z ↦ ρ z + -s := hρ.contDiff.add contDiff_const
  obtain ⟨u, h1, h2, h3, h4⟩ := exists_isWeakDbar_shell (r := fun z ↦ ρ z + -s) (T := T) hΨ
    hr.contDiffOn h.c_pos
    (fun z hz v ↦ by simpa only [levi, betaMatrix_add_const] using h.le_levi z hz.1 v)
    (fun z hz ↦ by
      have : ρ z < s := hz.2
      linarith)
    (fun z hz ↦ hT z hz.1) hfq hf hfc hε
  have e : {z ∈ collar ρ N s | -ε < ρ z + -s} = {z ∈ collar ρ N s | s - ε < ρ z} := by
    ext z
    refine and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨u, h1, h2, h3, e ▸ h4⟩

/-- The estimate `E(q)` on `D`. -/
theorem exists_isWeakDbar_dom_shell (hρ : IsDefining ρ) : ∃ C, 0 ≤ C ∧ ∀ q (f : Form n),
    IsDegree (q + 1) f → (∀ J, MemLp (f J) 2 (volume.restrict (dom ρ))) →
      IsWeakDbar (dom ρ) f 0 → ∀ ε, 0 < ε →
        ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict (dom ρ))) ∧
          IsWeakDbar (dom ρ) u f ∧
          ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, normSum (u · z) ≤
            C * ε * ∫ z in dom ρ, normSum (f · z) := by
  obtain ⟨N, c, s₀, hN⟩ := exists_isCollar hρ
  refine ⟨50 / c, by have := hN.c_pos; positivity, fun q f hq hf hc ε hε ↦ ?_⟩
  have h := hN.exists_isWeakDbar hρ hN.s₀_pos hq (by rwa [hN.collar_zero])
    (by rwa [hN.collar_zero]) hε
  rw [hN.collar_zero] at h
  have e : {z ∈ dom ρ | 0 - ε < ρ z} = {z | -ε < ρ z ∧ ρ z < 0} := by
    ext z; simp [dom, and_comm]
  rwa [e] at h

/-! ## The limit `s → 0` -/

/-- Near a point of `∂D` where `dρ(v) < 0`, no point of `∂D` is a translate of another one in the
direction of `v`. -/
private theorem ne_add_smul_of_frontier (hρ : IsDefining ρ) {p v a a' : Fin n → ℂ} {r τ : ℝ}
    (hr : ∀ z ∈ Metric.ball p r, fderiv ℝ ρ z v < 0)
    (ha : a ∈ frontier (dom ρ) ∩ Metric.ball p r)
    (ha' : a' ∈ frontier (dom ρ) ∩ Metric.ball p r) (hτ : 0 < τ) : a ≠ a' + τ • v := by
  intro he
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ ρ (a' + t • v)) (fderiv ℝ ρ (a' + x • v) v) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ a' + t • v) v x := by
      simpa using ((hasDerivAt_id x).smul_const v).const_add a'
    exact ((hρ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x hl
  have h0 : ρ (a' + (0 : ℝ) • v) = ρ (a' + τ • v) := by
    rw [zero_smul, add_zero, ← he, rho_eq_zero_of_mem_frontier hρ ha.1,
      rho_eq_zero_of_mem_frontier hρ ha'.1]
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hτ
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) h0
  rw [(hd x).deriv] at hx0
  have hmem : a' + x • v ∈ Metric.ball p r := by
    have h1 := (convex_ball p r).add_smul_sub_mem ha'.2 ha.2 (t := x / τ)
      ⟨div_nonneg hx.1.le hτ.le, (div_le_one hτ).2 hx.2.le⟩
    rwa [he, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hτ.ne'] at h1
  exact absurd hx0 (hr _ hmem).ne

/-- `∂D` is a null set. -/
theorem volume_frontier_dom (hρ : IsDefining ρ) : volume (frontier (dom ρ)) = 0 := by
  refine measure_null_of_locally_null _ fun p hp ↦ ?_
  obtain ⟨v, hv⟩ := exists_apply_neg (hρ.fderiv_ne_zero p hp)
  have hc : Continuous fun z ↦ fderiv ℝ ρ z v :=
    (hρ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) p hv
  refine ⟨frontier (dom ρ) ∩ Metric.ball p r,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p hr), ?_⟩
  set t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht : Function.Injective t := fun i j h ↦ by simpa [t] using h
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume (fun k ↦ t k • v)
    ?_ (fun i j hij ↦ ?_)
    (isClosed_frontier.measurableSet.inter measurableSet_ball)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := ‖v‖)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    simp only [t]
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  · rw [Function.onFun, Set.singleton_add, Set.singleton_add, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', he⟩
    change t j • v + a' = t i • v + a at he
    rcases (ht.ne hij).lt_or_gt with h | h
    · refine ne_add_smul_of_frontier hρ hball ha ha' (sub_pos.2 h) ?_
      rw [sub_smul, ← add_sub_assoc, add_comm a', he, add_sub_cancel_left]
    · refine ne_add_smul_of_frontier hρ hball ha' ha (sub_pos.2 h) ?_
      rw [sub_smul, ← add_sub_assoc, add_comm a, ← he, add_sub_cancel_left]

/-- `∫_{U_s} g → ∫_D g` as `s → 0`. -/
theorem IsCollar.tendsto_integral_collar (hρ : IsDefining ρ) (h : IsCollar ρ N c s₀)
    (hg : Continuous g) :
    Tendsto (fun s ↦ ∫ z in collar ρ N s, g z) (𝓝[>] 0) (𝓝 (∫ z in dom ρ, g z)) := by
  have hm (s : ℝ) : MeasurableSet (collar ρ N s) := (h.isOpen_collar hρ s).measurableSet
  have hlim : ∫ z in dom ρ, g z = ∫ z, (closure (dom ρ)).indicator g z := by
    rw [integral_indicator isClosed_closure.measurableSet]
    exact (setIntegral_congr_set
      (closure_ae_eq_of_null_frontier (volume_frontier_dom hρ))).symm
  rw [hlim]
  simp only [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (N.indicator fun z ↦ ‖g z‖)
    (Eventually.of_forall fun s ↦ hg.aestronglyMeasurable.indicator (hm s))
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun z ↦ ?_) ?_
    (Eventually.of_forall fun z ↦ tendsto_nhds_of_eventually_eq ?_)
  · rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset (fun _ (hz : _ ∈ collar ρ N s) ↦ hz.1)
      (fun _ ↦ norm_nonneg _) z
  · rw [integrable_indicator_iff h.isOpen.measurableSet]
    exact (hg.norm.continuousOn.integrableOn_compact h.isBounded.isCompact_closure).mono_set
      subset_closure
  by_cases hz : z ∈ closure (dom ρ)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [indicator_of_mem hz, indicator_of_mem (h.closure_dom_subset_collar hρ hs hz)]
  by_cases hzN : z ∈ N
  · filter_upwards [Ioo_mem_nhdsGT (h.pos z hzN hz)] with s hs
    rw [indicator_of_notMem hz, indicator_of_notMem (fun h' : z ∈ collar ρ N s ↦ ?_)]
    exact lt_asymm hs.2 h'.2
  · exact Eventually.of_forall fun s ↦ by
      rw [indicator_of_notMem hz,
        indicator_of_notMem fun h' : z ∈ collar ρ N s ↦ hzN h'.1]

end CH
