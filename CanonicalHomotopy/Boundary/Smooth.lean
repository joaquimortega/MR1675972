/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.DiscMean
public import CanonicalHomotopy.Boundary.Fibre

/-!
# Proposition 4.2: smoothness

`f` is smooth up to the boundary if and only if `f̃|_b` is smooth; see
`blueprint/M12_Boundary.md`, section 12.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ}

/-- The image of Lebesgue measure on `(0, 1]` under `s ↦ s²`. -/
private def smooth_sqMeasure : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).map fun s ↦ s ^ 2

private instance : IsFiniteMeasure smooth_sqMeasure :=
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  Measure.isFiniteMeasure_map _ _

private theorem smooth_ae_sqMeasure : ∀ᵐ l ∂smooth_sqMeasure, l ∈ Icc (0 : ℝ) 1 := by
  have hsq : Measurable fun s : ℝ ↦ s ^ 2 := by fun_prop
  refine (ae_map_iff hsq.aemeasurable (p := (· ∈ Icc (0 : ℝ) 1)) measurableSet_Icc).2 ?_
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    ⟨sq_nonneg s, pow_le_one₀ hs.1.le hs.2⟩

/-- A function continuous up to the boundary, times a power of `τ`, is integrable along the
radii of the discs. -/
private theorem smooth_integrable_radius (hρ : IsDefining ρ) {d : (Fin (n + 1) → ℂ) → ℂ}
    (hd : ContinuousOn d (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (k : ℤ) :
    Integrable (fun q : ℝ × ℂ ↦
        q.2 ^ k * d (Fin.snoc z (((q.1 * √(-ρ z) : ℝ) : ℂ) * q.2)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod circleMeasure) := by
  have hsI : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ Ioc_subset_Icc_self hs
  have hτ0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1, q.2 ≠ 0 := fun q hq ↦
    norm_ne_zero_iff.1 (by simp [show ‖q.2‖ = 1 by simpa using hq.2])
  refine integrable_prod_circle hsI
    ((continuousOn_snd.zpow₀ k fun q hq ↦ Or.inl (hτ0 q hq)).mul
      (hd.comp (Continuous.continuousOn (by fun_prop)) fun q hq ↦ ?_))
  exact snoc_ofReal_mul_mem_closure_dom hρ hz (by simpa using hq.2)
    ⟨mul_nonneg hq.1.1 (Real.sqrt_nonneg _), mul_le_of_le_one_left (Real.sqrt_nonneg _) hq.1.2⟩

/-- The mean for `smooth_sqMeasure`, as an integral along the radii. -/
private theorem smooth_discMean_eq (hρ : IsDefining ρ) {d : (Fin (n + 1) → ℂ) → ℂ}
    (hd : ContinuousOn d (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) (k : ℤ) :
    discMean ρ smooth_sqMeasure k d z =
      ∫ q : ℝ × ℂ, q.2 ^ k * d (Fin.snoc z (((q.1 * √(-ρ z) : ℝ) : ℂ) * q.2))
        ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod circleMeasure := by
  have hsq : Measurable fun s : ℝ ↦ s ^ 2 := by fun_prop
  have hi := integrable_discMean hρ smooth_ae_sqMeasure k hd hz
  rw [discMean, integral_prod _ hi, integral_prod _ (smooth_integrable_radius hρ hd hz k)]
  have hm := hi.integral_prod_left.aestronglyMeasurable
  unfold smooth_sqMeasure at hm ⊢
  rw [integral_map hsq.aemeasurable hm]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  dsimp only
  rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le]

/-- The fundamental theorem of calculus along the radius `τ` of the disc over `z`. -/
private theorem smooth_radial_formula (hρ : IsDefining ρ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) {z : Fin n → ℂ}
    (hz : z ∈ closure (dom ρ)) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    conj τ * c (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      τ ^ (-1 : ℤ) * c (Fin.snoc z 0) + (√(-ρ z) : ℂ) * ∫ s in Ioc (0 : ℝ) 1,
        (τ ^ (0 : ℤ) * dwWithin ρ c (Fin.snoc z (((s * √(-ρ z) : ℝ) : ℂ) * τ)) +
          τ ^ (-2 : ℤ) * dwbarWithin ρ c (Fin.snoc z (((s * √(-ρ z) : ℝ) : ℂ) * τ))) := by
  set x := √(-ρ z)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hτ' : τ ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ])
  have hconj : conj τ = τ⁻¹ := (Complex.inv_eq_conj hτ).symm
  set g' : ℝ → ℂ := fun y ↦ τ * dwWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) +
    conj τ * dwbarWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) with hg'
  have hg'c : ContinuousOn g' (Icc 0 x) := fun y hy ↦
    (hasDerivWithinAt_radius2 hρ hc hz hτ hy).continuousWithinAt
  have hsc := sub_eq_mul_setIntegral_Ioc (g := fun y : ℝ ↦ c (Fin.snoc z ((y : ℂ) * τ)))
    hx0 (fun y hy ↦ hasDerivWithinAt_radius hρ hc hz hτ hy) hg'c
  rw [Complex.ofReal_zero, zero_mul] at hsc
  have he : ∫ s in Ioc (0 : ℝ) 1,
      (τ ^ (0 : ℤ) * dwWithin ρ c (Fin.snoc z (((s * x : ℝ) : ℂ) * τ)) +
        τ ^ (-2 : ℤ) * dwbarWithin ρ c (Fin.snoc z (((s * x : ℝ) : ℂ) * τ))) =
      conj τ * ∫ s in Ioc (0 : ℝ) 1, g' (s * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [hg', hconj, _root_.zpow_neg, zpow_ofNat]
    field_simp
  rw [he, _root_.zpow_neg_one, ← hconj, mul_left_comm (x : ℂ), ← hsc]
  ring

/-- The mean of `w̄ c` over `|w|² = -ρ(z)` is `-ρ(z)` times a function smooth up to the boundary. -/
theorem exists_smooth_mean_conj_mul (hρ : IsDefining ρ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ∃ F, ContDiffOn ℝ ∞ F (closure (dom ρ)) ∧ ∀ z ∈ dom ρ,
      ∫ τ, conj τ * c (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure = (√(-ρ z) : ℂ) * F z := by
  have hκ := smooth_ae_sqMeasure
  have hw := contDiffOn_dwWithin hρ hc
  have hwb := contDiffOn_dwbarWithin hρ hc
  refine ⟨fun z ↦ discMean ρ smooth_sqMeasure 0 (dwWithin ρ c) z +
      discMean ρ smooth_sqMeasure (-2) (dwbarWithin ρ c) z,
    (contDiffOn_discMean hρ hκ Even.zero hw).add
      (contDiffOn_discMean hρ hκ even_two.neg hwb), fun z hz ↦ ?_⟩
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have h1 := (integrable_zpow_circleMeasure (-1)).mul_const (c (Fin.snoc z 0))
  have hi0 := smooth_integrable_radius hρ hw.continuousOn hzc 0
  have hi2 := smooth_integrable_radius hρ hwb.continuousOn hzc (-2)
  have h2 : Integrable (fun q : ℝ × ℂ ↦
      q.2 ^ (0 : ℤ) * dwWithin ρ c (Fin.snoc z (((q.1 * √(-ρ z) : ℝ) : ℂ) * q.2)) +
        q.2 ^ (-2 : ℤ) * dwbarWithin ρ c (Fin.snoc z (((q.1 * √(-ρ z) : ℝ) : ℂ) * q.2)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod circleMeasure) := hi0.add hi2
  have h3 := h2.integral_prod_right.const_mul (√(-ρ z) : ℂ)
  dsimp only
  rw [integral_congr_ae (ae_norm_circleMeasure.mono fun τ hτ ↦
      smooth_radial_formula hρ hc hzc hτ), integral_add h1 h3, integral_mul_const,
    integral_zpow_circleMeasure, integral_const_mul,
    smooth_discMean_eq hρ hw.continuousOn hzc, smooth_discMean_eq hρ hwb.continuousOn hzc,
    ← integral_add hi0 hi2, integral_prod_symm _ h2]
  simp

theorem isSmoothB_lift (hρ : IsDefining ρ) {f : Form n} (hf : SmoothUpTo ρ f) :
    IsSmoothB (rhoUp ρ) (lift f) := by
  intro K
  refine ⟨fun x ↦ tang (rhoUp ρ) (lift f) x K, ?_, fun _ _ ↦ rfl⟩
  have hl (J : Finset (Fin (n + 1))) :
      ContDiffOn ℝ ∞ (lift f J) (closure (dom (rhoUp ρ))) := by
    change ContDiffOn ℝ ∞ (fun x : Fin (n + 1) → ℂ ↦ if Fin.last n ∈ J then 0 else
      f {j | Fin.castSucc j ∈ J} (Fin.init x)) _
    split_ifs
    · exact contDiffOn_const
    · exact (hf _).comp (initL n).contDiff.contDiffOn fun x hx ↦ init_mem_closure_dom hx
  have ha := contDiff_dbarRho hρ.rhoUp.contDiff
  simp only [tang, wedge]
  exact ContDiffOn.sum fun j _ ↦ (contDiffOn_const.mul (ha j).contDiffOn).mul (hl _)

/-- **Proposition 4.2**, smoothness, for every `D`: `f` is smooth on the closure of `D` if and only
if `f̃|_b` is smooth on `∂D̃` (both up to null sets). -/
theorem prop42_smooth (hρ : IsDefining ρ) (f : Form n) :
    (∃ F, SmoothUpTo ρ F ∧ ∀ J, F J =ᵐ[volume.restrict (dom ρ)] f J) ↔
      ∃ G, IsSmoothB (rhoUp ρ) G ∧ TangEq (rhoUp ρ) G (lift f) := by
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨lift F, isSmoothB_lift hρ hF, (tangEq_lift_iff hρ).2 h⟩
  · rintro ⟨G, hG, h⟩
    have key (I : Finset (Fin n)) : ∃ F, ContDiffOn ℝ ∞ F (closure (dom ρ)) ∧
        F =ᵐ[volume.restrict (dom ρ)] f I := by
      obtain ⟨g, hg, hgG⟩ := hG (insert (Fin.last n) (lowSet I))
      obtain ⟨F, hF, hFg⟩ := exists_smooth_mean_conj_mul hρ hg
      refine ⟨fun z ↦ (-1) ^ #I * F z, contDiffOn_const.mul hF, ?_⟩
      have hq : ∀ᵐ q ∂fibProd ρ, g (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) =
          (-1) ^ #I * ((√(-ρ q.1) : ℂ) * q.2) * f I q.1 := by
        filter_upwards [(ae_bdryMeasure_rhoUp hρ _).1 h, ae_mem_fibProd hρ] with q h1 h2
        rw [← hgG _ (snoc_mem_frontier_dom hρ h2.1 h2.2), h1]
        have h3 := topPart_tang_rhoUp hρ (lift f) h2.1 h2.2 I
        rw [fibreForm_lift] at h3
        exact h3
      filter_upwards [Measure.ae_ae_of_ae_prod hq, ae_restrict_mem (measurableSet_dom hρ)]
        with z h1 hz
      have ht : (√(-ρ z) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (neg_pos.2 hz)).ne'
      have h2 : ∫ τ, conj τ * g (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure =
          (√(-ρ z) : ℂ) * ((-1) ^ #I * f I z) := by
        have h3 : ∀ᵐ τ ∂circleMeasure, conj τ * g (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
            (√(-ρ z) : ℂ) * ((-1) ^ #I * f I z) := by
          filter_upwards [h1, ae_norm_circleMeasure] with τ h4 hτ
          have h5 : conj τ * τ = 1 := by rw [Complex.conj_mul', hτ]; simp
          rw [h4]
          linear_combination ((√(-ρ z) : ℂ) * (-1) ^ #I * f I z) * h5
        rw [integral_congr_ae h3]
        simp
      have h6 : F z = (-1) ^ #I * f I z := mul_left_cancel₀ ht ((hFg z hz).symm.trans h2)
      change (-1) ^ #I * F z = f I z
      rw [h6, ← mul_assoc, ← mul_pow]
      simp
    choose F hF hFf using key
    exact ⟨F, hF, hFf⟩

end CH
