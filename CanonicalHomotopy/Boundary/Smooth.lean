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

/-- The mean of `w̄ c` over `|w|² = -ρ(z)` is `-ρ(z)` times a function smooth up to the boundary. -/
theorem exists_smooth_mean_conj_mul (hρ : IsDefining ρ) {c : (Fin (n + 1) → ℂ) → ℂ}
    (hc : ContDiffOn ℝ ∞ c (closure (dom (rhoUp ρ)))) :
    ∃ F, ContDiffOn ℝ ∞ F (closure (dom ρ)) ∧ ∀ z ∈ dom ρ,
      ∫ τ, conj τ * c (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure = (√(-ρ z) : ℂ) * F z := by
  set κ : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) 1)).map fun s ↦ s ^ 2 with hκdef
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure κ := Measure.isFiniteMeasure_map _ _
  have hsq : Measurable fun s : ℝ ↦ s ^ 2 := by fun_prop
  have hκ : ∀ᵐ l ∂κ, l ∈ Icc (0 : ℝ) 1 := by
    refine (ae_map_iff hsq.aemeasurable (p := (· ∈ Icc (0 : ℝ) 1)) measurableSet_Icc).2 ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      ⟨sq_nonneg s, pow_le_one₀ hs.1.le hs.2⟩
  have hw := contDiffOn_dwWithin hρ hc
  have hwb := contDiffOn_dwbarWithin hρ hc
  refine ⟨fun z ↦ discMean ρ κ 0 (dwWithin ρ c) z + discMean ρ κ (-2) (dwbarWithin ρ c) z,
    (contDiffOn_discMean hρ hκ Even.zero hw).add
      (contDiffOn_discMean hρ hκ even_two.neg hwb), fun z hz ↦ ?_⟩
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have ht : 0 ≤ -ρ z := neg_nonneg.2 (rho_nonpos hρ hzc)
  set x := √(-ρ z) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set S := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hmem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {τ : ℂ} (hτ : ‖τ‖ = 1) :
      (Fin.snoc z (((s * x : ℝ) : ℂ) * τ) : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
    refine snoc_mem_closure_dom hρ hzc ?_
    rw [norm_mul, hτ, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 hx0),
      mul_pow, hx, Real.sq_sqrt ht]
    exact mul_le_of_le_one_left ht (pow_le_one₀ hs.1 hs.2)
  -- the integrands along the radii
  set H : ℂ → ((Fin (n + 1) → ℂ) → ℂ) → ℝ × ℂ → ℂ := fun a d q ↦
    a * d (Fin.snoc z (((q.1 * x : ℝ) : ℂ) * q.2) : Fin (n + 1) → ℂ) with hH
  have hsI : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), s ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ Ioc_subset_Icc_self hs
  have hdc {d : (Fin (n + 1) → ℂ) → ℂ}
      (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ)))) :
      ContinuousOn (fun q : ℝ × ℂ ↦ d (Fin.snoc z (((q.1 * x : ℝ) : ℂ) * q.2))) S :=
    hd.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun q hq ↦
      hmem hq.1 (by simpa using hq.2)
  have hτ0 : ∀ q ∈ S, q.2 ≠ 0 := fun q hq ↦
    norm_ne_zero_iff.1 (by simp [show ‖q.2‖ = 1 by simpa using hq.2])
  have hint {d : (Fin (n + 1) → ℂ) → ℂ} (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ))))
      (k : ℤ) : Integrable (fun q : ℝ × ℂ ↦ H (q.2 ^ k) d q)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod circleMeasure) :=
    integrable_prod_circle hsI
      ((continuousOn_snd.zpow₀ k fun q hq ↦ Or.inl (hτ0 q hq)).mul (hdc hd))
  -- the means of `F`, as integrals along the radii
  have hF (k : ℤ) {d : (Fin (n + 1) → ℂ) → ℂ}
      (hd : ContDiffOn ℝ ∞ d (closure (dom (rhoUp ρ)))) : discMean ρ κ k d z =
      ∫ q, H (q.2 ^ k) d q ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod circleMeasure := by
    have hi := integrable_discMean hρ hκ k hd.continuousOn hzc
    rw [discMean, integral_prod _ hi, integral_prod _ (hint hd k), hκdef,
      integral_map hsq.aemeasurable (hκdef ▸ hi.integral_prod_left.aestronglyMeasurable)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [hH]
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1.le]
  -- the radial formula on each circle
  have hrad : ∀ᵐ τ ∂circleMeasure, conj τ * c (Fin.snoc z ((x : ℂ) * τ)) =
      τ ^ (-1 : ℤ) * c (Fin.snoc z 0) + (x : ℂ) * ∫ s in Ioc (0 : ℝ) 1,
        (H (τ ^ (0 : ℤ)) (dwWithin ρ c) (s, τ) + H (τ ^ (-2 : ℤ)) (dwbarWithin ρ c) (s, τ)) := by
    filter_upwards [ae_norm_circleMeasure] with τ hτ
    have hτ' : τ ≠ 0 := norm_ne_zero_iff.1 (by simp [hτ])
    have hconj : conj τ = τ⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm, Complex.mul_conj', hτ]; simp
    set g' : ℝ → ℂ := fun y ↦ τ * dwWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) +
      conj τ * dwbarWithin ρ c (Fin.snoc z ((y : ℂ) * τ)) with hg'
    have hder (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivWithinAt
        (fun y : ℝ ↦ c (Fin.snoc z ((y : ℂ) * τ))) (g' y) (Icc 0 x) y :=
      hasDerivWithinAt_radius hρ hc hzc hτ hy
    have hg'c : ContinuousOn g' (Icc 0 x) := fun y hy ↦
      (hasDerivWithinAt_radius2 hρ hc hzc hτ hy).continuousWithinAt
    have hftc : ∫ y in (0 : ℝ)..x, g' y =
        c (Fin.snoc z ((x : ℂ) * τ)) - c (Fin.snoc z (((0 : ℝ) : ℂ) * τ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun y : ℝ ↦ c (Fin.snoc z ((y : ℂ) * τ))) hx0
        (fun y hy ↦ (hder y hy).continuousWithinAt) (fun y hy ↦ ?_)
        (hg'c.intervalIntegrable_of_Icc hx0)
      exact (hder y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hsc := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) g' x
    rw [zero_mul, one_mul, hftc, intervalIntegral.integral_of_le zero_le_one,
      Complex.real_smul, Complex.ofReal_zero, zero_mul] at hsc
    have he : ∫ s in Ioc (0 : ℝ) 1, (H (τ ^ (0 : ℤ)) (dwWithin ρ c) (s, τ) +
        H (τ ^ (-2 : ℤ)) (dwbarWithin ρ c) (s, τ)) =
        conj τ * ∫ s in Ioc (0 : ℝ) 1, g' (s * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [hH, hg', hconj, _root_.zpow_neg, zpow_ofNat]
      field_simp
    rw [he, _root_.zpow_neg_one, ← hconj, mul_left_comm (x : ℂ), hsc]
    ring
  have h1 := (integrable_zpow_circleMeasure (-1)).mul_const (c (Fin.snoc z 0))
  have h2 := (hint hw 0).add (hint hwb (-2))
  have h3 : Integrable (fun τ ↦ (x : ℂ) * ∫ s in Ioc (0 : ℝ) 1,
      (H (τ ^ (0 : ℤ)) (dwWithin ρ c) (s, τ) + H (τ ^ (-2 : ℤ)) (dwbarWithin ρ c) (s, τ)))
      circleMeasure := h2.integral_prod_right.const_mul _
  dsimp only
  rw [integral_congr_ae hrad, integral_add h1 h3, integral_mul_const,
    integral_zpow_circleMeasure, integral_const_mul, hF 0 hw, hF (-2) hwb,
    ← integral_add (hint hw 0) (hint hwb (-2)), integral_prod_symm _ (by exact h2)]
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
  have ha (j : Fin (n + 1)) : ContDiff ℝ ∞ fun x ↦ dbarRho (rhoUp ρ) x j := by
    have hr : ContDiff ℝ ∞ fun x ↦ (rhoUp ρ x : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hρ.rhoUp.contDiff
    have hd (v : Fin (n + 1) → ℂ) :
        ContDiff ℝ ∞ fun x ↦ fderiv ℝ (fun w ↦ (rhoUp ρ w : ℂ)) x v :=
      (hr.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    unfold dbarRho dzbar
    exact ((hd _).add (contDiff_const.mul (hd _))).div_const 2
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
