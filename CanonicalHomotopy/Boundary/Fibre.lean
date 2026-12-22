/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Space
public import CanonicalHomotopy.UpDown.AdjointM

/-!
# `L²_b(∂D̃)` in the coordinates `(z, τ)`

Proposition 4.1 (i) for `α = 1`, and the adjoint `M` of `f ↦ f̃|_b`; see
`blueprint/M12_Boundary.md`, section 7.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F G : Form (n + 1)}

/-! ## At a point of `∂D̃` -/

/-- The signs `(-1)^#I` cancel in `formInner`. -/
theorem fibre_formInner_sign (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ)
    (c d : ℂ) : formInner G (fun I ↦ (-1) ^ #I * c * v I) (fun I ↦ (-1) ^ #I * d * w I) =
      c * conj d * formInner G v w := by
  simp only [formInner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases h : #J = #I
  · have h1 : ((-1 : ℂ) ^ #I) * (-1) ^ #I = 1 := by rw [← mul_pow]; simp
    simp only [map_mul, map_pow, map_neg, map_one, h]
    linear_combination gramMatrix G I J * c * conj d * v I * conj (w J) * h1
  · simp [gramMatrix_eq_zero G h]

/-- Wedging and the sign `(-1)^#I` anticommute. -/
theorem fibre_wedge_sign (a : Fin n → ℂ) (g : Finset (Fin n) → ℂ) (I : Finset (Fin n)) :
    wedge a (fun J ↦ (-1) ^ #J * g J) I = -((-1) ^ #I * wedge a g I) := by
  simp only [wedge, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h : (-1 : ℂ) ^ #I = (-1) ^ #(I.erase j) * (-1) := by
    rw [← pow_succ, Finset.card_erase_add_one hj]
  rw [h]
  ring

private theorem fibre_sqrt_ne_zero {z : Fin n → ℂ} (hz : ρ z < 0) : (√(-ρ z) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (neg_pos.2 hz)).ne'

private theorem fibre_conj_mul_self {τ : ℂ} (hτ : ‖τ‖ = 1) : conj τ * τ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]
  simp

theorem lowPart_tang_rhoUp (hρ : IsDefining ρ) (F : Form (n + 1)) (z : Fin n → ℂ) (τ : ℂ) :
    lowPart (tang (rhoUp ρ) F (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) =
      wedge (dbarRho ρ z) (fibreForm ρ F z τ) := by
  have h : fibreForm ρ F z τ = lowPart (F · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) -
      (conj τ / (√(-ρ z) : ℂ)) • wedge (dbarRho ρ z)
        (fun I ↦ (-1) ^ #I * topPart (F · (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) I) := rfl
  rw [tang, lowPart_wedge, init_dbarRho_rhoUp hρ, Fin.init_snoc, h, sub_eq_add_neg, wedge_add,
    wedge_neg, wedge_smul, wedge_self, smul_zero, neg_zero, add_zero]

theorem topPart_tang_rhoUp (hρ : IsDefining ρ) (F : Form (n + 1)) {z : Fin n → ℂ} (hz : ρ z < 0)
    {τ : ℂ} (hτ : ‖τ‖ = 1) (I : Finset (Fin n)) :
    topPart (tang (rhoUp ρ) F (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) I =
      (-1) ^ #I * ((√(-ρ z) : ℂ) * τ) * fibreForm ρ F z τ I := by
  set x : Fin (n + 1) → ℂ := Fin.snoc z ((√(-ρ z) : ℂ) * τ)
  set b : Finset (Fin n) → ℂ := fun J ↦ (-1) ^ #J * topPart (F · x) J with hb
  have htop : topPart (F · x) = fun J ↦ (-1) ^ #J * b J := by
    ext J
    simp only [hb, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hm : fibreForm ρ F z τ I = lowPart (F · x) I -
      conj τ / (√(-ρ z) : ℂ) * wedge (dbarRho ρ z) b I := rfl
  have hinit : (Fin.init x : Fin n → ℂ) = z := Fin.init_snoc _ _
  have hlast : x (Fin.last n) = (√(-ρ z) : ℂ) * τ := Fin.snoc_last _ _
  have h1 : (√(-ρ z) : ℂ) * τ * (conj τ / (√(-ρ z) : ℂ)) = 1 := by
    have := fibre_sqrt_ne_zero hz
    field_simp
    linear_combination fibre_conj_mul_self hτ
  rw [tang, topPart_wedge, dbarRho_rhoUp_last hρ, init_dbarRho_rhoUp hρ, hinit, hlast, htop,
    fibre_wedge_sign, hm]
  linear_combination (((-1) ^ #I) * wedge (dbarRho ρ z) b I) * h1

theorem densityB_rhoUp (hρ : IsDefining ρ) (F G : Form (n + 1)) {z : Fin n → ℂ} (hz : ρ z < 0)
    {τ : ℂ} (hτ : ‖τ‖ = 1) :
    densityB (rhoUp ρ) F G (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      2 * density ρ 1 (fun J _ ↦ fibreForm ρ F z τ J) (fun J _ ↦ fibreForm ρ G z τ J) z := by
  set x : Fin (n + 1) → ℂ := Fin.snoc z ((√(-ρ z) : ℂ) * τ)
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have hinit : (Fin.init x : Fin n → ℂ) = z := Fin.init_snoc _ _
  have htop (H : Form (n + 1)) : topPart (tang (rhoUp ρ) H x) =
      fun I ↦ (-1) ^ #I * ((√(-ρ z) : ℂ) * τ) * fibreForm ρ H z τ I :=
    funext fun I ↦ topPart_tang_rhoUp hρ H hz hτ I
  have hw : ((√(-ρ z) : ℂ) * τ) * conj ((√(-ρ z) : ℂ) * τ) = (-ρ z : ℂ) := by
    have h2 : (√(-ρ z) : ℂ) * √(-ρ z) = (-ρ z : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (neg_nonneg.2 hz.le)
    rw [map_mul, Complex.conj_ofReal]
    linear_combination (τ * conj τ) * h2 + (-ρ z : ℂ) * fibre_conj_mul_self hτ
  have hz' : z ∈ dom ρ := hz
  rw [densityB, betaMatrix_rhoUp_inv hρ (by rwa [hinit]), betaMatrix_rhoUp hρ, blockUp_det,
    hinit, formInner_blockUp, lowPart_tang_rhoUp hρ, lowPart_tang_rhoUp hρ, htop, htop,
    fibre_formInner_sign, hw, density_eq hρ 1 _ _ hz', sub_self, Real.rpow_zero]
  push_cast
  ring

/-! ## The spaces -/

private theorem fibre_tang_eq_iff (hρ : IsDefining ρ) (F G : Form (n + 1)) {z : Fin n → ℂ}
    (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    tang (rhoUp ρ) F (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
        tang (rhoUp ρ) G (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ↔
      fibreForm ρ F z τ = fibreForm ρ G z τ := by
  have hw : (√(-ρ z) : ℂ) * τ ≠ 0 :=
    mul_ne_zero (fibre_sqrt_ne_zero hz) (norm_ne_zero_iff.1 (by simp [hτ]))
  refine ⟨fun h ↦ funext fun I ↦ ?_, fun h ↦ funext fun J ↦ ?_⟩
  · have h1 := congrArg (fun v ↦ topPart v I) h
    simp only [topPart_tang_rhoUp hρ _ hz hτ] at h1
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hw) h1
  · obtain ⟨I, rfl | rfl⟩ := finset_up_cases J
    · exact (congrFun (lowPart_tang_rhoUp hρ F z τ) I).trans
        ((congrArg (fun v ↦ wedge (dbarRho ρ z) v I) h).trans
          (congrFun (lowPart_tang_rhoUp hρ G z τ) I).symm)
    · exact (topPart_tang_rhoUp hρ F hz hτ I).trans
        ((congrArg (fun v ↦ (-1) ^ #I * ((√(-ρ z) : ℂ) * τ) * v I) h).trans
          (topPart_tang_rhoUp hρ G hz hτ I).symm)

private theorem fibre_continuous_dbarRho (hρ : IsDefining ρ) (j : Fin n) :
    Continuous fun z ↦ dbarRho ρ z j :=
  continuous_iff_continuousAt.2 fun _ ↦
    (contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j).continuousAt

theorem tangEq_rhoUp_iff (hρ : IsDefining ρ) : TangEq (rhoUp ρ) F G ↔
    ∀ᵐ q ∂fibProd ρ, fibreForm ρ F q.1 q.2 = fibreForm ρ G q.1 q.2 := by
  rw [TangEq, ae_bdryMeasure_rhoUp hρ]
  refine eventually_congr ((ae_mem_fibProd hρ).mono fun q hq ↦ ?_)
  exact fibre_tang_eq_iff hρ F G hq.1 hq.2

theorem memL2B_rhoUp_iff (hρ : IsDefining ρ) : MemL2B (rhoUp ρ) F ↔
    (∀ J, AEStronglyMeasurable (fun q ↦ fibreForm ρ F q.1 q.2 J) (fibProd ρ)) ∧
      Integrable (fun q ↦ density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
        (fun J _ ↦ fibreForm ρ F q.1 q.2 J) q.1) (fibProd ρ) := by
  have hc := hρ.contDiff.continuous
  have hint : Integrable (densityB (rhoUp ρ) F F) (bdryMeasure (rhoUp ρ)) ↔
      Integrable (fun q ↦ density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
        (fun J _ ↦ fibreForm ρ F q.1 q.2 J) q.1) (fibProd ρ) := by
    rw [integrable_bdryMeasure_rhoUp hρ]
    exact (integrable_congr ((ae_mem_fibProd hρ).mono fun q hq ↦
      densityB_rhoUp hρ F F hq.1 hq.2)).trans
        (integrable_const_mul_iff (isUnit_iff_ne_zero.2 two_ne_zero) _)
  have hs : Measurable fun q : (Fin n → ℂ) × ℂ ↦ (√(-ρ q.1) : ℂ) :=
    Complex.measurable_ofReal.comp (hc.measurable.neg.sqrt.comp measurable_fst)
  have ha (j : Fin n) : AEStronglyMeasurable (fun q : (Fin n → ℂ) × ℂ ↦ dbarRho ρ q.1 j)
      (fibProd ρ) :=
    ((fibre_continuous_dbarRho hρ j).comp continuous_fst).aestronglyMeasurable
  have hmeas : (∀ K, AEStronglyMeasurable (fun x ↦ tang (rhoUp ρ) F x K)
      (bdryMeasure (rhoUp ρ))) ↔
      ∀ J, AEStronglyMeasurable (fun q ↦ fibreForm ρ F q.1 q.2 J) (fibProd ρ) := by
    simp only [aestronglyMeasurable_bdryMeasure_rhoUp hρ]
    refine ⟨fun h J ↦ ?_, fun h K ↦ ?_⟩
    · have hf : AEStronglyMeasurable (fun q : (Fin n → ℂ) × ℂ ↦
          (-1) ^ #J * (conj q.2 / (√(-ρ q.1) : ℂ))) (fibProd ρ) :=
        (measurable_const.mul ((Complex.continuous_conj.measurable.comp measurable_snd).div
          hs)).aestronglyMeasurable
      refine (hf.mul (h (insert (Fin.last n) (lowSet J)))).congr ?_
      filter_upwards [ae_mem_fibProd hρ] with q hq
      have h1 := topPart_tang_rhoUp hρ F hq.1 hq.2 J
      rw [topPart] at h1
      have h2 : ((-1 : ℂ) ^ #J) * (-1) ^ #J = 1 := by rw [← mul_pow]; simp
      have h3 := fibre_sqrt_ne_zero hq.1
      rw [Pi.mul_apply, h1]
      field_simp
      linear_combination fibreForm ρ F q.1 q.2 J * h2 +
        ((-1 : ℂ) ^ #J) ^ 2 * fibreForm ρ F q.1 q.2 J * fibre_conj_mul_self hq.2
    · obtain ⟨I, rfl | rfl⟩ := finset_up_cases K
      · have h1 : AEStronglyMeasurable (fun q ↦
            wedge (dbarRho ρ q.1) (fibreForm ρ F q.1 q.2) I) (fibProd ρ) := by
          simp only [wedge]
          exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
            (aestronglyMeasurable_const.mul (ha j)).mul (h _)
        exact h1.congr (Eventually.of_forall fun q ↦
          (congrFun (lowPart_tang_rhoUp hρ F q.1 q.2) I).symm)
      · have h1 : AEStronglyMeasurable (fun q : (Fin n → ℂ) × ℂ ↦
            (-1) ^ #I * ((√(-ρ q.1) : ℂ) * q.2)) (fibProd ρ) :=
          (measurable_const.mul (hs.mul measurable_snd)).aestronglyMeasurable
        refine (h1.mul (h I)).congr ?_
        filter_upwards [ae_mem_fibProd hρ] with q hq
        exact (topPart_tang_rhoUp hρ F hq.1 hq.2 I).symm
  exact ⟨fun h ↦ ⟨hmeas.1 h.aestronglyMeasurable, hint.1 h.integrable⟩,
    fun h ↦ ⟨hmeas.2 h.1, hint.2 h.2⟩⟩

theorem ipB_rhoUp (hρ : IsDefining ρ) (F G : Form (n + 1)) : ipB (rhoUp ρ) F G =
    ipConst n 1 * ∫ q, density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
      (fun J _ ↦ fibreForm ρ G q.1 q.2 J) q.1 ∂fibProd ρ := by
  have h : ∫ q, densityB (rhoUp ρ) F G (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ =
      2 * ∫ q, density ρ 1 (fun J _ ↦ fibreForm ρ F q.1 q.2 J)
        (fun J _ ↦ fibreForm ρ G q.1 q.2 J) q.1 ∂fibProd ρ := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((ae_mem_fibProd hρ).mono fun q hq ↦
      densityB_rhoUp hρ F G hq.1 hq.2)
  have hc : (((n + 1 - 1).factorial : ℝ) / (2 ^ (n + 1) * Real.pi ^ (n + 1))) * Real.pi * 2 =
      ipConst n 1 := by
    rw [ipConst, Real.Gamma_nat_eq_factorial, Real.Gamma_one, Nat.add_sub_cancel, pow_succ,
      pow_succ]
    field_simp
  rw [ipB, integral_bdryMeasure_rhoUp hρ, h, Complex.real_smul, ← hc]
  push_cast
  ring

/-- `f̃|_b` determines `f` (p. 255). -/
theorem tangEq_lift_iff (hρ : IsDefining ρ) : TangEq (rhoUp ρ) (lift f) (lift g) ↔
    ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J := by
  have := isFiniteMeasure_fibProd hρ
  rw [tangEq_rhoUp_iff hρ]
  simp only [fibreForm_lift]
  have h : (∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J) ↔
      ∀ᵐ z ∂volume.restrict (dom ρ), (f · z) = (g · z) := by
    simp only [Filter.EventuallyEq, funext_iff, ae_all_iff]
  rw [h]
  refine ⟨fun h ↦ ?_, fun h ↦ Measure.quasiMeasurePreserving_fst.ae h⟩
  exact (Measure.ae_ae_of_ae_prod h).mono fun z hz ↦ eventually_const.1 hz

/-- **Proposition 4.1 (i)** for `α = 1`, the membership. -/
theorem prop41_i_mem_one (hρ : IsDefining ρ) : MemL2B (rhoUp ρ) (lift f) ↔ MemL2 ρ 1 f := by
  have hν : circleMeasure ≠ 0 := IsProbabilityMeasure.ne_zero _
  rw [memL2B_rhoUp_iff hρ]
  simp only [fibreForm_lift]
  have h1 (J : Finset (Fin n)) : AEStronglyMeasurable (fun q ↦ f J q.1) (fibProd ρ) ↔
      AEStronglyMeasurable (f J) (volume.restrict (dom ρ)) :=
    AEStronglyMeasurable.comp_fst_iff hν
  have h2 : Integrable (fun q : (Fin n → ℂ) × ℂ ↦ density ρ 1 f f q.1) (fibProd ρ) ↔
      IntegrableOn (density ρ 1 f f) (dom ρ) := Integrable.comp_fst_iff hν
  exact ⟨fun h ↦ ⟨fun J ↦ (h1 J).1 (h.1 J), h2.1 h.2⟩,
    fun h ↦ ⟨fun J ↦ (h1 J).2 (h.aestronglyMeasurable J), h2.2 h.integrable⟩⟩

/-- **Proposition 4.1 (i)** for `α = 1`: `(f, g)_1 = (f̃, g̃)_b`. -/
theorem prop41_i_one (hρ : IsDefining ρ) (f g : Form n) :
    ipB (rhoUp ρ) (lift f) (lift g) = ip ρ 1 f g := by
  rw [ipB_rhoUp hρ, ip, ipConst]
  simp only [fibreForm_lift]
  have h := integral_fun_fst (μ := volume.restrict (dom ρ)) (ν := circleMeasure)
    (f := density ρ 1 f g)
  rw [probReal_univ, one_smul] at h
  exact congrArg _ h

/-! ## The adjoint of `f ↦ f̃|_b` -/

theorem opMB_eq (ρ : (Fin n → ℂ) → ℝ) (F : Form (n + 1)) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    opMB ρ F J z = ∫ τ, fibreForm ρ F z τ J ∂circleMeasure := rfl

theorem opMB_lift (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : opMB ρ (lift f) = f := by
  ext J z
  rw [opMB_eq]
  simp only [fibreForm_lift, integral_const, probReal_univ, one_smul]

/-- Almost every fibre: the mean exists, and its norm is at most the mean of the norms. -/
theorem opMB_ae (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (∀ J, Integrable (fun τ ↦ fibreForm ρ F z τ J)
      circleMeasure) ∧ ‖density ρ 1 (opMB ρ F) (opMB ρ F) z‖ ≤
        ∫ τ, ‖density ρ 1 (fun J _ ↦ fibreForm ρ F z τ J)
          (fun J _ ↦ fibreForm ρ F z τ J) z‖ ∂circleMeasure := by
  have hD := measurableSet_dom hρ
  have hF' := (memL2B_rhoUp_iff hρ).1 hF
  have h1 := hF'.2.prod_right_ae
  have h2 : ∀ᵐ z ∂volume.restrict (dom ρ), ∀ J,
      AEStronglyMeasurable (fun τ ↦ fibreForm ρ F z τ J) circleMeasure :=
    ae_all_iff.2 fun J ↦ (hF'.1 J).prodMk_left
  filter_upwards [h1, h2, ae_restrict_mem hD] with z h1 h2 (hz : ρ z < 0)
  obtain ⟨c, hc, h⟩ := exists_weight_eq hρ 1 hz
  simp only [density, h] at h1 ⊢
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  obtain ⟨h3, h4⟩ := formInner_mean_le (posDef_omegaMatrix hρ hz).inv h2
    ((integrable_const_mul_iff hc'.isUnit _).1 h1)
  refine ⟨h3, ?_⟩
  have h5 : (opMB ρ F · z) = fun J ↦ ∫ τ, fibreForm ρ F z τ J ∂circleMeasure := rfl
  simp only [norm_mul, integral_const_mul, norm_formInner_self hρ hz, h5]
  exact mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

theorem memL2_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) : MemL2 ρ 1 (opMB ρ F) := by
  have hF' := (memL2B_rhoUp_iff hρ).1 hF
  have h1 : ∀ J, AEStronglyMeasurable (opMB ρ F J) (volume.restrict (dom ρ)) :=
    fun J ↦ (hF'.1 J).integral_prod_right'
  exact ⟨h1, hF'.2.norm.integral_prod_left.mono'
    (aestronglyMeasurable_density hρ 1 h1 h1) ((opMB_ae hρ hF).mono fun _ h ↦ h.2)⟩

/-- **Proposition 5.4** for `α = 1`. -/
theorem ipB_lift_eq_ip_opMB (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hF : MemL2B (rhoUp ρ) F) :
    ipB (rhoUp ρ) (lift f) F = ip ρ 1 f (opMB ρ F) := by
  have hD := measurableSet_dom hρ
  have hi : Integrable (fun q ↦ density ρ 1 f (fun J _ ↦ fibreForm ρ F q.1 q.2 J) q.1)
      (fibProd ρ) := by
    have h := (integrable_bdryMeasure_rhoUp hρ _).1 <|
      MemL2B.integrable_densityB hρ.rhoUp ((prop41_i_mem_one hρ).2 hf) hF
    refine (integrable_const_mul_iff (c := (2 : ℂ)) (isUnit_iff_ne_zero.2 two_ne_zero) _).1
      (h.congr ((ae_mem_fibProd hρ).mono fun q hq ↦ ?_))
    change densityB (rhoUp ρ) (lift f) F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) = _
    rw [densityB_rhoUp hρ (lift f) F hq.1 hq.2]
    simp only [fibreForm_lift]
    rfl
  rw [ipB_rhoUp hρ, ip, ipConst]
  simp only [fibreForm_lift]
  refine congrArg _ ((integral_prod _ hi).trans (integral_congr_ae ?_))
  filter_upwards [opMB_ae hρ hF, ae_restrict_mem hD] with z h1 (hz : ρ z < 0)
  obtain ⟨c, -, h⟩ := exists_weight_eq hρ 1 hz
  simp only [density, h, integral_const_mul]
  rw [(formInner_integral_right h1.1 _).2]
  rfl

end CH
