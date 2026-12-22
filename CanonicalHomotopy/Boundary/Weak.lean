/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Fibre

/-!
# `∂̄` on `D` and `∂̄_b` on `∂D̃`

Proposition 4.1 (ii) for `α = 1`, and `∂̄M = M∂̄_b`; see `blueprint/M12_Boundary.md`, section 8.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F G : Form (n + 1)} {φ : (Fin (n + 1) → ℂ) → ℂ}

/-! ## Auxiliary lemmas -/

private theorem weak_integrableOn_mul {D : Set (Fin n → ℂ)} {u ψ : (Fin n → ℂ) → ℂ}
    (hu : LocallyIntegrableOn u D) (hψ : IsTest D ψ) :
    IntegrableOn (fun z ↦ u z * ψ z) D := by
  have h : IntegrableOn (fun z ↦ u z * ψ z) (tsupport ψ) :=
    (hu.integrableOn_compact_subset hψ.2.2 hψ.2.1).mul_continuousOn hψ.1.continuous.continuousOn
      hψ.2.1
  exact (h.integrable_of_forall_notMem_eq_zero fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]).integrableOn

private theorem weak_contDiff_dbarRho (hρ : IsDefining ρ) (j : Fin n) :
    ContDiff ℝ ∞ fun z ↦ dbarRho ρ z j :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j

/-- The pointwise identity behind `∂̄(∂̄ρ ∧ u) = -∂̄ρ ∧ ∂̄u`. -/
private theorem weak_wedge_identity (hρ : IsDefining ρ) (φ : (Fin n → ℂ) → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (u : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ J, sgn j J * ∑ k ∈ J.erase j, sgn k (J.erase j) * (u ((J.erase j).erase k) z *
        dzbar k (fun y ↦ dbarRho ρ y j * φ y) z) =
      -∑ j ∈ J, sgn j J * (tang ρ u z (J.erase j) * dzbar j φ z) := by
  set a : Fin n → ℂ := dbarRho ρ z
  set d : Fin n → ℂ := fun j ↦ dzbar j φ z
  set U : Finset (Fin n) → ℂ := fun K ↦ u K z with hU
  set V : Fin n → Fin n → Finset (Fin n) → ℂ := fun j k ↦
    (dzbar k (fun y ↦ dbarRho ρ y j) z * φ z) • U with hV
  have hsym : ∀ j k, V j k = V k j := by
    intro j k
    have h2 : ContDiffAt ℝ 2 (fun w ↦ (ρ w : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp hρ.contDiff).contDiffAt.of_le (by norm_cast)
    have h : dzbar k (fun y ↦ dbarRho ρ y j) z = dzbar j (fun y ↦ dbarRho ρ y k) z :=
      dzbar_dzbar_comm (j := k) (k := j) h2
    simp only [hV, h]
  have hsum := congrFun (sum_wedge_wedge_eq_zero hsym) J
  have hsingle (j : Fin n) (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)) :
      wedge (Pi.single j 1) v K = if j ∈ K then sgn j K * v (K.erase j) else 0 := by
    rw [wedge]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem j h fun k _ hk ↦ by simp [hk], Pi.single_eq_same, mul_one]
    · exact Finset.sum_eq_zero fun k hk ↦ by simp [ne_of_mem_of_not_mem hk h]
  have hfirst : ∑ j ∈ J, sgn j J * ∑ k ∈ J.erase j, sgn k (J.erase j) *
      (u ((J.erase j).erase k) z * (dzbar k (fun y ↦ dbarRho ρ y j) z * φ z)) = 0 := by
    rw [Pi.zero_apply] at hsum
    rw [← hsum]
    simp only [Finset.sum_apply, hsingle]
    rw [← Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦
      Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hj]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [ite_eq_left hj]
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (J.erase j)) fun k _ hk ↦ by
      rw [ite_eq_right hk, mul_zero]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left hk, hV]
    simp only [Pi.smul_apply, smul_eq_mul, hU]
    ring
  have hprod (j k : Fin n) : dzbar k (fun y ↦ dbarRho ρ y j * φ y) z =
      dzbar k (fun y ↦ dbarRho ρ y j) z * φ z + a j * d k :=
    dzbar_mul (((weak_contDiff_dbarRho hρ j).differentiable (by simp)) z)
      ((hφ.differentiable (by simp)) z)
  have hsecond : ∑ j ∈ J, sgn j J * ∑ k ∈ J.erase j, sgn k (J.erase j) *
      (u ((J.erase j).erase k) z * (a j * d k)) = wedge a (wedge d U) J := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wedge, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [hU]; ring
  have hthird : ∑ j ∈ J, sgn j J * (tang ρ u z (J.erase j) * dzbar j φ z) =
      wedge d (wedge a U) J := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change sgn j J * (wedge a U (J.erase j) * d j) = sgn j J * d j * wedge a U (J.erase j)
    ring
  simp only [hprod, mul_add, Finset.sum_add_distrib]
  rw [hfirst, zero_add, hsecond, hthird, wedge_wedge a d]
  rfl

/-- `-ρ |f|² + |∂̄ρ ∧ f|²` is controlled by the integrand of the norm of `L²_1`. -/
theorem exists_sq_norm_le_density (hρ : IsDefining ρ) :
    ∃ C, ∀ z ∈ dom ρ, ∀ (f : Form n) (J : Finset (Fin n)),
      -ρ z * ‖f J z‖ ^ 2 + ‖tang ρ f z J‖ ^ 2 ≤ C * ‖density ρ 1 f f z‖ := by
  obtain ⟨C, hC⟩ := exists_sq_norm_le_formInner hρ
  refine ⟨max C 0, fun z hz f J ↦ ?_⟩
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have ht : 0 < -ρ z := neg_pos.2 hz
  have hG := (hρ.posDef z hzc).inv.posSemidef
  have hw : (0 : ℂ) ≤ 2 ^ n * (betaMatrix ρ z).det := by
    refine mul_nonneg ?_ (hρ.posDef z hzc).det_pos.le
    exact_mod_cast (pow_nonneg (zero_le_two (α := ℝ)) n)
  have hpos (v : Finset (Fin n) → ℂ) : (0 : ℂ) ≤
      formInner (betaMatrix ρ z)⁻¹ v v * (2 ^ n * (betaMatrix ρ z).det) :=
    mul_nonneg (formInner_self_nonneg hG v) hw
  have hb (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)) : ‖v K‖ ^ 2 ≤
      max C 0 * ‖formInner (betaMatrix ρ z)⁻¹ v v * (2 ^ n * (betaMatrix ρ z).det)‖ :=
    (hC z hzc v K).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set p := ‖formInner (betaMatrix ρ z)⁻¹ (f · z) (f · z) * (2 ^ n * (betaMatrix ρ z).det)‖ with hp
  set q := ‖formInner (betaMatrix ρ z)⁻¹ (tang ρ f z) (tang ρ f z) *
    (2 ^ n * (betaMatrix ρ z).det)‖ with hq
  have hd : density ρ 1 f f z = ((-ρ z * p + q : ℝ) : ℂ) := by
    push_cast
    rw [hp, hq, ← Complex.eq_coe_norm_of_nonneg (hpos _),
      ← Complex.eq_coe_norm_of_nonneg (hpos _), density_eq hρ 1 _ _ hz, sub_self,
      Real.rpow_zero, tang]
    push_cast
    ring
  rw [hd, Complex.norm_real, Real.norm_of_nonneg
    (add_nonneg (mul_nonneg ht.le (norm_nonneg _)) (norm_nonneg _))]
  have h1 := mul_le_mul_of_nonneg_left (hb (f · z) J) ht.le
  have h2 := hb (tang ρ f z) J
  rw [← hp] at h1
  rw [← hq] at h2
  linarith

/-! ## Cutting off at the boundary -/

/-- `∂̄(∂̄ρ ∧ u) = -∂̄ρ ∧ ∂̄u`. -/
theorem isWeakDbar_wedge_dbarRho (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hv : ∀ J, LocallyIntegrableOn (v J) (dom ρ)) :
    IsWeakDbar (dom ρ) (fun J z ↦ tang ρ u z J) (fun J z ↦ -tang ρ v z J) := by
  intro φ hφ J
  have hD := isOpen_dom hρ
  have ha (j : Fin n) : ContDiff ℝ ∞ fun z ↦ dbarRho ρ z j := contDiff_iff_contDiffAt.2 fun z ↦
    contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl j
  have haφ (j : Fin n) : IsTest (dom ρ) fun z ↦ dbarRho ρ z j * φ z :=
    hφ.mul_contDiffOn hD (ha j).contDiffOn
  -- the two sides as single integrals
  have hI1 (j : Fin n) : IntegrableOn (fun z ↦ ∑ k ∈ J.erase j,
      sgn k (J.erase j) * (u ((J.erase j).erase k) z *
        dzbar k (fun y ↦ dbarRho ρ y j * φ y) z)) (dom ρ) :=
    integrable_finsetSum _ fun k _ ↦
      (weak_integrableOn_mul (hu _) ((haφ j).dzbar k)).const_mul _
  have hL : ∫ z in dom ρ, -tang ρ v z J * φ z = ∫ z in dom ρ, ∑ j ∈ J, sgn j J *
      ∑ k ∈ J.erase j, sgn k (J.erase j) * (u ((J.erase j).erase k) z *
        dzbar k (fun y ↦ dbarRho ρ y j * φ y) z) := by
    have h1 (z : Fin n → ℂ) : -tang ρ v z J * φ z =
        -∑ j ∈ J, sgn j J * (v (J.erase j) z * (dbarRho ρ z j * φ z)) := by
      rw [tang, wedge, neg_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [h1]
    rw [integral_neg, integral_finsetSum _ fun j _ ↦
        (weak_integrableOn_mul (hv _) (haφ j)).const_mul _,
      integral_finsetSum _ fun j _ ↦ (hI1 j).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, h _ (haφ j) (J.erase j), mul_neg, neg_neg,
      integral_finsetSum _ fun k _ ↦ (weak_integrableOn_mul (hu _) ((haφ j).dzbar k)).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  have hI2 (j : Fin n) : IntegrableOn (fun z ↦ tang ρ u z (J.erase j) * dzbar j φ z)
      (dom ρ) := by
    have h1 : (fun z ↦ tang ρ u z (J.erase j) * dzbar j φ z) = fun z ↦
        ∑ k ∈ J.erase j, sgn k (J.erase j) *
          (u ((J.erase j).erase k) z * (dbarRho ρ z k * dzbar j φ z)) := by
      ext z
      rw [tang, wedge, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1]
    exact integrable_finsetSum _ fun k _ ↦
      (weak_integrableOn_mul (hu _) ((hφ.dzbar j).mul_contDiffOn hD (ha k).contDiffOn)).const_mul _
  have hR : (-∑ j ∈ J, sgn j J * ∫ z in dom ρ, tang ρ u z (J.erase j) * dzbar j φ z) =
      ∫ z in dom ρ, -∑ j ∈ J, sgn j J * (tang ρ u z (J.erase j) * dzbar j φ z) := by
    rw [integral_neg, integral_finsetSum _ fun j _ ↦ (hI2 j).const_mul _]
    simp only [integral_const_mul]
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  exact weak_wedge_identity hρ φ hφ.1 u z J

/-- `∂̄u = v` can be tested with a function `Φ`, smooth in `D`, without compact support, provided
that `(∂̄ρ ∧ u) Φ = O(-ρ)` in `L¹`. -/
theorem IsWeakDbar.integral_mul_eq (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ (dom ρ)) (J : Finset (Fin n))
    (h1 : IntegrableOn (fun z ↦ v J z * Φ z) (dom ρ))
    (h2 : IntegrableOn (fun z ↦ wedge (fun j ↦ dzbar j Φ z) (u · z) J) (dom ρ))
    {k : (Fin n → ℂ) → ℝ} (hk : IntegrableOn k (dom ρ))
    (h3 : ∀ z ∈ dom ρ, ‖tang ρ u z J * Φ z‖ ≤ -ρ z * k z) :
    ∫ z in dom ρ, v J z * Φ z =
      -∫ z in dom ρ, wedge (fun j ↦ dzbar j Φ z) (u · z) J := by
  obtain ⟨χ, hχ, h0, h1', h01, hd2, -, C, -, hC⟩ := exists_step
  have hD := isOpen_dom hρ
  have hDm := measurableSet_dom hρ
  have hρc := hρ.contDiff.continuous
  set χe : ℝ → (Fin n → ℂ) → ℂ := fun ε z ↦ ((χ (-ρ z / ε) : ℝ) : ℂ) with hχe
  set W : (Fin n → ℂ) → ℂ := fun z ↦ wedge (fun j ↦ dzbar j Φ z) (u · z) J with hW
  set E : ℝ → (Fin n → ℂ) → ℂ := fun ε z ↦
    ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (tang ρ u z J * Φ z) with hE
  have hχm (ε : ℝ) : AEStronglyMeasurable (χe ε) (volume.restrict (dom ρ)) :=
    (Complex.continuous_ofReal.comp (hχ.continuous.comp
      (hρc.neg.div_const ε))).aestronglyMeasurable
  have hχ1 (ε : ℝ) (z : Fin n → ℂ) : ‖χe ε z‖ ≤ 1 := by
    simp only [hχe, Complex.norm_real, Real.norm_of_nonneg (h01 _).1]
    exact (h01 _).2
  have hsmall : ∀ z ∈ dom ρ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 < -ρ z / ε := by
    intro z hz
    have ht : 0 < -ρ z := neg_pos.2 hz
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with ε hε
    rw [lt_div_iff₀ hε.1]
    linarith [hε.2]
  -- the identity for the cut off function
  have key : ∀ ε : ℝ, 0 < ε → IntegrableOn (E ε) (dom ρ) ∧
      ∫ z in dom ρ, v J z * Φ z * χe ε z =
        -(∫ z in dom ρ, χe ε z * W z) + ∫ z in dom ρ, E ε z := by
    intro ε hε
    have hχt : IsTest (dom ρ) (χe ε) :=
      isTest_comp_rho hρ (h := fun t ↦ χ (t / ε)) (m := ∞)
        (hχ.comp (contDiff_id.div_const ε)) hε
        (fun t ht ↦ h0 _ ((div_le_one hε).2 ht)) le_rfl
    have hψ : IsTest (dom ρ) fun z ↦ Φ z * χe ε z := hχt.mul_contDiffOn hD hΦ
    have hψ' (j : Fin n) : IsTest (dom ρ) fun z ↦ dzbar j Φ z * χe ε z :=
      hχt.mul_contDiffOn hD fun z hz ↦ (contDiffAt_dzbar (m := ∞)
        (hΦ.contDiffAt (hD.mem_nhds hz)) le_rfl).contDiffWithinAt
    set q : Fin n → (Fin n → ℂ) → ℂ := fun j z ↦
      ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (u (J.erase j) z * (dbarRho ρ z j * Φ z)) with hq
    have hder (j : Fin n) : ∀ z ∈ dom ρ, u (J.erase j) z * dzbar j (fun y ↦ Φ y * χe ε y) z =
        u (J.erase j) z * (dzbar j Φ z * χe ε z) - q j z := by
      intro z hz
      have hΦd : DifferentiableAt ℝ Φ z :=
        (hΦ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
      have hr : HasDerivAt (fun t ↦ χ (-t / ε)) (deriv χ (-ρ z / ε) * (-1 / ε)) (ρ z) :=
        ((hχ.differentiable (by simp)) _).hasDerivAt.comp (ρ z)
          ((hasDerivAt_neg (ρ z)).div_const ε)
      have hχd : dzbar j (χe ε) z =
          ((deriv χ (-ρ z / ε) * (-1 / ε) : ℝ) : ℂ) * dbarRho ρ z j :=
        dzbar_ofReal_comp (φ := fun t ↦ χ (-t / ε)) hr
          ((hρ.contDiff.differentiable (by simp)) z)
      rw [dzbar_mul hΦd ((hχt.1.differentiable (by simp)) z), hχd]
      simp only [hq]
      push_cast
      ring
    have hi1 (j : Fin n) : IntegrableOn
        (fun z ↦ u (J.erase j) z * (dzbar j Φ z * χe ε z)) (dom ρ) :=
      weak_integrableOn_mul (hu _) (hψ' j)
    have hi2 (j : Fin n) : IntegrableOn
        (fun z ↦ u (J.erase j) z * dzbar j (fun y ↦ Φ y * χe ε y) z) (dom ρ) :=
      weak_integrableOn_mul (hu _) (hψ.dzbar j)
    have hi3 (j : Fin n) : IntegrableOn (q j) (dom ρ) := by
      refine IntegrableOn.congr_fun ((hi1 j).sub (hi2 j)) (fun z hz ↦ ?_) hDm
      rw [Pi.sub_apply, hder j z hz, sub_sub_cancel]
    have hEq : E ε = fun z ↦ ∑ j ∈ J, sgn j J * q j z := by
      ext z
      simp only [hE, hq, tang, wedge, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hWq : (fun z ↦ χe ε z * W z) = fun z ↦
        ∑ j ∈ J, sgn j J * (u (J.erase j) z * (dzbar j Φ z * χe ε z)) := by
      ext z
      simp only [hW, wedge, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨hEq ▸ integrable_finsetSum _ fun j _ ↦ (hi3 j).const_mul _, ?_⟩
    have h := h _ hψ J
    simp only [← mul_assoc] at h
    rw [h, hEq, hWq, integral_finsetSum _ fun j _ ↦ (hi1 j).const_mul _,
      integral_finsetSum _ fun j _ ↦ (hi3 j).const_mul _, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      setIntegral_congr_fun hDm (hder j), integral_sub (hi1 j) (hi3 j)]
    ring
  -- the limits
  have hl1 : Tendsto (fun ε ↦ ∫ z in dom ρ, v J z * Φ z * χe ε z) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, v J z * Φ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖v J z * Φ z‖)
      (Eventually.of_forall fun ε ↦ h1.aestronglyMeasurable.mul (hχm ε))
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ ?_) h1.norm ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 ε z)
    · filter_upwards [ae_restrict_mem hDm] with z hz
      refine tendsto_nhds_of_eventually_eq ((hsmall z hz).mono fun ε hε ↦ ?_)
      simp [hχe, h1' _ hε.le]
  have hl2 : Tendsto (fun ε ↦ ∫ z in dom ρ, χe ε z * W z) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, W z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖W z‖)
      (Eventually.of_forall fun ε ↦ (hχm ε).mul h2.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ ?_) h2.norm ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 ε z)
    · filter_upwards [ae_restrict_mem hDm] with z hz
      refine tendsto_nhds_of_eventually_eq ((hsmall z hz).mono fun ε hε ↦ ?_)
      simp [hχe, h1' _ hε.le]
  have hl3 : Tendsto (fun ε ↦ ∫ z in dom ρ, E ε z) (𝓝[>] 0)
      (𝓝 (∫ _ in dom ρ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ C * ‖k z‖)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ (key ε hε).1.aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) (hk.norm.const_mul C) ?_
    · filter_upwards [ae_restrict_mem hDm] with z hz
      have ht : 0 < -ρ z := neg_pos.2 hz
      have hb : ‖tang ρ u z J * Φ z‖ ≤ -ρ z * ‖k z‖ :=
        (h3 z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le)
      simp only [hE]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
      have hs : |deriv χ (-ρ z / ε)| / ε * -ρ z = |-ρ z / ε * deriv χ (-ρ z / ε)| := by
        rw [abs_mul, abs_of_pos (div_pos ht hε)]
        ring
      rw [← mul_assoc, hs]
      exact mul_le_mul_of_nonneg_right (hC _).2 (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hDm] with z hz
      refine tendsto_nhds_of_eventually_eq ((hsmall z hz).mono fun ε hε ↦ ?_)
      simp [hE, hd2 _ hε]
  rw [integral_zero] at hl3
  have h := hl2.neg.add hl3
  rw [add_zero] at h
  exact tendsto_nhds_unique hl1
    (h.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ (key ε hε).2.symm))

/-! ## Integrals over the circles `|w|² = -ρ(z)` -/

/-- The integral of `φ` over the circle `{(z, w) : |w|² = -ρ(z)}`, with respect to `dθ/2`. -/
def circPush (ρ : (Fin n → ℂ) → ℝ) (φ : (Fin (n + 1) → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  Real.pi * ∫ τ, φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure

theorem contDiffOn_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (circPush ρ φ) (dom ρ) := by
  sorry

theorem exists_norm_circPush_le (hρ : IsDefining ρ) (hφ : Continuous φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ φ z‖ ≤ C := by
  sorry

/-- `∫ w φ dθ/2 = O(-ρ)`. -/
theorem exists_norm_circPush_mul_last_le (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ (fun x ↦ x (Fin.last n) * φ x) z‖ ≤ C * -ρ z := by
  sorry

/-- `∂̄ ∫ φ dθ/2 = ∫ ∂̄_z φ dθ/2` modulo `∂̄ρ`. -/
theorem exists_dzbar_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : ∃ R : ℂ, ∀ j, dzbar j (circPush ρ φ) z =
      circPush ρ (dzbar (Fin.castSucc j) φ) z - R * dbarRho ρ z j := by
  sorry

/-- `∂̄ ∫ w φ dθ/2 = ∫ w ∂̄_z φ dθ/2 - ∂̄ρ ∫ ∂φ/∂w̄ dθ/2`. -/
theorem dzbar_circPush_mul_last (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    dzbar j (circPush ρ fun x ↦ x (Fin.last n) * φ x) z =
      circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z -
        dbarRho ρ z j * circPush ρ (dzbar (Fin.last n) φ) z := by
  sorry

/-! ## Proposition 4.1 (ii) -/

/-- `∂̄f = g` in `D` implies `∂̄_b f̃|_b = g̃|_b`. -/
theorem isWeakDbarB_lift (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) : IsWeakDbarB (rhoUp ρ) (lift f) (lift g) := by
  sorry

/-- `∂̄_b F = G` implies `∂̄MF = MG`. -/
theorem isWeakDbar_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) (hG : MemL2B (rhoUp ρ) G)
    (h : IsWeakDbarB (rhoUp ρ) F G) : IsWeakDbar (dom ρ) (opMB ρ F) (opMB ρ G) := by
  sorry

/-- **Proposition 4.1 (ii)** for the boundary. -/
theorem prop41_ii_one (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g) :
    IsWeakDbarB (rhoUp ρ) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g := by
  refine ⟨fun h ↦ ?_, isWeakDbarB_lift hρ hf hg⟩
  have := isWeakDbar_opMB hρ ((prop41_i_mem_one hρ).2 hf) ((prop41_i_mem_one hρ).2 hg) h
  rwa [opMB_lift, opMB_lift] at this

end CH
