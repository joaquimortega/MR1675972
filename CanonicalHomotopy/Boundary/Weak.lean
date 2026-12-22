/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Fibre
public import CanonicalHomotopy.UpDown.FibreIntegral

/-!
# `∂̄` on `D` and `∂̄_b` on `∂D̃`

Proposition 4.1 (ii) for `α = 1`, and `∂̄M = M∂̄_b`; see `blueprint/M12_Boundary.md`, section 8.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

universe u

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

private theorem weak_integrable_circle {E : Type*} [NormedAddCommGroup E] {g : ℂ → E}
    (hg : Continuous g) : Integrable g circleMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have hm : AEStronglyMeasurable g circleMeasure := by
    have h : AEStronglyMeasurable g (circleMeasure.restrict (Metric.sphere (0 : ℂ) 1)) :=
      hg.continuousOn.aestronglyMeasurable_of_isCompact (isCompact_sphere _ _)
        Metric.isClosed_sphere.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem
      (ae_norm_circleMeasure.mono fun τ hτ ↦ by simpa using hτ)] at h
  exact Integrable.of_bound hm C (ae_norm_circleMeasure.mono fun τ hτ ↦ hC τ (by simpa using hτ))

/-- Differentiation of a mean over the circle with respect to a parameter. -/
private theorem weak_hasFDerivAt_circleMean {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {G : P → ℂ → E}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (p : P) :
    HasFDerivAt (fun p ↦ ∫ τ, G p τ ∂circleMeasure)
      (∫ τ, (fderiv ℝ (Function.uncurry G) (p, τ)).comp (.inl ℝ P ℂ) ∂circleMeasure) p := by
  have hS : circleMeasure.restrict (Metric.sphere (0 : ℂ) 1) = circleMeasure :=
    Measure.restrict_eq_self_of_ae_mem (ae_norm_circleMeasure.mono fun τ hτ ↦ by simpa using hτ)
  have h := hasFDerivAt_integral_of_contDiffOn (μ := circleMeasure) (f := G) (x₀ := p)
    Filter.univ_mem (isCompact_sphere (0 : ℂ) 1) (measure_ne_top _ _) subset_rfl hG.contDiffOn
  rw [hS] at h
  have he (τ : ℂ) : fderiv ℝ (fun p ↦ G p τ) p =
      (fderiv ℝ (Function.uncurry G) (p, τ)).comp (.inl ℝ P ℂ) := by
    have h : HasFDerivAt (fun p ↦ G p τ)
        ((fderiv ℝ (Function.uncurry G) (p, τ)).comp (.inl ℝ P ℂ)) p :=
      HasFDerivAt.comp (g := Function.uncurry G) (f := fun p : P ↦ (p, τ)) p
        ((hG.differentiable one_ne_zero) (p, τ)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) p τ)
    exact h.fderiv
  simpa only [he] using h

private theorem weak_contDiff_circleMean {P E : Type u} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : P → ℂ → E}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun p ↦ ∫ τ, G p τ ∂circleMeasure) := by
  refine contDiff_infty.2 fun m ↦ ?_
  induction m generalizing E with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p ↦
      (weak_hasFDerivAt_circleMean (hG.of_le (by norm_cast)) p).continuousAt)
  | succ m ih =>
    have h1 := hG.of_le (m := 1) (by norm_cast)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (weak_hasFDerivAt_circleMean h1 p).differentiableAt, by simp, ?_⟩
    rw [funext fun p ↦ (weak_hasFDerivAt_circleMean h1 p).fderiv]
    exact ih (G := fun p τ ↦ (fderiv ℝ (Function.uncurry G) (p, τ)).comp (.inl ℝ P ℂ))
      ((hG.fderiv_right (by simp)).clm_comp contDiff_const)

/-- The real differential in one variable, in terms of `∂` and `∂̄`. -/
private theorem weak_fderiv_single {m : ℕ} (φ : (Fin m → ℂ) → ℂ) (x : Fin m → ℂ) (j : Fin m)
    (c : ℂ) : fderiv ℝ φ x (Pi.single j c) = c * dz j φ x + conj c * dzbar j φ x := by
  have h : (Pi.single j c : Fin m → ℂ) =
      c.re • (Pi.single j (1 : ℂ) : Fin m → ℂ) +
        c.im • (Pi.single j Complex.I : Fin m → ℂ) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    simp [Complex.re_add_im]
  have hc : conj c = c.re - c.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [h, map_add, map_smul, map_smul, dz, dzbar, hc]
  simp only [Complex.real_smul]
  conv_rhs => enter [1, 1]; rw [← Complex.re_add_im c]
  linear_combination ((c.im : ℂ) * fderiv ℝ φ x (Pi.single j Complex.I)) * Complex.I_sq

private theorem weak_snocL_zero (c : ℂ) :
    snocL n (0, c) = (Pi.single (Fin.last n) c : Fin (n + 1) → ℂ) := by
  rw [snocL_apply]
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

private theorem weak_contDiff_slice (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (Function.uncurry fun (p : (Fin n → ℂ) × ℝ) (τ : ℂ) ↦
      φ (snocL n (p.1, (p.2 : ℂ) * τ))) :=
  hφ.comp ((snocL n).contDiff.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_snd)))

/-- The differential of the mean of `φ` over `|w| = x`. -/
private theorem weak_fderiv_mean (hφ : ContDiff ℝ ∞ φ) (p v : (Fin n → ℂ) × ℝ) :
    fderiv ℝ (fun p : (Fin n → ℂ) × ℝ ↦
        ∫ τ, φ (snocL n (p.1, (p.2 : ℂ) * τ)) ∂circleMeasure) p v =
      ∫ τ, fderiv ℝ φ (snocL n (p.1, (p.2 : ℂ) * τ)) (snocL n (v.1, (v.2 : ℂ) * τ))
        ∂circleMeasure := by
  have h1 := (weak_contDiff_slice hφ).of_le (m := 1) (by norm_cast)
  rw [(weak_hasFDerivAt_circleMean h1 p).fderiv, ContinuousLinearMap.integral_apply
    (weak_integrable_circle (((h1.continuous_fderiv one_ne_zero).comp
      (Continuous.prodMk_right p)).clm_comp continuous_const))]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  have hd : HasFDerivAt (fun p : (Fin n → ℂ) × ℝ ↦ snocL n (p.1, (p.2 : ℂ) * τ))
      ((snocL n).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℂ) ℝ).prod
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ)).smulRight τ))) p :=
    (snocL n).hasFDerivAt.comp p (hasFDerivAt_fst.prodMk
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) ℝ)).smulRight τ).hasFDerivAt)
  have h2 := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp p hd
  have h3 := (((h1.differentiable one_ne_zero) (p, τ)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p τ)).unique h2
  exact congrArg (fun L : ((Fin n → ℂ) × ℝ) →L[ℝ] ℂ ↦ L v) h3

/-- The mean of the derivative along the circle vanishes. -/
private theorem weak_integral_fderiv_rot {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    ∫ τ, fderiv ℝ g τ (Complex.I * τ) ∂circleMeasure = 0 := by
  set G : ℝ → ℂ → ℂ := fun θ τ ↦ g (Complex.exp (θ * Complex.I) * τ)
  have hGc : ContDiff ℝ 1 (Function.uncurry G) :=
    hg.comp ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      contDiff_const)).mul contDiff_snd)
  have hconst : (fun θ ↦ ∫ τ, G θ τ ∂circleMeasure) = fun _ ↦ ∫ τ, g τ ∂circleMeasure := by
    ext θ
    have h := measurePreserving_mul_circleMeasure
      (c := Complex.exp (θ * Complex.I)) (Complex.norm_exp_ofReal_mul_I θ)
    have h2 := integral_map (μ := circleMeasure) h.measurable.aemeasurable (f := g)
      hg.continuous.aestronglyMeasurable
    rw [h.map_eq] at h2
    exact h2.symm
  have h1 := (weak_hasFDerivAt_circleMean hGc 0).hasDerivAt
  rw [hconst] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) (∫ τ, g τ ∂circleMeasure))
  rw [ContinuousLinearMap.integral_apply (weak_integrable_circle
    (((hGc.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right 0)).clm_comp
      continuous_const))] at h2
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)) h2
  have h3 : HasDerivAt (fun θ : ℝ ↦ Complex.exp (θ * Complex.I) * τ) (Complex.I * τ) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const τ
    simpa using h
  have h4 : HasFDerivAt g (fderiv ℝ g τ)
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * τ) := by
    simpa using ((hg.differentiable one_ne_zero) τ).hasFDerivAt
  have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
  have h6 := ((hGc.differentiable one_ne_zero) (0, τ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) τ))
  exact h5.unique h6

/-- The integral of `φ` over the circle `{(z, w) : |w|² = -ρ(z)}`, with respect to `dθ/2`. -/
def circPush (ρ : (Fin n → ℂ) → ℝ) (φ : (Fin (n + 1) → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  Real.pi * ∫ τ, φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure

private theorem weak_circPush_eq (φ : (Fin (n + 1) → ℂ) → ℂ) :
    circPush ρ φ = fun z ↦ (Real.pi : ℂ) *
      ∫ τ, φ (snocL n (z, (√(-ρ z) : ℂ) * τ)) ∂circleMeasure := by
  ext z
  simp only [circPush, snocL_apply]

/-- The chain rule for `circPush`. -/
private theorem weak_dzbar_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    dzbar j (circPush ρ φ) z = circPush ρ (dzbar (Fin.castSucc j) φ) z -
      Real.pi * (∫ τ, fderiv ℝ φ (snocL n (z, (√(-ρ z) : ℂ) * τ)) (Pi.single (Fin.last n) τ)
        ∂circleMeasure) / (2 * √(-ρ z)) * dbarRho ρ z j := by
  have ht : 0 < -ρ z := neg_pos.2 hz
  set M : (Fin n → ℂ) × ℝ → ℂ := fun p ↦
    ∫ τ, φ (snocL n (p.1, (p.2 : ℂ) * τ)) ∂circleMeasure with hM
  have hMd : DifferentiableAt ℝ M (z, √(-ρ z)) :=
    (weak_hasFDerivAt_circleMean ((weak_contDiff_slice hφ).of_le (m := 1)
      (by norm_cast)) _).differentiableAt
  have hρd := (hρ.contDiff.differentiable (by simp)) z
  have hsq : HasFDerivAt (fun y ↦ √(-ρ y)) ((1 / (2 * √(-ρ z))) • -fderiv ℝ ρ z) z :=
    (hρd.hasFDerivAt.neg).sqrt ht.ne'
  have hcomp := hMd.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hsq)
  set X := fderiv ℝ M (z, √(-ρ z)) (0, 1) with hX
  have hv (v : Fin n → ℂ) : fderiv ℝ (fun y ↦ M (y, √(-ρ y))) z v =
      fderiv ℝ M (z, √(-ρ z)) (v, 0) - (fderiv ℝ ρ z v / (2 * √(-ρ z))) • X := by
    rw [show (fun y ↦ M (y, √(-ρ y))) = M ∘ fun y ↦ (id y, √(-ρ y)) from rfl, hcomp.fderiv]
    change fderiv ℝ M (z, √(-ρ z)) (v, (1 / (2 * √(-ρ z))) • (-fderiv ℝ ρ z v)) = _
    rw [hX, ← map_smul, ← map_sub]
    congr 1
    refine Prod.ext (by simp) ?_
    simp [div_eq_inv_mul]
  have hz1 (c : ℂ) : fderiv ℝ M (z, √(-ρ z)) (Pi.single j c, 0) =
      ∫ τ, fderiv ℝ φ (snocL n (z, (√(-ρ z) : ℂ) * τ)) (Pi.single (Fin.castSucc j) c)
        ∂circleMeasure := by
    rw [hM, weak_fderiv_mean hφ]
    simp only [Complex.ofReal_zero, zero_mul, snocL_apply (_, (0 : ℂ)),
      ← single_castSucc_eq_snoc]
  have hX' : X = ∫ τ, fderiv ℝ φ (snocL n (z, (√(-ρ z) : ℂ) * τ)) (Pi.single (Fin.last n) τ)
      ∂circleMeasure := by
    rw [hX, hM, weak_fderiv_mean hφ]
    simp only [Complex.ofReal_one, one_mul, weak_snocL_zero]
  have hint (c : ℂ) : Integrable (fun τ ↦ fderiv ℝ φ (snocL n (z, (√(-ρ z) : ℂ) * τ))
      (Pi.single (Fin.castSucc j) c)) circleMeasure :=
    weak_integrable_circle (((hφ.continuous_fderiv (by simp)).comp ((snocL n).continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id)))).clm_apply
        continuous_const)
  have hbar : ∫ τ, dzbar (Fin.castSucc j) φ (snocL n (z, (√(-ρ z) : ℂ) * τ)) ∂circleMeasure =
      (fderiv ℝ M (z, √(-ρ z)) (Pi.single j 1, 0) +
        Complex.I * fderiv ℝ M (z, √(-ρ z)) (Pi.single j Complex.I, 0)) / 2 := by
    rw [hz1, hz1, ← integral_const_mul, ← integral_add (hint _) ((hint _).const_mul _),
      ← integral_div]
    rfl
  have hfun : circPush ρ φ = fun y ↦ (Real.pi : ℂ) * M (y, √(-ρ y)) := weak_circPush_eq φ
  have hd : DifferentiableAt ℝ (fun y ↦ M (y, √(-ρ y))) z := hcomp.differentiableAt
  rw [hfun, dzbar_const_mul _ hd, weak_circPush_eq]
  simp only
  rw [hbar, ← hX', dbarRho, dzbar_ofReal (hρ.contDiff.differentiable (by simp)), dzbar, hv, hv]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem contDiffOn_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (circPush ρ φ) (dom ρ) := by
  have h := weak_contDiff_circleMean (weak_contDiff_slice hφ)
  rw [weak_circPush_eq]
  refine contDiffOn_const.mul (h.comp_contDiffOn (contDiffOn_id.prodMk ?_))
  exact hρ.contDiff.contDiffOn.neg.sqrt fun z hz ↦ (neg_pos.2 hz).ne'

theorem exists_norm_circPush_le (hρ : IsDefining ρ) (hφ : Continuous φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ φ z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨Real.pi * C, fun z hz ↦ ?_⟩
  have h : ‖∫ τ, φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure‖ ≤
      C * circleMeasure.real univ :=
    norm_integral_le_of_norm_le_const (ae_norm_circleMeasure.mono fun τ hτ ↦
      hC _ (snoc_mem_frontier_dom hρ hz hτ).1)
  rw [probReal_univ, mul_one] at h
  rw [circPush, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

/-- `∫ w φ dθ/2 = O(-ρ)`. -/
theorem exists_norm_circPush_mul_last_le (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ C, ∀ z ∈ dom ρ, ‖circPush ρ (fun x ↦ x (Fin.last n) * φ x) z‖ ≤ C * -ρ z := by
  obtain ⟨R, hR⟩ := (isCompact_closure_dom hρ.rhoUp).isBounded.subset_closedBall 0
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin (n + 1) → ℂ) R).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  refine ⟨Real.pi * max L 0, fun z hz ↦ ?_⟩
  have ht : 0 < -ρ z := neg_pos.2 hz
  set x := √(-ρ z) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have h0 : (Fin.snoc z 0 : Fin (n + 1) → ℂ) ∈ closure (dom (rhoUp ρ)) := by
    refine subset_closure (show rhoUp ρ (Fin.snoc z 0) < 0 from ?_)
    simpa [rhoUp] using (show ρ z < 0 from hz)
  have hb : ∀ τ : ℂ, ‖τ‖ = 1 →
      ‖τ * (φ (Fin.snoc z ((x : ℂ) * τ)) - φ (Fin.snoc z 0))‖ ≤ max L 0 * x := by
    intro τ hτ
    have h1 := hR (snoc_mem_frontier_dom hρ hz hτ).1
    have h2 := (convex_closedBall (0 : Fin (n + 1) → ℂ) R).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := φ) (C := max L 0) (fun y _ ↦ (hφ.differentiable (by simp)) y)
      (fun y hy ↦ (hL y hy).trans (le_max_left _ _)) (hR h0) h1
    have h3 : (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ) - Fin.snoc z 0 =
        Pi.single (Fin.last n) ((x : ℂ) * τ) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [Fin.castSucc_ne_last]
    rw [← hx] at h2
    rw [h3, Pi.norm_single, norm_mul, hτ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx0] at h2
    rwa [norm_mul, hτ, one_mul]
  have hci : Continuous fun τ : ℂ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ) := by fun_prop
  have hsplit : ∫ τ, (x : ℂ) * τ * φ (Fin.snoc z ((x : ℂ) * τ)) ∂circleMeasure =
      (x : ℂ) * ∫ τ, τ * (φ (Fin.snoc z ((x : ℂ) * τ)) - φ (Fin.snoc z 0)) ∂circleMeasure := by
    have h1 : ∫ τ : ℂ, τ ∂circleMeasure = 0 := by
      have h := measurePreserving_mul_circleMeasure (c := -1) (by simp)
      have h2 := integral_map (μ := circleMeasure) h.measurable.aemeasurable
        (f := fun τ : ℂ ↦ τ) aestronglyMeasurable_id
      rw [h.map_eq] at h2
      simp only [neg_mul, one_mul] at h2
      exact self_eq_neg.1 (h2.trans (integral_neg _))
    have h2 : Integrable (fun τ : ℂ ↦ τ * φ (Fin.snoc z ((x : ℂ) * τ))) circleMeasure :=
      weak_integrable_circle (continuous_id.mul (hφ.continuous.comp hci))
    have h3 : Integrable (fun τ : ℂ ↦ τ * φ (Fin.snoc z 0)) circleMeasure :=
      weak_integrable_circle (continuous_id.mul continuous_const)
    simp only [mul_sub, mul_assoc]
    rw [integral_const_mul, integral_sub h2 h3, integral_mul_const, h1, zero_mul, sub_zero]
  have h : ‖∫ τ, τ * (φ (Fin.snoc z ((x : ℂ) * τ)) - φ (Fin.snoc z 0)) ∂circleMeasure‖ ≤
      max L 0 * x * circleMeasure.real univ :=
    norm_integral_le_of_norm_le_const (ae_norm_circleMeasure.mono hb)
  rw [probReal_univ, mul_one] at h
  simp only [circPush, Fin.snoc_last, ← hx]
  rw [hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx0]
  have hxx : x * x = -ρ z := Real.mul_self_sqrt ht.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx0) Real.pi_pos.le).trans_eq ?_
  rw [← hxx]
  ring

/-- `∂̄ ∫ φ dθ/2 = ∫ ∂̄_z φ dθ/2` modulo `∂̄ρ`. -/
theorem exists_dzbar_circPush (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : ∃ R : ℂ, ∀ j, dzbar j (circPush ρ φ) z =
      circPush ρ (dzbar (Fin.castSucc j) φ) z - R * dbarRho ρ z j := by
  exact ⟨_, fun j ↦ weak_dzbar_circPush hρ hφ j hz⟩

/-- `∂̄ ∫ w φ dθ/2 = ∫ w ∂̄_z φ dθ/2 - ∂̄ρ ∫ ∂φ/∂w̄ dθ/2`. -/
theorem dzbar_circPush_mul_last (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    dzbar j (circPush ρ fun x ↦ x (Fin.last n) * φ x) z =
      circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z -
        dbarRho ρ z j * circPush ρ (dzbar (Fin.last n) φ) z := by
  have ht : 0 < -ρ z := neg_pos.2 hz
  have hs : (√(-ρ z) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  set ψ : (Fin (n + 1) → ℂ) → ℂ := fun x ↦ x (Fin.last n) * φ x with hψ
  have hw : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ x (Fin.last n) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  have hψc : ContDiff ℝ ∞ ψ := hw.mul hφ
  have h1 : dzbar (Fin.castSucc j) ψ =
      fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x := by
    ext x
    rw [hψ, dzbar_mul ((hw.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x),
      dzbar_coord, zero_mul, zero_add]
  set x : ℝ := √(-ρ z) with hx
  set y : ℂ → Fin (n + 1) → ℂ := fun τ ↦ snocL n (z, (x : ℂ) * τ) with hy
  have hyc : Continuous y := (snocL n).continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hylast (τ : ℂ) : y τ (Fin.last n) = x * τ := by simp [hy, snocL_apply]
  have hd (τ c : ℂ) : fderiv ℝ φ (y τ) (Pi.single (Fin.last n) c) =
      c * dz (Fin.last n) φ (y τ) + conj c * dzbar (Fin.last n) φ (y τ) :=
    weak_fderiv_single _ _ _ _
  have hdψ (τ : ℂ) : fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) =
      τ * φ (y τ) + x * τ * fderiv ℝ φ (y τ) (Pi.single (Fin.last n) τ) := by
    have h := ((hw.differentiable (by simp)) (y τ)).hasFDerivAt.mul
      ((hφ.differentiable (by simp)) (y τ)).hasFDerivAt
    rw [show ψ = (fun x ↦ x (Fin.last n)) * φ from rfl, h.fderiv]
    have h2 : fderiv ℝ (fun x : Fin (n + 1) → ℂ ↦ x (Fin.last n)) (y τ) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).fderiv
    simp only [h2, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, hylast]
    ring
  -- integration by parts on the circle
  set g : ℂ → ℂ := fun τ ↦ τ * φ (snocL n (z, (x : ℂ) * τ))
  have hgc : ContDiff ℝ 1 g :=
    contDiff_id.mul ((hφ.of_le (by norm_cast)).comp ((snocL n).contDiff.comp
      (contDiff_const.prodMk (contDiff_const.mul contDiff_id))))
  have hg' (τ : ℂ) : fderiv ℝ g τ (Complex.I * τ) = Complex.I * (τ * φ (y τ) +
      x * τ ^ 2 * dz (Fin.last n) φ (y τ) - x * (τ * conj τ) * dzbar (Fin.last n) φ (y τ)) := by
    have hm : HasFDerivAt (fun τ : ℂ ↦ snocL n (z, (x : ℂ) * τ))
        ((snocL n).comp ((0 : ℂ →L[ℝ] (Fin n → ℂ)).prod
          ((x : ℂ) • ContinuousLinearMap.id ℝ ℂ))) τ :=
      (snocL n).hasFDerivAt.comp τ ((hasFDerivAt_const z τ).prodMk
        (((x : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt))
    have h := (hasFDerivAt_id (𝕜 := ℝ) τ).mul
      (((hφ.differentiable (by simp)) _).hasFDerivAt.comp τ hm)
    have h' : HasFDerivAt g _ τ := h
    rw [h'.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, _root_.zero_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, weak_snocL_zero, Function.comp_apply, id_eq]
    rw [show snocL n (z, (x : ℂ) * τ) = y τ from rfl, hd]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hcφ : Continuous fun τ ↦ φ (y τ) := hφ.continuous.comp hyc
  have hcdz : Continuous fun τ ↦ dz (Fin.last n) φ (y τ) :=
    (contDiff_dz (m := 0) (m' := ∞) hφ (by simp)).continuous.comp hyc
  have hcdzb : Continuous fun τ ↦ dzbar (Fin.last n) φ (y τ) :=
    (contDiff_dzbar (m := 0) (m' := ∞) hφ (by simp)).continuous.comp hyc
  have hi1 : Integrable (fun τ ↦ τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ))
      circleMeasure :=
    weak_integrable_circle ((continuous_id.mul hcφ).add
      ((continuous_const.mul (continuous_pow 2)).mul hcdz))
  have hi2 : Integrable (fun τ ↦ (x : ℂ) * dzbar (Fin.last n) φ (y τ)) circleMeasure :=
    weak_integrable_circle (continuous_const.mul hcdzb)
  have hparts : ∫ τ, (τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ)) ∂circleMeasure =
      ∫ τ, (x : ℂ) * dzbar (Fin.last n) φ (y τ) ∂circleMeasure := by
    have h := weak_integral_fderiv_rot hgc
    simp only [hg'] at h
    rw [integral_const_mul, mul_eq_zero, or_iff_right Complex.I_ne_zero] at h
    rw [← sub_eq_zero, ← integral_sub hi1 hi2, ← h]
    refine integral_congr_ae (ae_norm_circleMeasure.mono fun τ hτ ↦ ?_)
    have h1 : τ * conj τ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]
      simp
    simp only [h1, mul_one]
  have hint : ∫ τ, fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) ∂circleMeasure =
      2 * x * ∫ τ, dzbar (Fin.last n) φ (y τ) ∂circleMeasure := by
    have h (τ : ℂ) (hτ : ‖τ‖ = 1) : fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) =
        (τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ)) +
          x * dzbar (Fin.last n) φ (y τ) := by
      have h1 : τ * conj τ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]
        simp
      rw [hdψ, hd]
      linear_combination ((x : ℂ) * dzbar (Fin.last n) φ (y τ)) * h1
    rw [integral_congr_ae (ae_norm_circleMeasure.mono h), integral_add hi1 hi2, hparts,
      integral_const_mul]
    ring
  have hR : circPush ρ (dzbar (Fin.last n) φ) z =
      Real.pi * ∫ τ, dzbar (Fin.last n) φ (y τ) ∂circleMeasure := by
    rw [weak_circPush_eq]
  rw [weak_dzbar_circPush hρ hψc j hz, h1, hR, ← hx]
  change _ - _ * (∫ τ, fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) ∂circleMeasure) / _ * _ = _
  rw [hint]
  field_simp

/-! ## Proposition 4.1 (ii) -/

/-- `∂̄ρ ∧ f` and `√(-ρ) f` are integrable for `f ∈ L²_1`. -/
private theorem weak_integrableOn_of_memL2 (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f)
    (J : Finset (Fin n)) : IntegrableOn (fun z ↦ tang ρ f z J) (dom ρ) ∧
      IntegrableOn (fun z ↦ (√(-ρ z) : ℂ) * f J z) (dom ρ) := by
  have hfin : IsFiniteMeasure (volume.restrict (dom ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩
  obtain ⟨C, hC⟩ := exists_sq_norm_le_density hρ
  have hg : Integrable (fun z ↦ 1 + C * ‖density ρ 1 f f z‖) (volume.restrict (dom ρ)) :=
    (integrable_const 1).add (hf.integrable.norm.const_mul C)
  have h1 (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have htm : AEStronglyMeasurable (fun z ↦ tang ρ f z J) (volume.restrict (dom ρ)) := by
    simp only [tang, wedge]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (aestronglyMeasurable_const.mul
        (weak_contDiff_dbarRho hρ j).continuous.aestronglyMeasurable).mul
          (hf.aestronglyMeasurable _)
  have hsm : AEStronglyMeasurable (fun z ↦ (√(-ρ z) : ℂ) * f J z) (volume.restrict (dom ρ)) :=
    (Complex.continuous_ofReal.comp
      hρ.contDiff.continuous.neg.sqrt).aestronglyMeasurable.mul (hf.aestronglyMeasurable J)
  refine ⟨hg.mono' htm ?_, hg.mono' hsm ?_⟩
  · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    have h := hC z hz f J
    have ht : 0 < -ρ z := neg_pos.2 hz
    have h2 : 0 ≤ -ρ z * ‖f J z‖ ^ 2 := mul_nonneg ht.le (sq_nonneg _)
    linarith [h1 ‖tang ρ f z J‖]
  · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    have h := hC z hz f J
    have ht : 0 < -ρ z := neg_pos.2 hz
    have h2 : ‖(√(-ρ z) : ℂ) * f J z‖ ^ 2 = -ρ z * ‖f J z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ht.le]
    have h3 := h1 ‖(√(-ρ z) : ℂ) * f J z‖
    rw [h2] at h3
    linarith [sq_nonneg ‖tang ρ f z J‖]

/-- Fubini on `D × S¹` for a function of `z` times a function on `∂D̃`. -/
private theorem weak_integral_fibProd {a : (Fin n → ℂ) → ℂ}
    (hi : Integrable (fun q ↦ a q.1 * φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ)) :
    IntegrableOn (fun z ↦ a z * circPush ρ φ z) (dom ρ) ∧
      Real.pi • ∫ q, a q.1 * φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ =
        ∫ z in dom ρ, a z * circPush ρ φ z := by
  have h (z : Fin n → ℂ) : a z * circPush ρ φ z = (Real.pi : ℂ) *
      ∫ τ, a z * φ (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) ∂circleMeasure := by
    rw [circPush, integral_const_mul]
    ring
  simp only [h]
  refine ⟨hi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, Complex.real_smul, fibProd, integral_prod _ hi]

private theorem weak_integrable_fibProd {a : (Fin n → ℂ) → ℂ}
    (ha : IntegrableOn a (dom ρ)) {b : (Fin n → ℂ) × ℂ → ℂ} (hb : Measurable b) {C : ℝ}
    (hC : ∀ᵐ q ∂fibProd ρ, ‖b q‖ ≤ C) : Integrable (fun q ↦ a q.1 * b q) (fibProd ρ) :=
  Integrable.mul_bdd (ha.comp_fst circleMeasure) hb.aestronglyMeasurable hC

/-- `∂̄f = g` in `D` implies `∂̄_b f̃|_b = g̃|_b`. -/
theorem isWeakDbarB_lift (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) : IsWeakDbarB (rhoUp ρ) (lift f) (lift g) := by
  intro φ hφ K
  rw [integral_bdryMeasure_rhoUp hρ, integral_bdryMeasure_rhoUp hρ]
  set y : (Fin n → ℂ) × ℂ → (Fin (n + 1) → ℂ) :=
    fun q ↦ Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) with hy
  have hym : Measurable y := by
    have h : y = fun q ↦ snocL n (q.1, (√(-ρ q.1) : ℂ) * q.2) := by
      ext q : 1
      rw [snocL_apply]
    rw [h]
    exact ((snocL n).continuous.comp (continuous_fst.prodMk ((Complex.continuous_ofReal.comp
      (hρ.contDiff.continuous.comp continuous_fst).neg.sqrt).mul continuous_snd))).measurable
  have hbd : ∀ ψ : (Fin (n + 1) → ℂ) → ℂ, Continuous ψ →
      ∃ C, ∀ᵐ q ∂fibProd ρ, ‖ψ (y q)‖ ≤ C := by
    intro ψ hψ
    obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn
      hψ.continuousOn
    exact ⟨C, (ae_mem_fibProd hρ).mono fun q hq ↦
      hC _ (snoc_mem_frontier_dom hρ hq.1 hq.2).1⟩
  have hdz (j : Fin (n + 1)) : ContDiff ℝ ∞ (dzbar j φ) := contDiff_dzbar hφ (by simp)
  have hw : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ x (Fin.last n) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  have hylast (q : (Fin n → ℂ) × ℂ) : y q (Fin.last n) = (√(-ρ q.1) : ℂ) * q.2 := by simp [hy]
  -- products of an integrable function of `z` and a continuous function on `∂D̃`
  have hmul : ∀ {a : (Fin n → ℂ) → ℂ}, IntegrableOn a (dom ρ) →
      ∀ ψ : (Fin (n + 1) → ℂ) → ℂ, Continuous ψ →
        Integrable (fun q ↦ a q.1 * ψ (y q)) (fibProd ρ) := by
    intro a ha ψ hψ
    obtain ⟨C, hC⟩ := hbd ψ hψ
    exact weak_integrable_fibProd ha (hψ.measurable.comp hym) hC
  have hf' := weak_integrableOn_of_memL2 hρ hf
  have hg' := weak_integrableOn_of_memL2 hρ hg
  have hfl := hf.locallyIntegrableOn hρ
  have hgl := hg.locallyIntegrableOn hρ
  have hlowT (e : Form n) (q : (Fin n → ℂ) × ℂ) :
      lowPart (tang (rhoUp ρ) (lift e) (y q)) = tang ρ e q.1 := by
    rw [hy, lowPart_tang_rhoUp hρ, fibreForm_lift]
    rfl
  have htopT (e : Form n) : ∀ᵐ q ∂fibProd ρ, ∀ I, topPart (tang (rhoUp ρ) (lift e) (y q)) I =
      (-1) ^ #I * y q (Fin.last n) * e I q.1 := by
    filter_upwards [ae_mem_fibProd hρ] with q hq I
    rw [hylast, hy, topPart_tang_rhoUp hρ _ hq.1 hq.2, fibreForm_lift]
  obtain ⟨I, rfl | rfl⟩ := finset_up_cases K
  · -- the components without `dw̄`
    have hL : ∫ q, tang (rhoUp ρ) (lift g) (y q) (lowSet I) * φ (y q) ∂fibProd ρ =
        ∫ q, tang ρ g q.1 I * φ (y q) ∂fibProd ρ :=
      integral_congr_ae (Eventually.of_forall fun q ↦
        congrArg (· * φ (y q)) (congrFun (hlowT g q) I))
    have hR : ∫ q, wedge (fun j ↦ dzbar j φ (y q)) (tang (rhoUp ρ) (lift f) (y q)) (lowSet I)
        ∂fibProd ρ = ∫ q, ∑ j ∈ I, sgn j I *
          (tang ρ f q.1 (I.erase j) * dzbar (Fin.castSucc j) φ (y q)) ∂fibProd ρ := by
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      have h := congrFun (lowPart_wedge (fun j ↦ dzbar j φ (y q))
        (tang (rhoUp ρ) (lift f) (y q))) I
      rw [hlowT] at h
      refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Fin.init]
      ring
    have hi (j : Fin n) := hmul (hf'  (I.erase j)).1 _ (hdz (Fin.castSucc j)).continuous
    have h1 := weak_integral_fibProd (ρ := ρ) (a := fun z ↦ tang ρ g z I) (φ := φ)
      (hmul (hg' I).1 φ hφ.continuous)
    have h2 (j : Fin n) := weak_integral_fibProd (ρ := ρ) (a := fun z ↦ tang ρ f z (I.erase j))
      (φ := dzbar (Fin.castSucc j) φ) (hi j)
    have h2i (j : Fin n) : IntegrableOn (fun z ↦ sgn j I * (tang ρ f z (I.erase j) *
        circPush ρ (dzbar (Fin.castSucc j) φ) z)) (dom ρ) := (h2 j).1.const_mul _
    have hR' : Real.pi • ∫ q, ∑ j ∈ I, sgn j I *
        (tang ρ f q.1 (I.erase j) * dzbar (Fin.castSucc j) φ (y q)) ∂fibProd ρ =
        ∫ z in dom ρ, ∑ j ∈ I, sgn j I * (tang ρ f z (I.erase j) *
          circPush ρ (dzbar (Fin.castSucc j) φ) z) := by
      rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _,
        integral_finsetSum _ fun j _ ↦ h2i j, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, ← (h2 j).2, mul_smul_comm]
    rw [hL, hR, h1.2, hR']
    have hΦ := contDiffOn_circPush hρ hφ
    have hwedge (z : Fin n → ℂ) (hz : z ∈ dom ρ) :
        wedge (fun j ↦ dzbar j (circPush ρ φ) z) (tang ρ f z) I = ∑ j ∈ I, sgn j I *
          (tang ρ f z (I.erase j) * circPush ρ (dzbar (Fin.castSucc j) φ) z) := by
      obtain ⟨R, hR⟩ := exists_dzbar_circPush hρ hφ hz
      have h : (fun j ↦ dzbar j (circPush ρ φ) z) =
          (fun j ↦ circPush ρ (dzbar (Fin.castSucc j) φ) z) + (-R) • dbarRho ρ z := by
        ext j
        rw [hR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h0 : wedge (dbarRho ρ z) (tang ρ f z) = 0 := wedge_self _ _
      rw [h, add_wedge, smul_wedge, h0, smul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum : IntegrableOn (fun z ↦ ∑ j ∈ I, sgn j I * (tang ρ f z (I.erase j) *
        circPush ρ (dzbar (Fin.castSucc j) φ) z)) (dom ρ) :=
      integrable_finsetSum _ fun j _ ↦ h2i j
    have key := IsWeakDbar.integral_mul_eq (u := fun J z ↦ tang ρ f z J)
      (v := fun J z ↦ -tang ρ g z J) hρ (isWeakDbar_wedge_dbarRho hρ h hfl hgl)
      (fun J ↦ (hf' J).1.locallyIntegrableOn) hΦ I
      (h1.1.neg.congr (Eventually.of_forall fun z ↦ (neg_mul _ _).symm))
      (IntegrableOn.congr_fun hsum (fun z hz ↦ (hwedge z hz).symm) (measurableSet_dom hρ))
      (k := 0) integrableOn_zero (fun z _ ↦ by
        have h0 : tang ρ (fun J z ↦ tang ρ f z J) z = 0 := wedge_self _ _
        simp [h0])
    simp only [neg_mul, integral_neg, neg_inj] at key
    exact key.trans (setIntegral_congr_fun (measurableSet_dom hρ) hwedge)
  · -- the components with `dw̄`
    set ψ : (Fin (n + 1) → ℂ) → ℂ := fun x ↦ x (Fin.last n) * φ x with hψ
    have hψc : ContDiff ℝ ∞ ψ := hw.mul hφ
    -- the products with `f I`, which is only known to be integrable after multiplication by `√(-ρ)`
    have hmulw : ∀ {e : Form n}, MemL2 ρ 1 e → ∀ J (χ : (Fin (n + 1) → ℂ) → ℂ),
        Continuous χ →
        Integrable (fun q ↦ e J q.1 * (y q (Fin.last n) * χ (y q))) (fibProd ρ) := by
      intro e he J χ hχ
      obtain ⟨C, hC⟩ := hbd χ hχ
      have h := weak_integrable_fibProd (weak_integrableOn_of_memL2 hρ he J).2
        (b := fun q ↦ q.2 * χ (y q)) (measurable_snd.mul (hχ.measurable.comp hym)) (C := C) (by
          filter_upwards [hC, ae_mem_fibProd hρ] with q h1 h2
          rwa [norm_mul, h2.2, one_mul])
      refine h.congr (Eventually.of_forall fun q ↦ ?_)
      simp only [hylast]
      ring
    have hL : ∫ q, tang (rhoUp ρ) (lift g) (y q) (insert (Fin.last n) (lowSet I)) * φ (y q)
        ∂fibProd ρ = (-1) ^ #I * ∫ q, g I q.1 * ψ (y q) ∂fibProd ρ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((htopT g).mono fun q h ↦ ?_)
      change topPart (tang (rhoUp ρ) (lift g) (y q)) I * φ (y q) = _
      rw [h I]
      simp only [hψ]
      ring
    have hR : ∫ q, wedge (fun j ↦ dzbar j φ (y q)) (tang (rhoUp ρ) (lift f) (y q))
          (insert (Fin.last n) (lowSet I)) ∂fibProd ρ =
        (-1) ^ #I * ∫ q, (tang ρ f q.1 I * dzbar (Fin.last n) φ (y q) - ∑ j ∈ I, sgn j I *
          (f (I.erase j) q.1 * (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q))))
            ∂fibProd ρ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((htopT f).mono fun q h ↦ ?_)
      change topPart (wedge (fun j ↦ dzbar j φ (y q)) (tang (rhoUp ρ) (lift f) (y q))) I = _
      dsimp only
      rw [topPart_wedge, hlowT, mul_sub, sub_eq_add_neg]
      congr 1
      · ring
      · rw [wedge, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hs : (-1 : ℂ) ^ #I = (-1) ^ #(I.erase j) * (-1) := by
          rw [← pow_succ, Finset.card_erase_add_one hj]
        rw [h, hs]
        simp only [Fin.init]
        ring
    have h1 := weak_integral_fibProd (φ := ψ) (a := g I) (ρ := ρ)
      ((hmulw hg I φ hφ.continuous).congr (Eventually.of_forall fun q ↦ rfl))
    have hi0 := hmul (hf' I).1 _ (hdz (Fin.last n)).continuous
    have hi (j : Fin n) : Integrable (fun q ↦ f (I.erase j) q.1 *
        (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q))) (fibProd ρ) :=
      hmulw hf _ _ (hdz (Fin.castSucc j)).continuous
    have h2 (j : Fin n) := weak_integral_fibProd (ρ := ρ) (a := f (I.erase j))
      (φ := fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) (hi j)
    have h0 := weak_integral_fibProd (ρ := ρ) (a := fun z ↦ tang ρ f z I)
      (φ := dzbar (Fin.last n) φ) hi0
    have h2i (j : Fin n) : IntegrableOn (fun z ↦ sgn j I * (f (I.erase j) z *
        circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) (dom ρ) :=
      (h2 j).1.const_mul _
    have hsum : IntegrableOn (fun z ↦ ∑ j ∈ I, sgn j I * (f (I.erase j) z *
        circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) (dom ρ) :=
      integrable_finsetSum _ fun j _ ↦ h2i j
    have hR' : Real.pi • ∫ q, (tang ρ f q.1 I * dzbar (Fin.last n) φ (y q) - ∑ j ∈ I, sgn j I *
          (f (I.erase j) q.1 * (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q)))) ∂fibProd ρ =
        ∫ z in dom ρ, (tang ρ f z I * circPush ρ (dzbar (Fin.last n) φ) z - ∑ j ∈ I, sgn j I *
          (f (I.erase j) z *
            circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) := by
      have hs : Integrable (fun q ↦ ∑ j ∈ I, sgn j I * (f (I.erase j) q.1 *
          (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q)))) (fibProd ρ) :=
        integrable_finsetSum _ fun j _ ↦ (hi j).const_mul _
      rw [integral_sub hi0 hs, integral_sub h0.1 hsum, smul_sub, h0.2,
        integral_finsetSum _ fun j _ ↦ (hi j).const_mul _,
        integral_finsetSum _ fun j _ ↦ h2i j, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, ← (h2 j).2, mul_smul_comm]
    rw [hL, hR, ← mul_smul_comm, ← mul_smul_comm, h1.2, hR']
    congr 1
    have hwedge (z : Fin n → ℂ) (hz : z ∈ dom ρ) :
        wedge (fun j ↦ dzbar j (circPush ρ ψ) z) (f · z) I = (∑ j ∈ I, sgn j I *
          (f (I.erase j) z *
            circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) -
          tang ρ f z I * circPush ρ (dzbar (Fin.last n) φ) z := by
      rw [tang, wedge, wedge, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hψ, dzbar_circPush_mul_last hρ hφ j hz]
      ring
    obtain ⟨C, hC⟩ := exists_norm_circPush_mul_last_le hρ hφ
    have key := IsWeakDbar.integral_mul_eq hρ h hfl (contDiffOn_circPush hρ hψc) I h1.1
      (IntegrableOn.congr_fun (hsum.sub h0.1) (fun z hz ↦ (hwedge z hz).symm)
        (measurableSet_dom hρ))
      (k := fun z ↦ C * ‖tang ρ f z I‖) ((hf' I).1.norm.const_mul C) (fun z hz ↦ by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)).trans_eq ?_
        ring)
    rw [key, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ ?_
    simp only [hwedge z hz, neg_sub]

/-- `∂̄_b F = G` implies `∂̄MF = MG`. -/
theorem isWeakDbar_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) (hG : MemL2B (rhoUp ρ) G)
    (h : IsWeakDbarB (rhoUp ρ) F G) : IsWeakDbar (dom ρ) (opMB ρ F) (opMB ρ G) := by
  intro ψ hψ J
  have hD := isOpen_dom hρ
  have hinv : ContDiffOn ℝ ∞ (fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ)) (dom ρ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hρ.contDiff.contDiffOn.neg.inv fun z hz ↦ (neg_pos.2 hz).ne')
  -- multiplication by `-ρ` can be undone for test functions
  have hdiv : ∀ ξ : (Fin n → ℂ) → ℂ, IsTest (dom ρ) ξ →
      IsTest (dom ρ) (fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ) * ξ z) ∧
        ∀ z, ξ z = (((-ρ z) : ℝ) : ℂ) * ((((-ρ z)⁻¹ : ℝ) : ℂ) * ξ z) := by
    intro ξ hξ
    refine ⟨hξ.mul_contDiffOn hD hinv, fun z ↦ ?_⟩
    by_cases hz : z ∈ dom ρ
    · have ht : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_pos.2 hz).ne'
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ ht]
    · simp [hξ.eq_zero hz]
  set χ : (Fin n → ℂ) → ℂ := fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ) * ψ z
  have hχt : IsTest (dom ρ) χ := (hdiv ψ hψ).1
  set c : ℂ := (-1) ^ #J / Real.pi with hc
  set φ : (Fin (n + 1) → ℂ) → ℂ :=
    fun x ↦ c * (conj (x (Fin.last n)) * χ (Fin.init x)) with hφ
  have hw : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ conj (x (Fin.last n)) :=
    Complex.conjCLE.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  have hχi : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ χ (Fin.init x) :=
    hχt.1.comp (initL n).contDiff
  have hφc : ContDiff ℝ ∞ φ := contDiff_const.mul (hw.mul hχi)
  -- integrals of the fibre forms against test functions
  have hfib : ∀ H : Form (n + 1), MemL2B (rhoUp ρ) H → ∀ (K : Finset (Fin n))
      (ξ : (Fin n → ℂ) → ℂ), IsTest (dom ρ) ξ →
      Integrable (fun q ↦ fibreForm ρ H q.1 q.2 K * ξ q.1) (fibProd ρ) ∧
        IntegrableOn (fun z ↦ opMB ρ H K z * ξ z) (dom ρ) ∧
        ∫ q, fibreForm ρ H q.1 q.2 K * ξ q.1 ∂fibProd ρ = ∫ z in dom ρ, opMB ρ H K z * ξ z := by
    intro H hH K ξ hξ
    have hH' := (memL2B_rhoUp_iff hρ).1 hH
    have hfin' := isFiniteMeasure_fibProd hρ
    obtain ⟨C, hC⟩ := exists_sq_norm_le_density hρ
    obtain ⟨B, hB⟩ := (hdiv ξ hξ).1.2.1.exists_bound_of_continuous (hdiv ξ hξ).1.1.continuous
    obtain ⟨T, hT⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn
      hρ.contDiff.continuous.continuousOn
    have hi : Integrable (fun q ↦ fibreForm ρ H q.1 q.2 K * ξ q.1) (fibProd ρ) := by
      refine (((integrable_const T).add (hH'.2.norm.const_mul C)).const_mul B).mono'
        ((hH'.1 K).mul (hξ.1.continuous.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards [ae_mem_fibProd hρ] with q hq
      have ht : 0 < -ρ q.1 := neg_pos.2 hq.1
      have hTq : -ρ q.1 ≤ T :=
        (neg_le_abs _).trans (hT _ (subset_closure hq.1))
      have h1 := hC q.1 hq.1 (fun J _ ↦ fibreForm ρ H q.1 q.2 J) K
      have h2 : ‖ξ q.1‖ ≤ -ρ q.1 * B := by
        rw [(hdiv ξ hξ).2 q.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hB _) ht.le
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB q.1)
      set m := ‖fibreForm ρ H q.1 q.2 K‖ with hm
      have h3 : -ρ q.1 * m ≤ -ρ q.1 + -ρ q.1 * m ^ 2 := by
        have : m ≤ 1 + m ^ 2 := by nlinarith [sq_nonneg (m - 1)]
        nlinarith [mul_le_mul_of_nonneg_left this ht.le]
      rw [norm_mul, ← hm]
      refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
      rw [show m * (-ρ q.1 * B) = B * (-ρ q.1 * m) by ring, Pi.add_apply]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      linarith [sq_nonneg ‖tang ρ (fun J _ ↦ fibreForm ρ H q.1 q.2 J) q.1 K‖]
    have he (z : Fin n → ℂ) : ∫ τ, fibreForm ρ H z τ K * ξ z ∂circleMeasure =
        opMB ρ H K z * ξ z := by
      rw [integral_mul_const, opMB_eq]
    refine ⟨hi, hi.integral_prod_left.congr (Eventually.of_forall he), ?_⟩
    rw [fibProd, integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall he)
  have hdφ (j : Fin n) (x : Fin (n + 1) → ℂ) :
      dzbar (Fin.castSucc j) φ x = c * (conj (x (Fin.last n)) * dzbar j χ (Fin.init x)) := by
    have h1 := (hw.differentiable (by simp)) x
    have h2 := (hχi.differentiable (by simp)) x
    rw [hφ, dzbar_const_mul c (h1.fun_mul h2), dzbar_mul h1 h2, dzbar_conj_coord,
      ite_eq_right (Fin.castSucc_ne_last j), zero_mul, zero_add, dzbar_comp_init]
  have hdφl (x : Fin (n + 1) → ℂ) : dzbar (Fin.last n) φ x = c * χ (Fin.init x) := by
    have h1 := (hw.differentiable (by simp)) x
    have h2 := (hχi.differentiable (by simp)) x
    rw [hφ, dzbar_const_mul c (h1.fun_mul h2), dzbar_mul h1 h2, dzbar_conj_coord,
      ite_eq_left rfl, one_mul, dzbar_last_comp_init, mul_zero, add_zero]
  have hdψ (j : Fin n) (z : Fin n → ℂ) : dzbar j ψ z =
      (((-ρ z) : ℝ) : ℂ) * dzbar j χ z - χ z * dbarRho ρ z j := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (((-ρ w) : ℝ) : ℂ)) z :=
      (Complex.ofRealCLM.differentiable.comp (hρ.contDiff.differentiable (by simp)).neg) z
    have h2 : dzbar j (fun w ↦ (((-ρ w) : ℝ) : ℂ)) z = -dbarRho ρ z j := by
      simp only [Complex.ofReal_neg]
      rw [dzbar_neg, dbarRho]
    conv_lhs => rw [show ψ = fun w ↦ (((-ρ w) : ℝ) : ℂ) * χ w from funext (hdiv ψ hψ).2]
    rw [dzbar_mul h1 ((hχt.1.differentiable (by simp)) z), h2]
    ring
  -- the equation on `∂D̃`, tested with `φ`
  have key := h φ hφc (insert (Fin.last n) (lowSet J))
  rw [integral_bdryMeasure_rhoUp hρ, integral_bdryMeasure_rhoUp hρ] at key
  replace key := smul_right_injective ℂ Real.pi_ne_zero key
  have hsq : ((-1 : ℂ) ^ #J) * (-1) ^ #J = 1 := by rw [← mul_pow]; simp
  have hpt : ∀ᵐ q ∂fibProd ρ,
      tang (rhoUp ρ) G (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) (insert (Fin.last n) (lowSet J)) *
          φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) =
        (Real.pi : ℂ)⁻¹ * (fibreForm ρ G q.1 q.2 J * ψ q.1) ∧
      wedge (fun j ↦ dzbar j φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
          (tang (rhoUp ρ) F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
          (insert (Fin.last n) (lowSet J)) =
        -(Real.pi : ℂ)⁻¹ * ∑ j ∈ J, sgn j J *
          (fibreForm ρ F q.1 q.2 (J.erase j) * dzbar j ψ q.1) := by
    filter_upwards [ae_mem_fibProd hρ] with q hq
    obtain ⟨hz, hτ⟩ := hq
    set x : Fin (n + 1) → ℂ := Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) with hx
    set w : ℂ := (√(-ρ q.1) : ℂ) * q.2 with hwq
    have hinit : (Fin.init x : Fin n → ℂ) = q.1 := Fin.init_snoc _ _
    have hlast : x (Fin.last n) = w := Fin.snoc_last _ _
    have hww : w * conj w = (((-ρ q.1) : ℝ) : ℂ) := by
      have h1 : q.2 * conj q.2 = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]
        simp
      have h2 : (√(-ρ q.1) : ℂ) * √(-ρ q.1) = (((-ρ q.1) : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (neg_nonneg.2 hz.le)
      rw [hwq, map_mul, Complex.conj_ofReal]
      linear_combination (q.2 * conj q.2) * h2 + (((-ρ q.1) : ℝ) : ℂ) * h1
    have htop (H : Form (n + 1)) (I : Finset (Fin n)) : topPart (tang (rhoUp ρ) H x) I =
        (-1) ^ #I * w * fibreForm ρ H q.1 q.2 I := topPart_tang_rhoUp hρ H hz hτ I
    constructor
    · change topPart (tang (rhoUp ρ) G x) J * φ x = _
      have hψq : ψ q.1 = (((-ρ q.1) : ℝ) : ℂ) * χ q.1 := (hdiv ψ hψ).2 q.1
      rw [htop, hψq, ← hww]
      simp only [hφ, hlast, hinit, hc]
      linear_combination (w * conj w * fibreForm ρ G q.1 q.2 J * χ q.1 * (Real.pi : ℂ)⁻¹) * hsq
    · change topPart (wedge (fun j ↦ dzbar j φ x) (tang (rhoUp ρ) F x)) J = _
      have hlow : lowPart (tang (rhoUp ρ) F x) = wedge (dbarRho ρ q.1) (fibreForm ρ F q.1 q.2) :=
        lowPart_tang_rhoUp hρ F q.1 q.2
      rw [topPart_wedge, hlow, hdφl, hinit, wedge, wedge]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hs : (-1 : ℂ) ^ #J = (-1) ^ #(J.erase j) * (-1) := by
        rw [← pow_succ, Finset.card_erase_add_one hj]
      have he : (-1 : ℂ) ^ #(J.erase j) = -(-1) ^ #J := by rw [hs]; ring
      simp only [Fin.init, hdφ, htop, hlast]
      simp only [hinit, he]
      rw [hdψ, ← hww, hc]
      linear_combination ((Real.pi : ℂ)⁻¹ * sgn j J * (χ q.1 * dbarRho ρ q.1 j -
        w * conj w * dzbar j χ q.1) * fibreForm ρ F q.1 q.2 (J.erase j)) * hsq
  have hGi := hfib G hG J ψ hψ
  have hFi (j : Fin n) := hfib F hF (J.erase j) (dzbar j ψ) (hψ.dzbar j)
  have hFs (j : Fin n) : Integrable
      (fun q ↦ sgn j J * (fibreForm ρ F q.1 q.2 (J.erase j) * dzbar j ψ q.1)) (fibProd ρ) :=
    (hFi j).1.const_mul _
  rw [integral_congr_ae (hpt.mono fun q h ↦ h.1), integral_congr_ae (hpt.mono fun q h ↦ h.2),
    integral_const_mul, integral_const_mul, neg_mul, ← mul_neg] at key
  replace key := mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) key
  rw [← hGi.2.2, key, integral_finsetSum _ fun j _ ↦ hFs j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, (hFi j).2.2]

/-- **Proposition 4.1 (ii)** for the boundary. -/
theorem prop41_ii_one (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g) :
    IsWeakDbarB (rhoUp ρ) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g := by
  refine ⟨fun h ↦ ?_, isWeakDbarB_lift hρ hf hg⟩
  have := isWeakDbar_opMB hρ ((prop41_i_mem_one hρ).2 hf) ((prop41_i_mem_one hρ).2 hg) h
  rwa [opMB_lift, opMB_lift] at this

end CH
