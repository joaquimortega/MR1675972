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

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F G : Form (n + 1)} {φ : (Fin (n + 1) → ℂ) → ℂ}

/-! ## Auxiliary lemmas -/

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
  have hfirst : ∑ j ∈ J, sgn j J * ∑ k ∈ J.erase j, sgn k (J.erase j) *
      (u ((J.erase j).erase k) z * (dzbar k (fun y ↦ dbarRho ρ y j) z * φ z)) = 0 := by
    rw [Pi.zero_apply] at hsum
    rw [← hsum]
    simp only [Finset.sum_apply, wedge_single]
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
    dzbar_mul (((contDiff_dbarRho hρ j).differentiable (by simp)) z)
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
  have ha := contDiff_dbarRho hρ
  have haφ (j : Fin n) : IsTest (dom ρ) fun z ↦ dbarRho ρ z j * φ z :=
    hφ.mul_contDiffOn hD (ha j).contDiffOn
  -- the two sides as single integrals
  have hI1 (j : Fin n) : IntegrableOn (fun z ↦ ∑ k ∈ J.erase j,
      sgn k (J.erase j) * (u ((J.erase j).erase k) z *
        dzbar k (fun y ↦ dbarRho ρ y j * φ y) z)) (dom ρ) :=
    integrable_finsetSum _ fun k _ ↦
      (integrableOn_mul_isTest hD (hu _) ((haφ j).dzbar k)).const_mul _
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
        (integrableOn_mul_isTest hD (hv _) (haφ j)).const_mul _,
      integral_finsetSum _ fun j _ ↦ (hI1 j).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, h _ (haφ j) (J.erase j), mul_neg, neg_neg,
      integral_finsetSum _ fun k _ ↦
        (integrableOn_mul_isTest hD (hu _) ((haφ j).dzbar k)).const_mul _]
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
      (integrableOn_mul_isTest hD (hu _)
        ((hφ.dzbar j).mul_contDiffOn hD (ha k).contDiffOn)).const_mul _
  have hR : (-∑ j ∈ J, sgn j J * ∫ z in dom ρ, tang ρ u z (J.erase j) * dzbar j φ z) =
      ∫ z in dom ρ, -∑ j ∈ J, sgn j J * (tang ρ u z (J.erase j) * dzbar j φ z) := by
    rw [integral_neg, integral_finsetSum _ fun j _ ↦ (hI2 j).const_mul _]
    simp only [integral_const_mul]
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  exact weak_wedge_identity hρ φ hφ.1 u z J

/-- Removing a cutoff near the boundary. -/
private theorem weak_tendsto_cutoff (hρ : IsDefining ρ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (h1 : ∀ s, 2 ≤ s → χ s = 1) (h01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) {F : (Fin n → ℂ) → ℂ}
    (hF : IntegrableOn F (dom ρ)) :
    Tendsto (fun ε : ℝ ↦ ∫ z in dom ρ, F z * ((χ (-ρ z / ε) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ z in dom ρ, F z)) := by
  have hρc := hρ.contDiff.continuous
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖F z‖)
    (Eventually.of_forall fun ε ↦ hF.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (hχ.comp (hρc.neg.div_const ε))).aestronglyMeasurable)
    (Eventually.of_forall fun ε ↦ Eventually.of_forall fun z ↦ ?_) hF.norm ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h01 _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (h01 _).2
  · filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (neg_pos.2 hz))] with ε hε
    have h2 : 2 ≤ -ρ z / ε := by
      rw [le_div_iff₀ hε.1]
      linarith [hε.2]
    rw [h1 _ h2, Complex.ofReal_one, mul_one]

/-- The identity `∂̄u = v`, tested with `Φ` times a cutoff near the boundary. -/
private theorem weak_integral_mul_cutoff (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) {Φ : (Fin n → ℂ) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ (dom ρ)) (J : Finset (Fin n)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ s ≤ 1, χ s = 0) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun z ↦ ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (tang ρ u z J * Φ z))
      (dom ρ) ∧
      ∫ z in dom ρ, v J z * Φ z * ((χ (-ρ z / ε) : ℝ) : ℂ) =
        -(∫ z in dom ρ, wedge (fun j ↦ dzbar j Φ z) (u · z) J * ((χ (-ρ z / ε) : ℝ) : ℂ)) +
          ∫ z in dom ρ, ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (tang ρ u z J * Φ z) := by
  have hD := isOpen_dom hρ
  have hDm := measurableSet_dom hρ
  set χe : (Fin n → ℂ) → ℂ := fun z ↦ ((χ (-ρ z / ε) : ℝ) : ℂ)
  set E : (Fin n → ℂ) → ℂ := fun z ↦
    ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (tang ρ u z J * Φ z) with hE
  have hχt : IsTest (dom ρ) χe :=
    isTest_comp_rho hρ (h := fun t ↦ χ (t / ε)) (m := ∞)
      (hχ.comp (contDiff_id.div_const ε)) hε
      (fun t ht ↦ h0 _ ((div_le_one hε).2 ht)) le_rfl
  have hψ : IsTest (dom ρ) fun z ↦ Φ z * χe z := hχt.mul_contDiffOn hD hΦ
  have hψ' (j : Fin n) : IsTest (dom ρ) fun z ↦ dzbar j Φ z * χe z :=
    hχt.mul_contDiffOn hD fun z hz ↦ (contDiffAt_dzbar (m := ∞)
      (hΦ.contDiffAt (hD.mem_nhds hz)) le_rfl).contDiffWithinAt
  set q : Fin n → (Fin n → ℂ) → ℂ := fun j z ↦
    ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (u (J.erase j) z * (dbarRho ρ z j * Φ z)) with hq
  have hder (j : Fin n) : ∀ z ∈ dom ρ, u (J.erase j) z * dzbar j (fun y ↦ Φ y * χe y) z =
      u (J.erase j) z * (dzbar j Φ z * χe z) - q j z := by
    intro z hz
    have hΦd : DifferentiableAt ℝ Φ z :=
      (hΦ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    have hr : HasDerivAt (fun t ↦ χ (-t / ε)) (deriv χ (-ρ z / ε) * (-1 / ε)) (ρ z) :=
      ((hχ.differentiable (by simp)) _).hasDerivAt.comp (ρ z)
        ((hasDerivAt_neg (ρ z)).div_const ε)
    have hχd : dzbar j χe z = ((deriv χ (-ρ z / ε) * (-1 / ε) : ℝ) : ℂ) * dbarRho ρ z j :=
      dzbar_ofReal_comp (φ := fun t ↦ χ (-t / ε)) hr ((hρ.contDiff.differentiable (by simp)) z)
    rw [dzbar_mul hΦd ((hχt.1.differentiable (by simp)) z), hχd]
    simp only [hq]
    push_cast
    ring
  have hi1 (j : Fin n) : IntegrableOn
      (fun z ↦ u (J.erase j) z * (dzbar j Φ z * χe z)) (dom ρ) :=
    integrableOn_mul_isTest hD (hu _) (hψ' j)
  have hi2 (j : Fin n) : IntegrableOn
      (fun z ↦ u (J.erase j) z * dzbar j (fun y ↦ Φ y * χe y) z) (dom ρ) :=
    integrableOn_mul_isTest hD (hu _) (hψ.dzbar j)
  have hi3 (j : Fin n) : IntegrableOn (q j) (dom ρ) := by
    refine IntegrableOn.congr_fun ((hi1 j).sub (hi2 j)) (fun z hz ↦ ?_) hDm
    rw [Pi.sub_apply, hder j z hz, sub_sub_cancel]
  have hEq : E = fun z ↦ ∑ j ∈ J, sgn j J * q j z := by
    ext z
    simp only [hE, hq, tang, wedge, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hWq : (fun z ↦ wedge (fun j ↦ dzbar j Φ z) (u · z) J * χe z) = fun z ↦
      ∑ j ∈ J, sgn j J * (u (J.erase j) z * (dzbar j Φ z * χe z)) := by
    ext z
    simp only [wedge, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hEq ▸ integrable_finsetSum _ fun j _ ↦ (hi3 j).const_mul _, ?_⟩
  have h := h _ hψ J
  simp only [← mul_assoc] at h
  change ∫ z in dom ρ, v J z * Φ z * χe z =
    -(∫ z in dom ρ, wedge (fun j ↦ dzbar j Φ z) (u · z) J * χe z) + ∫ z in dom ρ, E z
  rw [h, hEq, hWq, integral_finsetSum _ fun j _ ↦ (hi1 j).const_mul _,
    integral_finsetSum _ fun j _ ↦ (hi3 j).const_mul _, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    setIntegral_congr_fun hDm (hder j), integral_sub (hi1 j) (hi3 j)]
  ring

/-- The error term of the cutoff tends to `0` if `(∂̄ρ ∧ u) Φ = O(-ρ)`. -/
private theorem weak_tendsto_cutoff_error (hρ : IsDefining ρ) {χ : ℝ → ℝ} {C : ℝ}
    (hd2 : ∀ s, 2 < s → deriv χ s = 0) (hC : ∀ s, |s * deriv χ s| ≤ C)
    {w : (Fin n → ℂ) → ℂ} {k' : (Fin n → ℂ) → ℝ} (hk : IntegrableOn k' (dom ρ))
    (h3 : ∀ z ∈ dom ρ, ‖w z‖ ≤ -ρ z * k' z)
    (hm : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable
      (fun z ↦ ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * w z) (volume.restrict (dom ρ))) :
    Tendsto (fun ε : ℝ ↦ ∫ z in dom ρ, ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * w z)
      (𝓝[>] 0) (𝓝 0) := by
  have hDm := measurableSet_dom hρ
  rw [← integral_zero (Fin n → ℂ) ℂ (μ := volume.restrict (dom ρ))]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ C * ‖k' z‖)
    (eventually_mem_nhdsWithin.mono fun ε hε ↦ hm ε hε)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) (hk.norm.const_mul C) ?_
  · filter_upwards [ae_restrict_mem hDm] with z hz
    have ht : 0 < -ρ z := neg_pos.2 hz
    have hb : ‖w z‖ ≤ -ρ z * ‖k' z‖ :=
      (h3 z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    have hs : |deriv χ (-ρ z / ε)| / ε * -ρ z = |-ρ z / ε * deriv χ (-ρ z / ε)| := by
      rw [abs_mul, abs_of_pos (div_pos ht hε)]
      ring
    rw [← mul_assoc, hs]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hDm] with z hz
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos (neg_pos.2 hz))] with ε hε
    have h2 : 2 < -ρ z / ε := by
      rw [lt_div_iff₀ hε.1]
      linarith [hε.2]
    rw [hd2 _ h2, zero_div, Complex.ofReal_zero, zero_mul]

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
  have key (ε : ℝ) (hε : 0 < ε) := weak_integral_mul_cutoff hρ h hu hΦ J hχ h0 hε
  have hl1 := weak_tendsto_cutoff hρ hχ.continuous h1' h01 h1
  have hl2 := weak_tendsto_cutoff hρ hχ.continuous h1' h01 h2
  have hl3 := weak_tendsto_cutoff_error hρ hd2 (fun s ↦ (hC s).2)
    (w := fun z ↦ tang ρ u z J * Φ z) hk h3
    fun ε hε ↦ (key ε hε).1.aestronglyMeasurable
  have h := hl2.neg.add hl3
  rw [add_zero] at h
  exact tendsto_nhds_unique hl1
    (h.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ (key ε hε).2.symm))

/-! ## Integrals over the circles `|w|² = -ρ(z)` -/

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

private theorem weak_contDiff_circleMean {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {G : P → ℂ → E}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun p ↦ ∫ τ, G p τ ∂circleMeasure) := by
  have hc : ContDiff ℝ ∞ fun q : P × ℝ ↦ G q.1 (Complex.exp (q.2 * Complex.I)) :=
    hG.comp (contDiff_fst.prodMk (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have h (p : P) : ∫ τ, G p τ ∂circleMeasure = (1 / (2 * Real.pi)) •
      ∫ θ in (-Real.pi)..Real.pi, G p (Complex.exp (θ * Complex.I)) := by
    rw [integral_circleMeasure, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (hG.continuous.comp (Continuous.prodMk_right p)).aestronglyMeasurable
  simp_rw [h]
  exact (ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞)) hc).const_smul _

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
  rw [snocL_apply, snoc_zero_eq_single]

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
    (integrable_circleMeasure (((h1.continuous_fderiv one_ne_zero).comp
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
  rw [ContinuousLinearMap.integral_apply (integrable_circleMeasure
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
    integrable_circleMeasure (((hφ.continuous_fderiv (by simp)).comp ((snocL n).continuous.comp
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

private theorem weak_integral_mul_eq_sub (hφ : Continuous φ) (z : Fin n → ℂ) (x : ℝ) :
    ∫ τ, (x : ℂ) * τ * φ (Fin.snoc z ((x : ℂ) * τ)) ∂circleMeasure =
      (x : ℂ) * ∫ τ, τ * (φ (Fin.snoc z ((x : ℂ) * τ)) - φ (Fin.snoc z 0)) ∂circleMeasure := by
  have hci : Continuous fun τ : ℂ ↦ (Fin.snoc z ((x : ℂ) * τ) : Fin (n + 1) → ℂ) := by fun_prop
  have h1 : ∫ τ : ℂ, τ ∂circleMeasure = 0 := by
    simpa using integral_zpow_circleMeasure 1
  have h2 : Integrable (fun τ : ℂ ↦ τ * φ (Fin.snoc z ((x : ℂ) * τ))) circleMeasure :=
    integrable_circleMeasure (continuous_id.mul (hφ.comp hci))
  have h3 : Integrable (fun τ : ℂ ↦ τ * φ (Fin.snoc z 0)) circleMeasure :=
    integrable_circleMeasure (continuous_id.mul continuous_const)
  simp only [mul_sub, mul_assoc]
  rw [integral_const_mul, integral_sub h2 h3, integral_mul_const, h1, zero_mul, sub_zero]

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
      rw [← snoc_zero_eq_single]
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [← hx] at h2
    rw [h3, Pi.norm_single, norm_mul, hτ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx0] at h2
    rwa [norm_mul, hτ, one_mul]
  have hsplit := weak_integral_mul_eq_sub hφ.continuous z x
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

/-- The derivative of `τ φ(z, x τ)` along the circle. -/
private theorem weak_fderiv_circle (hφ : ContDiff ℝ ∞ φ) (z : Fin n → ℂ) (x : ℝ) (τ : ℂ) :
    fderiv ℝ (fun τ : ℂ ↦ τ * φ (snocL n (z, (x : ℂ) * τ))) τ (Complex.I * τ) =
      Complex.I * (τ * φ (snocL n (z, (x : ℂ) * τ)) +
        x * τ ^ 2 * dz (Fin.last n) φ (snocL n (z, (x : ℂ) * τ)) -
          x * (τ * conj τ) * dzbar (Fin.last n) φ (snocL n (z, (x : ℂ) * τ))) := by
  have hm : HasFDerivAt (fun τ : ℂ ↦ snocL n (z, (x : ℂ) * τ))
      ((snocL n).comp ((0 : ℂ →L[ℝ] (Fin n → ℂ)).prod
        ((x : ℂ) • ContinuousLinearMap.id ℝ ℂ))) τ :=
    (snocL n).hasFDerivAt.comp τ ((hasFDerivAt_const z τ).prodMk
      (((x : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt))
  have h := (hasFDerivAt_id (𝕜 := ℝ) τ).mul
    (((hφ.differentiable (by simp)) _).hasFDerivAt.comp τ hm)
  have h' : HasFDerivAt (fun τ : ℂ ↦ τ * φ (snocL n (z, (x : ℂ) * τ))) _ τ := h
  rw [h'.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, weak_snocL_zero, Function.comp_apply, id_eq]
  rw [weak_fderiv_single]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Integration by parts on the circle `|w| = x`. -/
private theorem weak_integral_fderiv_mul_last (hφ : ContDiff ℝ ∞ φ) (z : Fin n → ℂ) (x : ℝ) :
    ∫ τ, fderiv ℝ (fun p : Fin (n + 1) → ℂ ↦ p (Fin.last n) * φ p)
        (snocL n (z, (x : ℂ) * τ)) (Pi.single (Fin.last n) τ) ∂circleMeasure =
      2 * x * ∫ τ, dzbar (Fin.last n) φ (snocL n (z, (x : ℂ) * τ)) ∂circleMeasure := by
  have hw : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ x (Fin.last n) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  set ψ : (Fin (n + 1) → ℂ) → ℂ := fun p ↦ p (Fin.last n) * φ p
  set y : ℂ → Fin (n + 1) → ℂ := fun τ ↦ snocL n (z, (x : ℂ) * τ) with hy
  have hyc : Continuous y := (snocL n).continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hylast (τ : ℂ) : y τ (Fin.last n) = x * τ := by simp [hy, snocL_apply]
  change ∫ τ, fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) ∂circleMeasure =
    2 * x * ∫ τ, dzbar (Fin.last n) φ (y τ) ∂circleMeasure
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
      x * τ ^ 2 * dz (Fin.last n) φ (y τ) - x * (τ * conj τ) * dzbar (Fin.last n) φ (y τ)) :=
    weak_fderiv_circle hφ z x τ
  have hcφ : Continuous fun τ ↦ φ (y τ) := hφ.continuous.comp hyc
  have hcdz : Continuous fun τ ↦ dz (Fin.last n) φ (y τ) :=
    (contDiff_dz (m := 0) (m' := ∞) hφ (by simp)).continuous.comp hyc
  have hcdzb : Continuous fun τ ↦ dzbar (Fin.last n) φ (y τ) :=
    (contDiff_dzbar (m := 0) (m' := ∞) hφ (by simp)).continuous.comp hyc
  have hi1 : Integrable (fun τ ↦ τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ))
      circleMeasure :=
    integrable_circleMeasure ((continuous_id.mul hcφ).add
      ((continuous_const.mul (continuous_pow 2)).mul hcdz))
  have hi2 : Integrable (fun τ ↦ (x : ℂ) * dzbar (Fin.last n) φ (y τ)) circleMeasure :=
    integrable_circleMeasure (continuous_const.mul hcdzb)
  have hparts : ∫ τ, (τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ)) ∂circleMeasure =
      ∫ τ, (x : ℂ) * dzbar (Fin.last n) φ (y τ) ∂circleMeasure := by
    have h := weak_integral_fderiv_rot hgc
    simp only [hg'] at h
    rw [integral_const_mul, mul_eq_zero, or_iff_right Complex.I_ne_zero] at h
    rw [← sub_eq_zero, ← integral_sub hi1 hi2, ← h]
    refine integral_congr_ae (ae_norm_circleMeasure.mono fun τ hτ ↦ ?_)
    have h1 : τ * conj τ = 1 := by simp [Complex.mul_conj', hτ]
    simp only [h1, mul_one]
  have h (τ : ℂ) (hτ : ‖τ‖ = 1) : fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) =
      (τ * φ (y τ) + x * τ ^ 2 * dz (Fin.last n) φ (y τ)) +
        x * dzbar (Fin.last n) φ (y τ) := by
    have h1 : τ * conj τ = 1 := by simp [Complex.mul_conj', hτ]
    rw [hdψ, hd]
    linear_combination ((x : ℂ) * dzbar (Fin.last n) φ (y τ)) * h1
  rw [integral_congr_ae (ae_norm_circleMeasure.mono h), integral_add hi1 hi2, hparts,
    integral_const_mul]
  ring

/-- `∂̄ ∫ w φ dθ/2 = ∫ w ∂̄_z φ dθ/2 - ∂̄ρ ∫ ∂φ/∂w̄ dθ/2`. -/
theorem dzbar_circPush_mul_last (hρ : IsDefining ρ) (hφ : ContDiff ℝ ∞ φ) (j : Fin n)
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    dzbar j (circPush ρ fun x ↦ x (Fin.last n) * φ x) z =
      circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z -
        dbarRho ρ z j * circPush ρ (dzbar (Fin.last n) φ) z := by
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
  have hint := weak_integral_fderiv_mul_last hφ z x
  have hR : circPush ρ (dzbar (Fin.last n) φ) z =
      Real.pi * ∫ τ, dzbar (Fin.last n) φ (y τ) ∂circleMeasure := by
    rw [weak_circPush_eq]
  rw [weak_dzbar_circPush hρ hψc j hz, h1, hR, ← hx]
  change _ - _ * (∫ τ, fderiv ℝ ψ (y τ) (Pi.single (Fin.last n) τ) ∂circleMeasure) / _ * _ = _
  have hs : (x : ℂ) ≠ 0 := ofReal_sqrt_neg_rho_ne_zero (show ρ z < 0 from hz)
  rw [hint]
  simp only [hy]
  field_simp

/-! ## Proposition 4.1 (ii) -/

/-- `∂̄ρ ∧ f` and `√(-ρ) f` are integrable for `f ∈ L²_1`. -/
private theorem weak_integrableOn_of_memL2 (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f)
    (J : Finset (Fin n)) : IntegrableOn (fun z ↦ tang ρ f z J) (dom ρ) ∧
      IntegrableOn (fun z ↦ (√(-ρ z) : ℂ) * f J z) (dom ρ) := by
  have := isFiniteMeasure_restrict_dom hρ
  obtain ⟨C, hC⟩ := exists_sq_norm_le_density hρ
  have hg : Integrable (fun z ↦ 1 + C * ‖density ρ 1 f f z‖) (volume.restrict (dom ρ)) :=
    (integrable_const 1).add (hf.integrable.norm.const_mul C)
  have h1 (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have htm : AEStronglyMeasurable (fun z ↦ tang ρ f z J) (volume.restrict (dom ρ)) := by
    simp only [tang, wedge]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (aestronglyMeasurable_const.mul
        (contDiff_dbarRho hρ j).continuous.aestronglyMeasurable).mul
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

/-- The parametrization `(z, τ) ↦ (z, √(-ρ(z)) τ)` of `∂D̃` is measurable. -/
private theorem weak_measurable_fibrePoint (hρ : IsDefining ρ) :
    Measurable fun q : (Fin n → ℂ) × ℂ ↦
      (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) : Fin (n + 1) → ℂ) := by
  have h : (fun q : (Fin n → ℂ) × ℂ ↦
      (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) : Fin (n + 1) → ℂ)) =
      fun q ↦ snocL n (q.1, (√(-ρ q.1) : ℂ) * q.2) := by
    ext q : 1
    rw [snocL_apply]
  rw [h]
  exact ((snocL n).continuous.comp (continuous_fst.prodMk ((Complex.continuous_ofReal.comp
    (hρ.contDiff.continuous.comp continuous_fst).neg.sqrt).mul continuous_snd))).measurable

private theorem weak_exists_bound_fibrePoint (hρ : IsDefining ρ)
    {ψ : (Fin (n + 1) → ℂ) → ℂ} (hψ : Continuous ψ) :
    ∃ C, ∀ᵐ q ∂fibProd ρ, ‖ψ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ.rhoUp).exists_bound_of_continuousOn
    hψ.continuousOn
  exact ⟨C, (ae_mem_fibProd hρ).mono fun q hq ↦
    hC _ (snoc_mem_frontier_dom hρ hq.1 hq.2).1⟩

/-- An integrable function of `z` times a continuous function on `∂D̃` is integrable. -/
private theorem weak_integrable_mul_fibre (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : IntegrableOn a (dom ρ)) {ψ : (Fin (n + 1) → ℂ) → ℂ} (hψ : Continuous ψ) :
    Integrable (fun q ↦ a q.1 * ψ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (fibProd ρ) := by
  obtain ⟨C, hC⟩ := weak_exists_bound_fibrePoint hρ hψ
  exact weak_integrable_fibProd ha (hψ.measurable.comp (weak_measurable_fibrePoint hρ)) hC

/-- For `e ∈ L²_1` the coefficient `e_J` is only known to be integrable after multiplication by
`√(-ρ) = |w|`. -/
private theorem weak_integrable_mul_last (hρ : IsDefining ρ) {e : Form n} (he : MemL2 ρ 1 e)
    (J : Finset (Fin n)) {χ : (Fin (n + 1) → ℂ) → ℂ} (hχ : Continuous χ) :
    Integrable (fun q ↦ e J q.1 *
      ((Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) : Fin (n + 1) → ℂ) (Fin.last n) *
        χ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))) (fibProd ρ) := by
  obtain ⟨C, hC⟩ := weak_exists_bound_fibrePoint hρ hχ
  have h := weak_integrable_fibProd (weak_integrableOn_of_memL2 hρ he J).2
    (b := fun q ↦ q.2 * χ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
    (measurable_snd.mul (hχ.measurable.comp (weak_measurable_fibrePoint hρ))) (C := C) (by
      filter_upwards [hC, ae_mem_fibProd hρ] with q h1 h2
      rwa [norm_mul, h2.2, one_mul])
  refine h.congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Fin.snoc_last]
  ring

/-- Fubini on `D × S¹` for a finite sum of products. -/
private theorem weak_integral_fibProd_sum (s : Finset (Fin n)) (c : Fin n → ℂ)
    {a : Fin n → (Fin n → ℂ) → ℂ} {φ : Fin n → (Fin (n + 1) → ℂ) → ℂ}
    (hi : ∀ j, Integrable (fun q ↦ a j q.1 * φ j (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
      (fibProd ρ)) :
    IntegrableOn (fun z ↦ ∑ j ∈ s, c j * (a j z * circPush ρ (φ j) z)) (dom ρ) ∧
      Real.pi • ∫ q, ∑ j ∈ s, c j *
          (a j q.1 * φ j (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) ∂fibProd ρ =
        ∫ z in dom ρ, ∑ j ∈ s, c j * (a j z * circPush ρ (φ j) z) := by
  have h (j : Fin n) := weak_integral_fibProd (hi j)
  have h' (j : Fin n) : IntegrableOn (fun z ↦ c j * (a j z * circPush ρ (φ j) z)) (dom ρ) :=
    (h j).1.const_mul _
  refine ⟨integrable_finsetSum _ fun j _ ↦ h' j, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _,
    integral_finsetSum _ fun j _ ↦ h' j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, ← (h j).2, mul_smul_comm]

private theorem weak_lowPart_tang_lift (hρ : IsDefining ρ) (e : Form n)
    (q : (Fin n → ℂ) × ℂ) :
    lowPart (tang (rhoUp ρ) (lift e) (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) =
      tang ρ e q.1 := by
  rw [lowPart_tang_rhoUp hρ, fibreForm_lift]
  rfl

/-- The weak equation on `∂D̃` for the components without `dw̄`. -/
private theorem weak_lift_low (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) {φ : (Fin (n + 1) → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (I : Finset (Fin n)) :
    Real.pi • ∫ q, tang (rhoUp ρ) (lift g) (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) (lowSet I) *
        φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ =
      Real.pi • ∫ q, wedge (fun j ↦ dzbar j φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
        (tang (rhoUp ρ) (lift f) (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))) (lowSet I) ∂fibProd ρ := by
  set y : (Fin n → ℂ) × ℂ → (Fin (n + 1) → ℂ) :=
    fun q ↦ Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)
  have hdz (j : Fin (n + 1)) : ContDiff ℝ ∞ (dzbar j φ) := contDiff_dzbar hφ (by simp)
  have hf' := weak_integrableOn_of_memL2 hρ hf
  have hg' := weak_integrableOn_of_memL2 hρ hg
  have hfl := hf.locallyIntegrableOn hρ
  have hgl := hg.locallyIntegrableOn hρ
  have hlowT (e : Form n) (q : (Fin n → ℂ) × ℂ) :
      lowPart (tang (rhoUp ρ) (lift e) (y q)) = tang ρ e q.1 := weak_lowPart_tang_lift hρ e q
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
  have h1 := weak_integral_fibProd (ρ := ρ) (a := fun z ↦ tang ρ g z I) (φ := φ)
    (weak_integrable_mul_fibre hρ (hg' I).1 hφ.continuous)
  have h2 := weak_integral_fibProd_sum (ρ := ρ) I (fun j ↦ sgn j I)
    (a := fun j z ↦ tang ρ f z (I.erase j)) (φ := fun j ↦ dzbar (Fin.castSucc j) φ)
    fun j ↦ weak_integrable_mul_fibre hρ (hf' (I.erase j)).1 (hdz (Fin.castSucc j)).continuous
  rw [hL, hR, h1.2, h2.2]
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
  have key := IsWeakDbar.integral_mul_eq (u := fun J z ↦ tang ρ f z J)
    (v := fun J z ↦ -tang ρ g z J) hρ (isWeakDbar_wedge_dbarRho hρ h hfl hgl)
    (fun J ↦ (hf' J).1.locallyIntegrableOn) hΦ I
    (h1.1.neg.congr (Eventually.of_forall fun z ↦ (neg_mul _ _).symm))
    (IntegrableOn.congr_fun h2.1 (fun z hz ↦ (hwedge z hz).symm) (measurableSet_dom hρ))
    (k := 0) integrableOn_zero (fun z _ ↦ by
      have h0 : tang ρ (fun J z ↦ tang ρ f z J) z = 0 := wedge_self _ _
      simp [h0])
  simp only [neg_mul, integral_neg, neg_inj] at key
  exact key.trans (setIntegral_congr_fun (measurableSet_dom hρ) hwedge)

private theorem weak_topPart_wedge_lift (hρ : IsDefining ρ) (f : Form n) {z : Fin n → ℂ}
    (hz : ρ z < 0) {τ : ℂ} (hτ : ‖τ‖ = 1) (I : Finset (Fin n)) (d : Fin (n + 1) → ℂ) :
    wedge d (tang (rhoUp ρ) (lift f) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))
        (insert (Fin.last n) (lowSet I)) =
      (-1) ^ #I * (tang ρ f z I * d (Fin.last n) - ∑ j ∈ I, sgn j I *
        (f (I.erase j) z * ((√(-ρ z) : ℂ) * τ * d (Fin.castSucc j)))) := by
  have htop (J : Finset (Fin n)) :
      topPart (tang (rhoUp ρ) (lift f) (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) J =
        (-1) ^ #J * ((√(-ρ z) : ℂ) * τ) * f J z := by
    rw [topPart_tang_rhoUp hρ _ hz hτ, fibreForm_lift]
  change topPart (wedge d (tang (rhoUp ρ) (lift f) (Fin.snoc z ((√(-ρ z) : ℂ) * τ)))) I = _
  rw [topPart_wedge, weak_lowPart_tang_lift hρ f (z, τ), mul_sub, sub_eq_add_neg]
  congr 1
  · ring
  · rw [wedge, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hs : (-1 : ℂ) ^ #I = (-1) ^ #(I.erase j) * (-1) := by
      rw [← pow_succ, Finset.card_erase_add_one hj]
    rw [htop, hs]
    simp only [Fin.init]
    ring

private theorem weak_wedge_circPush_mul_last (hρ : IsDefining ρ)
    {φ : (Fin (n + 1) → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ) (f : Form n) (I : Finset (Fin n))
    {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    wedge (fun j ↦ dzbar j (circPush ρ fun x ↦ x (Fin.last n) * φ x) z) (f · z) I =
      (∑ j ∈ I, sgn j I * (f (I.erase j) z *
        circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) -
        tang ρ f z I * circPush ρ (dzbar (Fin.last n) φ) z := by
  rw [tang, wedge, wedge, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dzbar_circPush_mul_last hρ hφ j hz]
  ring

/-- The weak equation on `∂D̃` for the components with `dw̄`. -/
private theorem weak_lift_top (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) {φ : (Fin (n + 1) → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (I : Finset (Fin n)) :
    Real.pi • ∫ q, tang (rhoUp ρ) (lift g) (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2))
          (insert (Fin.last n) (lowSet I)) *
        φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) ∂fibProd ρ =
      Real.pi • ∫ q, wedge (fun j ↦ dzbar j φ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
        (tang (rhoUp ρ) (lift f) (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
        (insert (Fin.last n) (lowSet I)) ∂fibProd ρ := by
  set y : (Fin n → ℂ) × ℂ → (Fin (n + 1) → ℂ) :=
    fun q ↦ Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) with hy
  have hdz (j : Fin (n + 1)) : ContDiff ℝ ∞ (dzbar j φ) := contDiff_dzbar hφ (by simp)
  have hf' := weak_integrableOn_of_memL2 hρ hf
  have hfl := hf.locallyIntegrableOn hρ
  have hw : ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ x (Fin.last n) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff
  have hylast (q : (Fin n → ℂ) × ℂ) : y q (Fin.last n) = (√(-ρ q.1) : ℂ) * q.2 := by simp [hy]
  have htopT (e : Form n) : ∀ᵐ q ∂fibProd ρ, ∀ I, topPart (tang (rhoUp ρ) (lift e) (y q)) I =
      (-1) ^ #I * y q (Fin.last n) * e I q.1 := by
    filter_upwards [ae_mem_fibProd hρ] with q hq I
    rw [hylast, hy, topPart_tang_rhoUp hρ _ hq.1 hq.2, fibreForm_lift]
  set ψ : (Fin (n + 1) → ℂ) → ℂ := fun x ↦ x (Fin.last n) * φ x with hψ
  have hψc : ContDiff ℝ ∞ ψ := hw.mul hφ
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
    refine integral_congr_ae ((ae_mem_fibProd hρ).mono fun q hq ↦
      (weak_topPart_wedge_lift hρ f hq.1 hq.2 I fun j ↦ dzbar j φ (y q)).trans ?_)
    simp only [hylast]
  have h1 := weak_integral_fibProd (φ := ψ) (a := g I) (ρ := ρ)
    ((weak_integrable_mul_last hρ hg I hφ.continuous).congr (Eventually.of_forall fun q ↦ rfl))
  have hi0 := weak_integrable_mul_fibre hρ (hf' I).1 (hdz (Fin.last n)).continuous
  have hi (j : Fin n) : Integrable (fun q ↦ f (I.erase j) q.1 *
      (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q))) (fibProd ρ) :=
    weak_integrable_mul_last hρ hf _ (hdz (Fin.castSucc j)).continuous
  have h0 := weak_integral_fibProd (ρ := ρ) (a := fun z ↦ tang ρ f z I)
    (φ := dzbar (Fin.last n) φ) hi0
  have h2 := weak_integral_fibProd_sum (ρ := ρ) I (fun j ↦ sgn j I)
    (a := fun j ↦ f (I.erase j))
    (φ := fun j x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) hi
  have hR' : Real.pi • ∫ q, (tang ρ f q.1 I * dzbar (Fin.last n) φ (y q) - ∑ j ∈ I, sgn j I *
        (f (I.erase j) q.1 * (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q)))) ∂fibProd ρ =
      ∫ z in dom ρ, (tang ρ f z I * circPush ρ (dzbar (Fin.last n) φ) z - ∑ j ∈ I, sgn j I *
        (f (I.erase j) z *
          circPush ρ (fun x ↦ x (Fin.last n) * dzbar (Fin.castSucc j) φ x) z)) := by
    have hs : Integrable (fun q ↦ ∑ j ∈ I, sgn j I * (f (I.erase j) q.1 *
        (y q (Fin.last n) * dzbar (Fin.castSucc j) φ (y q)))) (fibProd ρ) :=
      integrable_finsetSum _ fun j _ ↦ (hi j).const_mul _
    rw [integral_sub hi0 hs, integral_sub h0.1 h2.1, smul_sub, h0.2, ← h2.2]
  rw [hL, hR, ← mul_smul_comm, ← mul_smul_comm, h1.2, hR']
  congr 1
  have hwedge (z : Fin n → ℂ) (hz : z ∈ dom ρ) := weak_wedge_circPush_mul_last hρ hφ f I hz
  rw [← hψ] at hwedge
  obtain ⟨C, hC⟩ := exists_norm_circPush_mul_last_le hρ hφ
  have key := IsWeakDbar.integral_mul_eq hρ h hfl (contDiffOn_circPush hρ hψc) I h1.1
    (IntegrableOn.congr_fun (h2.1.sub h0.1) (fun z hz ↦ (hwedge z hz).symm)
      (measurableSet_dom hρ))
    (k := fun z ↦ C * ‖tang ρ f z I‖) ((hf' I).1.norm.const_mul C) (fun z hz ↦ by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)).trans_eq ?_
      ring)
  rw [key, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ ?_
  simp only [hwedge z hz, neg_sub]

/-- `∂̄f = g` in `D` implies `∂̄_b f̃|_b = g̃|_b`. -/
theorem isWeakDbarB_lift (hρ : IsDefining ρ) (hf : MemL2 ρ 1 f) (hg : MemL2 ρ 1 g)
    (h : IsWeakDbar (dom ρ) f g) : IsWeakDbarB (rhoUp ρ) (lift f) (lift g) := by
  intro φ hφ K
  rw [integral_bdryMeasure_rhoUp hρ, integral_bdryMeasure_rhoUp hρ]
  obtain ⟨I, rfl | rfl⟩ := finset_up_cases K
  · exact weak_lift_low hρ hf hg h hφ I
  · exact weak_lift_top hρ hf hg h hφ I

/-- Dividing a test function on `D` by `-ρ` gives a test function. -/
private theorem weak_isTest_div_rho (hρ : IsDefining ρ) {ξ : (Fin n → ℂ) → ℂ}
    (hξ : IsTest (dom ρ) ξ) :
    IsTest (dom ρ) (fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ) * ξ z) ∧
      ∀ z, ξ z = (((-ρ z) : ℝ) : ℂ) * ((((-ρ z)⁻¹ : ℝ) : ℂ) * ξ z) := by
  have hinv : ContDiffOn ℝ ∞ (fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ)) (dom ρ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hρ.contDiff.contDiffOn.neg.inv fun z hz ↦ (neg_pos.2 hz).ne')
  refine ⟨hξ.mul_contDiffOn (isOpen_dom hρ) hinv, fun z ↦ ?_⟩
  by_cases hz : z ∈ dom ρ
  · have ht : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_pos.2 hz).ne'
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ ht]
  · simp [hξ.eq_zero hz]

/-- The integral of a fibre form against a test function on `D` is that of its mean. -/
private theorem weak_integral_fibreForm_mul (hρ : IsDefining ρ) (H : Form (n + 1))
    (hH : MemL2B (rhoUp ρ) H) (K : Finset (Fin n)) {ξ : (Fin n → ℂ) → ℂ}
    (hξ : IsTest (dom ρ) ξ) :
    Integrable (fun q ↦ fibreForm ρ H q.1 q.2 K * ξ q.1) (fibProd ρ) ∧
      IntegrableOn (fun z ↦ opMB ρ H K z * ξ z) (dom ρ) ∧
      ∫ q, fibreForm ρ H q.1 q.2 K * ξ q.1 ∂fibProd ρ = ∫ z in dom ρ, opMB ρ H K z * ξ z := by
  have hH' := (memL2B_rhoUp_iff hρ).1 hH
  have hfin' := isFiniteMeasure_fibProd hρ
  obtain ⟨C, hC⟩ := exists_sq_norm_le_density hρ
  obtain ⟨B, hB⟩ := (weak_isTest_div_rho hρ hξ).1.2.1.exists_bound_of_continuous (
    weak_isTest_div_rho hρ hξ).1.1.continuous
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
      rw [(weak_isTest_div_rho hρ hξ).2 q.1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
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

/-- The test function `c w̄ χ(z)` on `ℂⁿ⁺¹`. -/
private def weak_testLift (c : ℂ) (χ : (Fin n → ℂ) → ℂ) (x : Fin (n + 1) → ℂ) : ℂ :=
  c * (conj (x (Fin.last n)) * χ (Fin.init x))

private theorem weak_contDiff_conj_last :
    ContDiff ℝ ∞ fun x : Fin (n + 1) → ℂ ↦ conj (x (Fin.last n)) :=
  Complex.conjCLE.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) (Fin.last n)).contDiff

private theorem weak_contDiff_testLift (c : ℂ) {χ : (Fin n → ℂ) → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (weak_testLift c χ) :=
  contDiff_const.mul (weak_contDiff_conj_last.mul (hχ.comp (initL n).contDiff))

private theorem weak_dzbar_testLift (c : ℂ) {χ : (Fin n → ℂ) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (x : Fin (n + 1) → ℂ) :
    (∀ j : Fin n, dzbar (Fin.castSucc j) (weak_testLift c χ) x =
      c * (conj (x (Fin.last n)) * dzbar j χ (Fin.init x))) ∧
      dzbar (Fin.last n) (weak_testLift c χ) x = c * χ (Fin.init x) := by
  have h1 := (weak_contDiff_conj_last (n := n)).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun x : Fin (n + 1) → ℂ ↦ χ (Fin.init x)) x :=
    (hχ.comp (initL n).contDiff).differentiable (by simp) x
  have h (i : Fin (n + 1)) : dzbar i (weak_testLift c χ) x =
      c * dzbar i (fun x ↦ conj (x (Fin.last n)) * χ (Fin.init x)) x :=
    dzbar_const_mul c (h1.fun_mul h2)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [h, dzbar_mul h1 h2, dzbar_conj_coord, ite_eq_right (Fin.castSucc_ne_last j), zero_mul,
      zero_add, dzbar_comp_init]
  · rw [h, dzbar_mul h1 h2, dzbar_conj_coord, ite_eq_left rfl, one_mul, dzbar_last_comp_init,
      mul_zero, add_zero]

private theorem weak_dzbar_neg_rho_mul (hρ : IsDefining ρ) {χ : (Fin n → ℂ) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (j : Fin n) (z : Fin n → ℂ) :
    dzbar j (fun w ↦ (((-ρ w) : ℝ) : ℂ) * χ w) z =
      (((-ρ z) : ℝ) : ℂ) * dzbar j χ z - χ z * dbarRho ρ z j := by
  have h1 : DifferentiableAt ℝ (fun w ↦ (((-ρ w) : ℝ) : ℂ)) z :=
    (Complex.ofRealCLM.differentiable.comp (hρ.contDiff.differentiable (by simp)).neg) z
  have h2 : dzbar j (fun w ↦ (((-ρ w) : ℝ) : ℂ)) z = -dbarRho ρ z j := by
    simp only [Complex.ofReal_neg]
    rw [dzbar_neg, dbarRho]
  rw [dzbar_mul h1 (hχ.differentiable (by simp) z), h2]
  ring

/-- The two sides of the weak equation on `∂D̃`, at a point, for the test function
`(-1)^#J w̄ χ / π`, in terms of `ψ = -ρ χ` on `D`. -/
private theorem weak_opMB_pointwise (hρ : IsDefining ρ) (F G : Form (n + 1))
    (J : Finset (Fin n)) {χ ψ : (Fin n → ℂ) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hψ : ∀ z, ψ z = (((-ρ z) : ℝ) : ℂ) * χ z) {q : (Fin n → ℂ) × ℂ} (hz : ρ q.1 < 0)
    (hτ : ‖q.2‖ = 1) :
    tang (rhoUp ρ) G (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) (insert (Fin.last n) (lowSet J)) *
          weak_testLift ((-1) ^ #J / Real.pi) χ (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)) =
        (Real.pi : ℂ)⁻¹ * (fibreForm ρ G q.1 q.2 J * ψ q.1) ∧
      wedge (fun j ↦ dzbar j (weak_testLift ((-1) ^ #J / Real.pi) χ)
            (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
          (tang (rhoUp ρ) F (Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2)))
          (insert (Fin.last n) (lowSet J)) =
        -(Real.pi : ℂ)⁻¹ * ∑ j ∈ J, sgn j J *
          (fibreForm ρ F q.1 q.2 (J.erase j) * dzbar j ψ q.1) := by
  have hsq : ((-1 : ℂ) ^ #J) * (-1) ^ #J = 1 := by rw [← mul_pow]; simp
  set c : ℂ := (-1) ^ #J / Real.pi with hc
  set x : Fin (n + 1) → ℂ := Fin.snoc q.1 ((√(-ρ q.1) : ℂ) * q.2) with hx
  set w : ℂ := (√(-ρ q.1) : ℂ) * q.2 with hwq
  have hinit : (Fin.init x : Fin n → ℂ) = q.1 := Fin.init_snoc _ _
  have hlast : x (Fin.last n) = w := Fin.snoc_last _ _
  have hww : w * conj w = (((-ρ q.1) : ℝ) : ℂ) := by
    have h1 : q.2 * conj q.2 = 1 := by simp [Complex.mul_conj', hτ]
    have h2 : (√(-ρ q.1) : ℂ) * √(-ρ q.1) = (((-ρ q.1) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (neg_nonneg.2 hz.le)
    rw [hwq, map_mul, Complex.conj_ofReal]
    linear_combination (q.2 * conj q.2) * h2 + (((-ρ q.1) : ℝ) : ℂ) * h1
  have htop (H : Form (n + 1)) (I : Finset (Fin n)) : topPart (tang (rhoUp ρ) H x) I =
      (-1) ^ #I * w * fibreForm ρ H q.1 q.2 I := topPart_tang_rhoUp hρ H hz hτ I
  have hdψ (j : Fin n) : dzbar j ψ q.1 =
      (((-ρ q.1) : ℝ) : ℂ) * dzbar j χ q.1 - χ q.1 * dbarRho ρ q.1 j := by
    rw [show ψ = fun w ↦ (((-ρ w) : ℝ) : ℂ) * χ w from funext hψ]
    exact weak_dzbar_neg_rho_mul hρ hχ j q.1
  constructor
  · change topPart (tang (rhoUp ρ) G x) J * weak_testLift c χ x = _
    rw [htop, hψ q.1, ← hww]
    simp only [weak_testLift, hlast, hinit, hc]
    linear_combination (w * conj w * fibreForm ρ G q.1 q.2 J * χ q.1 * (Real.pi : ℂ)⁻¹) * hsq
  · change topPart (wedge (fun j ↦ dzbar j (weak_testLift c χ) x) (tang (rhoUp ρ) F x)) J = _
    have hlow : lowPart (tang (rhoUp ρ) F x) = wedge (dbarRho ρ q.1) (fibreForm ρ F q.1 q.2) :=
      lowPart_tang_rhoUp hρ F q.1 q.2
    rw [topPart_wedge, hlow, (weak_dzbar_testLift c hχ x).2, hinit, wedge, wedge]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hs : (-1 : ℂ) ^ #J = (-1) ^ #(J.erase j) * (-1) := by
      rw [← pow_succ, Finset.card_erase_add_one hj]
    have he : (-1 : ℂ) ^ #(J.erase j) = -(-1) ^ #J := by rw [hs]; ring
    simp only [Fin.init, (weak_dzbar_testLift c hχ x).1, htop, hlast]
    simp only [hinit, he]
    rw [hdψ, ← hww, hc]
    linear_combination ((Real.pi : ℂ)⁻¹ * sgn j J * (χ q.1 * dbarRho ρ q.1 j -
      w * conj w * dzbar j χ q.1) * fibreForm ρ F q.1 q.2 (J.erase j)) * hsq

/-- `∂̄_b F = G` implies `∂̄MF = MG`. -/
theorem isWeakDbar_opMB (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F) (hG : MemL2B (rhoUp ρ) G)
    (h : IsWeakDbarB (rhoUp ρ) F G) : IsWeakDbar (dom ρ) (opMB ρ F) (opMB ρ G) := by
  intro ψ hψ J
  obtain ⟨hχt, hψχ⟩ := weak_isTest_div_rho hρ hψ
  set χ : (Fin n → ℂ) → ℂ := fun z ↦ (((-ρ z)⁻¹ : ℝ) : ℂ) * ψ z
  -- the equation on `∂D̃`, tested with `(-1)^#J w̄ χ / π`
  have key := h _ (weak_contDiff_testLift ((-1) ^ #J / Real.pi) hχt.1)
    (insert (Fin.last n) (lowSet J))
  rw [integral_bdryMeasure_rhoUp hρ, integral_bdryMeasure_rhoUp hρ] at key
  replace key := smul_right_injective ℂ Real.pi_ne_zero key
  have hpt := (ae_mem_fibProd hρ).mono fun q hq ↦
    weak_opMB_pointwise hρ F G J hχt.1 hψχ hq.1 hq.2
  have hGi := weak_integral_fibreForm_mul hρ G hG J hψ
  have hFi (j : Fin n) := weak_integral_fibreForm_mul hρ F hF (J.erase j) (hψ.dzbar j)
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
