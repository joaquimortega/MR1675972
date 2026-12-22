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
  sorry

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
