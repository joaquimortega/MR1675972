/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
public import CanonicalHomotopy.Boundary
public import CanonicalHomotopy.InteriorKernel
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# The boundary operator `H^b_α` is smooth up to the sphere

The kernel of `H^b_α` is a scalar function of `ζ̄·z` and `ζ·z̄` times `dζ_J`. A complex reflection
moves the point of the sphere to a fixed one, so that the dependence on it passes to the smooth
factor of the integrand; see `blueprint/M16_Omitted.md`, part E2.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {f : Form n} {ξ v z₀ x : Fin n → ℂ}

/-! ### The scalar kernel -/

/-- The scalar factor of the kernel `h^b_α` in degree `q`. -/
noncomputable def hbScalar (n : ℕ) (α : ℝ) (q : ℕ) (ζ z : Fin n → ℂ) : ℂ :=
  let m : ℝ := α + n - q - 1
  if q = 0 then -(Real.Gamma m / Real.Gamma (n + α) : ℝ) * Complex.log (1 - bdot z ζ) /
      (1 - bdot ζ z) ^ (m : ℂ)
  else ((q - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot z ζ) ^ q)

theorem kernelHBdry_eq (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) :
    kernelHBdry α J ζ z = hbScalar n α #J ζ z • basisForm J := rfl

theorem norm_log_le_rpow {B : ℂ} (h0 : B ≠ 0) (h2 : ‖B‖ ≤ 2) :
    ‖Complex.log B‖ ≤ 12 * ‖B‖ ^ (-(1 / 2) : ℝ) := by
  set t := ‖B‖
  have ht : 0 < t := norm_pos_iff.2 h0
  set s := t ^ (-(1 / 2) : ℝ)
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht _
  have hs2 : 1 / 2 ≤ s := by
    have h1 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have h3 := Real.rpow_le_rpow_of_nonpos ht h2 (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    rw [Real.rpow_neg_one] at h1
    linarith
  have hlog : |Real.log t| ≤ 2 * s + 1 := by
    have h1 : Real.log s = -(1 / 2) * Real.log t := Real.log_rpow ht _
    have h3 := Real.log_le_self hs0.le
    have h4 : Real.log t ≤ 1 := (Real.log_le_log ht h2).trans
      ((Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h5 := Complex.norm_le_abs_re_add_abs_im (Complex.log B)
  rw [Complex.log_re, Complex.log_im] at h5
  linarith [Complex.abs_arg_le_pi B, Real.pi_le_four]

theorem exists_norm_hbScalar_le (α : ℝ) (q : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ζ z : Fin n → ℂ, nsq ζ < 1 → nsq z ≤ 1 →
      ‖hbScalar n α q ζ z‖ ≤ C * ‖1 - bdot ζ z‖ ^ (-(n + α - 1 / 2)) := by
  set m : ℝ := α + n - q - 1 with hm
  set c₀ : ℝ := Real.Gamma m / Real.Gamma (n + α)
  set c₁ : ℝ := (q - 1).factorial * Real.Gamma m / Real.Gamma (n + α)
  refine ⟨12 * |c₀| + 2 * |c₁|, by positivity, fun ζ z hζ hz ↦ ?_⟩
  have hre := re_pos' hζ hz
  have h0 : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hre
  have hB : 1 - bdot z ζ = conj (1 - bdot ζ z) := by simp [conj_bdot]
  set t := ‖1 - bdot ζ z‖
  have ht0 : 0 < t := norm_pos_iff.2 h0
  have ht2 : t ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_bdot_le_one hζ.le hz]
  have hA : ‖(1 - bdot ζ z) ^ (m : ℂ)‖ = t ^ m := Complex.norm_cpow_real _ _
  have hB' : ‖1 - bdot z ζ‖ = t := by rw [hB, Complex.norm_conj]
  have hpow : 0 ≤ t ^ (-(n + α - 1 / 2)) := Real.rpow_nonneg ht0.le _
  by_cases hq : q = 0
  · have hlog : ‖Complex.log (1 - bdot z ζ)‖ ≤ 12 * t ^ (-(1 / 2) : ℝ) := by
      have := norm_log_le_rpow (B := 1 - bdot z ζ) (norm_pos_iff.1 (hB'.symm ▸ ht0))
        (hB'.symm ▸ ht2)
      rwa [hB'] at this
    have e : t ^ (-(n + α - 1 / 2)) = t ^ (-(1 / 2) : ℝ) / t ^ m := by
      rw [← Real.rpow_sub ht0, hm, hq]
      congr 1
      push_cast
      ring
    simp only [hbScalar, hq, ↓reduceIte, Nat.cast_zero]
    rw [show α + (n : ℝ) - 0 - 1 = m by rw [hm, hq, Nat.cast_zero], norm_div, norm_mul,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, hA]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (abs_nonneg _))
      (Real.rpow_nonneg ht0.le _)).trans ?_
    rw [show |c₀| * (12 * t ^ (-(1 / 2) : ℝ)) / t ^ m = 12 * |c₀| * t ^ (-(n + α - 1 / 2)) by
      rw [e]; ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpow
  · have e : (t ^ m * t ^ q)⁻¹ = t ^ (-(n + α - 1 / 2)) * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t q, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
        ← Real.rpow_neg ht0.le, hm]
      congr 1
      ring
    have h12 : t ^ (1 / 2 : ℝ) ≤ 2 := by
      refine (Real.rpow_le_rpow ht0.le ht2 (by norm_num)).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one 2)
    simp only [hbScalar, hq, ↓reduceIte]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hA, hB',
      div_eq_mul_inv, e]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hpow) (abs_nonneg _)).trans ?_
    rw [show |c₁| * (t ^ (-(n + α - 1 / 2)) * 2) = 2 * |c₁| * t ^ (-(n + α - 1 / 2)) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hpow

theorem measurable_hbScalar (α : ℝ) (q : ℕ) (z : Fin n → ℂ) :
    Measurable fun ζ ↦ hbScalar n α q ζ z := by
  have h1 : Measurable fun ζ : Fin n → ℂ ↦ 1 - bdot ζ z :=
    (continuous_const.sub (continuous_bdot_left z)).measurable
  have h2 : Measurable fun ζ : Fin n → ℂ ↦ 1 - bdot z ζ :=
    (continuous_const.sub (continuous_bdot z)).measurable
  unfold hbScalar
  split_ifs <;> fun_prop

/-- The kernel is integrable for `|ξ| = 1`. -/
theorem integrableOn_ballW_hbScalar (hα : 0 < α) (hξ : nsq ξ = 1) (q : ℕ) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * hbScalar n α q ζ ξ) (dom (rhoBall n)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_hbScalar_le (n := n) α q
  have h2 : Measurable (ballW n α) := by
    have := (continuous_nsq (n := n)).measurable
    unfold ballW
    fun_prop
  refine ((integrableOn_boundary hα hξ).const_mul C).mono'
    ((Complex.measurable_ofReal.comp h2).mul (measurable_hbScalar α q ξ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  have h0 := ballW_nonneg hα hζ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left (hC ζ ξ (mem_dom_iff.1 hζ) hξ.le) h0).trans_eq (by ring)

theorem closure_domBall : closure (dom (rhoBall n)) = {z | nsq z ≤ 1} :=
  Set.ext fun _ ↦ mem_closure_dom_iff

theorem integrableOn_ballW_hbScalar_mul (hα : 0 < α) (hξ : nsq ξ = 1) (q : ℕ)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : ContinuousOn ψ {ζ | nsq ζ ≤ 1}) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * hbScalar n α q ζ ξ * ψ ζ) (dom (rhoBall n)) := by
  obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn hψ
  refine (integrableOn_ballW_hbScalar hα hξ q).mul_bdd (c := M)
    ((hψ.mono dom_subset).aestronglyMeasurable measurableSet_domBall) ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  exact hM ζ (dom_subset hζ)

/-! ### The inner product with a scalar kernel -/

theorem ip_conj_mul (f : Form n) (g : (Fin n → ℂ) → ℂ) (T : Finset (Fin n) → ℂ) :
    ip (rhoBall n) α f (fun K ζ ↦ conj (g ζ) * T K) =
      ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * g ζ * ballInner ζ (f · ζ) T := by
  rw [ip_eq_integral]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have : (fun K ↦ conj (g ζ) * T K) = conj (g ζ) • T := rfl
  simp only [this, ballInner_smul, Complex.conj_conj, mul_assoc]

theorem contDiffOn_ballInner {s : Set (Fin n → ℂ)} (hf : ∀ J, ContDiffOn ℝ ∞ (f J) s)
    (T : Finset (Fin n) → ℂ) : ContDiffOn ℝ ∞ (fun ζ ↦ ballInner ζ (f · ζ) T) s := by
  have hc (j : Fin n) : ContDiffOn ℝ ∞ (fun ζ : Fin n → ℂ ↦ ζ j) s :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j).contDiffOn
  have hconj {g : (Fin n → ℂ) → ℂ} (hg : ContDiffOn ℝ ∞ g s) :
      ContDiffOn ℝ ∞ (fun ζ ↦ conj (g ζ)) s :=
    Complex.conjCLE.contDiff.comp_contDiffOn hg
  have hw (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (hg : ∀ J, ContDiffOn ℝ ∞ (g J) s)
      (J : Finset (Fin n)) : ContDiffOn ℝ ∞ (fun ζ ↦ wedge ζ (g · ζ) J) s := by
    unfold wedge
    exact ContDiffOn.sum fun j _ ↦ (contDiffOn_const.mul (hc j)).mul (hg _)
  have h1 : ContDiffOn ℝ ∞ (fun ζ : Fin n → ℂ ↦ ((1 - nsq ζ : ℝ) : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiff_nsq.contDiffOn)
  unfold ballInner
  exact (h1.mul (ContDiffOn.sum fun J _ ↦ (hf J).mul contDiffOn_const)).add
    (ContDiffOn.sum fun J _ ↦ (hw f hf J).mul
      (hconj (hw (fun J _ ↦ T J) (fun _ ↦ contDiffOn_const) J)))

/-! ### The complex reflection -/

/-- `x - ⟨x,v⟩/⟨z₀,v⟩ v`. -/
noncomputable def reflL (v z₀ : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.id - (bdot v z₀)⁻¹ • (bdotL v).toLinearMap.smulRight v

theorem reflL_apply (v z₀ x : Fin n → ℂ) : reflL v z₀ x = x - (bdot v x / bdot v z₀) • v := by
  simp [reflL, bdotL_apply, smul_smul, div_eq_inv_mul]

theorem bdot_sub_smul (x y v : Fin n → ℂ) (a b : ℂ) : bdot (x - a • v) (y - b • v) =
      bdot x y - b * bdot x v - conj a * bdot v y + conj a * b * bdot v v := by
  simp only [bdot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The reflection is unitary if `2 Re ⟨z₀,v⟩ = |v|²`. -/
theorem bdot_reflL (hv : bdot v v = bdot v z₀ + conj (bdot v z₀)) (h0 : bdot v z₀ ≠ 0)
    (x y : Fin n → ℂ) : bdot (reflL v z₀ x) (reflL v z₀ y) = bdot x y := by
  have h1 : conj (bdot v z₀) ≠ 0 := by simpa using h0
  rw [reflL_apply, reflL_apply, bdot_sub_smul, ← conj_bdot v x, hv, map_div₀]
  field_simp
  ring

theorem nsq_eq_of_bdot_eq {y : Fin n → ℂ} (h : bdot x x = bdot y y) : nsq x = nsq y := by
  rw [bdot_self, bdot_self] at h
  exact_mod_cast h

theorem measurePreserving_of_nsq {U : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : ∀ x, nsq (U x) = nsq x) (hU : Function.Injective U) :
    MeasurePreserving U volume volume := by
  have hmem (x : Fin n → ℂ) : U x ∈ dom (rhoBall n) ↔ x ∈ dom (rhoBall n) := by
    rw [mem_dom_iff, mem_dom_iff, h]
  set R := U.restrictScalars ℝ
  have himg : R '' dom (rhoBall n) = dom (rhoBall n) := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ (hmem x).2 hx) fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := LinearMap.injective_iff_surjective.1 hU y
    exact ⟨x, (hmem x).1 hy, rfl⟩
  have h0 : volume (dom (rhoBall n)) ≠ 0 :=
    (isOpen_domBall.measure_pos volume (isDefining_rhoBall n).nonempty).ne'
  have h1 : volume (dom (rhoBall n)) ≠ ⊤ := (isDefining_rhoBall n).isBounded.measure_lt_top.ne
  have h2 := Measure.addHaar_image_linearMap volume R (dom (rhoBall n))
  rw [himg] at h2
  have h3 : ENNReal.ofReal |LinearMap.det R| = 1 :=
    (ENNReal.mul_left_inj h0 h1).1 (by rw [one_mul, ← h2])
  rw [ENNReal.ofReal_eq_one] at h3
  have h4 : LinearMap.det R ≠ 0 := fun h' ↦ by simp [h'] at h3
  refine ⟨(LinearMap.continuous_of_finiteDimensional R).measurable, ?_⟩
  change Measure.map R volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume h4, abs_inv, h3]
  simp

theorem setIntegral_comp_of_nsq {U : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : ∀ x, nsq (U x) = nsq x) (hU : Function.Injective U) (F : (Fin n → ℂ) → ℂ) :
    ∫ x in dom (rhoBall n), F (U x) = ∫ x in dom (rhoBall n), F x := by
  have he : MeasurableEmbedding U :=
    (LinearEquiv.ofInjectiveEndo U hU).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h1 : U ⁻¹' dom (rhoBall n) = dom (rhoBall n) := by
    ext x
    rw [Set.mem_preimage, mem_dom_iff, mem_dom_iff, h]
  have h2 := (measurePreserving_of_nsq h hU).setIntegral_preimage_emb he F (dom (rhoBall n))
  rwa [h1] at h2

/-- The reflection that moves `z₀` to `w`. -/
theorem reflect_data {w : Fin n → ℂ} (hz : nsq z₀ = 1) (hw : nsq w = 1)
    (h0 : bdot (z₀ - w) z₀ ≠ 0) :
    bdot (z₀ - w) (z₀ - w) = bdot (z₀ - w) z₀ + conj (bdot (z₀ - w) z₀) ∧
      reflL (z₀ - w) z₀ z₀ = w := by
  have h1 : bdot z₀ z₀ = 1 := by rw [bdot_self, hz, Complex.ofReal_one]
  have h2 : bdot w w = 1 := by rw [bdot_self, hw, Complex.ofReal_one]
  have e (a b c : Fin n → ℂ) : bdot (a - b) c = bdot a c - bdot b c := by
    simp only [bdot, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
  have e' (a b c : Fin n → ℂ) : bdot a (b - c) = bdot a b - bdot a c := by
    simp only [bdot, Pi.sub_apply, mul_sub, sum_sub_distrib]
  refine ⟨?_, ?_⟩
  · simp only [e, e', h1, h2, map_sub, map_one, conj_bdot]
    ring
  · rw [reflL_apply, div_self h0, one_smul, sub_sub_cancel]

/-- The point of the sphere passes to the argument of the smooth factor. -/
theorem integral_hbScalar_reflect {w : Fin n → ℂ} (hz : nsq z₀ = 1) (hw : nsq w = 1)
    (h0 : bdot (z₀ - w) z₀ ≠ 0) (ψ : (Fin n → ℂ) → ℂ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * hbScalar n α q ζ w * ψ ζ = ∫ ζ in dom (rhoBall n),
        (ballW n α ζ : ℂ) * hbScalar n α q ζ z₀ * ψ (reflL (z₀ - w) z₀ ζ) := by
  obtain ⟨hv, hUz⟩ := reflect_data hz hw h0
  have hb := bdot_reflL hv h0
  have hn (x : Fin n → ℂ) : nsq (reflL (z₀ - w) z₀ x) = nsq x := nsq_eq_of_bdot_eq (hb x x)
  have hinj : Function.Injective (reflL (z₀ - w) z₀) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    by_contra h1
    exact (nsq_pos h1).ne' (by rw [← hn x, hx]; simp [nsq])
  rw [← setIntegral_comp_of_nsq hn hinj]
  refine setIntegral_congr_fun measurableSet_domBall fun ζ _ ↦ ?_
  have h1 : ballW n α (reflL (z₀ - w) z₀ ζ) = ballW n α ζ := by simp only [ballW, hn]
  have h2 : hbScalar n α q (reflL (z₀ - w) z₀ ζ) w = hbScalar n α q ζ z₀ := by
    have h3 := hb ζ z₀
    have h4 := hb z₀ ζ
    rw [hUz] at h3 h4
    simp only [hbScalar, h3, h4]
  simp only [h1, h2]

/-! ### Smoothness of the integral -/

/-- Smoothness of an integral over the ball with an integrable complex factor. -/
theorem contDiffOn_integral_mul {k : (Fin n → ℂ) → ℂ} (hk : IntegrableOn k (dom (rhoBall n)))
    {F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} {s : Set (Fin n → ℂ)} (hs : Convex ℝ s) (hso : IsOpen s)
    (hF : ContDiffOn ℝ ∞ F (s ×ˢ closure (dom (rhoBall n)))) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ ζ in dom (rhoBall n), k ζ * F (x, ζ)) s := by
  set K := closure (dom (rhoBall n))
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isDefining_rhoBall n).isBounded.isCompact_closure
  set μ : Measure K := (volume.restrict (dom (rhoBall n))).comap Subtype.val
  have hKm : MeasurableSet K := isClosed_closure.measurableSet
  have hr : (volume.restrict (dom (rhoBall n))).restrict K = volume.restrict (dom (rhoBall n)) := by
    rw [Measure.restrict_restrict hKm, Set.inter_eq_right.2 subset_closure]
  have hint {g : (Fin n → ℂ) → ℝ} (hg : IntegrableOn g (dom (rhoBall n))) :
      Integrable (fun y : K ↦ g y) μ := by
    refine (MeasurableEmbedding.subtypeVal hKm).integrable_map_iff.1 ?_
    rw [map_comap_subtypeVal hKm, hr]
    exact hg
  have hW : UniqueDiffOn ℝ (s ×ˢ K) :=
    hso.uniqueDiffOn.prod (uniqueDiffOn_closure_dom (isDefining_rhoBall n))
  have key {g : (Fin n → ℂ) → ℝ} (hg : IntegrableOn g (dom (rhoBall n)))
      {G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G (s ×ˢ K)) :
      ContDiffOn ℝ ∞ (fun x ↦ ∫ y : K, g y • G (x, y) ∂μ) s :=
    hs.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (hint hg) continuous_subtypeVal
      hso.uniqueDiffOn hW hG fun x hx y ↦ ⟨hx, y.property⟩
  have hre : IntegrableOn (fun ζ ↦ (k ζ).re) (dom (rhoBall n)) := Integrable.re hk
  have him : IntegrableOn (fun ζ ↦ (k ζ).im) (dom (rhoBall n)) := Integrable.im hk
  refine ((key hre hF).add (key him (contDiffOn_const.mul hF
    (f := fun _ ↦ Complex.I)))).congr fun x hx ↦ ?_
  have hc : ContinuousOn (fun ζ ↦ F (x, ζ)) K :=
    hF.continuousOn.comp (by fun_prop) fun ζ hζ ↦ ⟨hx, hζ⟩
  obtain ⟨M, hM⟩ :=
    (isDefining_rhoBall n).isBounded.isCompact_closure.exists_bound_of_continuousOn hc
  have hFm : AEStronglyMeasurable (fun ζ ↦ F (x, ζ)) (volume.restrict (dom (rhoBall n))) :=
    (hc.mono subset_closure).aestronglyMeasurable measurableSet_domBall
  have hb : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ‖F (x, ζ)‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
    exact hM ζ (subset_closure hζ)
  have i1 : IntegrableOn (fun ζ ↦ (k ζ).re • F (x, ζ)) (dom (rhoBall n)) := hre.smul_bdd M hFm hb
  have i2 : IntegrableOn (fun ζ ↦ (k ζ).im • (Complex.I * F (x, ζ))) (dom (rhoBall n)) := by
    refine him.smul_bdd M (hFm.const_mul _) ?_
    filter_upwards [hb] with ζ hζ
    simpa using hζ
  have e (G : (Fin n → ℂ) → ℂ) : ∫ y : K, G y ∂μ = ∫ ζ in dom (rhoBall n), G ζ := by
    rw [integral_subtype_comap hKm G, hr]
  rw [e (fun ζ ↦ (k ζ).re • F (x, ζ)),
    e (fun ζ ↦ (k ζ).im • (Complex.I * F (x, ζ))), ← integral_add i1 i2]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [Complex.real_smul]
  linear_combination (-F (x, ζ)) * Complex.re_add_im (k ζ)

/-- `x/|x|`. -/
noncomputable def normed (x : Fin n → ℂ) : Fin n → ℂ := ((√(nsq x))⁻¹ : ℂ) • x

theorem nsq_normed (h : 0 < nsq x) : nsq (normed x) = 1 := by
  have h1 : nsq (normed x) = (√(nsq x))⁻¹ ^ 2 * nsq x := by
    simp only [nsq, normed, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_sum]
  rw [h1, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem contDiffAt_normed (h : 0 < nsq x) : ContDiffAt ℝ ∞ normed x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : Fin n → ℂ ↦ (√(nsq y))⁻¹) x :=
    (contDiff_nsq.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'
  have h2 := (Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).smul (contDiffAt_id (x := x))
  refine h2.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp [normed, Function.comp_def]

theorem bdot_sub_normed_ne_zero {e : Fin n → ℂ} (he : nsq e = 1) (hx : 0 < (bdot e x).re) :
    bdot (-e - normed x) (-e) ≠ 0 := fun h ↦ by
  have h1 : bdot (-e - normed x) (-e) = bdot e e + bdot (normed x) e := by
    simp only [bdot, ← sum_add_distrib, Pi.sub_apply, Pi.neg_apply, map_sub, map_neg]
    exact sum_congr rfl fun j _ ↦ by ring
  have h2 : (bdot (normed x) e).re = (√(nsq x))⁻¹ * (bdot e x).re := by
    rw [← conj_bdot e, Complex.conj_re]
    have : bdot e (normed x) = ((√(nsq x))⁻¹ : ℝ) * bdot e x := by
      simp only [bdot, normed, Pi.smul_apply, smul_eq_mul, mul_sum, Complex.ofReal_inv]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [this, Complex.re_ofReal_mul]
  have h3 : 0 ≤ (√(nsq x))⁻¹ * (bdot e x).re :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_of_lt hx)
  have h4 := congrArg Complex.re h
  rw [h1, Complex.add_re, h2, bdot_self, he] at h4
  simp at h4
  linarith

theorem contDiffOn_reflL_normed {e : Fin n → ℂ} {s K : Set (Fin n → ℂ)}
    (hpos : ∀ x ∈ s, 0 < nsq x) (hden : ∀ x ∈ s, bdot (-e - normed x) (-e) ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ reflL (-e - normed p.1) (-e) p.2)
      (s ×ˢ K) := by
  intro p hp
  have hv : ContDiffAt ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ -e - normed p.1) p :=
    contDiffAt_const.sub ((contDiffAt_normed (hpos _ hp.1)).comp p contDiffAt_fst)
  have hb {a b : (Fin n → ℂ) × (Fin n → ℂ) → Fin n → ℂ} (ha : ContDiffAt ℝ ∞ a p)
      (hb : ContDiffAt ℝ ∞ b p) : ContDiffAt ℝ ∞ (fun p ↦ bdot (a p) (b p)) p := by
    unfold bdot
    exact ContDiffAt.sum fun j _ ↦
      (Complex.conjCLE.contDiff.contDiffAt.comp p (contDiffAt_pi.1 ha j)).mul
        (contDiffAt_pi.1 hb j)
  simp only [reflL_apply, div_eq_mul_inv]
  refine (contDiffAt_pi.2 fun j ↦ ?_).contDiffWithinAt
  exact (contDiffAt_pi.1 contDiffAt_snd j).sub (((hb hv contDiffAt_snd).mul
    ((hb hv contDiffAt_const).inv (hden _ hp.1))).mul (contDiffAt_pi.1 hv j))

/-- The integral over the ball, with the point of the sphere replaced by `x/|x|`, is smooth near
every point of a half-space. -/
theorem contDiffOn_integral_hbScalar (hα : 0 < α) (q : ℕ) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (closure (dom (rhoBall n)))) {e : Fin n → ℂ} (he : nsq e = 1) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ ζ in dom (rhoBall n),
      (ballW n α ζ : ℂ) * hbScalar n α q ζ (normed x) * ψ ζ) {x | 0 < (bdot e x).re} := by
  set s : Set (Fin n → ℂ) := {x | 0 < (bdot e x).re}
  have hz : nsq (-e) = 1 := by simpa [nsq] using he
  have hlin : IsLinearMap ℝ fun x ↦ (bdot e x).re := by
    refine ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩
    · simp only [bdot, Pi.add_apply, mul_add, sum_add_distrib, Complex.add_re]
    · simp only [← bdotL_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
      simp
  have hs : Convex ℝ s := convex_halfSpace_gt hlin 0
  have hso : IsOpen s := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_bdot e))
  have hpos : ∀ x ∈ s, 0 < nsq x := fun x hx ↦ by
    refine nsq_pos fun h ↦ ?_
    simp [s, h, bdot] at hx
  have hden : ∀ x ∈ s, bdot (-e - normed x) (-e) ≠ 0 := fun x hx ↦
    bdot_sub_normed_ne_zero he hx
  have hU := contDiffOn_reflL_normed (K := closure (dom (rhoBall n))) (e := e) hpos hden
  have hmaps : MapsTo (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ reflL (-e - normed p.1) (-e) p.2)
      (s ×ˢ closure (dom (rhoBall n))) (closure (dom (rhoBall n))) := fun p hp ↦ by
    have h := (reflect_data hz (nsq_normed (hpos _ hp.1)) (hden _ hp.1)).1
    have h1 := nsq_eq_of_bdot_eq (bdot_reflL h (hden _ hp.1) p.2 p.2)
    have h2 := hp.2
    rw [closure_domBall] at h2 ⊢
    exact h1.trans_le h2
  refine (contDiffOn_integral_mul (integrableOn_ballW_hbScalar hα hz q) hs hso
    (hψ.comp hU hmaps)).congr fun x hx ↦ ?_
  exact integral_hbScalar_reflect hz (nsq_normed (hpos x hx)) (hden x hx) ψ

/-- The integral of the kernel against a smooth factor is, on the sphere, the restriction of a
smooth function. -/
theorem exists_contDiff_eq_integral (hα : 0 < α) (q : ℕ) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (closure (dom (rhoBall n)))) :
    ∃ E : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ E ∧ ∀ w, nsq w = 1 →
      E w = ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * hbScalar n α q ζ w * ψ ζ := by
  set H : (Fin n → ℂ) → ℂ := fun w ↦
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * hbScalar n α q ζ w * ψ ζ
  set χ : (Fin n → ℂ) → ℂ := fun x ↦ (Real.smoothTransition (2 * nsq x - 1) : ℝ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_nsq).sub contDiff_const))
  refine ⟨fun x ↦ χ x * H (normed x), contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun w hw ↦ ?_⟩
  · rcases lt_or_ge (nsq x) (1 / 2) with hx | hx
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_nsq continuous_const).mem_nhds hx] with y hy
      have : χ y = 0 := by
        simp only [χ, Complex.ofReal_eq_zero]
        exact Real.smoothTransition.zero_of_nonpos (by linarith [show nsq y < 1 / 2 from hy])
      simp [this]
    have h0 : 0 < nsq x := by linarith
    have he := nsq_normed h0
    have hmem : 0 < (bdot (normed x) x).re := by
      have : bdot (normed x) x = ((√(nsq x))⁻¹ * nsq x : ℝ) := by
        rw [Complex.ofReal_mul, ← bdot_self]
        simp only [bdot, normed, Pi.smul_apply, smul_eq_mul, mul_sum, Complex.ofReal_inv,
          map_mul, map_inv₀, Complex.conj_ofReal, mul_assoc]
      rw [this, Complex.ofReal_re]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 h0)) h0
    have hso : IsOpen {y | 0 < (bdot (normed x) y).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_bdot _))
    exact hχ.contDiffAt.mul
      ((contDiffOn_integral_hbScalar hα q hψ he).contDiffAt (hso.mem_nhds hmem))
  · have h1 : normed w = w := by simp [normed, hw]
    have h2 : χ w = 1 := by
      simp only [χ, hw, Complex.ofReal_eq_one]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    change χ w * H (normed w) = H w
    rw [h1, h2, one_mul]

/-- The components of `H^b_α f` are, on the sphere, restrictions of smooth functions. -/
theorem exists_smooth_opHBdry (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (J : Finset (Fin n)) : ∃ E : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ E ∧
      ∀ w, nsq w = 1 → opHBdry α f J w = E w := by
  by_cases hJ : J = Finset.univ
  · exact ⟨fun _ ↦ 0, contDiff_const, fun w _ ↦ by simp [opHBdry, hJ]⟩
  obtain ⟨E, hE, h⟩ := exists_contDiff_eq_integral hα #J (contDiffOn_ballInner hf (basisForm J))
  refine ⟨E, hE, fun w hw ↦ ?_⟩
  have h1 : (fun K (ζ : Fin n → ℂ) ↦ conj (kernelHBdry α J ζ w K)) =
      fun K ζ ↦ conj (hbScalar n α #J ζ w) * basisForm J K := by
    funext K ζ
    rw [kernelHBdry_eq, Pi.smul_apply, smul_eq_mul, map_mul, conj_basisForm]
  rw [h w hw, opHBdry, ite_eq_right hJ, pairing, h1, ip_conj_mul]

end CH.Kernel
