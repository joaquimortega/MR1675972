/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
import CanonicalHomotopy.Omitted.FibreLog
import CanonicalHomotopy.Estimates
import CanonicalHomotopy.Omitted.KernelHBound

/-!
# Lemma 5.3: the symmetry of `H'_α`

See `blueprint/M16_Omitted.md`, part E1.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate

namespace CH

variable {n : ℕ} {α : ℝ}

namespace Kernel

/-! ### The matrix of the metric applied to a form -/

private theorem continuousOn_opG {g : Form n} (hg : SmoothUpTo (rhoBall n) g)
    (K : Finset (Fin n)) :
    ContinuousOn (fun ζ ↦ opG ζ (g · ζ) K) (closure (dom (rhoBall n))) := by
  have hc : ∀ j : Fin n, ContinuousOn (fun ζ : Fin n → ℂ ↦ ζ j) (closure (dom (rhoBall n))) :=
    fun j ↦ (continuous_apply j).continuousOn
  have hg' : ∀ L, ContinuousOn (g L) (closure (dom (rhoBall n))) := fun L ↦ (hg L).continuousOn
  have hr : Continuous fun ζ : Fin n → ℂ ↦ ((1 - nsq ζ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_nsq)
  simp only [opG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, contract, wedge]
  refine (hr.continuousOn.mul (hg' K)).add (continuousOn_finsetSum _ fun j _ ↦ ?_)
  refine (continuousOn_const.mul
    (Complex.continuous_conj.comp_continuousOn (hc j))).mul
    (continuousOn_finsetSum _ fun k _ ↦ ?_)
  exact (continuousOn_const.mul (hc k)).mul (hg' _)

private theorem exists_norm_opG_le {g : Form n} (hg : SmoothUpTo (rhoBall n) g) :
    ∃ M, 0 ≤ M ∧ ∀ K, ∀ ζ ∈ dom (rhoBall n), ‖opG ζ (g · ζ) K‖ ≤ M := by
  have h : ∀ K, ∃ M, ∀ ζ ∈ closure (dom (rhoBall n)), ‖opG ζ (g · ζ) K‖ ≤ M := fun K ↦
    isCompact_closure_domBall.exists_bound_of_continuousOn (continuousOn_opG hg K)
  choose M hM using h
  refine ⟨∑ K, max (M K) 0, sum_nonneg fun K _ ↦ le_max_right _ _, fun K ζ hζ ↦ ?_⟩
  exact ((hM K ζ (subset_closure hζ)).trans (le_max_left _ _)).trans
    (single_le_sum (f := fun K ↦ max (M K) 0) (fun K _ ↦ le_max_right _ _) (Finset.mem_univ K))

private theorem aestronglyMeasurable_opG {g : Form n} (hg : SmoothUpTo (rhoBall n) g)
    (K : Finset (Fin n)) :
    AEStronglyMeasurable (fun ζ ↦ opG ζ (g · ζ) K) (volume.restrict (dom (rhoBall n))) :=
  ((continuousOn_opG hg K).mono subset_closure).aestronglyMeasurable measurableSet_domBall

private theorem ballInner_eq_sum_opG_left (ζ : Fin n → ℂ) (u g : Finset (Fin n) → ℂ) :
    ballInner ζ u g = ∑ K, opG ζ u K * conj (g K) := by
  have h : ballInner ζ u g = conj (ballInner ζ g u) := by
    simp only [ballInner, map_add, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj]
    congr 1
    · congr 1
      exact sum_congr rfl fun J _ ↦ mul_comm _ _
    · exact sum_congr rfl fun J _ ↦ mul_comm _ _
  rw [h, ballInner_eq_sum_opG, map_sum]
  exact sum_congr rfl fun K _ ↦ by rw [map_mul, Complex.conj_conj, mul_comm]

/-! ### The integrand -/

/-- `w(ζ) (G_ζ f(ζ))_K h_{J,K}(ζ,z)`, with `w` the weight of `(·,·)_α`. -/
private noncomputable def hTerm (α : ℝ) (f : Form n) (J K : Finset (Fin n))
    (ζ z : Fin n → ℂ) : ℂ :=
  (ballW n α ζ : ℂ) * opG ζ (f · ζ) K * kernelH α J ζ z K

private theorem ballW_eq (ζ : Fin n → ℂ) :
    ballW n α ζ = ballW n α 0 * (1 - nsq ζ) ^ (α - 1) := by
  have h : nsq (0 : Fin n → ℂ) = 0 := by simp [nsq]
  rw [ballW, ballW, h, sub_zero, Real.one_rpow, mul_one]

private theorem norm_ballW (hα : 0 < α) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    ‖(ballW n α ζ : ℂ)‖ = ballW n α 0 * (1 - nsq ζ) ^ (α - 1) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (ballW_nonneg hα hζ), ballW_eq]

private theorem ballW_zero_nonneg (hα : 0 < α) : 0 ≤ ballW n α 0 :=
  ballW_nonneg hα (mem_dom_iff.2 (by simp [nsq]))

private theorem measurable_ofReal_ballW :
    Measurable fun ζ : Fin n → ℂ ↦ (ballW n α ζ : ℂ) := by
  have := (continuous_nsq (n := n)).measurable
  unfold ballW
  fun_prop

private theorem exists_norm_hTerm_le (hn : 0 < n) (hα : 1 < α) {f : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (J K : Finset (Fin n)) :
    ∃ B, 0 ≤ B ∧ ∀ ζ z : Fin n → ℂ, ζ ∈ dom (rhoBall n) → z ∈ dom (rhoBall n) → ζ ≠ z →
      ‖hTerm α f J K ζ z‖ ≤ B * ((1 - nsq ζ) ^ (α - 1) * hMaj n α z ζ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_opG_le hf
  obtain ⟨C, hC0, hC⟩ := exists_norm_kernelH_le hn hα J K
  have hw := ballW_zero_nonneg (n := n) (zero_lt_one.trans hα)
  refine ⟨ballW n α 0 * M * C, by positivity, fun ζ z hζ hz h ↦ ?_⟩
  have hr : 0 ≤ (1 - nsq ζ) ^ (α - 1) :=
    Real.rpow_nonneg (by linarith [mem_dom_iff.1 hζ]) _
  rw [hTerm, norm_mul, norm_mul, norm_ballW (zero_lt_one.trans hα) hζ, hMaj_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hM K ζ hζ) (mul_nonneg hw hr))
    (hC ζ z hζ hz h) (norm_nonneg _) (mul_nonneg (mul_nonneg hw hr) hM0)).trans_eq ?_
  ring

private theorem aestronglyMeasurable_hTerm {f : Form n} (hf : SmoothUpTo (rhoBall n) f)
    (J K : Finset (Fin n)) (z : Fin n → ℂ) :
    AEStronglyMeasurable (fun ζ ↦ hTerm α f J K ζ z) (volume.restrict (dom (rhoBall n))) :=
  (measurable_ofReal_ballW.aestronglyMeasurable.mul (aestronglyMeasurable_opG hf K)).mul
    ((measurable_kernelH α J K).comp measurable_prodMk_right).aestronglyMeasurable

private theorem ae_ne_restrict (hn : 0 < n) (z : Fin n → ℂ) :
    ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ∈ dom (rhoBall n) ∧ ζ ≠ z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (ae_restrict_mem measurableSet_domBall).and
    (ae_restrict_of_ae (Measure.ae_ne volume z))

private theorem integrable_hTerm (hn : 0 < n) (hα : 1 < α) {f : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (J K : Finset (Fin n)) {z : Fin n → ℂ}
    (hz : z ∈ dom (rhoBall n)) :
    Integrable (fun ζ ↦ hTerm α f J K ζ z) (volume.restrict (dom (rhoBall n))) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_hTerm_le hn hα hf J K
  obtain ⟨C, -, hC⟩ := exists_lintegral_hMaj_le (n := n) hα
  refine ⟨aestronglyMeasurable_hTerm hf J K z, ?_⟩
  have hle : ∫⁻ ζ in dom (rhoBall n), ‖hTerm α f J K ζ z‖ₑ ≤
      ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal B *
        ENNReal.ofReal ((1 - nsq ζ) ^ (α - 1) * hMaj n α z ζ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_ne_restrict hn z] with ζ hζ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal (hB ζ z hζ.1 hz hζ.2)
  refine hle.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hC z hz).trans_lt ENNReal.ofReal_lt_top)

private theorem ballW_mul_ballInner_kernelH (f : Form n) (J : Finset (Fin n))
    (ζ z : Fin n → ℂ) :
    (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (fun I ↦ conj (kernelH α J ζ z I)) =
      ∑ K, hTerm α f J K ζ z := by
  rw [ballInner_eq_sum_opG_left, mul_sum]
  exact sum_congr rfl fun K _ ↦ by rw [Complex.conj_conj, hTerm, mul_assoc]

private theorem opH_eq_sum (hn : 0 < n) (hα : 1 < α) {f : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (J : Finset (Fin n)) {z : Fin n → ℂ}
    (hz : z ∈ dom (rhoBall n)) :
    opH α f J z = ∑ K, ∫ ζ in dom (rhoBall n), hTerm α f J K ζ z := by
  rw [opH, pairing, ip_eq_integral, ← integral_finsetSum _ fun K _ ↦
    integrable_hTerm hn hα hf J K hz]
  simp only [ballW_mul_ballInner_kernelH]

private theorem integrableOn_density_iff (hα : 0 < α) (f g : Form n) :
    IntegrableOn (density (rhoBall n) α f g) (dom (rhoBall n)) ↔
      IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (g · ζ))
        (dom (rhoBall n)) := by
  set c : ℝ := Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) with hc
  have h0 : (c : ℂ) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hα
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < n + α by positivity)
    have := Real.pi_pos
    exact Complex.ofReal_ne_zero.2 (by rw [hc]; positivity)
  rw [IntegrableOn, IntegrableOn, ← integrable_const_mul_iff (isUnit_iff_ne_zero.2 h0)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  exact const_mul_density f g hζ

/-! ### The double integral -/

/-- The integrand of `(H'_α f, φ)_α` as a double integral. -/
private noncomputable def hPair (α : ℝ) (f φ : Form n) (p : (Fin n → ℂ) × (Fin n → ℂ)) : ℂ :=
  ∑ J, ∑ K, (ballW n α p.1 : ℂ) * conj (opG p.1 (φ · p.1) J) * hTerm α f J K p.2 p.1

private theorem aestronglyMeasurable_hPair_term {f φ : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (hφ : SmoothUpTo (rhoBall n) φ) (J K : Finset (Fin n)) :
    AEStronglyMeasurable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        (ballW n α p.1 : ℂ) * conj (opG p.1 (φ · p.1) J) * hTerm α f J K p.2 p.1)
      ((volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n)))) := by
  have hw := (measurable_ofReal_ballW (n := n) (α := α)).aestronglyMeasurable
    (μ := volume.restrict (dom (rhoBall n)))
  have h1 := (hw.mul (Complex.continuous_conj.comp_aestronglyMeasurable
    (aestronglyMeasurable_opG hφ J))).comp_fst (ν := volume.restrict (dom (rhoBall n)))
  have h2 := (hw.mul (aestronglyMeasurable_opG hf K)).comp_snd
    (μ := volume.restrict (dom (rhoBall n)))
  have h3 := ((measurable_kernelH (n := n) α J K).comp
    measurable_swap).aestronglyMeasurable
    (μ := (volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n))))
  exact h1.mul (h2.mul h3)

private theorem lintegral_rpow_half_lt_top (hα : 0 < α) :
    ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (α / 2 - 1)) < ⊤ := by
  have h := integrableOn_ballW (n := n) (α := α / 2) (by linarith)
  have h0 : 0 < ballW n (α / 2) 0 := by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < α / 2 by linarith)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < n + α / 2 by positivity)
    have := Real.pi_pos
    have h4 : nsq (0 : Fin n → ℂ) = 0 := by simp [nsq]
    rw [ballW, h4, sub_zero, Real.one_rpow, mul_one]
    positivity
  have h5 : IntegrableOn (fun z : Fin n → ℂ ↦ (1 - nsq z) ^ (α / 2 - 1)) (dom (rhoBall n)) := by
    refine (h.const_mul (ballW n (α / 2) 0)⁻¹).congr (.of_forall fun z ↦ ?_)
    change (ballW n (α / 2) 0)⁻¹ * ballW n (α / 2) z = _
    rw [ballW_eq z, inv_mul_cancel_left₀ h0.ne']
  exact h5.lintegral_lt_top

private theorem integrable_hPair_term (hn : 0 < n) (hα : 1 < α) {f φ : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (hφ : SmoothUpTo (rhoBall n) φ) (J K : Finset (Fin n)) :
    Integrable (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        (ballW n α p.1 : ℂ) * conj (opG p.1 (φ · p.1) J) * hTerm α f J K p.2 p.1)
      ((volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n)))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨B, hB0, hB⟩ := exists_norm_hTerm_le hn hα hf J K
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_hMaj_le (n := n) hα
  obtain ⟨M, hM0, hM⟩ := exists_norm_opG_le hφ
  have hm := aestronglyMeasurable_hPair_term (α := α) hf hφ J K
  refine ⟨hm, ?_⟩
  set D : ℝ := ballW n α 0 * M * B with hD
  have hw := ballW_zero_nonneg (n := n) hα0
  have hD0 : 0 ≤ D := by positivity
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
  have hle : ∀ z ∈ dom (rhoBall n), ∫⁻ ζ in dom (rhoBall n),
      ‖(ballW n α z : ℂ) * conj (opG z (φ · z) J) * hTerm α f J K ζ z‖ₑ ≤
      ENNReal.ofReal (D * C) * ENNReal.ofReal ((1 - nsq z) ^ (α / 2 - 1)) := by
    intro z hz
    have hr0 : 0 < 1 - nsq z := by linarith [mem_dom_iff.1 hz]
    have hr : 0 ≤ (1 - nsq z) ^ (α - 1) := Real.rpow_nonneg hr0.le _
    refine (lintegral_mono_ae (g := fun ζ ↦ ENNReal.ofReal (D * (1 - nsq z) ^ (α - 1)) *
      ENNReal.ofReal ((1 - nsq ζ) ^ (α - 1) * hMaj n α z ζ)) ?_).trans ?_
    · filter_upwards [ae_ne_restrict hn z] with ζ hζ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hD0 hr)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_mul, norm_ballW hα0 hz, RCLike.norm_conj]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hM J z hz) (mul_nonneg hw hr))
        (hB ζ z hζ.1 hz hζ.2) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hw hr) hM0)).trans_eq ?_
      rw [hD]
      ring
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hC z hz) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hD0 hr), ← ENNReal.ofReal_mul (mul_nonneg hD0 hC0),
      show α / 2 - 1 = (α - 1) + -(α / 2) by ring, Real.rpow_add hr0]
    ring_nf
  refine (setLIntegral_mono' measurableSet_domBall hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_rpow_half_lt_top hα0)

private theorem integrable_hPair (hn : 0 < n) (hα : 1 < α) {f φ : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (hφ : SmoothUpTo (rhoBall n) φ) :
    Integrable (hPair α f φ)
      ((volume.restrict (dom (rhoBall n))).prod (volume.restrict (dom (rhoBall n)))) :=
  integrable_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun K _ ↦
    integrable_hPair_term hn hα hf hφ J K

private theorem ballW_mul_ballInner_opH_left (hn : 0 < n) (hα : 1 < α) {f : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (φ : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    (ballW n α z : ℂ) * ballInner z (opH α f · z) (φ · z) =
      ∫ ζ in dom (rhoBall n), hPair α f φ (z, ζ) := by
  have hi : ∀ J K, Integrable (fun ζ ↦ (ballW n α z : ℂ) * conj (opG z (φ · z) J) *
      hTerm α f J K ζ z) (volume.restrict (dom (rhoBall n))) := fun J K ↦
    (integrable_hTerm hn hα hf J K hz).const_mul _
  simp only [hPair]
  rw [integral_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun K _ ↦ hi J K,
    ballInner_eq_sum_opG, mul_sum]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [integral_finsetSum _ fun K _ ↦ hi J K, opH_eq_sum hn hα hf J hz, sum_mul, mul_sum]
  refine sum_congr rfl fun K _ ↦ ?_
  rw [integral_const_mul]
  ring

private theorem integral_hPair_term_right (hn : 0 < n) (hα : 1 < α) (f φ : Form n)
    (J K : Finset (Fin n)) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    ∫ z in dom (rhoBall n),
        (ballW n α z : ℂ) * conj (opG z (φ · z) J) * hTerm α f J K ζ z =
      (ballW n α ζ : ℂ) * opG ζ (f · ζ) K *
        conj (∫ z in dom (rhoBall n), hTerm α φ K J z ζ) := by
  rw [← integral_conj, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_restrict hn ζ] with z hz
  rw [hTerm, hTerm, map_mul, map_mul, Complex.conj_ofReal,
    kernelH_conj hn hα hζ hz.1 hz.2.symm J K]
  ring

private theorem ballW_mul_ballInner_opH_right (hn : 0 < n) (hα : 1 < α) {f φ : Form n}
    (hφ : SmoothUpTo (rhoBall n) φ) {ζ : Fin n → ℂ}
    (hζ : ζ ∈ dom (rhoBall n))
    (hi : ∀ J K, Integrable (fun z ↦ (ballW n α z : ℂ) * conj (opG z (φ · z) J) *
      hTerm α f J K ζ z) (volume.restrict (dom (rhoBall n)))) :
    (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (opH α φ · ζ) =
      ∫ z in dom (rhoBall n), hPair α f φ (z, ζ) := by
  simp only [hPair]
  rw [integral_finsetSum _ fun J _ ↦ integrable_finsetSum _ fun K _ ↦ hi J K]
  simp only [integral_finsetSum _ fun K _ ↦ hi _ K]
  rw [sum_comm, ballInner_eq_sum_opG_left, mul_sum]
  refine sum_congr rfl fun K _ ↦ ?_
  simp only [integral_hPair_term_right hn hα f φ _ K hζ]
  rw [opH_eq_sum hn hα hφ K hζ, map_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun J _ ↦ by ring

private theorem ae_integrable_hPair_term_left (hn : 0 < n) (hα : 1 < α) {f φ : Form n}
    (hf : SmoothUpTo (rhoBall n) f) (hφ : SmoothUpTo (rhoBall n) φ) :
    ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ∀ J K, Integrable (fun z ↦
      (ballW n α z : ℂ) * conj (opG z (φ · z) J) * hTerm α f J K ζ z)
      (volume.restrict (dom (rhoBall n))) := by
  simp only [ae_all_iff]
  exact fun J K ↦ (integrable_hPair_term hn hα hf hφ J K).prod_left_ae

end Kernel

open Kernel

/-- The integrals that define `H'_α f` converge absolutely. -/
theorem integrableOn_kernelH (hn : 0 < n) (hα : 1 < α) {f : Form n} (hf : SmoothUpTo (rhoBall n) f)
    (J : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    IntegrableOn (density (rhoBall n) α f fun I ζ ↦ conj (kernelH α J ζ z I))
      (dom (rhoBall n)) := by
  rw [integrableOn_density_iff (zero_lt_one.trans hα)]
  simp only [ballW_mul_ballInner_kernelH]
  exact integrable_finsetSum _ fun K _ ↦ integrable_hTerm hn hα hf J K hz

/-- **Lemma 5.3**, the symmetry: `(H'_α f, φ)_α = (f, H'_α φ)_α`, and both integrals converge. The
forms may have components of all degrees, also of degree `n`. -/
theorem lemma53_symm (hn : 0 < n) (hα : 1 < α) {f φ : Form n} (hf : SmoothUpTo (rhoBall n) f)
    (hφ : SmoothUpTo (rhoBall n) φ) :
    IntegrableOn (density (rhoBall n) α (opH α f) φ) (dom (rhoBall n)) ∧
      IntegrableOn (density (rhoBall n) α f (opH α φ)) (dom (rhoBall n)) ∧
      ip (rhoBall n) α (opH α f) φ = ip (rhoBall n) α f (opH α φ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hS := integrable_hPair hn hα hf hφ
  have hl : ∀ᵐ z ∂volume.restrict (dom (rhoBall n)),
      (∫ ζ in dom (rhoBall n), hPair α f φ (z, ζ)) =
        (ballW n α z : ℂ) * ballInner z (opH α f · z) (φ · z) := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
    exact (ballW_mul_ballInner_opH_left hn hα hf φ hz).symm
  have hr : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)),
      (∫ z in dom (rhoBall n), hPair α f φ (z, ζ)) =
        (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (opH α φ · ζ) := by
    filter_upwards [ae_restrict_mem measurableSet_domBall,
      ae_integrable_hPair_term_left hn hα hf hφ] with ζ hζ hi
    exact (ballW_mul_ballInner_opH_right hn hα hφ hζ hi).symm
  refine ⟨(integrableOn_density_iff hα0 _ _).2 (hS.integral_prod_left.congr hl),
    (integrableOn_density_iff hα0 _ _).2 (hS.integral_prod_right.congr hr), ?_⟩
  rw [ip_eq_integral, ip_eq_integral, ← integral_congr_ae hl, ← integral_congr_ae hr]
  exact integral_integral_swap hS

end CH
