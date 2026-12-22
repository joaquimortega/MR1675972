/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Remarks.NotSurjective
public import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Remark 2: the kernel of `∂̄*_α` in the unit disc

A form `f dz̄ ∈ L²_α` of the disc satisfies `∂̄*_α f = 0` in the sense of distributions if and only
if `f = (1-|z|²)^{-α} h̄` with `h` holomorphic.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology Distributions

namespace CH

variable {α : ℝ} {f : Form 1}

/-- The function `(1-|z|²)^α f̄`. -/
def discWeight (α : ℝ) (f : Form 1) (z : Fin 1 → ℂ) : ℂ :=
  ((-rhoBall 1 z) ^ α : ℝ) * conj (f {0} z)

theorem ip_dbar_disc (φ : Form 1) : ip (rhoBall 1) α (dbar φ) f =
    (Real.Gamma ((1 : ℕ) + α) / (2 ^ 1 * Real.pi ^ 1 * Real.Gamma α) : ℝ) *
      (2 * ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 (φ ∅) z) := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  rw [ip]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (isOpen_domBall (n := 1)).measurableSet fun z hz ↦ ?_
  have h0 : ∀ J, J ≠ Finset.univ → dbar φ J z = 0 := fun J hJ ↦ by
    have : J = ∅ := by
      rw [← Finset.card_eq_zero]
      have := (Finset.card_lt_iff_ne_univ J).2 hJ
      simpa using this
    simp [this, dbar]
  simp only [density_top (isDefining_rhoBall 1) α hz (.inl h0), hu, discWeight]
  simp [dbar, sgn, Finset.filter_singleton]
  ring

theorem ip_dbar_disc_eq_zero_iff (hα : 0 < α) :
    (∀ φ : Form 1, (∀ J, IsTest (dom (rhoBall 1)) (φ J)) → ip (rhoBall 1) α (dbar φ) f = 0) ↔
      ∀ ψ, IsTest (dom (rhoBall 1)) ψ →
        ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 ψ z = 0 := by
  have hc : ((Real.Gamma ((1 : ℕ) + α) / (2 ^ 1 * Real.pi ^ 1 * Real.Gamma α) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (by positivity)
  constructor
  · intro h ψ hψ
    have := h (fun _ ↦ ψ) fun _ ↦ hψ
    rw [ip_dbar_disc] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)).resolve_left two_ne_zero
  · intro h φ hφ
    rw [ip_dbar_disc, h _ (hφ ∅), mul_zero, mul_zero]

theorem integrableOn_discWeight (hα : 0 < α) (hf : MemL2 (rhoBall 1) α f) :
    IntegrableOn (discWeight α f) (dom (rhoBall 1)) := by
  have hD := (isOpen_domBall (n := 1)).measurableSet
  have hc : ContinuousOn (fun z ↦ (((-rhoBall 1 z) ^ α : ℝ) : ℂ)) (dom (rhoBall 1)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((rhoBall_contDiff (m := ∞)).continuous.neg.continuousOn.rpow_const fun _ _ ↦ .inr hα.le)
  -- the top degree part of `f` is in `L²_α`
  have hi : IntegrableOn (fun z ↦ (-rhoBall 1 z) ^ α * ‖f {0} z‖ ^ 2) (dom (rhoBall 1)) := by
    refine Integrable.mono' (hf.integrable.norm.const_mul (2 ^ 1)⁻¹)
      (((rhoBall_contDiff (m := ∞)).continuous.neg.continuousOn.rpow_const fun _ _ ↦
        .inr hα.le).aestronglyMeasurable hD |>.mul
          ((hf.aestronglyMeasurable {0}).norm.pow 2))
      ((ae_restrict_iff' hD).2 (.of_forall fun z hz ↦ ?_))
    have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
    have h1 : ‖f {0} z‖ ^ 2 ≤ ∑ J, ‖f J z‖ ^ 2 := Finset.single_le_sum
      (f := fun J ↦ ‖f J z‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ {0})
    have h2 : 0 ≤ ∑ J, ‖wedge z (f · z) J‖ ^ 2 := by positivity
    have h3 : (-rhoBall 1 z) ^ α = (-rhoBall 1 z) ^ (α - 1) * -rhoBall 1 z := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [density_ball_self f hz, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), inv_mul_cancel_left₀ (by positivity), h3, mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_left h1 hr.le).trans (le_add_of_nonneg_right h2)
  refine Integrable.mono' ((integrableOn_const (C := (1 : ℝ))
    volume_dom_rhoBall_ne_top).add hi)
    ((hc.aestronglyMeasurable hD).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (hf.aestronglyMeasurable {0})))
    ((ae_restrict_iff' hD).2 (.of_forall fun z hz ↦ ?_))
  have hr : 0 < -rhoBall 1 z := neg_pos.2 hz
  have hr1 : (-rhoBall 1 z) ^ α ≤ 1 := Real.rpow_le_one hr.le
    (by linarith [(one_add_rhoBall_mem hz).1]) hα.le
  rw [discWeight, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg
    (by positivity)]
  have hp : 0 < (-rhoBall 1 z) ^ α := by positivity
  change _ ≤ 1 + (-rhoBall 1 z) ^ α * ‖f {0} z‖ ^ 2
  nlinarith [sq_nonneg (‖f {0} z‖ - 1), sq_nonneg (‖f {0} z‖)]

/-! ### Passage to `ℂ` -/

theorem mem_dom_disc {z : Fin 1 → ℂ} : z ∈ dom (rhoBall 1) ↔ z 0 ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [dom, rhoBall, Set.mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, mem_ball_zero_iff, sub_neg]
  exact sq_lt_one_iff₀ (norm_nonneg _)

theorem preimage_disc : (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Metric.ball 0 1 = dom (rhoBall 1) :=
  Set.ext fun _ ↦ mem_dom_disc.symm

theorem isTest_disc {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 1) :
    IsTest (dom (rhoBall 1)) fun z ↦ (ψ (z 0) : ℂ) := by
  let e : (Fin 1 → ℂ) ≃ₜ ℂ := Homeomorph.funUnique (Fin 1) ℂ
  have hsub : tsupport (fun z : Fin 1 → ℂ ↦ (ψ (z 0) : ℂ)) ⊆ e ⁻¹' tsupport ψ :=
    closure_minimal (fun z hz ↦ subset_closure fun h0 : ψ (z 0) = 0 ↦ hz (by
      simp [h0])) ((isClosed_tsupport ψ).preimage e.continuous)
  refine ⟨Complex.ofRealCLM.contDiff.comp (h.comp (contDiff_apply ℝ (fun _ ↦ ℂ) 0)),
    (e.isCompact_preimage.2 hc).of_isClosed_subset (isClosed_tsupport _) hsub,
    fun z hz ↦ mem_dom_disc.2 (hs (hsub hz))⟩

theorem dzbar_disc {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) (z : Fin 1 → ℂ) :
    dzbar 0 (fun z ↦ (ψ (z 0) : ℂ)) z =
      (lineDeriv ℝ ψ (z 0) 1 + Complex.I * lineDeriv ℝ ψ (z 0) Complex.I) / 2 := by
  have hd := (h.differentiable (by simp) (z 0))
  have hp : HasFDerivAt (fun z : Fin 1 → ℂ ↦ z 0) (ContinuousLinearMap.proj (R := ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : Fin 1 → ℂ ↦ (ψ (z 0) : ℂ)) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (HasFDerivAt.comp (g := ψ) z hd.hasFDerivAt hp)
  rw [dzbar, h1.fderiv, hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
  simp

theorem lineDeriv_eq_zero_of_notMem {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) {ζ v : ℂ}
    (hζ : ζ ∉ tsupport ψ) : lineDeriv ℝ ψ ζ v = 0 := by
  rw [(h.differentiable (by simp) ζ).lineDeriv_eq_fderiv,
    image_eq_zero_of_notMem_tsupport fun h' ↦ hζ (tsupport_fderiv_subset ℝ h')]
  simp

theorem integrable_lineDeriv_mul {W : ℂ → ℂ} (hW : IntegrableOn W (Metric.ball 0 1)) {ψ : ℂ → ℝ}
    (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : ℂ) :
    IntegrableOn (fun ζ ↦ lineDeriv ℝ ψ ζ v • W ζ) (Metric.ball 0 1) := by
  have e : (fun ζ ↦ lineDeriv ℝ ψ ζ v) = fun ζ ↦ fderiv ℝ ψ ζ v := by
    ext ζ; exact (h.differentiable (by simp) ζ).lineDeriv_eq_fderiv
  have hcont : Continuous fun ζ ↦ lineDeriv ℝ ψ ζ v := by
    rw [e]; exact (h.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C', hC'⟩ := hc.exists_bound_of_continuousOn (f := fun ζ ↦ lineDeriv ℝ ψ ζ v)
    hcont.continuousOn
  set C := |C'|
  have hC : ∀ ζ ∈ tsupport ψ, ‖lineDeriv ℝ ψ ζ v‖ ≤ C := fun ζ hζ ↦ (hC' ζ hζ).trans (le_abs_self _)
  refine (hW.norm.const_mul C).mono' (hcont.aestronglyMeasurable.smul hW.1) (.of_forall fun ζ ↦ ?_)
  rw [norm_smul]
  by_cases hζ : ζ ∈ tsupport ψ
  · gcongr; exact hC ζ hζ
  · rw [lineDeriv_eq_zero_of_notMem h hζ, norm_zero, zero_mul]
    positivity

/-- A weak solution of `∂̄* = 0` in the disc is holomorphic: Weyl's lemma. -/
private theorem exists_holomorphic_discWeight (hα : 0 < α) (hf : MemL2 (rhoBall 1) α f)
    (H : ∀ ψ, IsTest (dom (rhoBall 1)) ψ →
      ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 ψ z = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      ∀ᵐ z ∂volume.restrict (dom (rhoBall 1)), discWeight α f z = h (z 0) := by
  have he : MeasurePreserving (fun z : Fin 1 → ℂ ↦ z 0) volume volume :=
    volume_preserving_funUnique (Fin 1) ℂ
  have hm : MeasurableEmbedding (fun z : Fin 1 → ℂ ↦ z 0) :=
    (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
  let Ω : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let W : ℂ → ℂ := fun ζ ↦ discWeight α f fun _ ↦ ζ
  have hW : ∀ z : Fin 1 → ℂ, W (z 0) = discWeight α f z := fun z ↦ by
    change discWeight α f (fun _ ↦ z 0) = _
    rw [show (fun _ ↦ z 0) = z from funext fun j ↦ by rw [Subsingleton.elim j 0]]
  have hWi : IntegrableOn W (Metric.ball 0 1) := by
    rw [← he.integrableOn_comp_preimage hm,
      preimage_disc]
    exact (integrableOn_discWeight hα hf).congr (.of_forall fun z ↦ (hW z).symm)
  have hweak : TauCeti.HasWeakConjWirtingerDerivOn volume Ω W 0 := by
    refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hWi.locallyIntegrableOn,
      locallyIntegrableOn_zero, fun ψ ↦ ?_⟩
    have hT := isTest_disc ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
    have h1 := fun v ↦ integrable_lineDeriv_mul hWi ψ.contDiff ψ.hasCompactSupport v
    have h2 := H _ hT
    simp only [dzbar_disc ψ.contDiff, ← hW] at h2
    rw [← preimage_disc, he.setIntegral_preimage_emb hm
      (fun ζ ↦ W ζ * ((lineDeriv ℝ ψ ζ 1 + Complex.I * lineDeriv ℝ ψ ζ Complex.I) / 2))] at h2
    have h3 : ∀ v, ∫ ζ, lineDeriv ℝ ψ ζ v • W ζ =
        ∫ ζ in Metric.ball 0 1, lineDeriv ℝ ψ ζ v • W ζ := fun v ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
        rw [lineDeriv_eq_zero_of_notMem ψ.contDiff fun h' ↦ hζ (ψ.tsupport_subset h'),
          zero_smul]).symm
    have h5 : IntegrableOn (fun ζ ↦ Complex.I • lineDeriv ℝ ψ ζ Complex.I • W ζ)
      (Metric.ball 0 1) := (h1 Complex.I).smul Complex.I
    rw [h3, h3, ← integral_smul, ← integral_add (h1 1) h5]
    have h4 : ∀ ζ, lineDeriv ℝ ψ ζ 1 • W ζ + Complex.I • lineDeriv ℝ ψ ζ Complex.I • W ζ =
        2 * (W ζ * ((lineDeriv ℝ ψ ζ 1 + Complex.I * lineDeriv ℝ ψ ζ Complex.I) / 2)) :=
      fun ζ ↦ by simp only [Complex.real_smul, smul_eq_mul]; ring
    simp only [h4, integral_const_mul, h2]
    simp
  obtain ⟨v, hv, hvW⟩ := hweak.exists_differentiableOn_ae_eq
  refine ⟨v, hv, ?_⟩
  have := (he.restrict_preimage_emb hm
    (Metric.ball 0 1)).quasiMeasurePreserving.ae hvW
  rw [preimage_disc] at this
  filter_upwards [this] with z hz
  rw [← hW]; exact hz

private theorem integral_discWeight_mul_dzbar_eq_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hae : ∀ᵐ z ∂volume.restrict (dom (rhoBall 1)), discWeight α f z = h (z 0))
    {ψ : (Fin 1 → ℂ) → ℂ} (hψ : IsTest (dom (rhoBall 1)) ψ) :
    ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 ψ z = 0 := by
  have hD := (isOpen_domBall (n := 1)).measurableSet
  let u : Form 1 := fun _ z ↦ h (z 0)
  have hs : ∀ J, ContDiffOn ℝ 1 (u J) (dom (rhoBall 1)) := fun _ ↦
    ((hh.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ).comp
      (contDiff_apply ℝ (fun _ ↦ ℂ) 0).contDiffOn fun z hz ↦ mem_dom_disc.1 hz
  have h1 := IsWeakDbar.of_contDiffOn isOpen_domBall hs ψ hψ {0}
  have h2 : ∀ z ∈ dom (rhoBall 1), dbar u {0} z * ψ z = 0 := fun z hz ↦ by
    have hd := (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_dom_disc.1 hz)))
    have hp : HasFDerivAt (fun z : Fin 1 → ℂ ↦ z 0) (ContinuousLinearMap.proj (R := ℝ) 0) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt
    have h3 : HasFDerivAt (fun z : Fin 1 → ℂ ↦ h (z 0)) _ z :=
      HasFDerivAt.comp (g := h) z (hd.hasFDerivAt.restrictScalars ℝ) hp
    have : dzbar 0 (fun z : Fin 1 → ℂ ↦ h (z 0)) z = 0 := by
      rw [dzbar, h3.fderiv]
      have e : fderiv ℂ h (z 0) Complex.I = Complex.I * fderiv ℂ h (z 0) 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp [e, ← mul_assoc]
    simp [dbar, u, this]
  rw [setIntegral_congr_fun (g := 0) hD h2] at h1
  simp only [Pi.zero_apply, integral_zero, Finset.sum_singleton, zero_eq_neg] at h1
  have h4 : sgn (0 : Fin 1) {0} ≠ 0 := by simp [sgn]
  rw [← (mul_eq_zero.1 h1).resolve_left h4]
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz]

/-- **Remark 2**: in the unit disc, the `(0,1)`-forms `f ∈ L²_α` with `∂̄*_α f = 0` in the sense of
distributions are the forms `(1-|z|²)^{-α} h̄ dz̄` with `h` holomorphic. -/
theorem remark2_kernel_disc (hα : 0 < α) (hf : MemL2 (rhoBall 1) α f) :
    (∀ φ : Form 1, (∀ J, IsTest (dom (rhoBall 1)) (φ J)) → ip (rhoBall 1) α (dbar φ) f = 0) ↔
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
        ∀ᵐ z ∂volume.restrict (dom (rhoBall 1)),
          f {0} z = ((-rhoBall 1 z) ^ (-α) : ℝ) * conj (h (z 0)) := by
  have hD := (isOpen_domBall (n := 1)).measurableSet
  rw [ip_dbar_disc_eq_zero_iff hα]
  have key : ∀ h : ℂ → ℂ, (∀ᵐ z ∂volume.restrict (dom (rhoBall 1)),
      f {0} z = ((-rhoBall 1 z) ^ (-α) : ℝ) * conj (h (z 0))) ↔
        ∀ᵐ z ∂volume.restrict (dom (rhoBall 1)), discWeight α f z = h (z 0) := fun h ↦ by
    rw [ae_restrict_iff' hD, ae_restrict_iff' hD]
    refine eventually_congr (.of_forall fun z ↦ imp_congr_right fun hz ↦ ?_)
    have hp : (((-rhoBall 1 z) ^ α : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (neg_pos.2 hz) α).ne'
    rw [Real.rpow_neg (neg_pos.2 hz).le, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hp, discWeight]
    constructor
    · intro e; rw [← Complex.conj_conj (h (z 0)), ← e]; simp
    · intro e; rw [← e]; simp
  simp only [key]
  exact ⟨exists_holomorphic_discWeight hα hf,
    fun ⟨_, hh, hae⟩ _ hψ ↦ integral_discWeight_mul_dzbar_eq_zero hh hae hψ⟩

end CH
