/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Core

/-!
# The Bergman projection of the ball

The operator with kernel (5.1) is the orthogonal projection on `𝒦_α` in degree `0`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH

variable {n : ℕ} {α : ℝ} {f p h : Form n}

namespace Kernel

variable {z ζ : Fin n → ℂ}

/-- The conjugate of the kernel (5.1), as a form in `ζ`. -/
noncomputable def bergK (α : ℝ) (z : Fin n → ℂ) : Form n := fun J ζ ↦
  scalarG (n + α) 0 z ζ * basisForm ∅ J

theorem smoothUpTo_bergK (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (bergK α z) :=
  fun _ _ hζ ↦ ((contDiffAt_scalarG _ _
    (re_pos (closure_dom_subset hζ) hz)).mul contDiffAt_const).contDiffWithinAt

theorem isClosedL2_bergK (hα : 0 < α) (hz : nsq z < 1) :
    IsClosedL2 (rhoBall n) α (bergK α z) := by
  refine isClosedL2_of_smooth hα (smoothUpTo_bergK hz) fun J ζ hζ ↦ sum_eq_zero fun j _ ↦ ?_
  have hre := re_pos (dom_subset hζ) hz
  have hd := (hasFDerivAt_scalarG (n + α) 0 z hre).differentiableAt
  unfold bergK
  rw [dzbar_mul hd (by fun_prop), dzbar_const, dzbar_scalarG _ _ _ hre]
  simp

theorem ballInner_basis_empty (ζ : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ballInner ζ v (basisForm ∅) = v ∅ := by
  have h0 : contract (fun j ↦ conj (ζ j)) (basisForm ∅) = 0 := by
    ext I; exact contract_basisForm_eq_zero (by simp)
  have h1 : ∑ j, conj (ζ j) * ζ j = (nsq ζ : ℝ) := bdot_self ζ
  rw [ballInner, sum_wedge_mul_conj, contract_wedge, h0, h1]
  simp only [wedge_zero, sub_zero, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  simp_rw [mul_left_comm (v _) ((nsq ζ : ℝ) : ℂ)]
  rw [← mul_sum, sum_mul_conj_single]
  push_cast
  ring

theorem ip_bergK (f : Form n) (z : Fin n → ℂ) : ip (rhoBall n) α f (bergK α z) =
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (conj (scalarG (n + α) 0 z ζ) * f ∅ ζ) := by
  rw [ip_eq_integral]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have : (fun J ↦ bergK α z J ζ) = scalarG (n + α) 0 z ζ • basisForm ∅ := rfl
  simp only [this, ballInner_smul, ballInner_basis_empty]

/-- The operator (5.1) is the pairing with `bergK`. -/
theorem opP_empty (f : Form n) (hz : nsq z < 1) :
    opP α f ∅ z = ip (rhoBall n) α f (bergK α z) := by
  rw [opP, ite_eq_left rfl, pairing]
  refine ip_congr_ae (fun _ ↦ .rfl) fun I ↦ ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  have h1 := congrArg conj (conj_scalarG (n + α) 0 z ζ (re_pos (dom_subset hζ) hz))
  rw [Complex.conj_conj] at h1
  simp only [bergK, h1, pow_zero, inv_one, mul_one]
  by_cases hI : I = ∅
  · subst hI
    simp [basisForm]
  · simp [basisForm, hI]

/-- A closed polynomial form has a holomorphic polynomial as component of degree `0`. -/
theorem exists_holomorphic_of_isPoly (hh : IsPoly h) (h0 : dbar h = 0) :
    ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
      ∀ z, h ∅ z = ∑ a ∈ s, c a * ∏ j, z j ^ a j := by
  classical
  obtain ⟨F, rfl⟩ := hh
  set P := F ∅ with hP
  have h1 : ∀ j, MvPolynomial.pderiv (.inr j) P = 0 := fun j ↦ eq_zero_of_pev fun z _ ↦ by
    have h2 : dbar (toForm F) {j} z = 0 := by rw [h0]; rfl
    simp only [dbar, sum_singleton, erase_singleton, toForm, ← hP, dzbar_pev] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by simp [sgn])
  have h3 : ∀ m ∈ P.support, ∀ j, m (.inr j) = 0 := fun m hm j ↦ by
    have h4 := PForm.coeff_X_mul_pderiv (.inr j) P m
    rw [h1, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, eq_comm,
      mul_eq_zero] at h4
    exact_mod_cast h4.resolve_right (MvPolynomial.mem_support_iff.1 hm)
  let e : (Fin n ⊕ Fin n →₀ ℕ) → Fin n → ℕ := fun m j ↦ m (.inl j)
  let i : (Fin n → ℕ) → (Fin n ⊕ Fin n →₀ ℕ) := fun a ↦
    Finsupp.equivFunOnFinite.symm (Sum.elim a 0)
  have hi : ∀ m ∈ P.support, i (e m) = m := fun m hm ↦ by
    ext (j | j)
    · simp [i, e]
    · simp [i, h3 m hm j]
  refine ⟨P.support.image e, fun a ↦ P.coeff (i a), fun z ↦ ?_⟩
  rw [sum_image fun m hm m' hm' h ↦ by rw [← hi m hm, ← hi m' hm', h]]
  change pev P z = _
  rw [pev, MvPolynomial.eval_eq']
  refine sum_congr rfl fun m hm ↦ ?_
  simp only [hi m hm, Fintype.prod_sum_type]
  simp [h3 m hm, e]

/-- The projection is a limit of closed polynomial forms. -/
theorem exists_closed_poly_approx (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) {ε : ℝ}
    (hε : 0 < ε) : ∃ h, IsPoly h ∧ dbar h = 0 ∧
      (ip (rhoBall n) α (p - h) (p - h)).re < ε := by
  obtain ⟨g, hg, -, hg'⟩ := exists_poly_approx hα hp.1 hε
  exact ⟨polyProj α g, hg.polyProj, dbar_polyProj hα hg,
    (hp.norm_sub_polyProj_le hα hg).trans_lt hg'⟩

/-- The reproducing property for polynomials. -/
theorem ip_poly_bergK (hα : 0 < α) (hh : IsPoly h) (h0 : dbar h = 0) (hz : nsq z < 1) :
    ip (rhoBall n) α h (bergK α z) = h ∅ z := by
  obtain ⟨s, c, hc⟩ := exists_holomorphic_of_isPoly hh h0
  have h1 : ∀ ζ ∈ dom (rhoBall n), (ballW n α ζ : ℂ) *
      (conj (scalarG (n + α) 0 z ζ) * h ∅ ζ) = ∑ a ∈ s, c a * ((ballW n α ζ : ℂ) *
        (∏ j, ζ j ^ a j) * (1 - bdot ζ z) ^ (-((n + α : ℝ) : ℂ))) := fun ζ hζ ↦ by
    rw [conj_scalarG _ _ _ _ (re_pos (dom_subset hζ) hz), hc, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [pow_zero, inv_one, mul_one]
    ring
  have h2 : ContinuousOn (fun ζ ↦ (1 - bdot ζ z) ^ (-((n + α : ℝ) : ℂ))) {ζ | nsq ζ ≤ 1} := by
    refine ContinuousOn.congr (Complex.continuous_conj.comp_continuousOn
      (continuousOn_scalarG (n + α) 0 hz)) fun ζ hζ ↦ ?_
    simp [conj_scalarG _ _ _ _ (re_pos (show nsq ζ ≤ 1 from hζ) hz)]
  rw [ip_bergK, setIntegral_congr_fun measurableSet_domBall h1, integral_finsetSum _ fun a _ ↦ ?_,
    hc]
  · simp_rw [integral_const_mul, integral_ball_reproducing hα hz]
  · refine Integrable.const_mul ?_ _
    have := integrableOn_ballW_mul hα (F := fun ζ ↦
      (∏ j, ζ j ^ a j) * (1 - bdot ζ z) ^ (-((n + α : ℝ) : ℂ)))
      ((Continuous.continuousOn (by fun_prop)).mul h2)
    simp only [mul_assoc]
    exact this

/-- `|v_∅|² ≤ |v|²`. -/
theorem norm_sq_empty_le (hζ : nsq ζ ≤ 1) (v : Finset (Fin n) → ℂ) :
    ‖v ∅‖ ^ 2 ≤ (ballInner ζ v v).re := by
  have h1 : (ballInner ζ v v).re =
      (1 - nsq ζ) * ∑ J, ‖v J‖ ^ 2 + ∑ J, ‖wedge ζ v J‖ ^ 2 := by
    simp only [ballInner, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  have h2 : ‖v ∅‖ ^ 2 ≤ ∑ J, ‖v J‖ ^ 2 :=
    single_le_sum (f := fun J ↦ ‖v J‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ ∅)
  have h3 : nsq ζ * ‖v ∅‖ ^ 2 ≤ ∑ J, ‖wedge ζ v J‖ ^ 2 := by
    have h4 : ∀ j, wedge ζ v {j} = ζ j * v ∅ := fun j ↦ by
      rw [wedge, sum_singleton, sgn]
      simp [filter_singleton]
    calc _ = ∑ j, ‖wedge ζ v {j}‖ ^ 2 := by
          simp only [h4, norm_mul, mul_pow, nsq, sum_mul]
      _ = ∑ J ∈ Finset.univ.map ⟨fun j : Fin n ↦ ({j} : Finset (Fin n)),
            singleton_injective⟩, ‖wedge ζ v J‖ ^ 2 := by rw [sum_map]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  rw [h1]
  nlinarith

theorem integrableOn_ballInner {g : Form n} (hg : MemL2 (rhoBall n) α g) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * ballInner ζ (g · ζ) (g · ζ))
      (dom (rhoBall n)) := by
  refine ((hg.integrable).const_mul
    ((Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) : ℂ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  exact const_mul_density g g hζ

/-- `∫ |g_∅|² ≤ ‖g‖²`. -/
theorem lintegral_empty_le (hα : 0 < α) {g : Form n} (hg : MemL2 (rhoBall n) α g) :
    ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal (ballW n α ζ * ‖g ∅ ζ‖ ^ 2) ≤
      ENNReal.ofReal (ip (rhoBall n) α g g).re := by
  have hi := integrableOn_ballInner hg
  have h1 : ∀ ζ ∈ dom (rhoBall n), ballW n α ζ * ‖g ∅ ζ‖ ^ 2 ≤
      ((ballW n α ζ : ℂ) * ballInner ζ (g · ζ) (g · ζ)).re := fun ζ hζ ↦ by
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (norm_sq_empty_le (dom_subset hζ) (g · ζ))
      (ballW_nonneg hα hζ)
  rw [ip_eq_integral]
  have h2 : (∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * ballInner ζ (g · ζ) (g · ζ)).re =
      ∫ ζ in dom (rhoBall n), ((ballW n α ζ : ℂ) * ballInner ζ (g · ζ) (g · ζ)).re :=
    (integral_re hi).symm
  have hi' : IntegrableOn (fun ζ ↦ ((ballW n α ζ : ℂ) *
      ballInner ζ (g · ζ) (g · ζ)).re) (dom (rhoBall n)) := hi.re
  rw [h2, ofReal_integral_eq_lintegral_ofReal hi']
  · exact lintegral_mono_ae ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (h1 ζ hζ))
  · exact (ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦
      (mul_nonneg (ballW_nonneg hα hζ) (by positivity)).trans (h1 ζ hζ)

theorem ballW_pos (hα : 0 < α) (hζ : ζ ∈ dom (rhoBall n)) : 0 < ballW n α ζ :=
  mul_pos (ballC_pos n hα) (Real.rpow_pos_of_pos (by linarith [mem_dom_iff.1 hζ]) _)

/-- Closed polynomial forms that converge to the projection converge pointwise to (5.1). -/
theorem tendsto_closed_poly_empty (hα : 0 < α) (hp : IsProj (rhoBall n) α f p)
    {h : ℕ → Form n} (hh1 : ∀ k, IsPoly (h k)) (hh2 : ∀ k, dbar (h k) = 0)
    (hlim0 : Tendsto (fun k ↦ (ip (rhoBall n) α (p - h k) (p - h k)).re) atTop (𝓝 0))
    (hz1 : nsq z < 1) : Tendsto (fun k ↦ h k ∅ z) atTop (𝓝 (opP α f ∅ z)) := by
  have hρ := isDefining_rhoBall n
  have hp0 := hp.2.1.1
  have hhm : ∀ k, MemL2 (rhoBall n) α (h k) := fun k ↦ (hh1 k).memL2 hα
  have hb := isClosedL2_bergK (n := n) hα hz1
  have h1 : opP α f ∅ z = ip (rhoBall n) α p (bergK α z) := by
    have := hp.2.2.2 _ hb
    rw [ip_sub_left hρ hp.1 hp0 hb.1, sub_eq_zero] at this
    rw [opP_empty f hz1, this]
  rw [h1, tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k ↦ √(ip (rhoBall n) α (p - h k) (p - h k)).re *
      √(ip (rhoBall n) α (bergK α z) (bergK α z)).re) atTop (𝓝 0) := by
    simpa using (hlim0.sqrt).mul_const (√(ip (rhoBall n) α (bergK α z) (bergK α z)).re)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h2
  rw [← ip_poly_bergK hα (hh1 k) (hh2 k) hz1, norm_sub_rev, ← ip_sub_left hρ hp0 (hhm k) hb.1]
  exact norm_ip_le hρ hα (hp0.sub hρ (hhm k)) hb.1

/-- Fatou: if closed polynomial forms tend to `p` in norm and pointwise to `g`, then
`p_∅ = g` almost everywhere. -/
theorem ae_eq_of_tendsto_closed_poly (hα : 0 < α) (hp0 : MemL2 (rhoBall n) α p)
    {h : ℕ → Form n} (hhm : ∀ k, MemL2 (rhoBall n) α (h k))
    (hlim0 : Tendsto (fun k ↦ (ip (rhoBall n) α (p - h k) (p - h k)).re) atTop (𝓝 0))
    {g : (Fin n → ℂ) → ℂ}
    (hpt : ∀ z ∈ dom (rhoBall n), Tendsto (fun k ↦ h k ∅ z) atTop (𝓝 (g z))) :
    p ∅ =ᵐ[volume.restrict (dom (rhoBall n))] g := by
  have hρ := isDefining_rhoBall n
  have hm : ∀ k, AEMeasurable (fun ζ ↦ ENNReal.ofReal (ballW n α ζ * ‖(p - h k) ∅ ζ‖ ^ 2))
      (volume.restrict (dom (rhoBall n))) := fun k ↦
    ((integrableOn_ballW hα).1.mul
      (((hp0.sub hρ (hhm k)).aestronglyMeasurable ∅).norm.pow 2)).aemeasurable.ennreal_ofReal
  have hlim : ∀ ζ ∈ dom (rhoBall n),
      Tendsto (fun k ↦ ENNReal.ofReal (ballW n α ζ * ‖(p - h k) ∅ ζ‖ ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (ballW n α ζ * ‖p ∅ ζ - g ζ‖ ^ 2))) := fun ζ hζ ↦
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((((hpt ζ hζ).const_sub (p ∅ ζ)).norm.pow 2).const_mul _)
  have h0 : ∫⁻ ζ in dom (rhoBall n),
      ENNReal.ofReal (ballW n α ζ * ‖p ∅ ζ - g ζ‖ ^ 2) = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ = ∫⁻ ζ in dom (rhoBall n), liminf
          (fun k ↦ ENNReal.ofReal (ballW n α ζ * ‖(p - h k) ∅ ζ‖ ^ 2)) atTop :=
          setLIntegral_congr_fun measurableSet_domBall fun ζ hζ ↦ (hlim ζ hζ).liminf_eq.symm
      _ ≤ liminf (fun k ↦ ∫⁻ ζ in dom (rhoBall n),
          ENNReal.ofReal (ballW n α ζ * ‖(p - h k) ∅ ζ‖ ^ 2)) atTop := lintegral_liminf_le' hm
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (ip (rhoBall n) α (p - h k) (p - h k)).re) atTop :=
          liminf_le_liminf (.of_forall fun k ↦ lintegral_empty_le hα (hp0.sub hρ (hhm k)))
      _ = 0 := by
          have := (ENNReal.continuous_ofReal.tendsto _).comp hlim0
          rw [ENNReal.ofReal_zero] at this
          exact this.liminf_eq
  have hm0 : AEMeasurable (fun ζ ↦ ENNReal.ofReal (ballW n α ζ * ‖p ∅ ζ - g ζ‖ ^ 2))
      (volume.restrict (dom (rhoBall n))) :=
    aemeasurable_of_tendsto_metrizable_ae atTop hm
      ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦ hlim ζ hζ)
  filter_upwards [(lintegral_eq_zero_iff' hm0).1 h0, ae_restrict_mem measurableSet_domBall]
    with ζ hζ hζd
  have h1 := ballW_pos hα hζd
  have h2 : ballW n α ζ * ‖p ∅ ζ - g ζ‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hζ
  have h3 : ‖p ∅ ζ - g ζ‖ ^ 2 ≤ 0 := by
    by_contra h'
    exact absurd h2 (not_le.2 (mul_pos h1 (not_le.1 h')))
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h3 (sq_nonneg _))))

/-- The component of degree `0` of the projection is given by (5.1). -/
theorem opP_ae_eq (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) :
    p ∅ =ᵐ[volume.restrict (dom (rhoBall n))] opP α f ∅ := by
  have hρ := isDefining_rhoBall n
  have hp0 := hp.2.1.1
  choose! h hh1 hh2 hh3 using fun k : ℕ ↦ exists_closed_poly_approx hα hp
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  have hhm : ∀ k, MemL2 (rhoBall n) α (h k) := fun k ↦ (hh1 k).memL2 hα
  have hlim0 : Tendsto (fun k ↦ (ip (rhoBall n) α (p - h k) (p - h k)).re) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun k ↦ ?_)
      (.of_forall fun k ↦ (hh3 k).le)
    have hg := hp0.sub hρ (hhm k)
    rw [ip_eq_integral, ← RCLike.re_eq_complex_re, ← integral_re (integrableOn_ballInner hg)]
    refine setIntegral_nonneg measurableSet_domBall fun ζ hζ ↦ ?_
    rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    exact mul_nonneg (ballW_nonneg hα hζ)
      ((sq_nonneg _).trans (norm_sq_empty_le (dom_subset hζ) _))
  exact ae_eq_of_tendsto_closed_poly hα hp0 hhm hlim0 fun z hz ↦
    tendsto_closed_poly_empty hα hp hh1 hh2 hlim0 (mem_dom_iff.1 hz)

/-- The projection of a function is a function. -/
theorem isProj_degree_zero (hα : 0 < α) (hp : IsProj (rhoBall n) α f p) (h0 : IsDegree 0 f)
    {J : Finset (Fin n)} (hJ : J ≠ ∅) : p J =ᵐ[volume.restrict (dom (rhoBall n))] 0 := by
  have hρ := isDefining_rhoBall n
  have hp0 := hp.2.1.1
  have hz := MemL2.zero (ρ := rhoBall n) (α := α)
  have hd := hp0.degPart hρ 0
  have hw := hp.2.1.2.degPart 0
  have h1 : degPart (0 + 1) (0 : Form n) = 0 := by ext J z; simp [degPart]
  rw [h1] at hw
  set e := p - degPart 0 p with he
  have hem : MemL2 (rhoBall n) α e := hp0.sub hρ hd
  have hec : IsClosedL2 (rhoBall n) α e := by
    refine ⟨hem, ?_⟩
    have := IsWeakDbar.sub isOpen_domBall hp.2.1.2 hw (hp0.locallyIntegrableOn hρ)
      (hz.locallyIntegrableOn hρ) (hd.locallyIntegrableOn hρ) (hz.locallyIntegrableOn hρ)
    rwa [sub_zero] at this
  have he0 : degPart 0 e = 0 := by
    ext J z
    by_cases hJ : J = ∅ <;> simp [he, degPart, hJ]
  have hf0 : degPart 0 f = f := by
    ext J : 1
    by_cases hJ : #J = 0
    · simp [degPart, hJ]
    · simp [degPart, hJ, h0 J hJ]
  have hzr : ∀ g : Form n, ip (rhoBall n) α g 0 = 0 := fun g ↦ by
    have := ip_smul_right (ρ := rhoBall n) (α := α) 0 g 0
    simpa using this
  have h2 : ip (rhoBall n) α f e = 0 := by rw [← hf0, ip_degPart_left, he0, hzr]
  have h3 : ip (rhoBall n) α (degPart 0 p) e = 0 := by rw [ip_degPart_left, he0, hzr]
  have h4 : ip (rhoBall n) α p e = 0 := by
    have := hp.2.2.2 e hec
    rw [ip_sub_left hρ hp.1 hp0 hem, h2, zero_sub, neg_eq_zero] at this
    exact this
  have h5 : ip (rhoBall n) α e e = 0 := by
    conv_lhs => rw [he]
    rw [ip_sub_left hρ hp0 hd hem, h4, h3, sub_zero]
  filter_upwards [ae_eq_zero_of_ip_self hρ hα hem h5 J] with ζ hζ
  simpa [he, degPart, hJ] using hζ

end Kernel

open Kernel

/-- The Bergman projection of the ball has the kernel (5.1). -/
theorem bergman_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : IsDegree 0 f) :
    IsProj (rhoBall n) α f (opP α f) := by
  obtain ⟨p, hp⟩ := exists_isProj (isDefining_rhoBall n) hα hf
  refine hp.congr_ae (fun _ ↦ .rfl) fun J ↦ ?_
  by_cases hJ : J = ∅
  · subst hJ
    exact opP_ae_eq hα hp
  · filter_upwards [isProj_degree_zero hα hp h0 hJ] with ζ hζ
    rw [hζ, opP, ite_eq_right hJ]
    rfl

end CH
