/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Remarks.RadialForm
public import CanonicalHomotopy.Remarks.Remark4

/-!
# Remark 2: Proposition 3.4 fails for `0 < α < 1`

In the ball, for `0 < α < 1` and `1 ≤ q ≤ n`, there is a `∂̄`-closed `(0,q)`-form `f ∈ L²_α` with
`∂̄*_α f = 0` in the sense of distributions and which is not in the domain of the von Neumann
adjoint. So the hypothesis `1 ≤ α` of `CH.prop34` is sharp, in every degree. The paper only shows it
for `(0,n)`-forms, and guesses that (3.7) is true for `0 < α < 1`: it is not.

The form is `f = ∂̄(F(|z|²) z̄⌟dz̄_Q)` with `F` hypergeometric.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n : ℕ} {α : ℝ} {F : ℝ → ℝ} {Q : Finset (Fin n)} {z : Fin n → ℂ} {f g : Form n}

/-! ### Square integrability -/

theorem contDiffOn_radial {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioo (-1) 1)) :
    ContDiffOn ℝ ∞ (fun w : Fin n → ℂ ↦ (G (1 + rhoBall n w) : ℂ)) (dom (rhoBall n)) :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hG.comp (contDiff_const.add contDiff_rhoBall').contDiffOn fun _ hz ↦ one_add_rhoBall_mem' hz)

theorem contDiffOn_radialForm (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (radialForm F Q J) (dom (rhoBall n)) :=
  (contDiffOn_radial hF).mul (contDiff_coneForm Q J).contDiffOn

theorem contDiffOn_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (radialDbar F Q J) (dom (rhoBall n)) :=
  ((contDiffOn_radial (hF.deriv_of_isOpen isOpen_Ioo le_rfl)).mul
    (contDiff_wedge_coneForm Q J).contDiffOn).add ((contDiffOn_radial hF).mul contDiffOn_const)

theorem norm_basisForm_le (J K : Finset (Fin n)) : ‖basisForm J K‖ ≤ 1 := by
  rw [basisForm, Pi.single_apply]; split_ifs <;> simp

theorem norm_coneForm_le (hz : z ∈ dom (rhoBall n)) (J : Finset (Fin n)) :
    ‖coneForm Q z J‖ ≤ n * (1 * 1) :=
  norm_contract_le_mul (fun j ↦ by rw [Complex.norm_conj]; exact norm_apply_le_one (le_of_lt hz) j)
    (norm_basisForm_le Q) zero_le_one J

theorem memL2_radialForm (hα : 0 < α) (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) {C : ℝ}
    (hC : ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C) : MemL2 (rhoBall n) α (radialForm F Q) := by
  refine MemL2.of_bounded (isDefining_rhoBall n) hα (fun J ↦ (contDiffOn_radialForm hF
    J).continuousOn.aestronglyMeasurable isOpen_dom_ball.measurableSet)
    ⟨C * (n * (1 * 1)), fun J z hz ↦ ?_⟩
  rw [radialForm, norm_mul, Complex.norm_real]
  exact mul_le_mul (hC _ (one_add_rhoBall_mem hz)) (norm_coneForm_le hz J) (norm_nonneg _)
    ((abs_nonneg _).trans (hC _ (one_add_rhoBall_mem hz)))

/-- The density of a form in the ball. -/
theorem density_ball_eq (f g : Form n) (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f g z = 2 ^ n * ((-rhoBall n z) ^ (α - 1) : ℝ) *
      (-rhoBall n z * ∑ J, f J z * conj (g J z) +
        ∑ J, wedge z (f · z) J * conj (wedge z (g · z) J)) := by
  rw [density_eq (isDefining_rhoBall n) α f g hz, betaMatrix_rhoBall, dbarRho_rhoBall, inv_one,
    formInner_one, formInner_one, Matrix.det_one, mul_one]

/-- The density of `|f|²` in the ball. -/
theorem density_ball_self (f : Form n) (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ((2 ^ n * ((-rhoBall n z) ^ (α - 1) *
      (-rhoBall n z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2)) : ℝ) : ℂ) := by
  rw [density_ball_eq f f hz]
  simp only [Complex.mul_conj']
  push_cast
  ring

/-- A form whose components are `O(r^{-α})`, and with `∂̄ρ ∧ f` bounded, is in `L²_α` for
`0 < α < 1`. -/
theorem memL2_of_le (hα0 : 0 < α) (hα1 : α < 1)
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n)))) {A B : ℝ}
    (hA : ∀ J, ∀ z ∈ dom (rhoBall n), ‖f J z‖ ≤ A * (-rhoBall n z) ^ (-α))
    (hB : ∀ J, ∀ z ∈ dom (rhoBall n), ‖wedge z (f · z) J‖ ≤ B) : MemL2 (rhoBall n) α f := by
  have hρ := isDefining_rhoBall n
  set N : ℝ := ∑ _J : Finset (Fin n), 1
  have i1 := integrableOn_rpow hρ (sub_pos.2 hα1)
  have i2 := integrableOn_rpow hρ hα0
  refine ⟨hm, Integrable.mono' ((i1.const_mul (2 ^ n * (N * A ^ 2))).add
    (i2.const_mul (2 ^ n * (N * B ^ 2)))) (aestronglyMeasurable_density hρ α hm hm) ?_⟩
  refine (ae_restrict_iff' isOpen_dom_ball.measurableSet).2 (.of_forall fun z hz ↦ ?_)
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  have h1 : ‖∑ J, f J z * conj (f J z)‖ ≤ N * (A * (-rhoBall n z) ^ (-α)) ^ 2 := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun J _ ↦ ?_
    rw [norm_mul, Complex.norm_conj, one_mul, ← sq]
    gcongr
    exact hA J z hz
  have h2 : ‖∑ J, wedge z (f · z) J * conj (wedge z (f · z) J)‖ ≤ N * B ^ 2 := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun J _ ↦ ?_
    rw [norm_mul, Complex.norm_conj, one_mul, ← sq]
    gcongr
    exact hB J z hz
  have e : (-rhoBall n z) ^ (α - 1) * (-rhoBall n z * ((-rhoBall n z) ^ (-α)) ^ 2) =
      (-rhoBall n z) ^ (1 - α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    nth_rewrite 2 [← Real.rpow_one (-rhoBall n z)]
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  rw [density_ball_eq f f hz, norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_ofNat,
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 2 ^ n * (-rhoBall n z) ^ (α - 1) * (-rhoBall n z *
        (N * (A * (-rhoBall n z) ^ (-α)) ^ 2) + N * B ^ 2) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add ?_ h2)
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz]
        gcongr
    _ = 2 ^ n * (N * A ^ 2) * ((-rhoBall n z) ^ (α - 1) *
          (-rhoBall n z * ((-rhoBall n z) ^ (-α)) ^ 2)) +
        2 ^ n * (N * B ^ 2) * (-rhoBall n z) ^ (α - 1) := by ring
    _ = _ := by rw [e]; rfl

theorem memL2_radialDbar (hα0 : 0 < α) (hα1 : α < 1) (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) {C : ℝ}
    (hC : ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C ∧ |deriv F s| ≤ C * (1 - s) ^ (-α)) :
    MemL2 (rhoBall n) α (radialDbar F Q) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp)).1
  have hz1 : ∀ z ∈ dom (rhoBall n), ∀ j, ‖z j‖ ≤ 1 := fun z hz ↦ norm_apply_le_one (le_of_lt hz)
  refine memL2_of_le hα0 hα1 (fun J ↦ (contDiffOn_radialDbar hF
    J).continuousOn.aestronglyMeasurable isOpen_dom_ball.measurableSet)
    (A := C * (n * (1 * (n * (1 * 1)))) + C * (#Q * 1)) (B := C * #Q * (n * (1 * 1)))
    (fun J z hz ↦ ?_) fun J z hz ↦ ?_
  · obtain ⟨h1, h2⟩ := hC _ (one_add_rhoBall_mem hz)
    have hr : 0 < -rhoBall n z := neg_pos.2 hz
    have hge : 1 ≤ (-rhoBall n z) ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr
      (by linarith [(one_add_rhoBall_mem hz).1]) (by linarith)
    rw [show 1 - (1 + rhoBall n z) = -rhoBall n z by ring] at h2
    have h3 := norm_wedge_le_mul (hz1 z hz) (norm_coneForm_le (Q := Q) hz) (by positivity) J
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
      add_mul]
    refine add_le_add ?_ ?_
    · calc _ ≤ C * (-rhoBall n z) ^ (-α) * (n * (1 * (n * (1 * 1)))) := by gcongr; exact h2
        _ = _ := by ring
    · calc _ ≤ C * (#Q * 1) * 1 := by
            rw [mul_one]; gcongr
            · exact h1
            · exact norm_basisForm_le _ _
        _ ≤ _ := by gcongr
  · have e : (radialDbar F Q · z) = ((deriv F (1 + rhoBall n z) : ℝ) : ℂ) • wedge z (coneForm Q z) +
        ((F (1 + rhoBall n z) : ℂ) * #Q) • basisForm Q := by
      ext J; simp only [radialDbar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, wedge_add, wedge_smul, wedge_smul, wedge_self, smul_zero, zero_add, Pi.smul_apply,
      norm_smul, norm_mul, Complex.norm_real, Complex.norm_natCast]
    gcongr
    · exact (hC _ (one_add_rhoBall_mem hz)).1
    · exact norm_wedge_le_mul (hz1 z hz) (norm_basisForm_le Q) zero_le_one J

/-! ### The formal adjoint -/

theorem density_eq_zero {ρ : (Fin n → ℂ) → ℝ} (h : (∀ J, f J z = 0) ∨ ∀ J, g J z = 0) :
    density ρ α f g z = 0 := by
  rcases h with h | h <;> simp [density, formInner, h]

/-- A smooth cut-off function: `1` for `|z|² ≤ R`, and `0` for `|z|² ≥ (1 + R)/2`. -/
theorem exists_cutoff {R : ℝ} (hR : R < 1) : ∃ χ : (Fin n → ℂ) → ℂ, IsTest (dom (rhoBall n)) χ ∧
    ∀ z, 1 + rhoBall n z ≤ R → χ z = 1 := by
  set χ : (Fin n → ℂ) → ℂ := fun z ↦
    (Real.smoothTransition ((1 + R - 2 * (1 + rhoBall n z)) / (1 - R)) : ℂ)
  have hR' : 0 < 1 - R := by linarith
  have hsub : tsupport χ ⊆ {z | 1 + rhoBall n z ≤ (1 + R) / 2} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le
      (continuous_const.add contDiff_rhoBall'.continuous) continuous_const)
    by_contra h
    rw [Set.mem_ofPred_eq, not_le] at h
    refine hz ?_
    simp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR'.le)]
    simp
  have hsub' : tsupport χ ⊆ dom (rhoBall n) := fun z hz ↦ by
    have : 1 + rhoBall n z ≤ (1 + R) / 2 := hsub hz
    change rhoBall n z < 0
    linarith
  refine ⟨χ, ⟨?_, ?_, hsub'⟩, fun z hz ↦ ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul (contDiff_const.add contDiff_rhoBall'))).div_const
        _))
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ)
      ((isDefining_rhoBall n).isBounded.subset hsub')
  · simp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hR').2 (by linarith)), Complex.ofReal_one]

theorem IsTest.cutoff_mul {D : Set (Fin n → ℂ)} (hD : IsOpen D) {χ u : (Fin n → ℂ) → ℂ}
    (hχ : IsTest D χ) (hu : ContDiffOn ℝ ∞ u D) : IsTest D fun z ↦ χ z * u z := by
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, hχ.2.1.mul_right,
    (tsupport_mul_subset_left).trans hχ.2.2⟩
  by_cases hz : z ∈ D
  · exact hχ.1.contDiffAt.mul (hu.contDiffAt (hD.mem_nhds hz))
  · have : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hχ.2.2 h)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (this.mono fun w hw ↦ by simp [hw])

/-- If `∂̄*_α f = 0` in the open ball, then `f` is orthogonal to the forms `∂̄φ`, `φ` test form. -/
theorem ip_dbar_eq_zero (hf : ∀ J, ContDiffOn ℝ ∞ (f J) (dom (rhoBall n)))
    (h : ∀ J, ∀ z ∈ dom (rhoBall n), dbarStarBall α f J z = 0) {φ : Form n}
    (hφ : ∀ J, IsTest (dom (rhoBall n)) (φ J)) : ip (rhoBall n) α (dbar φ) f = 0 := by
  have hc : Continuous fun z ↦ 1 + rhoBall n z := continuous_const.add contDiff_rhoBall'.continuous
  obtain ⟨R, hR, hK⟩ : ∃ R < 1, ∀ z ∈ ⋃ J, tsupport (φ J), 1 + rhoBall n z < R := by
    have hK : IsCompact (⋃ J, tsupport (φ J)) := isCompact_iUnion fun J ↦ (hφ J).2.1
    obtain ⟨m, hm, h⟩ := hK.exists_forall_le' (f := fun z ↦ -rhoBall n z) (a := 0)
      contDiff_rhoBall'.continuous.neg.continuousOn fun z hz ↦ by
        obtain ⟨J, hJ⟩ := Set.mem_iUnion.1 hz
        exact neg_pos.2 ((hφ J).2.2 hJ)
    exact ⟨1 - m / 2, by linarith, fun z hz ↦ by linarith [h z hz]⟩
  obtain ⟨χ, hχ, hχ1⟩ := exists_cutoff (n := n) hR
  have hU : IsOpen {z | 1 + rhoBall n z < R} := isOpen_lt hc continuous_const
  set g : Form n := fun J z ↦ χ z * f J z
  have hg : ∀ J, IsTest (dom (rhoBall n)) (g J) := fun J ↦
    hχ.cutoff_mul isOpen_dom_ball (hf J)
  have hgf : ∀ J, EqOn (g J) (f J) {z | 1 + rhoBall n z < R} := fun J z hz ↦ by
    simp only [g]; rw [hχ1 z (le_of_lt hz), one_mul]
  have hφ0 : ∀ z, ¬ 1 + rhoBall n z < R → ∀ J, z ∉ tsupport (φ J) := fun z hz J hJ ↦
    hz (hK z (Set.mem_iUnion.2 ⟨J, hJ⟩))
  have hprop := prop31 (α := α) (isDefining_rhoBall n)
    (fun J ↦ ((hφ J).1.of_le (by simp)).contDiffOn) hg
  have e1 : ip (rhoBall n) α (dbar φ) f = ip (rhoBall n) α (dbar φ) g := by
    unfold ip
    congr 1
    refine setIntegral_congr_fun isOpen_dom_ball.measurableSet fun z _ ↦ ?_
    by_cases hz : 1 + rhoBall n z < R
    · simp only [density, hgf _ hz]
    · have : ∀ J, dbar φ J z = 0 := fun J ↦ Finset.sum_eq_zero fun j _ ↦ by
        have h0 : EqOn (φ (J.erase j)) 0 (tsupport (φ (J.erase j)))ᶜ := fun w hw ↦
          image_eq_zero_of_notMem_tsupport hw
        rw [dzbar_eqOn (isClosed_tsupport _).isOpen_compl h0 j (hφ0 z hz _)]
        simp [dzbar]
      exact (density_eq_zero (.inl this)).trans (density_eq_zero (.inl this)).symm
  rw [e1, hprop, dbarStar_rhoBall, ip, setIntegral_congr_fun (g := 0)
    isOpen_dom_ball.measurableSet fun z hz' ↦ ?_]
  · simp
  by_cases hz : 1 + rhoBall n z < R
  · refine density_eq_zero (.inr fun J ↦ ?_)
    rw [← h J z hz']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dz_eqOn hU (hgf _) _ hz, hgf _ hz]
  · exact density_eq_zero (.inl fun J ↦ image_eq_zero_of_notMem_tsupport (hφ0 z hz J))

/-! ### The counterexample -/

/-- **Remark 2**: for `0 < α < 1` Proposition 3.4 fails in every degree `#Q ≥ 1`: there is a closed
form `f ∈ L²_α` with `∂̄*_α f = 0` weakly, not orthogonal to `𝒦_α` and not in the domain of the von
Neumann adjoint with `∂̄*_α f = 0`. -/
theorem remark2_sharp_finset (hα0 : 0 < α) (hα1 : α < 1) (hQ : Q.Nonempty) : ∃ f : Form n,
    IsDegree #Q f ∧ IsClosedL2 (rhoBall n) α f ∧
      (∀ φ : Form n, (∀ J, IsTest (dom (rhoBall n)) (φ J)) →
        ip (rhoBall n) α φ 0 = ip (rhoBall n) α (dbar φ) f) ∧
      ¬ IsCoclosedL2 (rhoBall n) α f ∧ ¬ IsAdjointDbar (rhoBall n) α f 0 := by
  have hρ := isDefining_rhoBall n
  obtain ⟨F, hF, hF0, ode, C, hC⟩ := exists_radial n #Q hα0 hα1
  have hu := memL2_radialForm (Q := Q) hα0 hF fun s hs ↦ (hC s hs).1
  have hf := memL2_radialDbar (Q := Q) hα0 hα1 hF hC
  have huf : IsWeakDbar (dom (rhoBall n)) (radialForm F Q) (radialDbar F Q) :=
    (IsWeakDbar.of_contDiffOn isOpen_dom_ball fun J ↦
      (contDiffOn_radialForm hF J).of_le (by simp)).congr_ae (fun _ ↦ .rfl) fun J ↦
        (ae_restrict_iff' isOpen_dom_ball.measurableSet).2
          (.of_forall fun z hz ↦ dbar_radialForm hF hz J)
  have h0 : ∀ φ : Form n, ip (rhoBall n) α φ 0 = 0 := fun φ ↦ by
    rw [ip, setIntegral_congr_fun (g := 0) isOpen_dom_ball.measurableSet fun z _ ↦
      density_eq_zero (.inr fun J ↦ rfl)]
    simp
  have hne : ip (rhoBall n) α (radialDbar F Q) (radialDbar F Q) ≠ 0 := fun h ↦ by
    have hae := ae_eq_zero_of_ip_self hρ hα0 hf h Q
    have := Measure.eqOn_open_of_ae_eq hae isOpen_dom_ball
      (contDiffOn_radialDbar hF Q).continuousOn continuousOn_const zero_mem_dom_rhoBall
    have hr : 1 + rhoBall n 0 = 0 := by simp [rhoBall]
    rw [radialDbar, hr, hF0] at this
    simp [wedge, basisForm, hQ.ne_empty] at this
  refine ⟨radialDbar F Q, fun J hJ ↦ ?_, ⟨hf, huf.isWeakDbar_zero⟩,
    fun φ hφ ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · ext z
    have : J ≠ Q := fun e ↦ hJ (by rw [e])
    rw [radialDbar, wedge_coneForm_eq_zero hJ, basisForm, Pi.single_eq_of_ne this]
    simp
  · rw [h0, ip_dbar_eq_zero (fun J ↦ contDiffOn_radialDbar hF J)
      (fun J z hz ↦ dbarStarBall_radialDbar hF ode hz J) hφ]
  · exact hne (h.2 _ ⟨hf, huf.isWeakDbar_zero⟩)
  · exact hne ((h.2.2 _ _ hu hf huf).symm.trans (h0 _))

/-- **Remark 2**, sharpness of the hypothesis `1 ≤ α` of Proposition 3.4. This holds for all
`1 ≤ q ≤ n`, so the guess (3.7) of the paper is false (NOTEBOOK N-37). -/
theorem remark2_sharp (hα0 : 0 < α) (hα1 : α < 1) {q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) :
    ∃ f : Form n, IsDegree q f ∧ IsClosedL2 (rhoBall n) α f ∧
      (∀ φ : Form n, (∀ J, IsTest (dom (rhoBall n)) (φ J)) →
        ip (rhoBall n) α φ 0 = ip (rhoBall n) α (dbar φ) f) ∧
      ¬ IsCoclosedL2 (rhoBall n) α f ∧ ¬ IsAdjointDbar (rhoBall n) α f 0 := by
  obtain ⟨Q, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := q) (by simpa using hqn)
  exact remark2_sharp_finset hα0 hα1 (Finset.card_pos.1 hq)

end CH
