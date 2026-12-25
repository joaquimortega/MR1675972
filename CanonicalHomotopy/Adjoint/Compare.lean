/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Approx

/-!
# Comparison of the metric at nearby points

The norm of `L²_α` at a point is comparable to `t^{α-1}(t|f|² + |∂̄ρ∧f|²)`, `t = -ρ`; it changes by
a bounded factor under translations into the domain; multiplication by smooth functions and forms
(module M02, part 5; see `blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}

/-- The Euclidean norm squared of a form at a point. -/
noncomputable def normSum (x : Finset (Fin n) → ℂ) : ℝ := ∑ J, ‖x J‖ ^ 2

theorem normSum_nonneg (x : Finset (Fin n) → ℂ) : 0 ≤ normSum x :=
  sum_nonneg fun _ _ ↦ by positivity

theorem sq_norm_le_normSum (x : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ‖x J‖ ^ 2 ≤ normSum x :=
  single_le_sum (f := fun J ↦ ‖x J‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ J)

theorem normSum_smul (c : ℂ) (x : Finset (Fin n) → ℂ) : normSum (c • x) = ‖c‖ ^ 2 * normSum x := by
  simp [normSum, mul_pow, mul_sum]

theorem normSum_neg (x : Finset (Fin n) → ℂ) : normSum (-x) = normSum x := by simp [normSum]

theorem normSum_add_le (x y : Finset (Fin n) → ℂ) :
    normSum (x + y) ≤ 2 * normSum x + 2 * normSum y := by
  simp only [normSum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J _ ↦ ?_
  have h1 : ‖(x + y) J‖ ≤ ‖x J‖ + ‖y J‖ := norm_add_le _ _
  nlinarith [norm_nonneg ((x + y) J), sq_nonneg (‖x J‖ - ‖y J‖), norm_nonneg (x J),
    norm_nonneg (y J)]

theorem normSum_wedge_le {B : ℝ} (hB : 0 ≤ B) {b : Fin n → ℂ} (hb : ∀ j, ‖b j‖ ≤ B)
    (x : Finset (Fin n) → ℂ) :
    normSum (wedge b x) ≤ (∑ _J : Finset (Fin n), (n : ℝ) ^ 2) * B ^ 2 * normSum x := by
  have h1 (J) : ‖x J‖ ≤ √(normSum x) := Real.le_sqrt_of_sq_le (sq_norm_le_normSum x J)
  rw [mul_assoc, sum_mul, normSum]
  refine sum_le_sum fun J _ ↦ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_wedge_le hB hb h1 J) 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (normSum_nonneg x)]

/-- `2ⁿ det β |x|²_β`. -/
noncomputable def betaForm (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (x : Finset (Fin n) → ℂ) : ℂ :=
  2 ^ n * (betaMatrix ρ z).det * formInner (betaMatrix ρ z)⁻¹ x x

theorem betaForm_nonneg (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    (x : Finset (Fin n) → ℂ) : 0 ≤ betaForm ρ z x :=
  mul_nonneg (mul_nonneg (by positivity) (hρ.posDef z hz).det_pos.le)
    (formInner_self_nonneg (hρ.posDef z hz).inv.posSemidef x)

/-- Reduction to forms of norm one. -/
theorem exists_betaForm_eq_mul (z : Fin n → ℂ) {x : Finset (Fin n) → ℂ} (h0 : 0 < normSum x) :
    ∃ y, normSum y = 1 ∧ ‖betaForm ρ z x‖ = normSum x * ‖betaForm ρ z y‖ := by
  obtain ⟨s, hs2⟩ : ∃ s : ℂ, ‖s‖ ^ 2 = normSum x := ⟨((√(normSum x) : ℝ) : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0.le]⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow two_ne_zero] at hs2
    exact h0.ne hs2
  refine ⟨s⁻¹ • x, by rw [normSum_smul, norm_inv, inv_pow, hs2, inv_mul_cancel₀ h0.ne'], ?_⟩
  have hx : x = s • (s⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have h2 : betaForm ρ z x = s * conj s * betaForm ρ z (s⁻¹ • x) := by
    conv_lhs => rw [hx]
    rw [betaForm, betaForm, formInner_smul_left, formInner_smul_right]; ring
  rw [h2, norm_mul, norm_mul, RCLike.norm_conj, ← sq, hs2]

theorem isCompact_normSum_eq_one : IsCompact {x : Finset (Fin n) → ℂ | normSum x = 1} := by
  have hN : Continuous (normSum (n := n)) :=
    continuous_finsetSum _ fun J _ ↦ (continuous_apply J).norm.pow 2
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hN continuous_const)
    ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun x hx ↦ ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro J
  have h1 := sq_norm_le_normSum x J
  have h2 : normSum x = 1 := hx
  nlinarith [norm_nonneg (x J)]

theorem continuousAt_betaForm (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    (x : Finset (Fin n) → ℂ) :
    ContinuousAt (fun p : (Fin n → ℂ) × (Finset (Fin n) → ℂ) ↦ betaForm ρ p.1 p.2) (z, x) := by
  have hβ (j k) := (contDiffAt_betaMatrix (m := ∞)
    (hρ.contDiff.contDiffAt (x := z)) le_rfl j k)
  have hfst : Filter.Tendsto (Prod.fst : (Fin n → ℂ) × (Finset (Fin n) → ℂ) → _) (𝓝 (z, x))
    (𝓝 z) := continuous_fst.continuousAt
  have hsnd (J : Finset (Fin n)) : Filter.Tendsto
      (fun p : (Fin n → ℂ) × (Finset (Fin n) → ℂ) ↦ p.2 J) (𝓝 (z, x)) (𝓝 (x J)) :=
    ((continuous_apply J).comp continuous_snd).tendsto (z, x)
  simp only [betaForm, formInner_eq_sum]
  refine (tendsto_const_nhds.mul ((contDiffAt_det hβ).continuousAt.tendsto.comp hfst)).mul
    (tendsto_finsetSum _ fun I _ ↦ tendsto_finsetSum _ fun J _ ↦ ?_)
  exact (((contDiffAt_gramMatrix (contDiffAt_betaMatrix_inv hρ hz)
    I J).continuousAt.tendsto.comp hfst).mul (hsnd I)).mul
      ((Complex.continuous_conj.tendsto _).comp (hsnd J))

theorem exists_betaForm_bounds_of_eq_one (hρ : IsDefining ρ) : ∃ c K, 0 < c ∧ 0 < K ∧
    ∀ z ∈ closure (dom ρ), ∀ y, normSum y = 1 →
      c ≤ ‖betaForm ρ z y‖ ∧ ‖betaForm ρ z y‖ ≤ K := by
  have hS := (isCompact_closure_dom hρ).prod (isCompact_normSum_eq_one (n := n))
  have hF : ContinuousOn (fun p : (Fin n → ℂ) × (Finset (Fin n) → ℂ) ↦ ‖betaForm ρ p.1 p.2‖)
      (closure (dom ρ) ×ˢ {x | normSum x = 1}) := fun p hp ↦
    (continuousAt_betaForm hρ hp.1 p.2).norm.continuousWithinAt
  have hne : (closure (dom ρ) ×ˢ {x : Finset (Fin n) → ℂ | normSum x = 1}).Nonempty := by
    obtain ⟨z, hz⟩ := hρ.nonempty
    exact ⟨(z, Pi.single ∅ 1), subset_closure hz, by simp [normSum, Pi.single_apply, apply_ite]⟩
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hF
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨‖betaForm ρ p.1 p.2‖, max K 1, ?_, lt_max_of_lt_right one_pos, fun z hz y hy ↦ ?_⟩
  · refine norm_pos_iff.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (hρ.posDef _ hp.1).det_pos.ne') (formInner_self_pos (hρ.posDef _ hp.1).inv ?_).ne')
    intro h0
    have h1 : normSum p.2 = 1 := hp.2
    simp [h0, normSum] at h1
  · have hmem : (z, y) ∈ closure (dom ρ) ×ˢ {x : Finset (Fin n) → ℂ | normSum x = 1} := ⟨hz, hy⟩
    have h2 := hK (z, y) hmem
    have h3 := isMinOn_iff.1 hmin (z, y) hmem
    dsimp only at h2 h3
    rw [norm_norm] at h2
    exact ⟨h3, h2.trans (le_max_left K 1)⟩

/-- `2ⁿ det β |x|²_β` is comparable to `|x|²`, uniformly on the closure of `D`. -/
theorem exists_betaForm_bounds (hρ : IsDefining ρ) : ∃ c K, 0 < c ∧ 0 < K ∧
    ∀ z ∈ closure (dom ρ), ∀ x, c * normSum x ≤ ‖betaForm ρ z x‖ ∧
      ‖betaForm ρ z x‖ ≤ K * normSum x := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_betaForm_bounds_of_eq_one hρ
  refine ⟨c, K, hc, hK, fun z hz x ↦ ?_⟩
  rcases (normSum_nonneg x).eq_or_lt with h0 | h0
  · have hx : x = 0 := funext fun J ↦ by
      have h1 := sq_norm_le_normSum x J
      rw [← h0] at h1
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (by positivity)))
    subst hx
    simp [← h0, betaForm, formInner_eq_sum]
  · obtain ⟨y, hy, hG⟩ := exists_betaForm_eq_mul (ρ := ρ) z h0
    obtain ⟨h1, h2⟩ := h z hz y hy
    rw [hG, mul_comm c, mul_comm K]
    exact ⟨mul_le_mul_of_nonneg_left h1 h0.le, mul_le_mul_of_nonneg_left h2 h0.le⟩

/-- `t^{α-1} (t|x|² + |∂̄ρ∧x|²)`, `t = -ρ`. -/
noncomputable def model (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ)
    (x : Finset (Fin n) → ℂ) : ℝ :=
  (-ρ z) ^ (α - 1) * (-ρ z * normSum x + normSum (wedge (dbarRho ρ z) x))

/-- The norm of `L²_α` at a point is comparable to `model`. -/
theorem exists_density_bounds (hρ : IsDefining ρ) : ∃ c K, 0 < c ∧ 0 < K ∧
    ∀ α, ∀ z ∈ dom ρ, ∀ f : Form n, c * model ρ α z (f · z) ≤ ‖density ρ α f f z‖ ∧
      ‖density ρ α f f z‖ ≤ K * model ρ α z (f · z) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_betaForm_bounds hρ
  refine ⟨c, K, hc, hK, fun α z hz f ↦ ?_⟩
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have hzc := subset_closure hz
  obtain ⟨a, ha⟩ : ∃ a, a = betaForm ρ z (f · z) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = betaForm ρ z (wedge (dbarRho ρ z) (f · z)) := ⟨_, rfl⟩
  have ha' : ((‖a‖ : ℝ) : ℂ) = a := by
    rw [ha]; exact RCLike.norm_of_nonneg' (betaForm_nonneg hρ hzc _)
  have hb' : ((‖b‖ : ℝ) : ℂ) = b := by
    rw [hb]; exact RCLike.norm_of_nonneg' (betaForm_nonneg hρ hzc _)
  have hr : 0 ≤ (-ρ z) ^ (α - 1) := Real.rpow_nonneg hz0.le _
  have e : ‖density ρ α f f z‖ = (-ρ z) ^ (α - 1) * (-ρ z * ‖a‖ + ‖b‖) := by
    have e1 : density ρ α f f z = (((-ρ z) ^ (α - 1) * (-ρ z * ‖a‖ + ‖b‖) : ℝ) : ℂ) := by
      rw [density_eq hρ α f f hz, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
        ha', hb', ha, hb, betaForm, betaForm, Complex.ofReal_neg]
      ring
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr
      (add_nonneg (mul_nonneg hz0.le (norm_nonneg _)) (norm_nonneg _)))]
  obtain ⟨h1, h2⟩ := h z hzc (f · z)
  obtain ⟨h3, h4⟩ := h z hzc (wedge (dbarRho ρ z) (f · z))
  rw [← ha] at h1 h2
  rw [← hb] at h3 h4
  rw [e, model]
  constructor
  · have : -ρ z * (c * normSum (f · z)) + c * normSum (wedge (dbarRho ρ z) (f · z)) ≤
        -ρ z * ‖a‖ + ‖b‖ := add_le_add (mul_le_mul_of_nonneg_left h1 hz0.le) h3
    calc _ = (-ρ z) ^ (α - 1) * (-ρ z * (c * normSum (f · z)) +
          c * normSum (wedge (dbarRho ρ z) (f · z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hr
  · have : -ρ z * ‖a‖ + ‖b‖ ≤
        -ρ z * (K * normSum (f · z)) + K * normSum (wedge (dbarRho ρ z) (f · z)) :=
      add_le_add (mul_le_mul_of_nonneg_left h2 hz0.le) h4
    calc _ ≤ (-ρ z) ^ (α - 1) * (-ρ z * (K * normSum (f · z)) +
          K * normSum (wedge (dbarRho ρ z) (f · z))) := mul_le_mul_of_nonneg_left this hr
      _ = _ := by ring

/-! ### Translations -/

theorem exists_norm_dbarRho_sub_le (hρ : IsDefining ρ) : ∃ Λ, 0 ≤ Λ ∧
    ∀ z ∈ closure (dom ρ), ∀ w ∈ closure (dom ρ), ∀ j,
      ‖dbarRho ρ z j - dbarRho ρ w j‖ ≤ Λ * ‖z - w‖ := by
  have hc : ContDiff ℝ ∞ (dbarRho ρ) := contDiff_pi.2 (contDiff_dbarRho hρ.contDiff)
  obtain ⟨Λ, hΛ⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closure_dom hρ) (hc.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn
  refine ⟨Λ, Λ.coe_nonneg, fun z hz w hw j ↦ ?_⟩
  have h1 := hΛ.dist_le_mul z hz w hw
  rw [dist_eq_norm, dist_eq_norm] at h1
  exact (norm_le_pi_norm (dbarRho ρ z - dbarRho ρ w) j).trans h1

/-- `|a ∧ x|²` is controlled by `|b ∧ x|²` and `|x|²` when the coefficients of `a` and `b` differ
by at most `Λ L ε`, with `ε² ≤ T`. -/
private theorem normSum_wedge_le_of_close {a b : Fin n → ℂ} {Λ L ε T : ℝ} (hΛ0 : 0 ≤ Λ)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hab : ∀ j, ‖(a - b) j‖ ≤ Λ * (L * ε)) (hεT : ε ^ 2 ≤ T)
    (x : Finset (Fin n) → ℂ) :
    normSum (wedge a x) ≤ 2 * normSum (wedge b x) +
      2 * ((∑ _J : Finset (Fin n), (n : ℝ) ^ 2) * (Λ * L) ^ 2 * T) * normSum x := by
  set M : ℝ := ∑ _J : Finset (Fin n), (n : ℝ) ^ 2
  have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ by positivity
  have e : wedge a x = wedge b x + wedge (a - b) x := by rw [← add_wedge, add_sub_cancel]
  have h2 := normSum_wedge_le (B := Λ * (L * ε)) (by positivity) hab x
  have h3 : (Λ * (L * ε)) ^ 2 ≤ (Λ * L) ^ 2 * T := by
    calc _ = (Λ * L) ^ 2 * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hεT (by positivity)
  have h4 : M * (Λ * (L * ε)) ^ 2 * normSum x ≤ M * ((Λ * L) ^ 2 * T) * normSum x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hM) (normSum_nonneg x)
  rw [e]
  refine (normSum_add_le _ _).trans ?_
  linarith

/-- The norm of `L²_α` at `z` is bounded by the norm at a point `w` that is farther from the
boundary, if `|z - w|² = O(-ρ(w))`. -/
theorem exists_density_translate_le (hρ : IsDefining ρ) (hα : 1 ≤ α) {C L : ℝ} (hC : 0 ≤ C)
    (hL : 0 ≤ L) : ∃ K, 0 ≤ K ∧ ∀ z ∈ dom ρ, ∀ w ∈ dom ρ, ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖z - w‖ ≤ L * ε → -ρ z ≤ C * -ρ w → ε ≤ C * -ρ w → ∀ f g : Form n,
        (∀ J, f J z = g J w) → ‖density ρ α f f z‖ ≤ K * ‖density ρ α g g w‖ := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_density_bounds hρ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_norm_dbarRho_sub_le hρ
  set M : ℝ := ∑ _J : Finset (Fin n), (n : ℝ) ^ 2
  set A := C + 2 + 2 * M * (Λ * L) ^ 2 * C
  have hA : 0 ≤ A := by positivity
  refine ⟨K * (C ^ (α - 1) * A) / c, div_nonneg (mul_nonneg hK.le (mul_nonneg
    (Real.rpow_nonneg hC _) hA)) hc.le,
    fun z hz w hw ε hε hε1 hzw hT hεS f g hfg ↦ ?_⟩
  have hfg' : (f · z) = (g · w) := funext hfg
  set x := (g · w)
  have hT0 : 0 < -ρ z := neg_pos.2 hz
  have hS0 : 0 < -ρ w := neg_pos.2 hw
  set S := -ρ w
  set T := -ρ z
  have hN := normSum_nonneg x
  have hNa := normSum_nonneg (wedge (dbarRho ρ w) x)
  have h1 : normSum (wedge (dbarRho ρ z) x) ≤
      2 * normSum (wedge (dbarRho ρ w) x) + 2 * (M * (Λ * L) ^ 2 * (C * S)) * normSum x :=
    normSum_wedge_le_of_close hΛ0 hL hε (fun j ↦ (hΛ z (subset_closure hz) w
      (subset_closure hw) j).trans (mul_le_mul_of_nonneg_left hzw hΛ0)) (by nlinarith) x
  have hr : T ^ (α - 1) ≤ C ^ (α - 1) * S ^ (α - 1) := by
    rw [← Real.mul_rpow hC hS0.le]
    exact Real.rpow_le_rpow hT0.le hT (by linarith)
  have h5 : T * normSum x + normSum (wedge (dbarRho ρ z) x) ≤
      A * (S * normSum x + normSum (wedge (dbarRho ρ w) x)) := by
    have h6 : T * normSum x ≤ C * S * normSum x := mul_le_mul_of_nonneg_right hT hN
    have h7 : 0 ≤ 2 * (S * normSum x) := by positivity
    have h8 : 0 ≤ (C + 2 * M * (Λ * L) ^ 2 * C) * normSum (wedge (dbarRho ρ w) x) := by
      positivity
    calc _ ≤ C * S * normSum x + (2 * normSum (wedge (dbarRho ρ w) x) +
          2 * (M * (Λ * L) ^ 2 * (C * S)) * normSum x) := add_le_add h6 h1
      _ ≤ _ := by simp only [A]; linarith
  have h9 : model ρ α z x ≤ C ^ (α - 1) * A * model ρ α w x := by
    calc model ρ α z x ≤ (C ^ (α - 1) * S ^ (α - 1)) *
          (A * (S * normSum x + normSum (wedge (dbarRho ρ w) x))) :=
          mul_le_mul hr h5 (add_nonneg (by positivity) (normSum_nonneg _)) (by positivity)
      _ = _ := by rw [model]; ring
  have h10 := (h α z hz f).2
  have h11 := (h α w hw g).1
  rw [hfg'] at h10
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖density ρ α f f z‖ * c ≤ K * model ρ α z x * c := mul_le_mul_of_nonneg_right h10 hc.le
    _ ≤ K * (C ^ (α - 1) * A * model ρ α w x) * c := by gcongr
    _ = K * (C ^ (α - 1) * A) * (c * model ρ α w x) := by ring
    _ ≤ K * (C ^ (α - 1) * A) * ‖density ρ α g g w‖ :=
        mul_le_mul_of_nonneg_left h11 (by positivity)

/-! ### Multiplication by bounded functions and forms -/

theorem MemL2.mul_bounded (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {ζ : (Fin n → ℂ) → ℂ}
    (hm : AEStronglyMeasurable ζ (volume.restrict (dom ρ))) {C : ℝ}
    (hζ : ∀ z ∈ dom ρ, ‖ζ z‖ ≤ C) : MemL2 ρ α fun J z ↦ ζ z * u J z := by
  have hm' (J) := hm.mul (hu.aestronglyMeasurable J)
  refine ⟨hm', (hu.integrable.norm.const_mul (C ^ 2)).mono'
    (aestronglyMeasurable_density hρ α hm' hm') ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  have e : density ρ α (fun J z ↦ ζ z * u J z) (fun J z ↦ ζ z * u J z) z =
      ζ z * conj (ζ z) * density ρ α u u z := by
    simp only [density_eq_sum, map_mul, mul_sum]
    exact sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ by ring
  rw [e, norm_mul, norm_mul, RCLike.norm_conj, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hζ z hz) 2) (norm_nonneg _)

theorem MemL2.wedge_bounded (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {b : Fin n → (Fin n → ℂ) → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (b j) (volume.restrict (dom ρ))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ z ∈ dom ρ, ‖b j z‖ ≤ C) :
    MemL2 ρ α fun J z ↦ wedge (b · z) (u · z) J := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_density_bounds hρ
  set M : ℝ := (∑ _J : Finset (Fin n), (n : ℝ) ^ 2) * C ^ 2
  have hM : 0 ≤ M := mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hm' (J : Finset (Fin n)) : AEStronglyMeasurable (fun z ↦ wedge (b · z) (u · z) J)
      (volume.restrict (dom ρ)) := by
    simp only [wedge]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((hm j).const_mul _).mul (hu.aestronglyMeasurable _)
  refine ⟨hm', (hu.integrable.norm.const_mul (K * M / c)).mono'
    (aestronglyMeasurable_density hρ α hm' hm') ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have hr : 0 ≤ (-ρ z) ^ (α - 1) := Real.rpow_nonneg hz0.le _
  have h1 := (h α z hz fun J z ↦ wedge (b · z) (u · z) J).2
  have h2 := (h α z hz u).1
  have h3 : model ρ α z (fun J ↦ wedge (b · z) (u · z) J) ≤ M * model ρ α z (u · z) := by
    have h4 := normSum_wedge_le hC (fun j ↦ hb j z hz) (u · z)
    have h5 : normSum (wedge (dbarRho ρ z) (wedge (b · z) (u · z))) ≤
        M * normSum (wedge (dbarRho ρ z) (u · z)) := by
      rw [wedge_wedge, normSum_neg]
      exact normSum_wedge_le hC (fun j ↦ hb j z hz) _
    calc _ ≤ (-ρ z) ^ (α - 1) * (-ρ z * (M * normSum (u · z)) +
          M * normSum (wedge (dbarRho ρ z) (u · z))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4 hz0.le) h5) hr
      _ = _ := by rw [model]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc _ ≤ K * (M * model ρ α z (u · z)) * c := by
        refine mul_le_mul_of_nonneg_right (h1.trans ?_) hc.le
        exact mul_le_mul_of_nonneg_left h3 hK.le
    _ = K * M * (c * model ρ α z (u · z)) := by ring
    _ ≤ K * M * ‖density ρ α u u z‖ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hK.le hM)

/-- The Leibniz rule for the weak `∂̄` and a function that is smooth on `D` only. -/
theorem IsWeakDbar.contDiffOn_mul (hD : IsOpen D) (h : IsWeakDbar D u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) D) (hv : ∀ J, LocallyIntegrableOn (v J) D)
    {ζ : (Fin n → ℂ) → ℂ} (hζ : ContDiffOn ℝ ∞ ζ D) :
    IsWeakDbar D (fun J z ↦ ζ z * u J z)
      (fun J z ↦ ζ z * v J z + wedge (dzbar · ζ z) (u · z) J) := by
  intro φ hφ J
  have hφζ : IsTest D fun z ↦ ζ z * φ z := hφ.mul_contDiffOn hD hζ
  have hφj (j : Fin n) : IsTest D fun z ↦ dzbar j ζ z * φ z :=
    hφ.mul_contDiffOn hD (contDiffOn_dzbar hD hζ (by simp))
  have hφj' (j : Fin n) : IsTest D fun z ↦ ζ z * dzbar j φ z :=
    (hφ.dzbar j).mul_contDiffOn hD hζ
  have hd (j : Fin n) : EqOn (dzbar j fun z ↦ ζ z * φ z)
      (fun z ↦ dzbar j ζ z * φ z + ζ z * dzbar j φ z) D := fun z hz ↦
    dzbar_mul ((hζ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp))
      (hφ.1.differentiable (by simp) z)
  have i1 := integrableOn_mul_isTest hD (hv J) hφζ
  have i2 (j : Fin n) (K) := integrableOn_mul_isTest hD (hu K) (hφj j)
  have i3 (j : Fin n) (K) := integrableOn_mul_isTest hD (hu K) (hφj' j)
  have h1 := h _ hφζ J
  have hd' (j : Fin n) : ∫ z in D, u (J.erase j) z * dzbar j (fun z ↦ ζ z * φ z) z =
      (∫ z in D, u (J.erase j) z * (dzbar j ζ z * φ z)) +
        ∫ z in D, u (J.erase j) z * (ζ z * dzbar j φ z) := by
    rw [← integral_add (i2 j _) (i3 j _)]
    refine setIntegral_congr_fun hD.measurableSet fun z hz ↦ ?_
    simp only [hd j hz, mul_add]
  simp only [hd'] at h1
  have e : ∀ z, (ζ z * v J z + wedge (dzbar · ζ z) (u · z) J) * φ z = v J z * (ζ z * φ z) +
      ∑ j ∈ J, sgn j J * (u (J.erase j) z * (dzbar j ζ z * φ z)) := by
    intro z
    rw [wedge, add_mul, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_add i1 (integrable_finsetSum _ fun j _ ↦ (i2 j _).const_mul _),
    integral_finsetSum _ fun j _ ↦ (i2 j _).const_mul _, h1, ← sub_eq_zero]
  simp only [integral_const_mul]
  rw [← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun j _ ↦ ?_
  have e2 : ∫ z in D, ζ z * u (J.erase j) z * dzbar j φ z =
      ∫ z in D, u (J.erase j) z * (ζ z * dzbar j φ z) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  rw [e2]
  ring

end CH
