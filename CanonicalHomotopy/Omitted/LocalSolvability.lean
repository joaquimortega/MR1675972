/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
import CanonicalHomotopy.Solvability
import CanonicalHomotopy.SolvabilityB.Twist
import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion

/-!
# Theorem 2.2 for forms in `L²_loc`

Every closed form that is locally in `L²` is `∂̄u` with `u` locally in `L²`, on every domain
`{ρ < 0}` with a strictly plurisubharmonic defining function; see
`blueprint/M16_Omitted.md`, part A.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ}

/-- A form of `L²_α` is in `L²` on the compact subsets of `D`. -/
private theorem memLp_compact_of_memL2 (hρ : IsDefining ρ) {u : Form n} (hu : MemL2 ρ α u)
    (J : Finset (Fin n)) {K : Set (Fin n → ℂ)} (hKD : K ⊆ dom ρ) (hK : IsCompact K) :
    MemLp (u J) 2 (volume.restrict K) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_density_bounds hρ
  have hm : AEStronglyMeasurable (u J) (volume.restrict K) :=
    (hu.aestronglyMeasurable J).mono_measure (Measure.restrict_mono hKD le_rfl)
  have hw : ContinuousOn (fun z ↦ ((-ρ z) ^ α)⁻¹) K :=
    ((hρ.contDiff.continuous.neg.continuousOn).rpow_const fun z hz ↦
      Or.inl (neg_pos.2 (hKD hz)).ne').inv₀ fun z hz ↦
        (Real.rpow_pos_of_pos (neg_pos.2 (hKD hz)) α).ne'
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi : IntegrableOn (fun z ↦ M * c⁻¹ * ‖density ρ α u u z‖) K :=
    (hu.integrable.mono_set hKD).norm.const_mul _
  refine Integrable.mono' hi (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hz0 : 0 < -ρ z := neg_pos.2 (hKD hz)
  have hp := Real.rpow_pos_of_pos hz0 α
  have h1 : (-ρ z) ^ α * ‖u J z‖ ^ 2 ≤ model ρ α z (u · z) := by
    have e : (-ρ z) ^ α = (-ρ z) ^ (α - 1) * -ρ z := by
      rw [← Real.rpow_add_one hz0.ne', sub_add_cancel]
    rw [model, e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hz0.le _)
    refine le_add_of_le_of_nonneg ?_ (normSum_nonneg _)
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun I ↦ ‖u I z‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)) hz0.le
  have h2 : ‖u J z‖ ^ 2 ≤ ((-ρ z) ^ α)⁻¹ * (c⁻¹ * ‖density ρ α u u z‖) := by
    rw [le_inv_mul_iff₀ hp, le_inv_mul_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans (h α z (hKD hz) u).1
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM z hz))
    (mul_nonneg (inv_nonneg.2 hc.le) (norm_nonneg _)))

/-- A multiple `Ψ = -a log(-ρ)` of the exhaustion has `i∂∂̄Ψ ≥ i∂∂̄|z|²` on `D`. -/
private theorem exists_le_levi_logWeight (hρ : IsDefining ρ) : ∃ a T : ℝ, 0 < a ∧ 0 < T ∧
    (∀ z ∈ dom ρ, -ρ z ≤ T) ∧ ∀ z ∈ dom ρ, ∀ v : Finset (Fin n) → ℂ,
      ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi (logWeight ρ a) z v := by
  obtain ⟨c, hc, hl⟩ := exists_le_levi hρ
  obtain ⟨T, hT0, hT⟩ := exists_neg_rho_le hρ
  refine ⟨T / c, T, div_pos hT0 hc, hT0, fun z hz ↦ hT z (subset_closure hz), fun z hz v ↦ ?_⟩
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have h2 : ContDiffAt ℝ 2 ρ z := hρ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := hl z (subset_closure hz) v
  have h0 : 0 ≤ ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  rw [levi_logWeight h2 hz]
  calc ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 = T / c * (T⁻¹ * (c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2)) := by
        field_simp
    _ ≤ T / c * ((-ρ z)⁻¹ * levi ρ z v) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_pos hT0 hc).le
        exact mul_le_mul (inv_anti₀ hz0 (hT z (subset_closure hz))) h1
          (mul_nonneg hc.le h0) (inv_nonneg.2 hz0.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (normSum_nonneg _))) (div_pos hT0 hc).le

/-- Composing with a convex function of slope at least `1` does not decrease the curvature. -/
private theorem levi_le_levi_comp {χ : ℝ → ℝ} {Ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hχ : ContDiffAt ℝ 2 χ (Ψ z)) (hΨ : ContDiffAt ℝ 2 Ψ z) (h1 : 1 ≤ deriv χ (Ψ z))
    (h2 : 0 ≤ iteratedDeriv 2 χ (Ψ z))
    (h0 : ∀ w : Fin n → ℂ, 0 ≤ (TauCeti.leviForm Ψ z w w).re) (v : Finset (Fin n) → ℂ) :
    levi Ψ z v ≤ levi (fun y ↦ χ (Ψ y)) z v := by
  have hc : ContDiffAt ℝ 2 (fun y ↦ χ (Ψ y)) z := hχ.comp z hΨ
  have e (φ : (Fin n → ℂ) → ℝ) (h : ContDiffAt ℝ 2 φ z) :
      levi φ z v = ∑ K, (TauCeti.leviForm φ z (slice v K) (slice v K)).re := by
    simp only [levi, Complex.re_sum, leviForm_self_eq_sum h]
  rw [e Ψ hΨ, e _ hc]
  refine sum_le_sum fun K _ ↦ ?_
  rw [Twisted.re_leviForm_comp hχ hΨ]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (h0 _) h1)
    (mul_nonneg h2 (sq_nonneg _))

/-- Cauchy–Schwarz for a form of degree `q + 1`. -/
private theorem sq_norm_pairing_le_of_degree {q : ℕ} (x v : Finset (Fin n) → ℂ)
    (hx : ∀ J, #J ≠ q + 1 → x J = 0) :
    ‖∑ J, x J * conj (v J)‖ ^ 2 ≤ normSum x * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 := by
  set w : Finset (Fin n) → ℝ := fun J ↦ if #J = q + 1 then ‖v J‖ else 0
  have h : ‖∑ J, x J * conj (v J)‖ ≤ ∑ J, ‖x J‖ * w J := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun J _ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    by_cases hJ : #J = q + 1
    · simp only [w, ite_eq_left hJ]
    · simp [hx J hJ]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun J _ ↦ ?_) (normSum_nonneg _)
  simp only [w]
  split_ifs with hJ
  · exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hJ ▸ Nat.le_add_left 1 q)
  · rw [zero_pow two_ne_zero]; positivity

/-- `e^{-1 - log(1 + 2^k x)} x ≤ 2^{-k}`. -/
private theorem exp_neg_mul_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(1 + Real.log (1 + 2 ^ k * x))) * x ≤ (1 / 2) ^ k := by
  have h0 : 0 < 1 + 2 ^ k * x := by positivity
  have h1 : Real.exp (-(1 + Real.log (1 + 2 ^ k * x))) ≤ (1 + 2 ^ k * x)⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 h0), Real.exp_le_exp, Real.log_inv]
    linarith
  refine (mul_le_mul_of_nonneg_right h1 hx).trans ?_
  rw [one_div_pow, one_div, inv_mul_le_iff₀ h0, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- A form in `L²(e^{-φ})`, `φ` continuous on `U`, is in `L²` on the compact subsets of `U`. -/
private theorem memLp_of_weighted {U : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ} {u : Form n}
    (hφ : ContinuousOn φ U) (hu : ∀ J, AEStronglyMeasurable (u J) (volume.restrict U))
    (hi : IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) U) (J : Finset (Fin n))
    {K : Set (Fin n → ℂ)} (hKU : K ⊆ U) (hK : IsCompact K) :
    MemLp (u J) 2 (volume.restrict K) := by
  have hm : AEStronglyMeasurable (u J) (volume.restrict K) :=
    (hu J).mono_measure (Measure.restrict_mono hKU le_rfl)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hφ.mono hKU)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine Integrable.mono' ((hi.mono_set hKU).const_mul (Real.exp B)) (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have h1 : ‖u J z‖ ^ 2 ≤ normSum (u · z) := single_le_sum (f := fun I ↦ ‖u I z‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ J)
  have h2 : 1 ≤ Real.exp B * Real.exp (-φ z) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [(le_abs_self _).trans (hB z hz)]
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_left_comm]
  exact h1.trans (le_mul_of_one_le_right (normSum_nonneg _) h2)

/-- The integral of `g e^{-h}` over a set where `h ≥ 1 + log(1 + 2^k ∫_S g)` is at most
`2^{-k}`. -/
private theorem lintegral_shell_le {B S : Set (Fin n → ℂ)} {g h : (Fin n → ℂ) → ℝ}
    (hBm : MeasurableSet B) (hsub : B ⊆ S) (hg0 : ∀ z, 0 ≤ g z) (hg : IntegrableOn g S) (k : ℕ)
    (hge : ∀ z ∈ B, 1 + Real.log (1 + 2 ^ k * ∫ y in S, g y) ≤ h z) :
    ∫⁻ z in B, ENNReal.ofReal (g z * Real.exp (-h z)) ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
  set I := ∫ y in S, g y
  have hI0 : 0 ≤ I := integral_nonneg fun z ↦ hg0 z
  set M := 1 + Real.log (1 + 2 ^ k * I)
  calc ∫⁻ z in B, ENNReal.ofReal (g z * Real.exp (-h z))
      ≤ ∫⁻ z in B, ENNReal.ofReal (Real.exp (-M)) * ENNReal.ofReal (g z) := by
        refine setLIntegral_mono_ae' hBm (Filter.Eventually.of_forall fun z hz ↦ ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm (Real.exp _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (neg_le_neg (hge z hz))) (hg0 z))
    _ ≤ ENNReal.ofReal (Real.exp (-M)) * ENNReal.ofReal I := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg0)]
        exact mul_le_mul_right (lintegral_mono_set hsub) _
    _ ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (exp_neg_mul_le k hI0)

/-- A weight that grows fast enough makes a function, integrable on each sublevel set of the
exhaustion `Ψ`, integrable on the whole of `U`. -/
private theorem exists_weight {U : Set (Fin n → ℂ)} {Ψ g : (Fin n → ℂ) → ℝ} {k₀ : ℝ}
    (hU : IsOpen U) (hΨ : ContinuousOn Ψ U) (hmin : ∀ z ∈ U, k₀ + 1 ≤ Ψ z)
    (hg0 : ∀ z, 0 ≤ g z) (hgm : AEStronglyMeasurable g (volume.restrict U))
    (hg : ∀ s : ℝ, IntegrableOn g {z ∈ U | Ψ z ≤ s}) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z ∈ U, 1 ≤ deriv χ (Ψ z)) ∧
      (∀ t, 0 ≤ iteratedDeriv 2 χ t) ∧
      IntegrableOn (fun z ↦ g z * Real.exp (-χ (Ψ z))) U := by
  set I : ℕ → ℝ := fun k ↦ ∫ z in {z ∈ U | Ψ z ≤ k₀ + k + 2}, g z
  have hI0 (k) : 0 ≤ I k := integral_nonneg fun z ↦ hg0 z
  set M : ℕ → ℝ := fun k ↦ 1 + Real.log (1 + 2 ^ k * I k)
  have hM (k) : 1 ≤ M k := le_add_of_nonneg_right
    (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) (hI0 k))))
  obtain ⟨χ, hχ, -, hpos, hge⟩ := Complex.exists_smooth_convex_ramp_ge k₀ M
  have hd (z) (hz : z ∈ U) : 1 ≤ deriv χ (Ψ z) :=
    (hM 0).trans (hge 0 _ (by simpa using hmin z hz)).2
  refine ⟨χ, hχ, hd, fun t ↦ (hpos t).2.2, ?_, ?_⟩
  · exact hgm.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((hχ.continuous.comp_continuousOn hΨ).neg.aestronglyMeasurable hU.measurableSet))
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z ↦
    mul_nonneg (hg0 z) (Real.exp_nonneg _))]
  set B : ℕ → Set (Fin n → ℂ) := fun k ↦ {z ∈ U | k₀ + k + 1 ≤ Ψ z ∧ Ψ z ≤ k₀ + k + 2}
  have hcov : U ⊆ ⋃ k, B k := fun z hz ↦ by
    have h0 : 0 ≤ Ψ z - (k₀ + 1) := sub_nonneg.2 (hmin z hz)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (Ψ z - (k₀ + 1))
    exact mem_iUnion.2 ⟨⌊Ψ z - (k₀ + 1)⌋₊, hz, by linarith, by linarith⟩
  have hB (k) : ∫⁻ z in B k, ENNReal.ofReal (g z * Real.exp (-χ (Ψ z))) ≤
      ENNReal.ofReal ((1 / 2) ^ k) := by
    have h := hΨ.isOpen_inter_preimage hU
      (isClosed_Icc (a := k₀ + k + 1) (b := k₀ + k + 2)).isOpen_compl
    have e : B k = U \ (U ∩ Ψ ⁻¹' (Icc (k₀ + k + 1) (k₀ + k + 2))ᶜ) := by
      rw [sdiff_self_inter, preimage_compl, sdiff_compl]; rfl
    refine lintegral_shell_le (B := B k) (S := {z ∈ U | Ψ z ≤ k₀ + k + 2}) ?_
      (fun z hz ↦ ⟨hz.1, hz.2.2⟩)
      hg0 (hg _) k fun z hz ↦ (hge k _ hz.2.1).1
    rw [e]
    exact hU.measurableSet.diff h.measurableSet
  calc ∫⁻ z in U, ENNReal.ofReal (g z * Real.exp (-χ (Ψ z)))
      ≤ ∑' k, ∫⁻ z in B k, ENNReal.ofReal (g z * Real.exp (-χ (Ψ z))) :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ k) := tsum_le_tsum hB
    _ < ⊤ := summable_geometric_two.tsum_ofReal_lt_top

/-- `|u|² e^{-φ}` is integrable if `u ∈ L²` and `φ` is bounded and continuous. -/
private theorem integrableOn_normSum_mul_exp {V : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ}
    {u : Form n} {B : ℝ} (hV : MeasurableSet V) (hφ : ContinuousOn φ V)
    (hB : ∀ z ∈ V, |φ z| ≤ B) (hu : ∀ J, MemLp (u J) 2 (volume.restrict V)) :
    IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) V := by
  have hn : IntegrableOn (fun z ↦ normSum (u · z)) V :=
    integrable_finsetSum _ fun J _ ↦
      (memLp_two_iff_integrable_sq_norm (hu J).aestronglyMeasurable).1 (hu J)
  refine Integrable.mul_bdd (c := Real.exp B) hn
    (Real.continuous_exp.comp_aestronglyMeasurable (hφ.neg.aestronglyMeasurable hV)) ?_
  filter_upwards [ae_restrict_mem hV] with z hz
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact (neg_le_abs _).trans (hB z hz)

/-- The solution on `{ρ < -t}`, for a weight that is smooth on `D` and curved enough. -/
private theorem exists_solution_sublevel (hρ : IsDefining ρ) {q : ℕ} {f : Form n}
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ (dom ρ))
    (hlevi : ∀ z ∈ dom ρ, ∀ v : Finset (Fin n) → ℂ,
      ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi φ z v)
    (hfq : IsDegree (q + 1) f)
    (hf : ∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (f J) 2 (volume.restrict K))
    (hfc : IsWeakDbar (dom ρ) f 0)
    (hfi : IntegrableOn (fun z ↦ normSum (f · z) * Real.exp (-φ z)) (dom ρ))
    {t : ℝ} (ht : 0 < t) :
    ∃ u, IsDegree q u ∧ (∀ J, AEStronglyMeasurable (u J) (volume.restrict {z | ρ z < -t})) ∧
      IsWeakDbar {z | ρ z < -t} u f ∧
      IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) {z | ρ z < -t} ∧
      ∫ z in {z | ρ z < -t}, normSum (u · z) * Real.exp (-φ z) ≤
        2 * ∫ z in dom ρ, normSum (f · z) * Real.exp (-φ z) := by
  set V := {z | ρ z < -t}
  set K := {z | ρ z ≤ -t}
  have hKD : K ⊆ dom ρ := fun z (hz : ρ z ≤ -t) ↦ show ρ z < 0 by linarith
  have hVK : V ⊆ K := fun z (hz : ρ z < -t) ↦ le_of_lt hz
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hρ.contDiff.continuous continuous_const) (hρ.isBounded.subset hKD)
  have hVm : MeasurableSet V :=
    (isOpen_lt hρ.contDiff.continuous continuous_const).measurableSet
  obtain ⟨A, -, hex⟩ := exists_isPshExhaustion_sublevel hρ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.mono hKD)
  have hfV (J) : MemLp (f J) 2 (volume.restrict V) :=
    (hf J K hKD hK).mono_measure (Measure.restrict_mono hVK le_rfl)
  have hH : IntegrableOn (fun z ↦ normSum (f · z)) V :=
    integrable_finsetSum _ fun J _ ↦
      (memLp_two_iff_integrable_sq_norm (hfV J).aestronglyMeasurable).1 (hfV J)
  obtain ⟨u, huq, huL, hud, hle⟩ := exists_isWeakDbar_of_levi (U := V) (B := B) (φ := φ)
    (H := fun z ↦ normSum (f · z)) (hex t ht) (hφ.mono (hVK.trans hKD))
    (fun z hz ↦ hB z (hVK hz))
    (fun z hz v ↦ (sum_nonneg fun _ _ ↦ by positivity).trans (hlevi z (hKD (hVK hz)) v))
    hfq hfV (hfc.mono (hVK.trans hKD)) (fun z _ ↦ normSum_nonneg _) hH
    (fun z hz v ↦ (sq_norm_pairing_le_of_degree (q := q) _ v
      fun J hJ ↦ congrFun (hfq J hJ) z).trans
        (mul_le_mul_of_nonneg_left (hlevi z (hKD (hVK hz)) v) (normSum_nonneg _))) one_pos
  have hui := integrableOn_normSum_mul_exp (B := B) hVm (hφ.continuousOn.mono (hVK.trans hKD))
    (fun z hz ↦ hB z (hVK hz)) huL
  refine ⟨u, huq, fun J ↦ (huL J).aestronglyMeasurable, hud, hui, hle.trans ?_⟩
  rw [one_add_one_eq_two]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hfi (Filter.Eventually.of_forall
    fun z ↦ mul_nonneg (normSum_nonneg _) (Real.exp_nonneg _))
    (Filter.Eventually.of_forall (hVK.trans hKD))) zero_le_two

/-- The weight of part A: smooth on `D`, curved enough, and such that `∫ |f|² e^{-φ} < ∞`. -/
private theorem exists_weight_dom (hρ : IsDefining ρ) {f : Form n}
    (hf : ∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (f J) 2 (volume.restrict K))
    (hfm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) :
    ∃ φ : (Fin n → ℂ) → ℝ, ContDiffOn ℝ 2 φ (dom ρ) ∧
      (∀ z ∈ dom ρ, ∀ v : Finset (Fin n) → ℂ, ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi φ z v) ∧
      IntegrableOn (fun z ↦ normSum (f · z) * Real.exp (-φ z)) (dom ρ) := by
  obtain ⟨a, T, ha, -, hT, hlevi⟩ := exists_le_levi_logWeight hρ
  set Ψ := logWeight ρ a with hΨ
  have hΨc : ContDiffOn ℝ ∞ Ψ (dom ρ) := contDiffOn_logWeight hρ.contDiff a fun _ hz ↦ hz
  have hΨ2 (z) (hz : z ∈ dom ρ) : ContDiffAt ℝ 2 Ψ z :=
    (hΨc.contDiffAt ((isOpen_dom hρ).mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hmin (z) (hz : z ∈ dom ρ) : (-(a * Real.log T) - 1) + 1 ≤ Ψ z := by
    rw [sub_add_cancel, hΨ, logWeight, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (neg_pos.2 hz) (hT z hz)) ha.le
  have hsub (s : ℝ) : IntegrableOn (fun z ↦ normSum (f · z)) {z ∈ dom ρ | Ψ z ≤ s} := by
    set K := {z | ρ z ≤ -Real.exp (-s / a)}
    have hKD : K ⊆ dom ρ := fun z (hz : ρ z ≤ -Real.exp (-s / a)) ↦
      show ρ z < 0 by linarith [Real.exp_pos (-s / a)]
    have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hρ.contDiff.continuous continuous_const) (hρ.isBounded.subset hKD)
    have hi : IntegrableOn (fun z ↦ normSum (f · z)) K :=
      integrable_finsetSum _ fun J _ ↦
        (memLp_two_iff_integrable_sq_norm (hf J K hKD hK).aestronglyMeasurable).1 (hf J K hKD hK)
    refine hi.mono_set fun z hz ↦ ?_
    have h1 : Real.exp (-s / a) ≤ -ρ z := by
      rw [← Real.le_log_iff_exp_le (neg_pos.2 hz.1), div_le_iff₀ ha, neg_le, mul_comm]
      exact hz.2
    exact show ρ z ≤ -Real.exp (-s / a) by linarith
  have hgm : AEStronglyMeasurable (fun z ↦ normSum (f · z)) (volume.restrict (dom ρ)) :=
    aestronglyMeasurable_fun_sum univ fun J _ ↦ (hfm J).norm.pow 2
  obtain ⟨χ, hχ, hd, h2, hi⟩ := exists_weight (isOpen_dom hρ) hΨc.continuousOn hmin
    (fun z ↦ normSum_nonneg _) hgm hsub
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨fun z ↦ χ (Ψ z), hχ2.comp_contDiffOn
    (hΨc.of_le (WithTop.coe_le_coe.2 le_top)), fun z hz v ↦ ?_, hi⟩
  refine (hlevi z hz v).trans (levi_le_levi_comp hχ2.contDiffAt (hΨ2 z hz) (hd z hz) (h2 _)
    (fun w ↦ ?_) v)
  have h3 := Twisted.le_re_leviForm_of_le_levi (c := 0) (hΨ2 z hz)
    (fun v' ↦ by
      rw [zero_mul]
      exact (sum_nonneg fun _ _ ↦ by positivity).trans (hlevi z hz v')) w
  rwa [zero_mul] at h3

/-- Forms locally in `L²` have a solution of `∂̄u = f` that is locally in `L²`. -/
private theorem exists_solution_loc (hρ : IsDefining ρ) {q : ℕ} {f : Form n}
    (hfq : IsDegree (q + 1) f)
    (hf : ∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (f J) 2 (volume.restrict K))
    (hfc : IsWeakDbar (dom ρ) f 0) :
    ∃ u, IsDegree q u ∧ (∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (u J) 2 (volume.restrict K)) ∧
      IsWeakDbar (dom ρ) u f := by
  have hfl (J) : LocallyIntegrableOn (f J) (dom ρ) := by
    rw [locallyIntegrableOn_iff (isOpen_dom hρ).isLocallyClosed]
    intro K hKD hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (hf J K hKD hK).integrable one_le_two
  obtain ⟨φ, hφ, hlevi, hfi⟩ :=
    exists_weight_dom hρ hf fun J ↦ (hfl J).aestronglyMeasurable
  set s : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hs (k) : 0 < s k := by positivity
  choose u huq hum hud hui hle using fun k ↦
    exists_solution_sublevel hρ hφ hlevi hfq hf hfc hfi (hs k)
  have hVm : Monotone fun k ↦ {z | ρ z < -s k} := fun a b hab z (hz : ρ z < -s a) ↦ by
    have : s b ≤ s a := Nat.one_div_le_one_div hab
    change ρ z < -s b
    linarith
  have hVU : ⋃ k, {z | ρ z < -s k} = dom ρ := by
    refine subset_antisymm (iUnion_subset fun k z (hz : ρ z < -s k) ↦
      show ρ z < 0 by linarith [hs k]) fun z (hz : ρ z < 0) ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hz)
    exact mem_iUnion.2 ⟨k, show ρ z < -s k by simp only [s]; linarith⟩
  obtain ⟨w, hwq, hwm, hwd, hwi, -⟩ := exists_isWeakDbar_of_forall_nat (U := dom ρ)
    (V := fun k ↦ {z | ρ z < -s k}) (φ := φ) (f := f) (u := u) (q := q)
    (fun k ↦ isOpen_lt hρ.contDiff.continuous continuous_const) hVm hVU hφ.continuousOn
    hfl hum hui hle huq hud
  exact ⟨w, hwq, fun J K hKD hK ↦
    memLp_of_weighted hφ.continuousOn hwm hwi J hKD hK, hwd⟩

/-- **Theorem 2.2**, as stated in the paper: for `α > 0` every closed `f ∈ L²_loc` of degree `q + 1`
is `∂̄u` with `u ∈ L²_loc`, and `‖u‖²_α ≤ C ‖f‖²_{α+1}`, estimate (2.3), if the right side is
finite; `C` depends only on `ρ` and `α`. -/
theorem theorem22_loc (hρ : IsDefining ρ) (hα : 0 < α) : ∃ C : ℝ, ∀ q (f : Form n),
    IsDegree (q + 1) f →
    (∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (f J) 2 (volume.restrict K)) →
    IsWeakDbar (dom ρ) f 0 → ∃ u, IsDegree q u ∧
      (∀ J, ∀ K ⊆ dom ρ, IsCompact K → MemLp (u J) 2 (volume.restrict K)) ∧
      IsWeakDbar (dom ρ) u f ∧
      (MemL2 ρ (α + 1) f → MemL2 ρ α u ∧ (ip ρ α u u).re ≤ C * (ip ρ (α + 1) f f).re) := by
  obtain ⟨C, hC⟩ := theorem22 hρ hα
  refine ⟨C, fun q f hfq hf hfc ↦ ?_⟩
  by_cases h : MemL2 ρ (α + 1) f
  · obtain ⟨u, huq, huL, hud, hle⟩ := hC q f hfq ⟨h, hfc⟩
    exact ⟨u, huq, fun J K hKD hK ↦ memLp_compact_of_memL2 hρ huL J hKD hK, hud,
      fun _ ↦ ⟨huL, hle⟩⟩
  · obtain ⟨u, huq, huL, hud⟩ := exists_solution_loc hρ hfq hf hfc
    exact ⟨u, huq, huL, hud, fun h' ↦ absurd h' h⟩

end CH
