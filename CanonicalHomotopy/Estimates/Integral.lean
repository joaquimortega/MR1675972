/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex

/-!
# An integral over the ball (task T3)

`∫ s^{ℓ-1} |A|^{-(n+ℓ+c)} d^{1-2n} dm(z) ≤ C r^{-c}` for `ℓ, c > 0`, with `ℓ C` bounded as
`ℓ → 0`.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ} {ζ z : Fin n → ℂ}

/-! ### Inequalities for `Γ` -/

/-- Log-convexity: with a fixed sum the product is largest at the ends. -/
theorem Gamma_add_mul_Gamma_add_le {x ℓ c : ℝ} (hx : 0 < x) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) :
    Real.Gamma (x + ℓ) * Real.Gamma (x + c) ≤ Real.Gamma x * Real.Gamma (x + (ℓ + c)) := by
  rcases eq_or_lt_of_le (add_nonneg hℓ hc) with h0 | h0
  · obtain rfl : ℓ = 0 := by linarith
    obtain rfl : c = 0 := by linarith
    simp
  have hy : 0 < x + (ℓ + c) := by linarith
  set θ : ℝ := c / (ℓ + c)
  have hθ0 : 0 ≤ θ := div_nonneg hc h0.le
  have hθ1 : θ ≤ 1 := (div_le_one h0).2 (by linarith)
  have hθc : θ * (ℓ + c) = c := div_mul_cancel₀ c h0.ne'
  have h1 := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
    hθ0 (sub_nonneg.2 hθ1) (by ring)
  have h2 := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy)
    (sub_nonneg.2 hθ1) hθ0 (by ring)
  have e1 : θ * x + (1 - θ) * (x + (ℓ + c)) = x + ℓ := by linear_combination -hθc
  have e2 : (1 - θ) * x + θ * (x + (ℓ + c)) = x + c := by linear_combination hθc
  simp only [Function.comp_apply, smul_eq_mul] at h1 h2
  rw [e1] at h1
  rw [e2] at h2
  have hX := Real.Gamma_pos_of_pos hx
  have hY := Real.Gamma_pos_of_pos hy
  have hA := Real.Gamma_pos_of_pos (by linarith : 0 < x + ℓ)
  have hB := Real.Gamma_pos_of_pos (by linarith : 0 < x + c)
  rw [← Real.log_le_log_iff (mul_pos hA hB) (mul_pos hX hY), Real.log_mul hA.ne' hB.ne',
    Real.log_mul hX.ne' hY.ne']
  linarith

/-- Log-convexity at the midpoint. -/
theorem Gamma_sq_le {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y = 2 * a) :
    Real.Gamma a ^ 2 ≤ Real.Gamma x * Real.Gamma y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [mul_comm]
    exact this hy hx (by linarith) (le_of_not_ge hxy)
  have h1 := Gamma_add_mul_Gamma_add_le (x := x) (ℓ := a - x) (c := a - x) hx
    (by linarith) (by linarith)
  rwa [add_sub_cancel, ← sq, show x + (a - x + (a - x)) = y by linarith] at h1

theorem tendsto_Gamma_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ Real.Gamma (k + a) / (Real.Gamma k * (k : ℝ) ^ a)) atTop (𝓝 1) := by
  have h0 : ∀ᶠ x : ℝ in atTop, Real.Gamma (x + 1) / Real.Gamma (x + a) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith))).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one h0).1
    (Real.isEquivalent_Gamma_add_one_div_Gamma_add a).symm
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 := (Real.Gamma_pos_of_pos hk').ne'
  have h2 := (Real.Gamma_pos_of_pos (add_pos hk' ha)).ne'
  have h3 := (Real.rpow_pos_of_pos hk' a).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [Real.Gamma_add_one hk'.ne', Real.rpow_sub hk', Real.rpow_one]
  field_simp

/-- The terms of the series for the constant, without the factor that depends on `ℓ`. -/
theorem summable_gamma_series (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    Summable fun k : ℕ ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
      (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0 : ℝ) < n - 1 / 2 := by linarith
  have hb : (0 : ℝ) < (n + L) / 2 := by linarith
  set R : ℝ → ℕ → ℝ := fun a k ↦ Real.Gamma (k + a) / (Real.Gamma k * (k : ℝ) ^ a)
  set G : ℕ → ℝ := fun k ↦
    R (n - 1 / 2) k * R L k / R ((n + L) / 2) k ^ 2 / Real.Gamma (n - 1 / 2) with hG
  have hlim : Tendsto G atTop (𝓝 (1 * 1 / 1 ^ 2 / Real.Gamma (n - 1 / 2))) :=
    (((tendsto_Gamma_ratio ha).mul (tendsto_Gamma_ratio hL)).div
      ((tendsto_Gamma_ratio hb).pow 2) (by norm_num)).div_const _
  have hO : (fun k : ℕ ↦ G k * (k : ℝ) ^ (-(3 / 2) : ℝ)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2) : ℝ) := by
    simpa using (hlim.isBigO_one ℝ).mul
      (Asymptotics.isBigO_refl (fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2) : ℝ)) atTop)
  refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num)) (hO.congr' ?_ .rfl)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hΓ := Real.Gamma_pos_of_pos hk'
  have h1 : (k.factorial : ℝ) = k * Real.Gamma k := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hk'.ne']
  have h2 : (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) =
      Real.Gamma (k + (n - 1 / 2)) / Real.Gamma (n - 1 / 2) := by
    rw [add_comm (k : ℝ), Gamma_add_nat ha, mul_div_cancel_right₀ _
      (Real.Gamma_pos_of_pos ha).ne']
  have h3 : ∀ a : ℝ, 0 < a → Real.Gamma (k + a) = R a k * (Real.Gamma k * (k : ℝ) ^ a) :=
    fun a _ ↦ (div_mul_cancel₀ _ (mul_pos hΓ (Real.rpow_pos_of_pos hk' a)).ne').symm
  have h4 : ∀ a : ℝ, 0 < a → R a k ≠ 0 := fun a ha ↦
    (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos hΓ (Real.rpow_pos_of_pos hk' a))).ne'
  have h5 : (k : ℝ) ^ (-(3 / 2) : ℝ) * ((k : ℝ) * ((k : ℝ) ^ ((n + L) / 2)) ^ 2) =
      (k : ℝ) ^ (n - 1 / 2 : ℝ) * (k : ℝ) ^ L := by
    rw [← Real.rpow_mul_natCast hk'.le]
    nth_rewrite 2 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add hk', ← Real.rpow_add hk', ← Real.rpow_add hk']
    congr 1
    push_cast
    ring
  have h6 : (k : ℝ) ^ ((n + L) / 2) ≠ 0 := (Real.rpow_pos_of_pos hk' _).ne'
  have h7 := h4 _ hb
  have h8 := (Real.Gamma_pos_of_pos ha).ne'
  rw [h2, h1, h3 _ ha, h3 _ hL, h3 _ hb]
  simp only [hG]
  generalize (n : ℝ) - 1 / 2 = m at h5 h8 ⊢
  field_simp
  linear_combination (R m k * R L k) * h5

/-! ### The hypergeometric function -/

private theorem ascPochhammer_eval_ofReal (r : ℝ) (k : ℕ) :
    (ascPochhammer ℂ k).eval (r : ℂ) = (((ascPochhammer ℝ k).eval r : ℝ) : ℂ) := by
  rw [← Complex.ofRealHom_eq_coe, ← ascPochhammer_map Complex.ofRealHom, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, Complex.ofRealHom_eq_coe]

theorem hasSum_one_sub_rpow {a t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a / k.factorial * t ^ k) ((1 - t) ^ (-a)) := by
  have ht : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have h := hasSum_binCoeff (a : ℂ) ht
  have h2 : (1 - (t : ℂ)) ^ (-(a : ℂ)) = (((1 - t) ^ (-a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith)]
    push_cast
    rfl
  have h3 : ∀ k : ℕ, binCoeff a k * (t : ℂ) ^ k =
      (((ascPochhammer ℝ k).eval a / k.factorial * t ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [binCoeff, ascPochhammer_eval_ofReal]
    push_cast
    rfl
  rw [h2, funext h3] at h
  exact Complex.hasSum_ofReal.1 h

/-- `₂F₁(a,a;γ;x) ≤ Γ(γ)Γ(2a-γ)/Γ(a)² (1-x)^{γ-2a}`. -/
theorem hyp_le {a γ x : ℝ} (hγ : 0 < γ) (h : γ < 2 * a) (hx : 0 ≤ x) (hx1 : x < 1) :
    (ordinaryHypergeometric (a : ℂ) a γ (x : ℂ)).re ≤
      Real.Gamma γ * Real.Gamma (2 * a - γ) / Real.Gamma a ^ 2 * (1 - x) ^ (γ - 2 * a) := by
  have ha : 0 < a := by linarith
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx]
  have hb : 0 < 2 * a - γ := by linarith
  have h := TauCeti.hasSum_ordinaryHypergeometric (a : ℂ) a γ hx'
  have h3 : ∀ k : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) a γ k • (x : ℂ) ^ k =
      (((k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval a *
        ((ascPochhammer ℝ k).eval γ)⁻¹ * x ^ k : ℝ) : ℂ) := fun k ↦ by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_ofReal, smul_eq_mul]
    push_cast
    ring
  rw [funext h3] at h
  have h4 := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h4
  have h5 := (hasSum_one_sub_rpow (a := 2 * a - γ) hx hx1).mul_left
    (Real.Gamma γ * Real.Gamma (2 * a - γ) / Real.Gamma a ^ 2)
  rw [neg_sub] at h5
  refine hasSum_le (fun k ↦ ?_) h4 h5
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  have h6 := Gamma_sq_le (a := a + k) (x := γ + k) (y := 2 * a - γ + k)
    (by linarith) (by linarith) (by ring)
  rw [Gamma_add_nat ha, Gamma_add_nat hγ, Gamma_add_nat hb] at h6
  have hG := Real.Gamma_pos_of_pos ha
  have hP := ascPochhammer_pos k _ hγ
  have h7 : (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval a *
      ((ascPochhammer ℝ k).eval γ)⁻¹ ≤ Real.Gamma γ * Real.Gamma (2 * a - γ) / Real.Gamma a ^ 2 *
      (ascPochhammer ℝ k).eval (2 * a - γ) := by
    rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ hP (pow_pos hG 2)]
    linear_combination h6
  have h8 := mul_le_mul_of_nonneg_left h7
    (show 0 ≤ (k.factorial : ℝ)⁻¹ * x ^ k by positivity)
  calc (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval a *
        ((ascPochhammer ℝ k).eval γ)⁻¹ * x ^ k
      = (k.factorial : ℝ)⁻¹ * x ^ k * ((ascPochhammer ℝ k).eval a *
        (ascPochhammer ℝ k).eval a * ((ascPochhammer ℝ k).eval γ)⁻¹) := by ring
    _ ≤ _ := h8
    _ = _ := by ring

theorem lintegral_rpow_mul_norm_rpow_le {β b : ℝ} (hβ : 0 < β) (h : n + β < 2 * b)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (β - 1) * ‖1 - bdot ζ z‖ ^ (-(2 * b))) ≤
      ENNReal.ofReal (Real.pi ^ n * (Real.Gamma β * Real.Gamma (2 * b - (n + β)) /
        Real.Gamma b ^ 2) * (1 - nsq ζ) ^ (n + β - 2 * b)) := by
  have hnβ : (0 : ℝ) < n + β := by positivity
  set F : (Fin n → ℂ) → ℝ := fun z ↦ ‖1 - bdot ζ z‖ ^ (-(2 * b))
  have hcont : ContinuousOn F {z | nsq z ≤ 1} := by
    refine ContinuousOn.rpow_const (Continuous.continuousOn ?_) fun z hz ↦ Or.inl ?_
    · unfold bdot
      fun_prop
    · refine norm_ne_zero_iff.2 fun h0 ↦ ?_
      have := re_pos' hζ hz
      simp [h0] at this
  have hint : IntegrableOn (fun z ↦ ballW n β z * F z) (dom (rhoBall n)) := by
    have := (integrableOn_ballW_mul (n := n) hβ (F := fun z ↦ (F z : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn hcont)).re
    simpa using this
  set K : ℝ := Real.Gamma (n + β) / (Real.pi ^ n * Real.Gamma β) with hK
  have hK0 : 0 < K := div_pos (Real.Gamma_pos_of_pos hnβ)
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos hβ))
  have hW : ∀ z : Fin n → ℂ, (1 - nsq z) ^ (β - 1) * F z = K⁻¹ * (ballW n β z * F z) := by
    intro z
    rw [show ballW n β z = K * (1 - nsq z) ^ (β - 1) from rfl, mul_assoc,
      inv_mul_cancel_left₀ hK0.ne']
  have hint' : IntegrableOn (fun z ↦ (1 - nsq z) ^ (β - 1) * F z) (dom (rhoBall n)) := by
    simp only [hW]
    exact hint.const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (dom (rhoBall n))]
      fun z ↦ (1 - nsq z) ^ (β - 1) * F z :=
    ae_restrict_of_forall_mem measurableSet_domBall fun z hz ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [mem_dom_iff.1 hz]) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hnn]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ z in dom (rhoBall n), ballW n β z * F z =
      (ordinaryHypergeometric (b : ℂ) b ((n + β : ℝ) : ℂ) (nsq ζ : ℂ)).re := by
    have := congrArg Complex.re (integral_ball_norm_rpow (n := n) hβ hζ b)
    simp only [Complex.ofReal_re, norm_one_sub_comm ζ] at this
    exact this
  have h2 := hyp_le (a := b) (γ := n + β) (x := nsq ζ) hnβ h
    (Finset.sum_nonneg fun _ _ ↦ by positivity) hζ
  simp only [hW]
  rw [integral_const_mul, h1]
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hK0.le)).trans_eq ?_
  have h3 := (Real.Gamma_pos_of_pos hnβ).ne'
  rw [hK]
  field_simp

/-! ### The integral -/

private theorem absASq_self (hζ : nsq ζ < 1) : absASq ζ ζ = 1 := by
  have h0 : 1 - bdot ζ ζ ≠ 0 := fun h' ↦ by
    have := re_pos hζ.le hζ
    simp [h'] at this
  have h := one_sub_absASq (ζ := ζ) (z := ζ) h0
  have h2 : nsq (ζ - ζ) = 0 := by simp [nsq]
  have h3 : bdot (ζ - ζ) ζ = 0 := by simp [bdot]
  rw [h2, h3] at h
  simp only [mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, zero_div] at h
  linarith

/-- The binomial series of the factor `(1 - |a|²) ^ (1/2 - n)` in `lintegral_ball_le_tsum`. -/
private theorem ofReal_integrand_le_tsum (hn : 0 < n) (ℓ c : ℝ) (hζ : nsq ζ < 1)
    (hz' : nsq z < 1) :
    ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * ‖1 - bdot ζ z‖ ^ (-(n + (ℓ + c))) *
        (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
        (1 - nsq ζ) ^ k) * ENNReal.ofReal ((1 - nsq z) ^ ((k + ℓ : ℝ) - 1) *
          ‖1 - bdot ζ z‖ ^ (-(2 * (k + (n + (ℓ + c)) / 2)))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0 : ℝ) < n - 1 / 2 := by linarith
  set b : ℝ := (n + (ℓ + c)) / 2 with hb
  set r : ℝ := 1 - nsq ζ with hr
  have hr0 : 0 < r := by linarith
  set a : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (ascPochhammer_pos k _ ha).le (by positivity)
  set g : ℕ → (Fin n → ℂ) → ℝ := fun k z ↦
    (1 - nsq z) ^ ((k + ℓ : ℝ) - 1) * ‖1 - bdot ζ z‖ ^ (-(2 * (k + b))) with hg
  change _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k * r ^ k) * ENNReal.ofReal (g k z)
  rcases eq_or_ne ζ z with rfl | hne
  · rw [absASq_self hζ, sub_self, Real.zero_rpow (by linarith), mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  set t := absASq ζ z with ht
  set s : ℝ := 1 - nsq z with hs
  set A : ℝ := ‖1 - bdot ζ z‖ with hA
  have hs0 : 0 < s := by linarith
  have hA0 : 0 < A := norm_pos_iff.2 fun h' ↦ by
    have := re_pos hζ.le hz'
    simp [h'] at this
  have htr : t = r * s / A ^ 2 := by
    rw [ht, absASq, rhoBall_eq, rhoBall_eq, hr, hs, hA]
    ring
  have ht0 : 0 ≤ t := by
    rw [htr]
    positivity
  have ht1 : t < 1 := absASq_lt_one hz' hζ.le hne
  have hS := (hasSum_one_sub_rpow (a := n - 1 / 2) ht0 ht1).mul_left
    (s ^ (ℓ - 1) * A ^ (-(n + (ℓ + c))))
  rw [neg_sub] at hS
  have hterm : ∀ k : ℕ, s ^ (ℓ - 1) * A ^ (-(n + (ℓ + c))) * (a k * t ^ k) =
      a k * r ^ k * g k z := by
    intro k
    have h1 : s ^ ((k + ℓ : ℝ) - 1) = s ^ (ℓ - 1) * s ^ k := by
      rw [← Real.rpow_natCast s k, ← Real.rpow_add hs0]
      ring_nf
    have h2 : A ^ (-(2 * (k + b))) = A ^ (-(n + (ℓ + c))) * ((A ^ 2) ^ k)⁻¹ := by
      rw [← pow_mul, ← Real.rpow_natCast A (2 * k), ← Real.rpow_neg hA0.le,
        ← Real.rpow_add hA0, hb]
      push_cast
      ring_nf
    simp only [hg]
    rw [← hs, ← hA, h1, h2, htr, div_pow, mul_pow]
    ring
  rw [← hS.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ ?_) hS.summable]
  · refine (tsum_congr fun k ↦ ?_).le
    rw [hterm, ENNReal.ofReal_mul (mul_nonneg (ha0 k) (pow_nonneg hr0.le k))]
  · rw [hterm]
    exact mul_nonneg (mul_nonneg (ha0 k) (pow_nonneg hr0.le k))
      (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hA0.le _))

theorem lintegral_ball_le_tsum {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (ℓ + c))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.pi ^ n * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) /
        k.factorial * (Real.Gamma (k + ℓ) * Real.Gamma (k + c) /
          Real.Gamma (k + (n + (ℓ + c)) / 2) ^ 2)) * (1 - nsq ζ) ^ (-c)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [absASq, rhoBall, bdot, nsq]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0 : ℝ) < n - 1 / 2 := by linarith
  set b : ℝ := (n + (ℓ + c)) / 2 with hb
  set r : ℝ := 1 - nsq ζ with hr
  have hr0 : 0 < r := by linarith
  set a : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial with haa
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (ascPochhammer_pos k _ ha).le (by positivity)
  set g : ℕ → (Fin n → ℂ) → ℝ := fun k z ↦
    (1 - nsq z) ^ ((k + ℓ : ℝ) - 1) * ‖1 - bdot ζ z‖ ^ (-(2 * (k + b)))
  have hgm : ∀ k, Measurable fun z ↦ ENNReal.ofReal (g k z) := fun k ↦ by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (measurable_const.sub (contDiff_nsq (m := 0)).continuous.measurable).pow_const _
    · have : Continuous fun z : Fin n → ℂ ↦ ‖1 - bdot ζ z‖ := by
        unfold bdot
        fun_prop
      exact this.measurable.pow_const _
  have hpt : ∀ z ∈ dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (ℓ + c))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (a k * r ^ k) * ENNReal.ofReal (g k z) := fun z hz ↦
    ofReal_integrand_le_tsum hn ℓ c hζ (mem_dom_iff.1 hz)
  refine (setLIntegral_mono' measurableSet_domBall hpt).trans ?_
  rw [lintegral_tsum fun k ↦ ((hgm k).const_mul _).aemeasurable]
  refine _root_.tsum_le_tsum fun k ↦ ?_
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [lintegral_const_mul _ (hgm k)]
  have hI := lintegral_rpow_mul_norm_rpow_le (n := n) (ζ := ζ) (β := k + ℓ) (b := k + b)
    (by linarith) (by rw [hb]; linarith) hζ
  refine (mul_le_mul_right hI _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (ha0 k) (pow_nonneg hr0.le k))]
  congr 1
  have h1 : 2 * (k + b) - (n + (k + ℓ)) = k + c := by rw [hb]; ring
  have h2 : (n : ℝ) + (k + ℓ) - 2 * (k + b) = -c + -(k : ℝ) := by rw [hb]; ring
  rw [h1, h2, ← hr, Real.rpow_add hr0, Real.rpow_neg hr0.le (k : ℝ), Real.rpow_natCast]
  have h3 : r ^ k ≠ 0 := pow_ne_zero _ hr0.ne'
  simp only [haa]
  field_simp

private theorem exists_Gamma_add_le {s : Set ℝ} (hs : IsCompact s) (d : ℝ)
    (hpos : ∀ y ∈ s, 0 < d + y) : ∃ M, ∀ y ∈ s, Real.Gamma (d + y) ≤ M := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (f := fun y ↦ Real.Gamma (d + y))
    fun y hy ↦ ((Real.differentiableAt_Gamma fun m ↦ by
      have := hpos y hy
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith).continuousAt.comp (f := fun y ↦ d + y)
        (by fun_prop)).continuousWithinAt
  exact ⟨M, fun y hy ↦ (le_abs_self _).trans (hM y hy)⟩

/-- `ℓ` times the `k`-th term of `lintegral_ball_le_tsum` is bounded uniformly in `ℓ`. -/
private theorem mul_gamma_term_le (hn : 0 < n) {ℓ c L δ M₁ M₂ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hc : δ ≤ c) (h : ℓ + c = L) (h₁ : ∀ y ∈ Set.Icc 0 L, Real.Gamma (1 + y) ≤ M₁)
    (h₂ : ∀ y ∈ Set.Icc δ L, Real.Gamma (0 + y) ≤ M₂) (k : ℕ) :
    ℓ * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
        (Real.Gamma (k + ℓ) * Real.Gamma (k + c) / Real.Gamma (k + (n + L) / 2) ^ 2)) ≤
      (if k = 0 then max M₁ 0 * max M₂ 0 / Real.Gamma ((n + L) / 2) ^ 2 else 0) +
        L * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
          (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2)) := by
  have hc0 : 0 < c := hδ.trans_le hc
  have hL : 0 < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoch : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial := fun k ↦
    div_nonneg (ascPochhammer_pos k _ (by linarith)).le (by positivity)
  set t : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
    (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2) with ht
  set M : ℝ := max M₁ 0 * max M₂ 0 / Real.Gamma ((n + L) / 2) ^ 2 with hM
  change _ ≤ (if k = 0 then M else 0) + L * t k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : t 0 = 0 := by simp [ht, Real.Gamma_zero]
    have e1 : Real.Gamma (1 + ℓ) ≤ max M₁ 0 :=
      (h₁ ℓ ⟨hℓ.le, by linarith⟩).trans (le_max_left _ _)
    have e2 : Real.Gamma c ≤ max M₂ 0 := by
      have := h₂ c ⟨hc, by linarith⟩
      rw [zero_add] at this
      exact this.trans (le_max_left _ _)
    have e3 : ℓ * Real.Gamma ℓ = Real.Gamma (1 + ℓ) := by
      rw [add_comm, Real.Gamma_add_one hℓ.ne']
    simp only [h0, ite_true, mul_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one,
      Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, div_one, one_mul, zero_add]
    rw [← mul_div_assoc, ← mul_assoc, e3, hM]
    gcongr
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have e := Gamma_add_mul_Gamma_add_le (x := k) (ℓ := ℓ) (c := c) hk' hℓ.le hc0.le
    rw [h] at e
    have e1 : (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
        (Real.Gamma (k + ℓ) * Real.Gamma (k + c) / Real.Gamma (k + (n + L) / 2) ^ 2) ≤ t k := by
      simp only [ht]
      gcongr
      exact hpoch k
    have e2 : 0 ≤ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
        (Real.Gamma (k + ℓ) * Real.Gamma (k + c) / Real.Gamma (k + (n + L) / 2) ^ 2) :=
      mul_nonneg (hpoch k) (div_nonneg (mul_nonneg
        (Real.Gamma_nonneg_of_nonneg (by linarith))
        (Real.Gamma_nonneg_of_nonneg (by linarith))) (sq_nonneg _))
    simp only [ite_eq_right hk.ne', zero_add]
    exact mul_le_mul (by linarith) e1 e2 hL.le

/-- The integral lemma, uniformly for `ℓ → 0` with `ℓ + c = L` fixed. -/
theorem exists_mul_lintegral_ball_le (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ c : ℝ, 0 < ℓ → δ ≤ c → ℓ + c = L → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + L)) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (-c)) := by
  rcases le_or_gt L 0 with hL | hL
  · exact ⟨0, le_rfl, fun ℓ c hℓ hc h ↦ absurd h (by linarith)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun ℓ c _ _ _ ζ _ ↦ by simp [absASq, rhoBall, bdot, nsq]⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨M₁, h₁⟩ := exists_Gamma_add_le (isCompact_Icc (a := 0) (b := L)) 1
    fun y hy ↦ by linarith [hy.1]
  obtain ⟨M₂, h₂⟩ := exists_Gamma_add_le (isCompact_Icc (a := δ) (b := L)) 0
    fun y hy ↦ by linarith [hy.1]
  set t : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
    (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2)
  have hpoch : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial := fun k ↦
    div_nonneg (ascPochhammer_pos k _ (by linarith)).le (by positivity)
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦
    mul_nonneg (hpoch k) (div_nonneg (mul_nonneg
      (Real.Gamma_nonneg_of_nonneg k.cast_nonneg)
      (Real.Gamma_nonneg_of_nonneg (add_nonneg k.cast_nonneg hL.le))) (sq_nonneg _))
  set M : ℝ := max M₁ 0 * max M₂ 0 / Real.Gamma ((n + L) / 2) ^ 2
  set u : ℕ → ℝ := fun k ↦ (if k = 0 then M else 0) + L * t k
  have hM0 : 0 ≤ M := by positivity
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦
    add_nonneg (by split <;> simp [hM0]) (mul_nonneg hL.le (ht0 k))
  have husum : Summable u :=
    (hasSum_ite_eq 0 M).summable.add ((summable_gamma_series hn hL).mul_left L)
  refine ⟨Real.pi ^ n * ∑' k, u k, mul_nonneg (by positivity) (tsum_nonneg hu0),
    fun ℓ c hℓ hc h ζ hζ ↦ ?_⟩
  have hc0 : 0 < c := hδ.trans_le hc
  have hr0 : 0 < 1 - nsq ζ := by linarith
  have hI := lintegral_ball_le_tsum (n := n) (ζ := ζ) hℓ hc0 hζ
  rw [h] at hI
  refine (mul_le_mul_right hI _).trans ?_
  have hR : 0 ≤ Real.pi ^ n * (1 - nsq ζ) ^ (-c) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _)
  rw [← ENNReal.tsum_mul_left]
  have hrhs : Real.pi ^ n * (∑' k, u k) * (1 - nsq ζ) ^ (-c) =
      ∑' k, Real.pi ^ n * (1 - nsq ζ) ^ (-c) * u k := by
    rw [tsum_mul_left]
    ring
  rw [hrhs, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hR (hu0 k)) (husum.mul_left _)]
  refine _root_.tsum_le_tsum fun k ↦ ?_
  rw [← ENNReal.ofReal_mul hℓ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : ℓ * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
      (Real.Gamma (k + ℓ) * Real.Gamma (k + c) / Real.Gamma (k + (n + L) / 2) ^ 2)) ≤ u k :=
    mul_gamma_term_le hn hℓ hδ hc h h₁ h₂ k
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left key hR)
  ring

end CH.Kernel
