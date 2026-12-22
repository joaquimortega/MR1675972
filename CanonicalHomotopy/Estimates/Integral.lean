/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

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

/-- Log-convexity at the midpoint. -/
theorem Gamma_sq_le {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y = 2 * a) :
    Real.Gamma a ^ 2 ≤ Real.Gamma x * Real.Gamma y := by
  sorry

/-- Log-convexity: with a fixed sum the product is largest at the ends. -/
theorem Gamma_add_mul_Gamma_add_le {x ℓ c : ℝ} (hx : 0 < x) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) :
    Real.Gamma (x + ℓ) * Real.Gamma (x + c) ≤ Real.Gamma x * Real.Gamma (x + (ℓ + c)) := by
  sorry

theorem tendsto_Gamma_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ Real.Gamma (k + a) / (Real.Gamma k * (k : ℝ) ^ a)) atTop (𝓝 1) := by
  sorry

/-- The terms of the series for the constant, without the factor that depends on `ℓ`. -/
theorem summable_gamma_series (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    Summable fun k : ℕ ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
      (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2) := by
  sorry

/-! ### The hypergeometric function -/

/-- `₂F₁(a,a;γ;x) ≤ Γ(γ)Γ(2a-γ)/Γ(a)² (1-x)^{γ-2a}`. -/
theorem hyp_le {a γ x : ℝ} (hγ : 0 < γ) (h : γ < 2 * a) (hx : 0 ≤ x) (hx1 : x < 1) :
    (ordinaryHypergeometric (a : ℂ) a γ (x : ℂ)).re ≤
      Real.Gamma γ * Real.Gamma (2 * a - γ) / Real.Gamma a ^ 2 * (1 - x) ^ (γ - 2 * a) := by
  sorry

theorem lintegral_rpow_mul_norm_rpow_le {β b : ℝ} (hβ : 0 < β) (h : n + β < 2 * b)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (β - 1) * ‖1 - bdot ζ z‖ ^ (-(2 * b))) ≤
      ENNReal.ofReal (Real.pi ^ n * (Real.Gamma β * Real.Gamma (2 * b - (n + β)) /
        Real.Gamma b ^ 2) * (1 - nsq ζ) ^ (n + β - 2 * b)) := by
  sorry

/-! ### The integral -/

theorem hasSum_one_sub_rpow {a t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a / k.factorial * t ^ k) ((1 - t) ^ (-a)) := by
  sorry

theorem lintegral_ball_le_tsum (hn : 0 < n) {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (ℓ + c))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.pi ^ n * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) /
        k.factorial * (Real.Gamma (k + ℓ) * Real.Gamma (k + c) /
          Real.Gamma (k + (n + (ℓ + c)) / 2) ^ 2)) * (1 - nsq ζ) ^ (-c)) := by
  sorry

/-- The integral lemma, uniformly for `ℓ → 0` with `ℓ + c = L` fixed. -/
theorem exists_mul_lintegral_ball_le (hn : 0 < n) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ c : ℝ, 0 < ℓ → δ ≤ c → ℓ + c = L → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + L)) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (-c)) := by
  sorry

end CH.Kernel
