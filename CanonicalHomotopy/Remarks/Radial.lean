/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# The radial solution used in Remark 2

The hypergeometric function `F = ₂F₁(q, α + n - q; n + 1; ·)` solves
`s(1 - s)F'' + (n + 1 - (n + α + 1)s)F' = q(α + n - q)F` on `(-1, 1)`. For `0 < α < 1` it is bounded
on `[0, 1)` and `F' = O((1 - s)^{-α})`. The bounds follow from the differential equation alone, by
a Gronwall argument for `F² + ((1 - s)^α F')²`.
-/

public section

open Set
open scoped ContDiff

namespace CH

variable {α κ c : ℝ} {F : ℝ → ℝ}

/-- `(1 - s)^α` is differentiable for `s < 1`. -/
theorem hasDerivAt_one_sub_rpow (β : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ β) (-β * (1 - s) ^ (β - 1)) s := by
  have h := ((hasDerivAt_id s).const_sub 1).rpow_const (p := β) (.inl (by simp; linarith))
  have e : -1 * β * (1 - id s) ^ (β - 1) = -β * (1 - s) ^ (β - 1) := by
    rw [id, neg_one_mul]
  rw [← e]
  exact h

/-- The Gronwall estimate on `[1/2, 1)`. -/
theorem energy_le (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt F (deriv F s) s)
    (hF' : ∀ s ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt (deriv F) (deriv (deriv F) s) s)
    (ode : ∀ s ∈ Ico (1 / 2 : ℝ) 1,
      s * (1 - s) * deriv (deriv F) s + (c - (c + α) * s) * deriv F s = κ * F s) :
    ∃ C, ∀ s ∈ Ico (1 / 2 : ℝ) 1, F s ^ 2 + ((1 - s) ^ α * deriv F s) ^ 2 ≤ C := by
  set G : ℝ → ℝ := fun s ↦ -(1 - s) ^ (1 - α) / (1 - α) - 2 * |κ| * (1 - s) ^ α / α
  set E : ℝ → ℝ := fun s ↦ F s ^ 2 + ((1 - s) ^ α * deriv F s) ^ 2
  have hG : ∀ s < 1, HasDerivAt G ((1 - s) ^ (-α) + 2 * |κ| * (1 - s) ^ (α - 1)) s := by
    intro s hs
    have h1 := ((hasDerivAt_one_sub_rpow (1 - α) hs).neg.div_const (1 - α)).sub
      (((hasDerivAt_one_sub_rpow α hs).const_mul (2 * |κ|)).div_const α)
    have h2 : 1 - α ≠ 0 := by linarith
    convert h1 using 1
    rw [show 1 - α - 1 = -α by ring]
    field_simp
    ring
  have hE : ∀ s ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt (fun s ↦ E s * Real.exp (-G s))
      ((2 * F s * deriv F s + 2 * ((1 - s) ^ α * deriv F s) *
        (-α * (1 - s) ^ (α - 1) * deriv F s + (1 - s) ^ α * deriv (deriv F) s) -
        E s * ((1 - s) ^ (-α) + 2 * |κ| * (1 - s) ^ (α - 1))) * Real.exp (-G s)) s := by
    intro s hs
    have h1 := (((hF s hs).pow 2).add (((hasDerivAt_one_sub_rpow α hs.2).mul (hF' s hs)).pow 2)).mul
      (hG s hs.2).neg.exp
    convert h1 using 1
    simp only [E, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.neg_apply]
    norm_num
    ring
  have hneg : ∀ s ∈ Ico (1 / 2 : ℝ) 1, 2 * F s * deriv F s + 2 * ((1 - s) ^ α * deriv F s) *
      (-α * (1 - s) ^ (α - 1) * deriv F s + (1 - s) ^ α * deriv (deriv F) s) -
        E s * ((1 - s) ^ (-α) + 2 * |κ| * (1 - s) ^ (α - 1)) ≤ 0 := by
    intro s hs
    have h1 : 0 < 1 - s := by linarith [hs.2]
    have h0 : 0 < s := by linarith [hs.1]
    have hp : (1 - s) ^ α = (1 - s) ^ (α - 1) * (1 - s) := by
      rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
    have hq : (1 - s) ^ (-α) * (1 - s) ^ α = 1 := by
      rw [← Real.rpow_add h1]; simp
    set a := (1 - s) ^ (-α)
    set b := (1 - s) ^ (α - 1)
    set Φ := (1 - s) ^ α * deriv F s
    have ha : 0 < a := Real.rpow_pos_of_pos h1 _
    have hb : 0 < b := Real.rpow_pos_of_pos h1 _
    have e1 : deriv F s = a * Φ := by simp only [Φ]; rw [← mul_assoc, hq, one_mul]
    have e2 : -α * b * deriv F s + (1 - s) ^ α * deriv (deriv F) s =
        b * (κ * F s) / s - c * Φ / s := by
      have := ode s hs
      rw [← sub_div, eq_div_iff h0.ne']
      simp only [Φ]
      linear_combination b * this + (s * deriv (deriv F) s + c * deriv F s) * hp
    rw [e2]
    have e3 : 2 * F s * deriv F s = 2 * F s * Φ * a := by rw [e1]; ring
    rw [e3]
    have i1 : 2 * F s * Φ ≤ E s := by
      have := sq_nonneg (F s - Φ); simp only [E]; nlinarith
    have i2 : 2 * Φ * (κ * F s) / s ≤ E s * (2 * |κ|) := by
      have j1 : |2 * Φ * F s| ≤ E s := by
        rw [abs_le]; simp only [E]
        constructor <;> nlinarith [sq_nonneg (F s - Φ), sq_nonneg (F s + Φ)]
      have j2 : 1 / s ≤ 2 := by rw [div_le_iff₀ h0]; linarith [hs.1]
      calc 2 * Φ * (κ * F s) / s ≤ |2 * Φ * (κ * F s) / s| := le_abs_self _
        _ = |2 * Φ * F s| * |κ| * (1 / s) := by
            rw [abs_div, abs_of_pos h0, show 2 * Φ * (κ * F s) = 2 * Φ * F s * κ by ring, abs_mul]
            ring
        _ ≤ E s * |κ| * 2 := by gcongr
        _ = _ := by ring
    have i3 : 0 ≤ 2 * Φ * (c * Φ) / s := by
      have : 0 ≤ Φ * Φ := mul_self_nonneg _
      have : 2 * Φ * (c * Φ) = 2 * c * (Φ * Φ) := by ring
      rw [this]; positivity
    have i1' := mul_le_mul_of_nonneg_right i1 ha.le
    have i2' := mul_le_mul_of_nonneg_right i2 hb.le
    have : 2 * Φ * (b * (κ * F s) / s - c * Φ / s) =
        2 * Φ * (κ * F s) / s * b - 2 * Φ * (c * Φ) / s := by ring
    rw [this]
    linarith
  have hanti : AntitoneOn (fun s ↦ E s * Real.exp (-G s)) (Ico (1 / 2 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [(hE s (interior_subset hs)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hneg s (interior_subset hs)) (Real.exp_pos _).le
  refine ⟨E (1 / 2) * Real.exp (-G (1 / 2)), fun s hs ↦ ?_⟩
  have h1 := hanti (left_mem_Ico.2 (by norm_num)) hs hs.1
  have h2 : 0 < 1 - s := by linarith [hs.2]
  have h3 : G s ≤ 0 := by
    have : 0 < 1 - α := by linarith
    have k2 : 0 ≤ (1 - s) ^ (1 - α) / (1 - α) := by positivity
    have k3 : 0 ≤ 2 * |κ| * (1 - s) ^ α / α := by positivity
    simp only [G, neg_div]
    linarith
  calc E s = E s * 1 := (mul_one _).symm
    _ ≤ E s * Real.exp (-G s) := by
        gcongr
        exact Real.one_le_exp (by linarith)
    _ ≤ _ := h1

/-- The radial function of Remark 2 and its bounds. -/
theorem exists_radial (n q : ℕ) (hα0 : 0 < α) (hα1 : α < 1) : ∃ F : ℝ → ℝ,
    ContDiffOn ℝ ∞ F (Ioo (-1) 1) ∧ F 0 = 1 ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, s * (1 - s) * deriv (deriv F) s +
        ((n + 1) - (n + 1 + α) * s) * deriv F s = q * (α + n - q) * F s) ∧
      ∃ C, ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C ∧ |deriv F s| ≤ C * (1 - s) ^ (-α) := by
  set F : ℝ → ℝ := ordinaryHypergeometric (q : ℝ) (α + n - q) (n + 1)
  have hA : AnalyticOnNhd ℝ F (Ioo (-1) 1) := by
    have := TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (q : ℝ) (α + n - q) (n + 1 : ℝ)
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at this
  have ode : ∀ s ∈ Ioo (-1 : ℝ) 1, s * (1 - s) * deriv (deriv F) s +
      ((n + 1) - (n + 1 + α) * s) * deriv F s = q * (α + n - q) * F s := fun s hs ↦ by
    have := TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one (q : ℝ) (α + n - q)
      (n + 1 : ℝ) (fun k ↦ by
        linarith) (x := s) (by rw [Real.norm_eq_abs, abs_lt]; exact hs)
    linear_combination this
  refine ⟨F, hA.contDiffOn (uniqueDiffOn_Ioo _ _), ordinaryHypergeometric_zero _ _ _, ode, ?_⟩
  have sub : Ico (1 / 2 : ℝ) 1 ⊆ Ioo (-1) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨C₁, h1⟩ := energy_le (F := F) (κ := q * (α + n - q)) (c := n + 1) hα0 hα1 (by positivity)
    (fun s hs ↦ (hA s (sub hs)).differentiableAt.hasDerivAt)
    (fun s hs ↦ (hA s (sub hs)).deriv.differentiableAt.hasDerivAt) fun s hs ↦ ode s (sub hs)
  have sub' : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨C₂, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn.mono sub')
  obtain ⟨C₃, h3⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.deriv.continuousOn.mono sub')
  refine ⟨1 + |C₁| + |C₂| + |C₃|, fun s hs ↦ ?_⟩
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hge : 1 ≤ (1 - s) ^ (-α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs1 (by linarith [hs.1]) (by linarith)
  have p1 := abs_nonneg C₁
  have p2 := abs_nonneg C₂
  have p3 := abs_nonneg C₃
  rcases le_total s (1 / 2) with h | h
  · have k1 := (h2 s ⟨hs.1, h⟩).trans (le_abs_self _)
    have k2 := (h3 s ⟨hs.1, h⟩).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at k1 k2
    refine ⟨by linarith, ?_⟩
    calc |deriv F s| ≤ (1 + |C₁| + |C₂| + |C₃|) * 1 := by linarith
      _ ≤ _ := by gcongr
  · have k := (h1 s ⟨h, hs.2⟩).trans (le_abs_self _)
    have k1 : |F s| ≤ 1 + F s ^ 2 := by nlinarith [sq_nonneg (|F s| - 1), sq_abs (F s)]
    set Φ := (1 - s) ^ α * deriv F s
    have k2 : |Φ| ≤ 1 + Φ ^ 2 := by nlinarith [sq_nonneg (|Φ| - 1), sq_abs Φ]
    have e1 : deriv F s = (1 - s) ^ (-α) * Φ := by
      simp only [Φ]
      rw [← mul_assoc, ← Real.rpow_add hs1]; simp
    have q1 := sq_nonneg (F s)
    have q2 := sq_nonneg Φ
    refine ⟨by linarith, ?_⟩
    rw [e1, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    gcongr
    linarith

end CH
