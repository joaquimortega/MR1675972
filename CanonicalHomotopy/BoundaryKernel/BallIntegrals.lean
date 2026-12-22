/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Moments
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussSummation

/-!
# Integrals of `(1 - ζ̄·z)^{-a} (1 - ζ·z̄)^{-b}` over the ball

With the normalized weight `c (1 - |ζ|²)^{α-1}` the integral is `₂F₁(a, b; n + α; |z|²)`. The
behaviour as `|z| → 1` is given by Euler's transformation and Gauss's theorem.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {z ω : Fin n → ℂ}

theorem ae_norm_bdot_le (z : Fin n → ℂ) :
    ∀ᵐ ζ ∂(volume.restrict (dom (rhoBall n))), ‖bdot z ζ‖ ≤ √(nsq z) := by
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  refine Real.le_sqrt_of_sq_le ((norm_bdot_sq_le z ζ).trans ?_)
  nlinarith [mem_dom_iff.1 hζ, nsq_nonneg z]

theorem continuous_bdot (z : Fin n → ℂ) : Continuous (bdot z) := by
  unfold bdot
  fun_prop

/-- `ζ ↦ ζ̄·z` is continuous. -/
theorem continuous_bdot_left (z : Fin n → ℂ) : Continuous fun ζ ↦ bdot ζ z := by
  unfold bdot
  fun_prop

/-- **Forelli–Rudin integrals**: `∫ (1 - ζ̄·z)^{-a} (1 - ζ·z̄)^{-b} = ₂F₁(a, b; n + α; |z|²)`. -/
theorem integral_ball_cpow (hα : 0 < α) (hz : nsq z < 1) (a b : ℂ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) *
        ((1 - bdot ζ z) ^ (-a) * (1 - bdot z ζ) ^ (-b)) =
      ordinaryHypergeometric a b ((n : ℂ) + α) (nsq z : ℂ) := by
  have h1 : √(nsq z) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hz
  have h2 : ‖(nsq z : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg z)]
  have hw : IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ)) (dom (rhoBall n)) :=
    (integrableOn_ballW hα).ofReal
  have h := integral_cpow_mul_cpow hw
    (continuous_bdot z).aestronglyMeasurable h1 (ae_norm_bdot_le z) a b
    ((n : ℂ) + α) h2 (integral_ball_moment hα z)
  simpa only [conj_bdot] using h

/-- The moments `∫ ζ^a (ζ̄·z)^m` of the ball. -/
theorem integral_ball_monomial_mul_bdot_pow (hα : 0 < α) (z : Fin n → ℂ) (a : Fin n → ℕ)
    (m : ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (∏ j, ζ j ^ a j) * bdot ζ z ^ m =
      if m = ∑ j, a j then
        (m ! : ℂ) / (ascPochhammer ℂ m).eval ((n + α : ℝ) : ℂ) * ∏ j, z j ^ a j else 0 := by
  set c : ℂ := ((n + α : ℝ) : ℂ) with hc
  have h4 : ∀ ζ, (ballW n α ζ : ℂ) * (∏ j, ζ j ^ a j) * bdot ζ z ^ m =
      ∑ b ∈ piAntidiag Finset.univ m,
        ((Nat.multinomial Finset.univ b : ℂ) * ∏ j, z j ^ b j) *
          ((ballW n α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j))) := fun ζ ↦ by
    rw [← conj_bdot z ζ, ← map_pow, bdot_pow, map_sum, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    simp only [map_mul, map_natCast, map_prod, map_pow, Complex.conj_conj]
    ring
  simp_rw [h4]
  rw [integral_finsetSum _ fun b _ ↦
    (integrableOn_ballW_mul hα (Continuous.continuousOn (by fun_prop))).const_mul _]
  simp_rw [integral_const_mul, integral_ball_monomial hα]
  split_ifs with hm
  · have ha : a ∈ piAntidiag Finset.univ m := mem_piAntidiag.2 ⟨hm.symm, by simp⟩
    rw [sum_eq_single_of_mem a ha fun b _ hb ↦ by rw [ite_eq_right hb.symm, mul_zero],
      ite_eq_left rfl, ← hm, Complex.ofReal_div, ofReal_ascPochhammer, ← hc]
    have h5 : (∏ j, ((a j)! : ℂ)) * (Nat.multinomial Finset.univ a : ℂ) = (m ! : ℂ) := by
      have := Nat.multinomial_spec Finset.univ a
      rw [← hm] at this
      exact_mod_cast this
    rw [← h5]
    push_cast
    ring
  · refine sum_eq_zero fun b hb ↦ ?_
    have : a ≠ b := fun h ↦ hm (by rw [← (mem_piAntidiag.1 hb).1, h])
    rw [ite_eq_right this, mul_zero]

/-- The reproducing property of the Bergman kernel for monomials. -/
theorem integral_ball_reproducing (hα : 0 < α) (hz : nsq z < 1) (a : Fin n → ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (∏ j, ζ j ^ a j) *
        (1 - bdot ζ z) ^ (-((n + α : ℝ) : ℂ)) = ∏ j, z j ^ a j := by
  have h1 : √(nsq z) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hz
  have hw : IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * ∏ j, ζ j ^ a j) (dom (rhoBall n)) :=
    integrableOn_ballW_mul hα (Continuous.continuousOn (by fun_prop))
  have hX := continuous_bdot_left z
  have hXR : ∀ᵐ ζ ∂(volume.restrict (dom (rhoBall n))), ‖bdot ζ z‖ ≤ √(nsq z) := by
    filter_upwards [ae_norm_bdot_le z] with ζ hζ
    rwa [← conj_bdot, Complex.norm_conj]
  set c : ℂ := ((n + α : ℝ) : ℂ) with hc
  have h2 := hasSum_integral_mul_pow hw hX.aestronglyMeasurable hXR
    (summable_norm_binCoeff c (Real.sqrt_nonneg _) h1)
  have h3 := integral_ball_monomial_mul_bdot_pow hα z a
  simp only [← hc] at h3
  simp_rw [h3] at h2
  have h6 := h2.unique (hasSum_single (∑ j, a j) fun m hm ↦ by rw [ite_eq_right hm, mul_zero])
  rw [ite_eq_left rfl] at h6
  refine Eq.trans (integral_congr_ae ?_) (h6.trans ?_)
  · filter_upwards [hXR] with ζ hζ
    rw [(hasSum_binCoeff c (hζ.trans_lt h1)).tsum_eq]
  · have e1 : (ascPochhammer ℂ (∑ j, a j)).eval c ≠ 0 := by
      rw [hc, ← ofReal_ascPochhammer]
      have : (0 : ℝ) < n + α := by positivity
      exact_mod_cast (ascPochhammer_pos _ _ this).ne'
    have e2 : ((∑ j, a j)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [binCoeff]
    field_simp

/-! ### Limits at the boundary -/

theorem tendsto_ofReal_nhdsWithin_ball :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball 0 1] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    simpa [abs_of_pos hx.1] using hx.2

theorem ne_neg_natCast {c : ℝ} (hc : 0 < c) (k : ℕ) : (c : ℂ) ≠ -k := fun h ↦ by
  have h1 : c = -k := by exact_mod_cast h
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

/-- Gauss's theorem as a limit along the radius. -/
theorem tendsto_hyp {a b c : ℝ} (hc : 0 < c) (h : a + b < c) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric (a : ℂ) b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c * Complex.Gamma (c - a - b) /
        (Complex.Gamma (c - a) * Complex.Gamma (c - b)))) := by
  refine (Complex.tendsto_ordinaryHypergeometric_nhdsWithin_ball_one (ne_neg_natCast hc)
    ?_).comp tendsto_ofReal_nhdsWithin_ball
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_re]
  linarith

/-- For `a + b = c + 1`, `(1 - x) ₂F₁(a, b; c; x) → Γ(c)/(Γ(a)Γ(b))` as `x → 1`. -/
theorem tendsto_one_sub_mul_hyp {a b c : ℝ} (hc : 0 < c) (h : a + b = c + 1) :
    Tendsto (fun x : ℝ ↦ (1 - x : ℂ) * ordinaryHypergeometric (a : ℂ) b c (x : ℂ)) (𝓝[<] 1)
      (𝓝 (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma b))) := by
  have h1 := tendsto_hyp (a := c - a) (b := c - b) hc (by linarith)
  have e1 : (c : ℂ) - (c - a : ℝ) - (c - b : ℝ) = 1 := by
    have : c - (c - a) - (c - b) = 1 := by linarith
    exact_mod_cast this
  have e2 : ∀ d : ℝ, (c : ℂ) - (c - d : ℝ) = d := fun d ↦ by push_cast; ring
  rw [e1, e2, e2, Complex.Gamma_one, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x ⟨hx0, hx1⟩
  have h2 : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have h3 : (1 - x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  have h4 : (c : ℂ) - a - b = -1 := by
    have : c - a - b = -1 := by linarith
    exact_mod_cast this
  rw [Complex.ordinaryHypergeometric_euler (a : ℂ) b (ne_neg_natCast hc) h2, h4,
    Complex.cpow_neg_one, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, Complex.ofReal_sub,
    Complex.ofReal_sub]

end CH.Kernel
