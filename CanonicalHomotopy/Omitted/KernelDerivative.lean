/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
import CanonicalHomotopy.Omitted.FibreLog
import CanonicalHomotopy.Omitted.KernelHBound
import CanonicalHomotopy.BoundaryKernel
import CanonicalHomotopy.Fibre
import CanonicalHomotopy.InteriorKernel
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The kernel (5.3) is the derivative of the kernel of `H'_α`

See `blueprint/M16_Omitted.md`, part E3.
-/

public section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate

namespace CH

open Kernel

variable {n : ℕ} {α : ℝ}

/-- The contiguous relation `F(m, q; c) + (m/c) x F(m+1, q+1; c+1) = F(m, q+1; c)`. -/
private theorem hyp_contiguous (m q c : ℂ) (hc : ∀ j : ℕ, c ≠ -j) {x : ℂ} (hx : ‖x‖ < 1) :
    ordinaryHypergeometric m q c x +
        m / c * x * ordinaryHypergeometric (m + 1) (q + 1) (c + 1) x =
      ordinaryHypergeometric m (q + 1) c x := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ j : ℕ, c + 1 ≠ -j := fun j h ↦ hc (j + 1) (by
    push_cast
    linear_combination h)
  have h := Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul m q c hx
  rw [← Complex.Gamma_mul_regularizedGaussHGFun hc, ← Complex.Gamma_mul_regularizedGaussHGFun hc,
    ← Complex.Gamma_mul_regularizedGaussHGFun hc1, Complex.Gamma_add_one c hc0]
  field_simp
  linear_combination Complex.Gamma c * h

/-- `F(m, 0; c; x) = 1`. -/
private theorem hyp_zero (m c x : ℂ) : ordinaryHypergeometric m 0 c x = 1 := by
  rw [TauCeti.ordinaryHypergeometric_symm, ← neg_zero, ← Nat.cast_zero,
    TauCeti.ordinaryHypergeometric_neg_nat_eq_sum]
  simp

section Calculus

variable {ζ z : Fin n → ℂ} {g : ℂ → ℂ} {g' : ℂ}

private theorem hasFDerivAt_hol (hg : HasDerivAt g g' (1 - bdot z ζ)) :
    HasFDerivAt (fun w ↦ g (1 - bdot z w))
      (((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ).comp
        (-(bdotL z).restrictScalars ℝ)) ζ := by
  have d : HasFDerivAt (fun w ↦ 1 - bdot z w) (-(bdotL z).restrictScalars ℝ) ζ := by
    have := ((bdotL z).restrictScalars ℝ).hasFDerivAt (x := ζ)
    simpa [bdotL_apply] using this.const_sub 1
  exact (hg.hasFDerivAt.restrictScalars ℝ).comp ζ d

private theorem hasFDerivAt_antihol (hg : HasDerivAt g g' (1 - bdot ζ z)) :
    HasFDerivAt (fun w ↦ g (1 - bdot w z))
      (((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ).comp (-bdotR z)) ζ := by
  have d : HasFDerivAt (fun w ↦ 1 - bdot w z) (-bdotR z) ζ := by
    have := (bdotR z).hasFDerivAt (x := ζ)
    simpa [bdotR_apply] using this.const_sub 1
  exact (hg.hasFDerivAt.restrictScalars ℝ).comp ζ d

private theorem dz_hol (hg : HasDerivAt g g' (1 - bdot z ζ)) (j : Fin n) :
    dz j (fun w ↦ g (1 - bdot z w)) ζ = -g' * conj (z j) := by
  rw [dz, (hasFDerivAt_hol hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    bdotL_apply, bdot_single, smul_eq_mul, mul_one]
  linear_combination (g' * conj (z j) / 2) * Complex.I_sq

private theorem dz_antihol (hg : HasDerivAt g g' (1 - bdot ζ z)) (j : Fin n) :
    dz j (fun w ↦ g (1 - bdot w z)) ζ = 0 := by
  rw [dz, (hasFDerivAt_antihol hg).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    bdotR_apply, ← conj_bdot z, bdot_single, smul_eq_mul, mul_one, map_mul, Complex.conj_conj,
    Complex.conj_I]
  linear_combination (-(z j * g') / 2) * Complex.I_sq

private theorem dz_rhoBall_coe (j : Fin n) :
    dz j (fun w ↦ (rhoBall n w : ℂ)) ζ = conj (ζ j) := by
  rw [dz_ofReal, dzbar_rhoBall]

private theorem differentiableAt_rhoBall_coe :
    DifferentiableAt ℝ (fun w ↦ (rhoBall n w : ℂ)) ζ :=
  Complex.ofRealCLM.differentiableAt.comp ζ
    ((contDiff_rhoBall n).differentiable (by simp)).differentiableAt

/-- `∂|a|² = (|a|² z̄ + ρ(z) ζ̄/(1 - ζ̄·z)) · dζ / (1 - ζ·z̄)`. -/
private theorem dz_absASq (hA : 1 - bdot z ζ ≠ 0) (hA' : 1 - bdot ζ z ≠ 0) (j : Fin n) :
    dz j (fun w ↦ (absASq w z : ℂ)) ζ =
      (1 - bdot z ζ)⁻¹ * ((absASq ζ z : ℂ) * conj (z j) +
        rhoBall n z * (1 - bdot ζ z)⁻¹ * conj (ζ j)) := by
  have e : ∀ w, (absASq w z : ℂ) = (rhoBall n w : ℂ) * (rhoBall n z : ℂ) *
      (1 - bdot w z)⁻¹ * (1 - bdot z w)⁻¹ := fun w ↦ by
    have h : ((‖1 - bdot w z‖ : ℂ)) ^ 2 = (1 - bdot w z) * (1 - bdot z w) := by
      rw [← Complex.mul_conj', map_sub, map_one, conj_bdot]
    rw [absASq]
    push_cast
    rw [h, div_eq_mul_inv, mul_inv]
    ring
  have h1 := hasFDerivAt_antihol (z := z) (hasDerivAt_inv hA')
  have h2 := hasFDerivAt_hol (z := z) (hasDerivAt_inv hA)
  have h3 := (differentiableAt_rhoBall_coe (ζ := ζ)).mul_const (rhoBall n z : ℂ)
  rw [funext e, dz_mul (h3.fun_mul h1.differentiableAt) h2.differentiableAt,
    dz_mul h3 h1.differentiableAt, dz_antihol (hasDerivAt_inv hA'),
    dz_hol (hasDerivAt_inv hA), e]
  have h4 : dz j (fun w ↦ (rhoBall n w : ℂ) * (rhoBall n z : ℂ)) ζ =
      conj (ζ j) * rhoBall n z := by
    rw [dz_mul differentiableAt_rhoBall_coe (differentiableAt_const _), dz_const,
      dz_rhoBall_coe]
    ring
  rw [h4]
  field_simp
  ring

/-- The derivative of `G(|a|²) (1 - ζ̄·z)^{-m} (1 - ζ·z̄)^{-q}`, and its differentiability. -/
private theorem dz_term {G : ℝ → ℂ} {G' : ℂ} (m : ℝ) (q : ℕ) (hA : 0 < (1 - bdot z ζ).re)
    (hA' : 0 < (1 - bdot ζ z).re) (hG : HasDerivAt G G' (absASq ζ z)) :
    DifferentiableAt ℝ (fun w ↦ G (absASq w z) * (1 - bdot w z) ^ (-m : ℂ) *
        ((1 - bdot z w) ^ q)⁻¹) ζ ∧
      ∀ j, dz j (fun w ↦ G (absASq w z) * (1 - bdot w z) ^ (-m : ℂ) *
          ((1 - bdot z w) ^ q)⁻¹) ζ =
        (1 - bdot ζ z) ^ (-m : ℂ) * ((1 - bdot z ζ) ^ (q + 1))⁻¹ *
          (G' * ((absASq ζ z : ℂ) * conj (z j) +
              rhoBall n z * (1 - bdot ζ z)⁻¹ * conj (ζ j)) +
            q * G (absASq ζ z) * conj (z j)) := by
  have h0 : 1 - bdot z ζ ≠ 0 := fun h ↦ by simp [h] at hA
  have h0' : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hA'
  have e1 : HasDerivAt (fun y : ℂ ↦ y ^ (-m : ℂ)) (-m * (1 - bdot ζ z) ^ (-m - 1 : ℂ))
      (1 - bdot ζ z) := by
    simpa using (hasDerivAt_id _).cpow_const (c := (-m : ℂ)) (Or.inl hA')
  have e2 := (hasDerivAt_pow q (1 - bdot z ζ)).fun_inv (pow_ne_zero _ h0)
  have hx : DifferentiableAt ℝ (fun w ↦ G (absASq w z)) ζ :=
    (hG.hasFDerivAt.comp ζ (differentiableAt_absASq h0').hasFDerivAt).differentiableAt
  have h1 := (hasFDerivAt_antihol (z := z) e1).differentiableAt
  have h2 := (hasFDerivAt_hol (z := z) e2).differentiableAt
  refine ⟨(hx.fun_mul h1).fun_mul h2, fun j ↦ ?_⟩
  rw [dz_mul (hx.fun_mul h1) h2, dz_mul hx h1, dz_antihol e1, dz_hol e2,
    dz_comp_ofReal (r := fun w ↦ absASq w z) j hG (differentiableAt_absASq h0'),
    dz_absASq h0 h0']
  have h3 : (q : ℂ) * (1 - bdot z ζ) ^ (q - 1) / ((1 - bdot z ζ) ^ q) ^ 2 =
      q * ((1 - bdot z ζ) ^ (q + 1))⁻¹ := by
    rcases q with _ | q
    · simp
    · rw [Nat.add_sub_cancel]; field_simp; ring
  rw [neg_div, neg_neg, h3, pow_succ, mul_inv]
  ring

end Calculus

section Wedge

private theorem wedge_lin (a b : Fin n → ℂ) (s t : ℂ) (v : Finset (Fin n) → ℂ)
    (K : Finset (Fin n)) :
    wedge (fun j ↦ s * a j + t * b j) v K = s * wedge a v K + t * wedge b v K := by
  simp only [wedge, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem sum_sgn_eq_wedge (c : ℂ) (a b : Fin n → ℂ) (u v : Finset (Fin n) → ℂ)
    (K : Finset (Fin n)) :
    ∑ j ∈ K, sgn j K * (c * (a j * u (K.erase j) + b j * v (K.erase j))) =
      c * (wedge a u K + wedge b v K) := by
  simp only [wedge, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem sum_sgn_eq_smul_wedge (c s t : ℂ) (a b : Fin n → ℂ)
    (u : Finset (Fin n) → ℂ) (K : Finset (Fin n)) :
    ∑ j ∈ K, sgn j K * (c * (s * a j * u (K.erase j) + t * b j * u (K.erase j))) =
      c * (s * wedge a u K + t * wedge b u K) := by
  simp only [wedge, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem wedge_basisForm_univ (a : Fin n → ℂ) (K : Finset (Fin n)) :
    wedge a (basisForm univ) K = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  have h : K.erase j ≠ Finset.univ := fun h ↦ notMem_erase j K (by rw [h]; exact Finset.mem_univ j)
  simp [basisForm, h]

end Wedge

/-- The common value of `k_α` and `∂_ζ h_α`. -/
private noncomputable def kForm (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ)
    (K : Finset (Fin n)) : ℂ :=
  let m : ℝ := α + n - #J - 1
  let x : ℂ := (absASq ζ z : ℝ)
  let zb := fun j ↦ conj (z j)
  let ζb := fun j ↦ conj (ζ j)
  let F₂ := ordinaryHypergeometric ((m : ℂ) + 1) ((#J : ℂ) + 1) ((α : ℂ) + 1) x
  ((#J).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) *
    (1 - bdot ζ z) ^ (-m : ℂ) * ((1 - bdot z ζ) ^ (#J + 1))⁻¹ *
    (ordinaryHypergeometric (m : ℂ) ((#J : ℂ) + 1) (α : ℂ) x * wedge zb (basisForm J) K +
      m / α * F₂ * rhoBall n z * (1 - bdot ζ z)⁻¹ * wedge ζb (basisForm J) K +
      m / α * F₂ * (1 - bdot ζ z)⁻¹ * wedge zb (wedge ζb (contract z (basisForm J))) K)

private theorem ofReal_ne_neg_natCast {c : ℝ} (hc : 0 < c) (j : ℕ) : (c : ℂ) ≠ -j := fun h ↦ by
  have h' : c = -j := by exact_mod_cast h
  linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

section Points

variable {ζ z : Fin n → ℂ}

private theorem eventually_mem (hζ : ζ ∈ dom (rhoBall n)) (h : ζ ≠ z) :
    ∀ᶠ w in nhds ζ, w ∈ dom (rhoBall n) ∧ w ≠ z :=
  ((isOpen_lt (contDiff_rhoBall n).continuous continuous_const).eventually_mem hζ).and
    (isOpen_ne.eventually_mem h)

/-- The two terms of `h^q_α`, `q ≥ 1`, near `ζ`. -/
private theorem kernelH_eventuallyEq (hα : 1 < α) {J : Finset (Fin n)} (hJ : #J ≠ 0)
    (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (I : Finset (Fin n)) :
    let m : ℝ := α + n - #J - 1
    (fun w ↦ kernelH α J w z I) =ᶠ[nhds ζ] fun w ↦
      (((#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) *
        (ordinaryHypergeometric (m : ℂ) (#J : ℂ) (α : ℂ) (absASq w z : ℂ) *
              (1 - bdot w z) ^ (-m : ℂ) * ((1 - bdot z w) ^ #J)⁻¹ * basisForm J I +
          m / α * (ordinaryHypergeometric ((m : ℂ) + 1) (#J : ℂ) ((α : ℂ) + 1)
              (absASq w z : ℂ) *
              (1 - bdot w z) ^ (-((m + 1 : ℝ) : ℂ)) * ((1 - bdot z w) ^ #J)⁻¹) *
            wedge (fun j ↦ conj (w j)) (contract z (basisForm J)) I) := by
  intro m
  refine (eventually_mem hζ h).mono fun w hw ↦ ?_
  have ha := norm_aFun_lt_one hw.1 hz hw.2
  have e1 : ((α - 2 : ℝ) : ℂ) + 2 = (α : ℂ) := by push_cast; ring
  have e2 : ((α - 1 : ℝ) : ℂ) + 2 = (α : ℂ) + 1 := by push_cast; ring
  have e3 : ((m + 1 : ℝ) : ℂ) = (m : ℂ) + 1 := by push_cast; ring
  dsimp only [kernelH]
  rw [ite_eq_right hJ, mInt_eq_hyp (by linarith) ha, mInt_eq_hyp (by linarith) ha,
    norm_aFun_sq hw.1 hz, e1, e2, Complex.ofReal_natCast]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv,
    mul_inv, Complex.cpow_neg, e3, Complex.ofReal_mul, Complex.ofReal_inv, m]
  ring

private theorem dz_wedge_conj (C : Finset (Fin n) → ℂ) (I : Finset (Fin n)) (j : Fin n) :
    DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ wedge (fun k ↦ conj (w k)) C I) ζ ∧
      dz j (fun w ↦ wedge (fun k ↦ conj (w k)) C I) ζ = 0 := by
  have hd : ∀ k ∈ I, DifferentiableAt ℝ
      (fun w : Fin n → ℂ ↦ sgn k I * conj (w k) * C (I.erase k)) ζ := fun k _ ↦ by
    fun_prop
  unfold wedge
  refine ⟨DifferentiableAt.fun_sum hd, ?_⟩
  rw [dz_sum I hd]
  refine sum_eq_zero fun k _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k)) ζ := by fun_prop
  rw [dz_mul (h1.const_mul _) (differentiableAt_const _), dz_const_mul _ h1, dz_const,
    dz_conj_coord]
  ring

private theorem fac_mul_card {q : ℕ} (hq : q ≠ 0) (a b : ℝ) :
    (((q - 1).factorial * a / b : ℝ) : ℂ) * q = ((q.factorial * a / b : ℝ) : ℂ) := by
  rw [← Nat.mul_factorial_pred hq]
  push_cast
  ring

/-- `∂_ζ h_α` for `q ≥ 1`. -/
private theorem sum_dz_kernelH_pos (hα : 1 < α) {J : Finset (Fin n)} (hJ : #J ≠ 0)
    (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (K : Finset (Fin n)) :
    ∑ j ∈ K, sgn j K * dz j (fun w ↦ kernelH α J w z (K.erase j)) ζ = kForm α J ζ z K := by
  set m : ℝ := α + n - #J - 1 with hm
  set C := contract z (basisForm J) with hC
  have hA := Kernel.re_pos (Kernel.mem_dom_iff.1 hz).le (Kernel.mem_dom_iff.1 hζ)
  have hA' := Kernel.re_pos (Kernel.mem_dom_iff.1 hζ).le (Kernel.mem_dom_iff.1 hz)
  have hx := absASq_mem hζ hz h
  have hx1 : |absASq ζ z| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hxn : ‖(absASq ζ z : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have hc := ofReal_ne_neg_natCast (c := α) (by linarith)
  have hc1 : ∀ j : ℕ, (α : ℂ) + 1 ≠ -j := fun j ↦ by
    exact_mod_cast ofReal_ne_neg_natCast (c := α + 1) (by linarith) j
  have h1 := dz_term (z := z) m #J hA hA'
    (hasDerivAt_ordinaryHypergeometric_ofReal (m : ℂ) (#J : ℂ) (α : ℂ) hc hx1)
  have h2 := dz_term (z := z) (m + 1) #J hA hA'
    (hasDerivAt_ordinaryHypergeometric_ofReal ((m : ℂ) + 1) (#J : ℂ) ((α : ℂ) + 1) hc1 hx1)
  have hd : ∀ j I, dz j (fun w ↦ kernelH α J w z I) ζ =
      (((#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) * (#J : ℂ) *
        (1 - bdot ζ z) ^ (-m : ℂ) * ((1 - bdot z ζ) ^ (#J + 1))⁻¹ *
        ((ordinaryHypergeometric (m : ℂ) ((#J : ℂ) + 1) (α : ℂ) (absASq ζ z : ℂ) * conj (z j) +
            m / α * ordinaryHypergeometric ((m : ℂ) + 1) ((#J : ℂ) + 1) ((α : ℂ) + 1)
              (absASq ζ z : ℂ) * rhoBall n z * (1 - bdot ζ z)⁻¹ * conj (ζ j)) * basisForm J I +
          (m / α * ordinaryHypergeometric ((m : ℂ) + 1) ((#J : ℂ) + 1) ((α : ℂ) + 1)
              (absASq ζ z : ℂ) * (1 - bdot ζ z)⁻¹ * conj (z j) +
            m / α * ((m + 1) / (α + 1) * ordinaryHypergeometric ((m : ℂ) + 1 + 1) ((#J : ℂ) + 1)
              ((α : ℂ) + 1 + 1) (absASq ζ z : ℂ)) * rhoBall n z * ((1 - bdot ζ z)⁻¹) ^ 2 *
              conj (ζ j)) * wedge (fun k ↦ conj (ζ k)) C I) := by
    intro j I
    have hw := dz_wedge_conj (ζ := ζ) C I j
    have d1 := h1.1.mul_const (basisForm J I)
    have d2 := h2.1.const_mul ((m : ℂ) / α)
    rw [dz_congr (kernelH_eventuallyEq hα hJ hζ hz h I), ← hm, ← hC,
      dz_const_mul _ (d1.fun_add (d2.fun_mul hw.1)), dz_add d1 (d2.fun_mul hw.1),
      dz_mul h1.1 (differentiableAt_const _), dz_mul d2 hw.1, dz_const_mul _ h2.1, dz_const,
      hw.2, h1.2, h2.2]
    have e1 := hyp_contiguous (m : ℂ) (#J : ℂ) (α : ℂ) hc hxn
    have e2 := hyp_contiguous ((m : ℂ) + 1) (#J : ℂ) ((α : ℂ) + 1) hc1 hxn
    have e3 : (1 - bdot ζ z) ^ (-((m + 1 : ℝ) : ℂ)) =
        (1 - bdot ζ z) ^ (-m : ℂ) * (1 - bdot ζ z)⁻¹ := by
      have h0 : 1 - bdot ζ z ≠ 0 := fun h' ↦ by simp [h'] at hA'
      rw [show -((m + 1 : ℝ) : ℂ) = -m + -1 by push_cast; ring, Complex.cpow_add _ _ h0,
        Complex.cpow_neg_one]
    rw [← e1, e3, eq_sub_of_add_eq e2]
    ring
  simp_rw [hd]
  rw [sum_sgn_eq_wedge, fac_mul_card hJ, wedge_lin, wedge_lin, wedge_self]
  simp only [kForm, ← hm, ← hC, wedge, Pi.zero_apply, mul_zero]
  ring

/-- The integral in `h^0_α` is `log (1 - ζ·z̄) + Φ(|a|²)`. -/
private theorem integral_log_add (n : ℕ) (hα : 1 < α) (c : ℂ) {a : ℂ} (ha : ‖a‖ < 1) :
    ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
        ((c + Complex.log (1 - conj a * τ)) * (1 - a * conj τ) ^ (-(α + n - 1 : ℝ) : ℂ)) =
      c + phiSeries n α (‖a‖ ^ 2) := by
  rw [integral_fibre_log_add hα _ _ ha, integral_log_eq_phiSeries n hα ha]

/-- `h^0_α` near `ζ`. -/
private theorem kernelH_empty_eventuallyEq (hα : 1 < α) (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (I : Finset (Fin n)) :
    let m : ℝ := α + n - 1
    (fun w ↦ kernelH α ∅ w z I) =ᶠ[nhds ζ] fun w ↦
      -((Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) * basisForm ∅ I *
        ((1 - bdot w z) ^ (-m : ℂ) *
          (Complex.log (1 - bdot z w) + (phiSeries n α (absASq w z) : ℂ))) := by
  intro m
  refine (eventually_mem hζ h).mono fun w hw ↦ ?_
  have ha := norm_aFun_lt_one hw.1 hz hw.2
  have hm : α + n - (0 : ℕ) - 1 = m := by simp [m]
  dsimp only [kernelH]
  rw [Finset.card_empty, ite_eq_left rfl, hm,
    integral_log_add n hα (Complex.log (1 - bdot z w)) ha, norm_aFun_sq hw.1 hz]
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, Complex.cpow_neg]
  ring

/-- `∂_ζ h_α` for `q = 0`. -/
private theorem sum_dz_kernelH_zero (hα : 1 < α) (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (K : Finset (Fin n)) :
    ∑ j ∈ K, sgn j K * dz j (fun w ↦ kernelH α ∅ w z (K.erase j)) ζ = kForm α ∅ ζ z K := by
  set m : ℝ := α + n - 1 with hm
  have hA := Kernel.re_pos (Kernel.mem_dom_iff.1 hz).le (Kernel.mem_dom_iff.1 hζ)
  have hA' := Kernel.re_pos (Kernel.mem_dom_iff.1 hζ).le (Kernel.mem_dom_iff.1 hz)
  have h0 : 1 - bdot z ζ ≠ 0 := fun h' ↦ by simp [h'] at hA
  have h0' : 1 - bdot ζ z ≠ 0 := fun h' ↦ by simp [h'] at hA'
  have hx := absASq_mem hζ hz h
  have hx1 : |absASq ζ z| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hxn : ‖(absASq ζ z : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have e1 : HasDerivAt (fun y : ℂ ↦ y ^ (-m : ℂ)) (-m * (1 - bdot ζ z) ^ (-m - 1 : ℂ))
      (1 - bdot ζ z) := by
    simpa using (hasDerivAt_id _).cpow_const (c := (-m : ℂ)) (Or.inl hA')
  have e2 := Complex.hasDerivAt_log (z := 1 - bdot z ζ) (Or.inl hA)
  have hΦ := (hasDerivAt_phiSeries n (by linarith : 0 < α) hx1).ofReal_comp
  have d1 := (hasFDerivAt_antihol (z := z) e1).differentiableAt
  have d2 := (hasFDerivAt_hol (z := z) e2).differentiableAt
  have d3 : DifferentiableAt ℝ (fun w ↦ (phiSeries n α (absASq w z) : ℂ)) ζ :=
    (hΦ.hasFDerivAt.comp ζ (differentiableAt_absASq h0').hasFDerivAt).differentiableAt
  have hd : ∀ j I, dz j (fun w ↦ kernelH α ∅ w z I) ζ =
      (((Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) * (1 - bdot ζ z) ^ (-m : ℂ) *
          (1 - bdot z ζ)⁻¹) *
        (ordinaryHypergeometric (m : ℂ) 1 (α : ℂ) (absASq ζ z : ℂ) * conj (z j) * basisForm ∅ I +
          m / α * ordinaryHypergeometric ((m : ℂ) + 1) 1 ((α : ℂ) + 1) (absASq ζ z : ℂ) *
            rhoBall n z * (1 - bdot ζ z)⁻¹ * conj (ζ j) * basisForm ∅ I) := by
    intro j I
    rw [dz_congr (kernelH_empty_eventuallyEq hα hζ hz h I), ← hm,
      dz_const_mul _ (d1.fun_mul (d2.fun_add d3)), dz_mul d1 (d2.fun_add d3), dz_add d2 d3,
      dz_antihol e1, dz_hol e2, dz_comp_ofReal (r := fun w ↦ absASq w z) j hΦ
        (differentiableAt_absASq h0'), dz_absASq h0 h0']
    have c1 := hyp_contiguous (m : ℂ) 0 (α : ℂ) (ofReal_ne_neg_natCast (by linarith)) hxn
    rw [hyp_zero, zero_add] at c1
    rw [← c1, ← hm, Complex.ofReal_neg, Complex.ofReal_mul, ofReal_ordinaryHypergeometric]
    push_cast
    ring
  have hC : contract z (basisForm (∅ : Finset (Fin n))) = 0 := by
    funext I
    exact sum_eq_zero fun j _ ↦ by simp [basisForm, (Finset.insert_nonempty j I).ne_empty]
  have hm' : α + n - (0 : ℝ) - 1 = m := by rw [sub_zero]
  simp_rw [hd]
  rw [sum_sgn_eq_smul_wedge]
  simp only [kForm, Finset.card_empty, Nat.cast_zero, hm', hC, wedge_zero, Pi.zero_apply,
    Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one, mul_zero, add_zero]

/-- The constants of (5.3): the two hypergeometric functions of `∂_ζ h_α` are the Jacobi
polynomials. -/
private theorem jacobi_const (hα : 1 < α) {q : ℕ} (hq : q + 1 ≤ n) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) :
    let m : ℝ := α + n - q - 1
    ((q.factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) *
          ordinaryHypergeometric (m : ℂ) ((q : ℂ) + 1) (α : ℂ) (t : ℂ) =
        ((q.factorial * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α) *
          ((1 - t) ^ n)⁻¹ * jacobiAt (n - q - 1) (α - 1) (-n) t : ℝ) : ℂ) ∧
      ((q.factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ) * (m / α *
          ordinaryHypergeometric ((m : ℂ) + 1) ((q : ℂ) + 1) ((α : ℂ) + 1) (t : ℂ)) =
        ((q.factorial * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α) *
          ((1 - t) ^ n)⁻¹ * jacobiAt (n - q - 1) α (-n) t : ℝ) : ℂ) := by
  intro m
  obtain ⟨M, hM⟩ : ∃ M, M = n - q - 1 := ⟨_, rfl⟩
  rw [← hM]
  have hn : n = M + q + 1 := by omega
  have hnq : (n : ℝ) - q = M + 1 := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show n = M + 1 + q by omega)
  have hmM : m = α + M := by
    simp only [m]
    linear_combination hnq
  have hG : Real.Gamma m = (ascPochhammer ℝ M).eval α * Real.Gamma α := by
    rw [hmM, Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul fun k h ↦ by
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]]
  have hG' : Real.Gamma (n - q) = M.factorial := by rw [hnq, Real.Gamma_nat_eq_factorial]
  have hp : (ascPochhammer ℝ M).eval α * m = α * (ascPochhammer ℝ M).eval (α + 1) := by
    rw [hmM, ← ascPochhammer_succ_eval, TauCeti.ascPochhammer_succ_eval_left]
  have p1 : (ascPochhammer ℝ M).eval α ≠ 0 := (ascPochhammer_pos _ _ (by linarith)).ne'
  have p2 : (ascPochhammer ℝ M).eval (α + 1) ≠ 0 := (ascPochhammer_pos _ _ (by linarith)).ne'
  have e1 := Kernel.hyp_eq_jacobiAt (a := α - 1) (m := m) hn (by linarith)
    (by rw [hmM]; ring) h0 h1
  have e2 := Kernel.hyp_eq_jacobiAt (a := α) (m := m + 1) hn (by linarith)
    (by rw [hmM]; ring) h0 h1
  rw [sub_add_cancel] at e1
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_one] at e2
  rw [Nat.cast_add, Nat.cast_one] at e1 e2
  rw [e1, e2, hG', hG]
  constructor
  · rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  · have hα0 : α ≠ 0 := by linarith
    have key : m / α * ((ascPochhammer ℝ M).eval α / (ascPochhammer ℝ M).eval (α + 1)) = 1 := by
      field_simp
      linear_combination hp
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    linear_combination (q.factorial * Real.Gamma α * M.factorial / Real.Gamma (n + α) *
      ((1 - t) ^ n)⁻¹ * jacobiAt M α (-n) t) * key

/-- The kernel (5.3) is `kForm`. -/
private theorem kernelInt_eq_kForm (hα : 1 < α) (J : Finset (Fin n))
    (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (K : Finset (Fin n)) :
    kernelInt α J ζ z K = kForm α J ζ z K := by
  have hx := absASq_mem hζ hz h
  rcases eq_or_ne J Finset.univ with rfl | hJ
  · have hw : ∀ j ∈ K, wedge (fun j ↦ conj (ζ j)) (contract z (basisForm Finset.univ)) (K.erase j) =
        0 := fun j _ ↦ by
      refine wedge_contract_eq_zero_of_card (q := n) (fun I hI ↦ ?_) fun h' ↦ ?_
      · have : I ≠ Finset.univ := fun h' ↦ hI (by simp [h'])
        simp [basisForm, this]
      · have : K.erase j = Finset.univ := eq_univ_of_card _ (by simpa using h')
        exact notMem_erase j K (by rw [this]; exact Finset.mem_univ j)
    have h3 : wedge (fun j ↦ conj (z j)) (wedge (fun j ↦ conj (ζ j))
        (contract z (basisForm Finset.univ))) K = 0 :=
      sum_eq_zero fun j hj ↦ by rw [hw j hj, mul_zero]
    have h4 : kernelInt α Finset.univ ζ z K = 0 := by
      simp [kernelInt, Real.Gamma_zero]
    simp only [h4, kForm, wedge_basisForm_univ, h3, mul_zero, add_zero]
  have hq : #J + 1 ≤ n := by
    have := (card_lt_iff_ne_univ J).2 hJ
    rw [Fintype.card_fin] at this
    omega
  have hA' := Kernel.re_pos (Kernel.mem_dom_iff.1 hζ).le (Kernel.mem_dom_iff.1 hz)
  have h0' : 1 - bdot ζ z ≠ 0 := fun h' ↦ by simp [h'] at hA'
  obtain ⟨c1, c2⟩ := jacobi_const hα hq hx.1 hx.2
  set m : ℝ := α + n - #J - 1 with hm
  have hpow : (1 - bdot ζ z) ^ ((n + α - #J : ℝ) : ℂ) =
      (1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot ζ z) := by
    rw [show ((n + α - #J : ℝ) : ℂ) = m + 1 by rw [hm]; push_cast; ring,
      Complex.cpow_add _ _ h0', Complex.cpow_one]
  simp only [kernelInt, kForm, ← hm, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    hpow, Complex.cpow_neg]
  set d : ℂ := (((#J).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) : ℂ)
  set F₁ := ordinaryHypergeometric (m : ℂ) ((#J : ℂ) + 1) (α : ℂ) (absASq ζ z : ℂ)
  set F₂ := ordinaryHypergeometric ((m : ℂ) + 1) ((#J : ℂ) + 1) ((α : ℂ) + 1) (absASq ζ z : ℂ)
  set w₁ := wedge (fun j ↦ conj (z j)) (basisForm J) K
  set w₂ := wedge (fun j ↦ conj (ζ j)) (basisForm J) K
  set w₃ := wedge (fun j ↦ conj (z j))
    (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) K
  have e : d * ((1 - bdot ζ z) ^ (m : ℂ))⁻¹ * ((1 - bdot z ζ) ^ (#J + 1))⁻¹ *
      (F₁ * w₁ + m / α * F₂ * rhoBall n z * (1 - bdot ζ z)⁻¹ * w₂ +
        m / α * F₂ * (1 - bdot ζ z)⁻¹ * w₃) =
      ((1 - bdot ζ z) ^ (m : ℂ))⁻¹ * ((1 - bdot z ζ) ^ (#J + 1))⁻¹ *
      (d * F₁ * w₁ + d * (m / α * F₂) * rhoBall n z * (1 - bdot ζ z)⁻¹ * w₂ +
        d * (m / α * F₂) * (1 - bdot ζ z)⁻¹ * w₃) := by ring
  rw [e, c1, c2]
  push_cast
  field_simp

end Points

/-- **Remark 6**: `k_α = ∂_ζ h_α`, with the kernel (5.3) of `K_α`. For `J = univ` both sides are
`0`. -/
theorem remark6_kernel (hα : 1 < α) (J : Finset (Fin n))
    {ζ z : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z)
    (K : Finset (Fin n)) :
    kernelInt α J ζ z K = ∑ j ∈ K, sgn j K * dz j (fun w ↦ kernelH α J w z (K.erase j)) ζ := by
  rw [kernelInt_eq_kForm hα J hζ hz h]
  rcases eq_or_ne #J 0 with hJ | hJ
  · rw [Finset.card_eq_zero.1 hJ]
    exact (sum_dz_kernelH_zero hα hζ hz h K).symm
  · exact (sum_dz_kernelH_pos hα hJ hζ hz h K).symm

end CH
