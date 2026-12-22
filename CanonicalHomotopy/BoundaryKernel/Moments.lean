/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Geometry
public import CanonicalHomotopy.InteriorKernel.Disc
public import CanonicalHomotopy.BallL2
public import CanonicalHomotopy.UpDown
public import CanonicalHomotopy.Regularity.Hardy
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The moments of the ball

`∫ ζ^a ζ̄^b dμ = δ_{ab} a!/(n + α)_{|a|}` for `μ = Γ(n+α)/(πⁿΓ(α)) (1 - |ζ|²)^{α-1} dλ`, by
induction on the dimension, and the moments of `ζ·z̄`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Nat Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {z : Fin n → ℂ}

/-- The constant `Γ(n+α)/(πⁿΓ(α))`. -/
noncomputable def ballC (n : ℕ) (α : ℝ) : ℝ := Real.Gamma (n + α) / (π ^ n * Real.Gamma α)

/-- The normalized weight `Γ(n+α)/(πⁿΓ(α)) (1 - |ζ|²)^{α-1}`. -/
noncomputable def ballW (n : ℕ) (α : ℝ) (ζ : Fin n → ℂ) : ℝ :=
  Real.Gamma (n + α) / (π ^ n * Real.Gamma α) * (1 - nsq ζ) ^ (α - 1)

theorem ballC_pos (n : ℕ) (hα : 0 < α) : 0 < ballC n α :=
  div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos hα))

theorem ballW_nonneg (hα : 0 < α) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    0 ≤ ballW n α ζ :=
  mul_nonneg (ballC_pos n hα).le (Real.rpow_nonneg (by linarith [mem_dom_iff.1 hζ]) _)

theorem integrableOn_ballW (hα : 0 < α) : IntegrableOn (ballW n α) (dom (rhoBall n)) := by
  have h := (integrableOn_rpow (isDefining_rhoBall n) hα).const_mul
    (Real.Gamma (n + α) / (π ^ n * Real.Gamma α))
  refine h.congr (.of_forall fun ζ ↦ ?_)
  simp [ballW, rhoBall_eq]

theorem isCompact_closedBall : IsCompact {ζ : Fin n → ℂ | nsq ζ ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_nsq continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := 1)).subset fun ζ hζ ↦ ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have h1 : ‖ζ j‖ ^ 2 ≤ nsq ζ :=
    single_le_sum (f := fun j ↦ ‖ζ j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have h2 : ‖ζ j‖ ^ 2 ≤ 1 ^ 2 := by rw [one_pow]; exact h1.trans hζ
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h2

theorem dom_subset : dom (rhoBall n) ⊆ {ζ | nsq ζ ≤ 1} := fun _ h ↦ (mem_dom_iff.1 h).le

/-- A continuous function on the closed ball is integrable for the weight. -/
theorem integrableOn_ballW_mul (hα : 0 < α) {F : (Fin n → ℂ) → ℂ}
    (hF : ContinuousOn F {ζ | nsq ζ ≤ 1}) :
    IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ) * F ζ) (dom (rhoBall n)) := by
  obtain ⟨M, hM⟩ := isCompact_closedBall.exists_bound_of_continuousOn hF
  have hw : IntegrableOn (fun ζ ↦ (ballW n α ζ : ℂ)) (dom (rhoBall n)) :=
    (integrableOn_ballW hα).ofReal
  exact hw.mul_bdd ((hF.mono dom_subset).aestronglyMeasurable measurableSet_domBall)
    ((ae_restrict_mem measurableSet_domBall).mono fun ζ hζ ↦ hM ζ (dom_subset hζ))

/-! ### Induction on the dimension -/

theorem rhoUp_rhoBall (n : ℕ) : rhoUp (rhoBall n) = rhoBall (n + 1) := by
  ext z
  simp only [rhoUp, rhoBall, Fin.sum_univ_castSucc, Fin.init]
  ring

theorem Gamma_add_nat {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + k) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : x + k ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval, Nat.cast_add_one, ← add_assoc, Real.Gamma_add_one h, ih]
    ring

/-- The constants of the induction. -/
theorem moment_const (hα : 0 < α) (n k m : ℕ) (P : ℝ) :
    π / α * ballC (n + 1) α * (P / (ascPochhammer ℝ m).eval (n + (α + 1 + k)) /
      ballC n (α + 1 + k)) * (k ! / (ascPochhammer ℝ k).eval (α + 1)) =
      P * k ! / (ascPochhammer ℝ (k + m)).eval (((n + 1 : ℕ) : ℝ) + α) := by
  have h1 := Gamma_add_nat (show 0 < α + 1 by linarith) k
  have h2 := Gamma_add_nat (show 0 < ((n + 1 : ℕ) : ℝ) + α by positivity) k
  have h3 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have h4 : (n : ℝ) + (α + 1 + k) = ((n + 1 : ℕ) : ℝ) + α + k := by push_cast; ring
  have e1 := (ascPochhammer_pos k _ (show 0 < α + 1 by linarith)).ne'
  have e2 := (ascPochhammer_pos k _ (show 0 < ((n + 1 : ℕ) : ℝ) + α by positivity)).ne'
  have e3 := (ascPochhammer_pos m _ (show 0 < ((n + 1 : ℕ) : ℝ) + α + k by positivity)).ne'
  have e4 := (Real.Gamma_pos_of_pos hα).ne'
  have e5 := (Real.Gamma_pos_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) + α by positivity)).ne'
  rw [TauCeti.ascPochhammer_add_eval, ballC, ballC, h4, h1, h2, h3]
  field_simp
  ring

/-- The moments of the disc, for `diskMeasure`. -/
theorem integral_diskMeasure_moment (hα : 0 < α) (k l : ℕ) :
    ∫ τ, τ ^ k * conj τ ^ l ∂diskMeasure (α + 1) =
      if k = l then ((k ! / (ascPochhammer ℝ k).eval (α + 1) : ℝ) : ℂ) else 0 := by
  have h := integral_disk_moment (γ := α - 1) (by linarith) k l
  rw [integral_diskMeasure (by linarith)]
  have h1 : ((α - 1 : ℝ) : ℂ) + 2 = ((α + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, ← ofReal_ascPochhammer] at h
  push_cast at h ⊢
  rw [← h]
  refine setIntegral_congr_fun measurableSet_ball fun τ _ ↦ ?_
  simp only [Complex.real_smul]
  rw [show α + 1 - 1 = α - 1 + 1 by ring, show α + 1 - 2 = α - 1 by ring]
  push_cast
  rfl

/-- The moments of the ball of `ℂⁿ⁺¹` factor through the ball of `ℂⁿ` and the disc. -/
theorem integral_ball_monomial_succ (hα : 0 < α) (a b : Fin (n + 1) → ℕ) :
    ∫ ζ in dom (rhoBall (n + 1)),
        (ballW (n + 1) α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j)) =
      (2 * π / (α + 1 - 1)) • ((∫ z in dom (rhoBall n), ((1 / 2 * ballC (n + 1) α : ℝ) : ℂ) *
        (((-rhoBall n z) ^ α * √(-rhoBall n z) ^ (a (Fin.last n) + b (Fin.last n)) : ℝ) *
          ((∏ j : Fin n, z j ^ a j.castSucc) * conj (∏ j : Fin n, z j ^ b j.castSucc)))) *
        ∫ τ, τ ^ a (Fin.last n) * conj τ ^ b (Fin.last n) ∂diskMeasure (α + 1)) := by
  set k := a (Fin.last n)
  set l := b (Fin.last n)
  set a' : Fin n → ℕ := fun j ↦ a j.castSucc
  set b' : Fin n → ℕ := fun j ↦ b j.castSucc
  set A : (Fin n → ℂ) → ℂ := fun z ↦ (∏ j, z j ^ a' j) * conj (∏ j, z j ^ b' j)
  have hm : Measurable (rhoBall n) := (isDefining_rhoBall n).contDiff.continuous.measurable
  have h1 := integral_domUp (ρ := rhoBall n) hm (α := α + 1) (by linarith)
    (F := fun ζ ↦ (ballW (n + 1) α ζ : ℂ) *
      ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j)))
    (H := fun p ↦ (((1 / 2 * ballC (n + 1) α : ℝ) : ℂ) *
      (((-rhoBall n p.1) ^ α * √(-rhoBall n p.1) ^ (k + l) : ℝ) * A p.1)) *
        (p.2 ^ k * conj p.2 ^ l)) fun z τ hz hτ ↦ by
      have hr : 0 < -rhoBall n z := by linarith
      have hs : 0 < 1 - ‖τ‖ ^ 2 := by nlinarith [norm_nonneg τ]
      have e1 : 1 - nsq (Fin.snoc z ((√(-rhoBall n z) : ℂ) * τ) : Fin (n + 1) → ℂ) =
          -rhoBall n z * (1 - ‖τ‖ ^ 2) := by
        have : √(-rhoBall n z) ^ 2 = -rhoBall n z := Real.sq_sqrt hr.le
        simp only [nsq, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_mul,
          Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, this]
        simp only [rhoBall]
        ring
      have e2 : (-rhoBall n z) ^ α = -rhoBall n z * (-rhoBall n z) ^ (α - 1) := by
        rw [Real.rpow_sub_one hr.ne', mul_div_cancel₀ _ hr.ne']
      simp only [ballW, e1, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Complex.real_smul, map_mul, map_pow, Complex.conj_ofReal, A, ballC, e2,
        Real.mul_rpow hr.le hs.le, show α + 1 - 2 = α - 1 by ring]
      push_cast
      ring
  have := isProbabilityMeasure_diskMeasure (show 1 < α + 1 by linarith)
  rw [← rhoUp_rhoBall, h1, upProd]
  congr 1
  exact integral_prod_mul (μ := volume.restrict (dom (rhoBall n))) (ν := diskMeasure (α + 1))
    (fun z ↦ ((1 / 2 * ballC (n + 1) α : ℝ) : ℂ) *
      (((-rhoBall n z) ^ α * √(-rhoBall n z) ^ (k + l) : ℝ) * A z))
    (fun τ ↦ τ ^ k * conj τ ^ l)

/-- A half-integer power of `1 - |z|²` turns the weight `α` into the weight `α + 1 + k`. -/
theorem integral_ball_rpow_mul_sqrt_pow {k : ℕ} (hα' : 0 < α + 1 + k) (A : (Fin n → ℂ) → ℂ) :
    ∫ z in dom (rhoBall n), (((-rhoBall n z) ^ α * √(-rhoBall n z) ^ (k + k) : ℝ) : ℂ) * A z =
      ((ballC n (α + 1 + k))⁻¹ : ℝ) *
        ∫ z in dom (rhoBall n), (ballW n (α + 1 + k) z : ℂ) * A z := by
  have hc := (ballC_pos n hα').ne'
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_domBall fun z hz ↦ ?_
  have hr : 0 < -rhoBall n z := by have : rhoBall n z < 0 := hz; linarith
  have e1 : (-rhoBall n z) ^ α * √(-rhoBall n z) ^ (k + k) =
      (ballC n (α + 1 + k))⁻¹ * ballW n (α + 1 + k) z := by
    have e2 : 1 - nsq z = -rhoBall n z := by rw [rhoBall_eq]; ring
    rw [ballW, ← ballC, inv_mul_cancel_left₀ hc, ← two_mul, pow_mul,
      Real.sq_sqrt hr.le, e2, ← Real.rpow_add_natCast hr.ne']
    congr 1; ring
  simp only [e1]
  push_cast
  ring

/-- The moments of the ball. -/
theorem integral_ball_monomial (hα : 0 < α) (a b : Fin n → ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j)) =
      if a = b then (((∏ j, ((a j)! : ℝ)) / (ascPochhammer ℝ (∑ j, a j)).eval (n + α) : ℝ) : ℂ)
        else 0 := by
  induction n generalizing α with
  | zero =>
    have h1 : dom (rhoBall 0) = Set.univ := by
      ext z; simp [mem_dom_iff, nsq]
    have h2 := (Real.Gamma_pos_of_pos hα).ne'
    have h3 : a = b := Subsingleton.elim _ _
    simp [h1, volume_pi, ballW, nsq, h2, h3, Measure.real]
  | succ n ih =>
    set k := a (Fin.last n)
    set l := b (Fin.last n)
    set a' : Fin n → ℕ := fun j ↦ a j.castSucc
    set b' : Fin n → ℕ := fun j ↦ b j.castSucc
    set A : (Fin n → ℂ) → ℂ := fun z ↦ (∏ j, z j ^ a' j) * conj (∏ j, z j ^ b' j)
    have h2 := integral_diskMeasure_moment hα k l
    rw [integral_ball_monomial_succ hα, h2, integral_const_mul]
    have hab : a = b ↔ k = l ∧ a' = b' := by
      refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun h ↦ ?_⟩
      ext j
      refine Fin.lastCases h.1 (fun i ↦ congrFun h.2 i) j
    by_cases hkl : k = l
    swap
    · simp [hkl, hab]
    have hα' : 0 < α + 1 + k := by positivity
    have h2 : ∫ z in dom (rhoBall n),
        (((-rhoBall n z) ^ α * √(-rhoBall n z) ^ (k + l) : ℝ) : ℂ) * A z =
        ((ballC n (α + 1 + k))⁻¹ : ℝ) * if a' = b' then
          (((∏ j, ((a' j)! : ℝ)) / (ascPochhammer ℝ (∑ j, a' j)).eval (n + (α + 1 + k)) : ℝ) : ℂ)
          else 0 := by
      rw [← ih hα' a' b', ← hkl]
      exact integral_ball_rpow_mul_sqrt_pow hα' A
    rw [h2]
    by_cases hab' : a' = b'
    swap
    · simp [hab', hab]
    rw [ite_eq_left hkl, ite_eq_left hab', ite_eq_left (hab.2 ⟨hkl, hab'⟩), Complex.real_smul]
    simp only [← Complex.ofReal_mul]
    congr 1
    have h3 := moment_const hα n k (∑ j, a' j) (∏ j, ((a' j)! : ℝ))
    have h4 : ∑ j, a j = k + ∑ j, a' j := by rw [Fin.sum_univ_castSucc, add_comm]
    rw [Fin.prod_univ_castSucc, h4, ← h3, show α + 1 - 1 = α by ring]
    ring

/-- The multinomial expansion of `(ζ·z̄)^m`. -/
theorem bdot_pow (z ζ : Fin n → ℂ) (m : ℕ) : bdot z ζ ^ m =
    ∑ a ∈ piAntidiag Finset.univ m,
      ((Nat.multinomial Finset.univ a : ℂ) * ∏ j, conj (z j) ^ a j) * ∏ j, ζ j ^ a j := by
  rw [bdot, sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [mul_pow, prod_mul_distrib, mul_assoc]

/-- The moments of `ζ·z̄`. -/
theorem integral_ball_moment (hα : 0 < α) (z : Fin n → ℂ) (k l : ℕ) :
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * (bdot z ζ ^ k * conj (bdot z ζ) ^ l) =
      if k = l then (k ! : ℂ) / (ascPochhammer ℂ k).eval ((n : ℂ) + α) * (nsq z : ℂ) ^ k
        else 0 := by
  set c : (Fin n → ℕ) → ℂ := fun a ↦
    (Nat.multinomial Finset.univ a : ℂ) * ∏ j, conj (z j) ^ a j with hc
  have h1 : ∀ ζ, (ballW n α ζ : ℂ) * (bdot z ζ ^ k * conj (bdot z ζ) ^ l) =
      ∑ a ∈ piAntidiag Finset.univ k, ∑ b ∈ piAntidiag Finset.univ l, c a * conj (c b) *
        ((ballW n α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j))) := fun ζ ↦ by
    rw [← map_pow, bdot_pow z ζ k, bdot_pow z ζ l, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [map_mul]
    ring
  have hi : ∀ a b : Fin n → ℕ, IntegrableOn (fun ζ ↦ c a * conj (c b) *
      ((ballW n α ζ : ℂ) * ((∏ j, ζ j ^ a j) * conj (∏ j, ζ j ^ b j)))) (dom (rhoBall n)) :=
    fun a b ↦ (integrableOn_ballW_mul hα (Continuous.continuousOn (by fun_prop))).const_mul _
  simp_rw [h1]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
  simp_rw [integral_finsetSum _ fun b _ ↦ hi _ b, integral_const_mul,
    integral_ball_monomial hα]
  split_ifs with hkl
  swap
  · refine sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ ?_
    have : a ≠ b := fun h ↦ hkl (by
      rw [← (mem_piAntidiag.1 ha).1, ← (mem_piAntidiag.1 hb).1, h])
    rw [ite_eq_right this, mul_zero]
  subst hkl
  have h2 : ((nsq z : ℝ) : ℂ) ^ k = ∑ a ∈ piAntidiag Finset.univ k,
      (Nat.multinomial Finset.univ a : ℂ) * ∏ j, (conj (z j) * z j) ^ a j := by
    rw [← sum_pow_eq_sum_piAntidiag, ← bdot_self, bdot]
  rw [h2, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [sum_eq_single_of_mem a ha fun b _ hb ↦ by rw [ite_eq_right hb.symm, mul_zero],
    ite_eq_left rfl, (mem_piAntidiag.1 ha).1]
  have h3 : (∏ j, ((a j)! : ℂ)) * (Nat.multinomial Finset.univ a : ℂ) = (k ! : ℂ) := by
    have := Nat.multinomial_spec Finset.univ a
    rw [(mem_piAntidiag.1 ha).1] at this
    exact_mod_cast this
  have h4 : (((ascPochhammer ℝ k).eval ((n : ℝ) + α) : ℝ) : ℂ) =
      (ascPochhammer ℂ k).eval ((n : ℂ) + α) := by
    rw [ofReal_ascPochhammer]; push_cast; rfl
  rw [Complex.ofReal_div, h4, ← h3, hc]
  simp only [map_mul, map_natCast, map_prod, map_pow, Complex.conj_conj, mul_pow,
    prod_mul_distrib, Complex.ofReal_prod, Complex.ofReal_natCast]
  ring

end CH.Kernel
