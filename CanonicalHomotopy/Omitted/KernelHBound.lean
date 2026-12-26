/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Defs
public import CanonicalHomotopy.Omitted.FibreLog
public import CanonicalHomotopy.InteriorKernel
public import CanonicalHomotopy.Estimates

/-!
# The kernel of `H'_α`: explicit form, symmetry and bound

For `ζ ≠ z` in the ball the coefficients of the kernel `h_α` are hypergeometric functions of `|a|²`
(for `q = 0`, the function `Φ` of Remark 6). Hence `h_{J,K}(ζ,z) = conj h_{K,J}(z,ζ)` and
`|h_{J,K}(ζ,z)| ≤ C |1 - ζ̄·z|^{-(n+α)} (1 - |a|²)^{1/2-n}`; see `blueprint/M16_Omitted.md`,
part E1.
-/

public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ENNReal

namespace CH.Kernel

variable {n : ℕ} {α : ℝ} {ζ z : Fin n → ℂ} {J K : Finset (Fin n)}

/-! ### The coefficients of the series -/

/-- `(a)_k (b)_k / (c)_k ≤ C (s)_k` if `a + b < c + s`. -/
theorem exists_ascPochhammer_le {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < s) (h : a + b < c + s) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b /
      (ascPochhammer ℝ k).eval c ≤ C * (ascPochhammer ℝ k).eval s := by
  set r : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b /
    (ascPochhammer ℝ k).eval c / (ascPochhammer ℝ k).eval s with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by
    have h1 := ascPochhammer_pos k _ ha
    have h2 := ascPochhammer_pos k _ hb
    have h3 := ascPochhammer_pos k _ hc
    have h4 := ascPochhammer_pos k _ hs
    positivity
  have hstep : ∀ k : ℕ, r (k + 1) = r k * ((a + k) * (b + k) / ((c + k) * (s + k))) := by
    intro k
    simp only [hr, ascPochhammer_succ_eval, div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨N, hN⟩ := exists_nat_ge (a * b / (c + s - a - b))
  have hbound : ∀ k, r k ≤ ∑ j ∈ range (N + 1), r j := by
    intro k
    induction k with
    | zero => exact single_le_sum (fun j _ ↦ hr0 j) (mem_range.2 N.succ_pos)
    | succ k ih =>
      by_cases hk : k < N
      · exact single_le_sum (fun j _ ↦ hr0 j) (mem_range.2 (by omega))
      have hNk : (N : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
      have h1 : a * b ≤ k * (c + s - a - b) :=
        (div_le_iff₀ (by linarith)).1 (hN.trans hNk)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      have h2 : (a + k) * (b + k) / ((c + k) * (s + k)) ≤ 1 := by
        rw [div_le_one (mul_pos (by linarith) (by linarith))]
        nlinarith [mul_pos hc hs]
      rw [hstep]
      exact (mul_le_of_le_one_right (hr0 k) h2).trans ih
  refine ⟨∑ j ∈ range (N + 1), r j, sum_nonneg fun j _ ↦ hr0 j, fun k ↦ ?_⟩
  exact (div_le_iff₀ (ascPochhammer_pos k _ hs)).1 (hbound k)

/-- `|F(a,b;c;x)| ≤ C (1-x)^{1/2-n}` on `[0,1)` if `a + b = c + n - 1`. -/
theorem exists_hyp_bound (hn : 0 < n) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b = c + n - 1) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x < 1 → ∃ S : ℝ,
      ordinaryHypergeometric (a : ℂ) b c (x : ℂ) = S ∧ |S| ≤ C * (1 - x) ^ (1 / 2 - n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) < n - 1 / 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_ascPochhammer_le ha hb hc hs (by linarith)
  refine ⟨C, hC0, fun x hx hx1 ↦ ?_⟩
  set t : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval a *
    (ascPochhammer ℝ k).eval b * ((ascPochhammer ℝ k).eval c)⁻¹ * x ^ k with ht
  have hx' : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hx]
  have hF := TauCeti.hasSum_ordinaryHypergeometric (a : ℂ) b c hx'
  have h3 : ∀ k : ℕ, ordinaryHypergeometricCoefficient (a : ℂ) b c k • (x : ℂ) ^ k =
      (t k : ℂ) := fun k ↦ by
    simp only [ht, ordinaryHypergeometricCoefficient, ← ofReal_ascPochhammer, smul_eq_mul]
    push_cast
    ring
  rw [funext h3] at hF
  have ht0 : ∀ k, 0 ≤ t k := fun k ↦ by
    have h1 := ascPochhammer_pos k _ ha
    have h2 := ascPochhammer_pos k _ hb
    have h4 := ascPochhammer_pos k _ hc
    positivity
  have hmaj := (hasSum_one_sub_rpow (a := n - 1 / 2) hx hx1).mul_left C
  rw [neg_sub] at hmaj
  have hle : ∀ k, t k ≤ C * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial * x ^ k) := by
    intro k
    have h1 := mul_le_mul_of_nonneg_left (hC k)
      (show 0 ≤ (k.factorial : ℝ)⁻¹ * x ^ k by positivity)
    simp only [ht, div_eq_mul_inv] at h1 ⊢
    linear_combination h1
  have hsum : Summable t := Summable.of_nonneg_of_le ht0 hle hmaj.summable
  have hS : ordinaryHypergeometric (a : ℂ) b c (x : ℂ) = ((∑' k, t k : ℝ) : ℂ) :=
    hF.unique (Complex.hasSum_ofReal.2 hsum.hasSum)
  refine ⟨_, hS, ?_⟩
  rw [abs_of_nonneg (tsum_nonneg ht0)]
  exact hasSum_le hle hsum.hasSum hmaj

/-! ### The explicit form -/

theorem norm_one_sub_bdot_comm (ζ z : Fin n → ℂ) : ‖1 - bdot z ζ‖ = ‖1 - bdot ζ z‖ := by
  have h : 1 - bdot z ζ = conj (1 - bdot ζ z) := by rw [map_sub, map_one, conj_bdot]
  rw [h, RCLike.norm_conj]

theorem absASq_comm (ζ z : Fin n → ℂ) : absASq z ζ = absASq ζ z := by
  rw [absASq, absASq, norm_one_sub_bdot_comm, mul_comm (rhoBall n z)]

theorem absASq_mem (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) :
    0 ≤ absASq ζ z ∧ absASq ζ z < 1 :=
  ⟨by rw [← norm_aFun_sq hζ hz]; positivity,
    absASq_lt_one (mem_dom_iff.1 hz) (mem_dom_iff.1 hζ).le h⟩

/-- The vector part of the second term of the kernel. -/
noncomputable def hW (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))

theorem kernelH_of_ne_empty (hα : 1 < α) (hJ : J ≠ ∅) (ha : ‖aFun ζ z‖ < 1) :
    kernelH α J ζ z K =
      ((#J - 1).factorial * Real.Gamma (α + n - #J - 1) / Real.Gamma (n + α) : ℝ) *
        (ordinaryHypergeometric ((α + n - #J - 1 : ℝ) : ℂ) ((#J : ℝ) : ℂ) (α : ℂ)
              ((‖aFun ζ z‖ ^ 2 : ℝ) : ℂ) /
            ((1 - bdot ζ z) ^ ((α + n - #J - 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ #J) *
              basisForm J K +
          (((α + n - #J - 1) / α : ℝ) : ℂ) *
              ordinaryHypergeometric ((α + n - #J - 1 + 1 : ℝ) : ℂ) ((#J : ℝ) : ℂ)
                ((α + 1 : ℝ) : ℂ) ((‖aFun ζ z‖ ^ 2 : ℝ) : ℂ) /
            ((1 - bdot ζ z) ^ ((α + n - #J - 1 + 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ #J) *
              hW J ζ z K) := by
  have h1 : mInt (α - 2) (α + n - #J - 1) #J (aFun ζ z) =
      ordinaryHypergeometric ((α + n - #J - 1 : ℝ) : ℂ) ((#J : ℝ) : ℂ) (α : ℂ)
        ((‖aFun ζ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mInt_eq_hyp (by linarith) ha,
      show ((α - 2 : ℝ) : ℂ) + 2 = α by push_cast; ring]
  have h2 : mInt (α - 1) (α + n - #J - 1 + 1) #J (aFun ζ z) =
      ordinaryHypergeometric ((α + n - #J - 1 + 1 : ℝ) : ℂ) ((#J : ℝ) : ℂ) ((α + 1 : ℝ) : ℂ)
        ((‖aFun ζ z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mInt_eq_hyp (by linarith) ha,
      show ((α - 1 : ℝ) : ℂ) + 2 = (α + 1 : ℝ) by push_cast; ring]
  have h0 : #J ≠ 0 := by simpa using hJ
  simp only [kernelH, ite_eq_right h0, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
    smul_eq_mul, h1, h2, hW]

/-- The constant `log A` leaves the fibre integral, as `m_{α-2,m,0} = 1`. -/
theorem integral_fibre_log_add (hα : 1 < α) (m : ℝ) (L : ℂ) {a : ℂ} (ha : ‖a‖ < 1) :
    (((α - 1) / Real.pi : ℝ) : ℂ) * ∫ τ in Metric.ball (0 : ℂ) 1,
        (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
        ((L + Complex.log (1 - conj a * τ)) * (1 - a * conj τ) ^ (-m : ℂ)) =
      L + (((α - 1) / Real.pi : ℝ) : ℂ) * ∫ τ in Metric.ball (0 : ℂ) 1,
        (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
        (Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-m : ℂ)) := by
  have hne : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, 1 - a * conj τ ∈ Complex.slitPlane ∧
      1 - conj a * τ ∈ Complex.slitPlane := fun τ hτ ↦ by
    rw [mem_closedBall_zero_iff] at hτ
    refine ⟨Complex.mem_slitPlane_of_norm_lt_one (z := -(a * conj τ)) ?_,
      Complex.mem_slitPlane_of_norm_lt_one (z := -(conj a * τ)) ?_⟩ <;>
    · rw [norm_neg, norm_mul, RCLike.norm_conj]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hτ) ha
  have hw : IntegrableOn (fun τ : ℂ ↦ (1 - ‖τ‖ ^ 2) ^ (α - 2)) (Metric.ball (0 : ℂ) 1) := by
    have h := (integrableOn_diskWeight (γ := α - 2) (by linarith)).re.const_mul
      (Real.pi / (α - 1))
    refine h.congr (.of_forall fun τ ↦ ?_)
    have h1 : α - 1 ≠ 0 := by linarith
    have h2 : α - 2 + 1 = α - 1 := by ring
    change Real.pi / (α - 1) * ((((α - 2 + 1) / Real.pi * (1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ)).re = _
    rw [Complex.ofReal_re, h2]
    field_simp
  have hint : ∀ g : ℂ → ℂ, ContinuousOn g (Metric.closedBall 0 1) →
      IntegrableOn (fun τ ↦ (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) * g τ)
        (Metric.ball (0 : ℂ) 1) := fun g hg ↦ by
    obtain ⟨M, hM⟩ := (ProperSpace.isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg
    refine hw.ofReal.mul_bdd (c := M) ?_ ?_
    · exact (hg.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
    · filter_upwards [ae_restrict_mem measurableSet_ball] with τ hτ
      exact hM τ (Metric.ball_subset_closedBall hτ)
  have hc1 : ContinuousOn (fun τ ↦ (1 - a * conj τ) ^ (-m : ℂ)) (Metric.closedBall 0 1) :=
    ContinuousOn.cpow_const (by fun_prop) fun τ hτ ↦ (hne τ hτ).1
  have hc2 : ContinuousOn (fun τ ↦ Complex.log (1 - conj a * τ)) (Metric.closedBall 0 1) :=
    ContinuousOn.clog (by fun_prop) fun τ hτ ↦ (hne τ hτ).2
  have h1 : (((α - 1) / Real.pi : ℝ) : ℂ) * ∫ τ in Metric.ball (0 : ℂ) 1,
      (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) * (1 - a * conj τ) ^ (-m : ℂ) = 1 := by
    have h0 := remark6_first hα m ha
    rw [mInt, show α - 2 + 1 = α - 1 by ring] at h0
    simpa only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one] using h0
  have e : ∀ τ : ℂ, (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
        ((L + Complex.log (1 - conj a * τ)) * (1 - a * conj τ) ^ (-m : ℂ)) =
      L * ((((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) * (1 - a * conj τ) ^ (-m : ℂ)) +
        (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
          (Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-m : ℂ)) := fun τ ↦ by ring
  have i2 : IntegrableOn (fun τ ↦ (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
      (Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-m : ℂ))) (Metric.ball (0 : ℂ) 1) :=
    hint (fun τ ↦ Complex.log (1 - conj a * τ) * (1 - a * conj τ) ^ (-m : ℂ)) (hc2.mul hc1)
  rw [integral_congr_ae (.of_forall e), integral_add ((hint _ hc1).const_mul L) i2,
    integral_const_mul, mul_add, mul_left_comm, h1, mul_one]

/-- For `q = 0` the kernel is `-Γ(m)/Γ(n+α) Ā^{-m} (log A + Φ(|a|²))`. -/
theorem exists_kernelH_empty (hn : 0 < n) (hα : 1 < α) :
    ∃ Φ : ℝ → ℝ, (∃ Q : Polynomial ℝ, ∀ x ∈ Ico (0 : ℝ) 1,
        Φ x = Real.log (1 - x) + Q.eval x / (1 - x) ^ (n - 1)) ∧
      ∀ ζ z : Fin n → ℂ, ‖aFun ζ z‖ < 1 → ∀ K, kernelH α ∅ ζ z K =
        -(Real.Gamma (α + n - 1) / Real.Gamma (n + α) : ℝ) /
            (1 - bdot ζ z) ^ ((α + n - 1 : ℝ) : ℂ) *
          (Complex.log (1 - bdot z ζ) + Φ (‖aFun ζ z‖ ^ 2)) * basisForm ∅ K := by
  obtain ⟨Φ, -, -, hΦ, -, -, hQ⟩ := remark6_phi hn hα
  refine ⟨Φ, hQ, fun ζ z ha K ↦ ?_⟩
  have hm0 : α + n - (#(∅ : Finset (Fin n)) : ℝ) - 1 = α + n - 1 := by simp
  have h00 : #(∅ : Finset (Fin n)) = 0 := card_empty
  simp only [kernelH, ite_eq_left h00, Pi.smul_apply, smul_eq_mul]
  rw [hm0, integral_fibre_log_add hα _ _ ha, hΦ _ ha]

/-! ### The symmetry -/

theorem wedge_contract_eq_sum (J K : Finset (Fin n)) (ζ z : Fin n → ℂ) :
    hW J ζ z K = ∑ L, contract z (basisForm J) L * conj (contract ζ (basisForm K) L) := by
  have h := sum_wedge_mul_conj (fun j ↦ conj (ζ j)) (contract z (basisForm J)) (basisForm K)
  simp only [Complex.conj_conj] at h
  rw [hW, ← h, sum_eq_single K (fun L _ hL ↦ ?_) (by simp)]
  · simp [basisForm]
  · simp [basisForm, hL]

theorem hW_conj (J K : Finset (Fin n)) (ζ z : Fin n → ℂ) : conj (hW K z ζ J) = hW J ζ z K := by
  rw [wedge_contract_eq_sum, wedge_contract_eq_sum, map_sum]
  exact sum_congr rfl fun L _ ↦ by rw [map_mul, Complex.conj_conj, mul_comm]

theorem hW_eq_zero (h : #J ≠ #K) (ζ z : Fin n → ℂ) : hW J ζ z K = 0 := by
  rw [wedge_contract_eq_sum]
  refine sum_eq_zero fun L _ ↦ ?_
  have key : ∀ (w : Fin n → ℂ) (M : Finset (Fin n)), #M ≠ #L + 1 →
      contract w (basisForm M) L = 0 := fun w M hM ↦
    sum_eq_zero fun j hj ↦ by
      have h1 : insert j L ≠ M := fun h1 ↦
        hM (by rw [← h1, card_insert_of_notMem (mem_compl.1 hj)])
      simp [basisForm, h1]
  by_cases hJ : #J = #L + 1
  · rw [key ζ K (by omega), map_zero, mul_zero]
  · rw [key z J hJ, zero_mul]

theorem kernelH_eq_zero (h : #J ≠ #K) (ζ z : Fin n → ℂ) : kernelH α J ζ z K = 0 := by
  have h1 : basisForm J K = 0 := Pi.single_eq_of_ne (fun e ↦ h (by rw [e])) _
  have h2 : wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)) K = 0 := hW_eq_zero h ζ z
  unfold kernelH
  split_ifs <;>
    simp only [Pi.smul_apply, Pi.add_apply, h1, h2, smul_zero, add_zero]

theorem conj_one_sub_bdot (ζ z : Fin n → ℂ) : conj (1 - bdot ζ z) = 1 - bdot z ζ := by
  rw [map_sub, map_one, conj_bdot]

theorem arg_one_sub_bdot_ne (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) :
    (1 - bdot ζ z).arg ≠ Real.pi := fun h ↦
  lt_asymm (re_pos (mem_dom_iff.1 hζ).le (mem_dom_iff.1 hz)) (Complex.arg_eq_pi_iff.1 h).1

theorem conj_cpow_one_sub_bdot (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) (m : ℝ) :
    conj ((1 - bdot z ζ) ^ (m : ℂ)) = (1 - bdot ζ z) ^ (m : ℂ) := by
  have h := Complex.cpow_conj (1 - bdot z ζ) (m : ℂ) (arg_one_sub_bdot_ne hz hζ)
  rw [Complex.conj_ofReal, conj_one_sub_bdot] at h
  rw [h, Complex.conj_conj]

theorem norm_aFun_comm (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) :
    ‖aFun z ζ‖ ^ 2 = ‖aFun ζ z‖ ^ 2 := by
  rw [norm_aFun_sq hz hζ, norm_aFun_sq hζ hz, absASq_comm]

private theorem kernelH_conj_of_ne (hn : 0 < n) (hα : 1 < α) (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (hJ : J ≠ ∅) (hJK : #J = #K) :
    conj (kernelH α K z ζ J) = kernelH α J ζ z K := by
  have hK : K ≠ ∅ := fun e ↦ hJ (card_eq_zero.1 (by rw [hJK, e, Finset.card_empty]))
  have hqn : (#J : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le J
  have hq : (0 : ℝ) < #J := by exact_mod_cast card_pos.2 (nonempty_of_ne_empty hJ)
  have ha := norm_aFun_lt_one hζ hz h
  have ha' := norm_aFun_lt_one hz hζ h.symm
  obtain ⟨hx0, hx1⟩ := absASq_mem hζ hz h
  rw [← norm_aFun_sq hζ hz] at hx0 hx1
  set m : ℝ := α + n - #J - 1 with hm
  have hm0 : 0 < m := by linarith
  obtain ⟨_, -, h1⟩ := exists_hyp_bound (a := m) (b := #J) (c := α) hn hm0 hq (by linarith)
    (by rw [hm]; ring)
  obtain ⟨S1, e1, -⟩ := h1 _ hx0 hx1
  obtain ⟨_, -, h2⟩ := exists_hyp_bound (a := m + 1) (b := #J) (c := α + 1) hn (by linarith) hq
    (by linarith) (by rw [hm]; ring)
  obtain ⟨S2, e2, -⟩ := h2 _ hx0 hx1
  have hb : basisForm K J = basisForm J K := by
    rcases eq_or_ne J K with rfl | hne
    · rfl
    · simp [basisForm, hne, hne.symm]
  rw [kernelH_of_ne_empty hα hK ha', kernelH_of_ne_empty hα hJ ha, ← hJK, ← hm,
    norm_aFun_comm hζ hz, e1, e2, hb]
  have hbr : (basisForm J K : ℂ) = if K = J then 1 else 0 := Pi.single_apply _ _ _
  have hbc : conj (basisForm J K : ℂ) = basisForm J K := by rw [hbr]; split <;> simp
  simp only [map_mul, map_add, map_div₀, map_pow, Complex.conj_ofReal, hbc, hW_conj,
    conj_cpow_one_sub_bdot hζ hz, conj_one_sub_bdot]

/-- `h_{J,K}(ζ,z) = conj h_{K,J}(z,ζ)`. -/
theorem kernelH_conj (hn : 0 < n) (hα : 1 < α) (hζ : ζ ∈ dom (rhoBall n))
    (hz : z ∈ dom (rhoBall n)) (h : ζ ≠ z) (J K : Finset (Fin n)) :
    conj (kernelH α K z ζ J) = kernelH α J ζ z K := by
  rcases ne_or_eq #J #K with hJK | hJK
  · rw [kernelH_eq_zero hJK, kernelH_eq_zero hJK.symm, map_zero]
  rcases ne_or_eq J ∅ with hJ | rfl
  · exact kernelH_conj_of_ne hn hα hζ hz h hJ hJK
  obtain rfl : K = ∅ := card_eq_zero.1 (by rw [← hJK, Finset.card_empty])
  obtain ⟨Φ, -, hΦ⟩ := exists_kernelH_empty hn hα
  have hb : conj (basisForm (∅ : Finset (Fin n)) (∅ : Finset (Fin n))) =
      basisForm (∅ : Finset (Fin n)) ∅ := by simp [basisForm]
  have hlog : conj (Complex.log (1 - bdot ζ z)) = Complex.log (1 - bdot z ζ) := by
    rw [← conj_one_sub_bdot z ζ, Complex.log_conj _ (arg_one_sub_bdot_ne hz hζ),
      Complex.conj_conj]
  rw [hΦ z ζ (norm_aFun_lt_one hz hζ h.symm), hΦ ζ z (norm_aFun_lt_one hζ hz h),
    norm_aFun_comm hζ hz]
  simp only [map_mul, map_add, map_div₀, map_neg, Complex.conj_ofReal, hb, hlog,
    conj_cpow_one_sub_bdot hζ hz]

/-! ### The bound -/

/-- `|1 - ζ̄·z|^{-(n+α)} (1 - |a|²)^{1/2-n}`. -/
noncomputable def hMaj (n : ℕ) (α : ℝ) (ζ z : Fin n → ℂ) : ℝ :=
  ‖1 - bdot ζ z‖ ^ (-(n + α)) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)

theorem hMaj_comm (ζ z : Fin n → ℂ) : hMaj n α z ζ = hMaj n α ζ z := by
  rw [hMaj, hMaj, norm_one_sub_bdot_comm, absASq_comm]

theorem norm_one_sub_bdot_mem (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n)) :
    0 < ‖1 - bdot ζ z‖ ∧ ‖1 - bdot ζ z‖ ≤ 2 := by
  have h := re_pos (mem_dom_iff.1 hζ).le (mem_dom_iff.1 hz)
  refine ⟨norm_pos_iff.2 fun e ↦ by simp [e] at h, (norm_sub_le _ _).trans ?_⟩
  have h1 : rhoBall n ζ < 0 := hζ
  have h2 : rhoBall n z < 0 := hz
  have h3 := norm_bdot_le ζ z
  rw [norm_one]
  linarith

theorem norm_hW_le (hζ : ζ ∈ dom (rhoBall n)) (hz : z ∈ dom (rhoBall n))
    (J K : Finset (Fin n)) : ‖hW J ζ z K‖ ≤ n * n := by
  have h1 : ∀ w : Fin n → ℂ, w ∈ dom (rhoBall n) → ∀ j, ‖w j‖ ≤ 1 := fun w hw j ↦
    (norm_apply_le_sqrt w j).trans (Real.sqrt_le_one.2 (mem_dom_iff.1 hw).le)
  have h2 : ∀ L, ‖(basisForm J : Finset (Fin n) → ℂ) L‖ ≤ 1 := fun L ↦ by
    rw [basisForm, Pi.single_apply]
    split <;> simp
  have h3 := norm_contract_le zero_le_one (h1 z hz) h2
  unfold hW
  simpa using norm_wedge_le (a := fun j ↦ conj (ζ j)) zero_le_one
    (fun j ↦ by rw [RCLike.norm_conj]; exact h1 ζ hζ j) h3 K

/-- `|Φ(x)| ≤ C (1-x)^{1/2-n}`, for `Φ = log(1-x) + Q(x)/(1-x)^{n-1}`. -/
theorem exists_phi_bound (hn : 0 < n) {Φ : ℝ → ℝ} {Q : Polynomial ℝ}
    (hQ : ∀ x ∈ Ico (0 : ℝ) 1, Φ x = Real.log (1 - x) + Q.eval x / (1 - x) ^ (n - 1)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Ico (0 : ℝ) 1, |Φ x| ≤ C * (1 - x) ^ (1 / 2 - n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨2 + M, by linarith, fun x hx ↦ ?_⟩
  set y := 1 - x
  have hy0 : 0 < y := by linarith [hx.2]
  have hy1 : y ≤ 1 := by linarith [hx.1]
  have h1 : |Real.log y| ≤ 2 * y ^ (1 / 2 - n : ℝ) := by
    have h2 := Real.log_le_rpow_div (inv_nonneg.2 hy0.le) (ε := 1 / 2) (by norm_num)
    rw [Real.log_inv, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le] at h2
    rw [abs_of_nonpos (Real.log_nonpos hy0.le hy1)]
    have h3 := Real.rpow_le_rpow_of_exponent_ge hy0 hy1
      (show (1 / 2 - n : ℝ) ≤ -(1 / 2) by linarith)
    linarith
  have h4 : |Q.eval x / y ^ (n - 1)| ≤ M * y ^ (1 / 2 - n : ℝ) := by
    have h5 : (y ^ (n - 1))⁻¹ ≤ y ^ (1 / 2 - n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hy0.le]
      refine Real.rpow_le_rpow_of_exponent_ge hy0 hy1 ?_
      rw [Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one]
      linarith
    rw [abs_div, abs_of_pos (pow_pos hy0 _), div_eq_mul_inv]
    exact mul_le_mul (hM x ⟨hx.1, hx.2.le⟩) h5 (inv_nonneg.2 (pow_nonneg hy0.le _)) hM0
  rw [hQ x hx, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h4)

theorem norm_log_le_div {w : ℂ} (h0 : 0 < ‖w‖) (h2 : ‖w‖ ≤ 2) : ‖Complex.log w‖ ≤ 16 / ‖w‖ := by
  rw [le_div_iff₀ h0]
  have h1 : |Real.log ‖w‖| ≤ ‖w‖⁻¹ + ‖w‖ := by
    have h3 := Real.log_le_sub_one_of_pos h0
    have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at h4
    have := inv_pos.2 h0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [Complex.log_re]
    · rw [Complex.log_im]
      exact Complex.abs_arg_le_pi w
  have h6 := mul_le_mul_of_nonneg_right (h5.trans (add_le_add h1 Real.pi_le_four)) h0.le
  rw [add_mul, add_mul, inv_mul_cancel₀ h0.ne'] at h6
  nlinarith

theorem norm_one_div_cpow_mul_pow {w w' : ℂ} (h : ‖w'‖ = ‖w‖) (h0 : 0 < ‖w‖) (m : ℝ) (q : ℕ) :
    ‖w ^ (m : ℂ) * w' ^ q‖⁻¹ = ‖w‖ ^ (-(m + q)) := by
  rw [norm_mul, norm_pow, h, Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_add h0,
    ← Real.rpow_neg h0.le]

theorem norm_div_mul_le {w w' : ℂ} (h : ‖w'‖ = ‖w‖) (h0 : 0 < ‖w‖) (S v : ℂ) {V : ℝ}
    (hv : ‖v‖ ≤ V) (m : ℝ) (q : ℕ) :
    ‖S / (w ^ (m : ℂ) * w' ^ q) * v‖ ≤ ‖S‖ * ‖w‖ ^ (-(m + q)) * V := by
  rw [norm_mul, norm_div, div_eq_mul_inv, norm_one_div_cpow_mul_pow h h0]
  exact mul_le_mul_of_nonneg_left hv
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h0.le _))

/-- `|A|^{-(n+α-1)} ≤ 2 |A|^{-(n+α)}`. -/
theorem rpow_le_two_mul {A e : ℝ} (h0 : 0 < A) (h2 : A ≤ 2) :
    A ^ (e + 1) ≤ 2 * A ^ e := by
  rw [Real.rpow_add h0, Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h0.le _)

private theorem exists_norm_kernelH_le_of_ne (hn : 0 < n) (hα : 1 < α) (hJ : J ≠ ∅)
    (K : Finset (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ ζ z : Fin n → ℂ, ζ ∈ dom (rhoBall n) → z ∈ dom (rhoBall n) → ζ ≠ z →
      ‖kernelH α J ζ z K‖ ≤ C * hMaj n α ζ z := by
  have hqn : (#J : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le J
  have hq : (0 : ℝ) < #J := by exact_mod_cast card_pos.2 (nonempty_of_ne_empty hJ)
  set m : ℝ := α + n - #J - 1 with hm
  have hm0 : 0 < m := by linarith
  obtain ⟨C1, hC1, h1⟩ := exists_hyp_bound (a := m) (b := #J) (c := α) hn hm0 hq (by linarith)
    (by rw [hm]; ring)
  obtain ⟨C2, hC2, h2⟩ := exists_hyp_bound (a := m + 1) (b := #J) (c := α + 1) hn (by linarith) hq
    (by linarith) (by rw [hm]; ring)
  set c : ℝ := ((#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ)
  refine ⟨‖(c : ℂ)‖ * (2 * C1 + ‖((m / α : ℝ) : ℂ)‖ * C2 * (n * n)), by positivity,
    fun ζ z hζ hz h ↦ ?_⟩
  obtain ⟨hA0, hA2⟩ := norm_one_sub_bdot_mem hζ hz
  have hx := absASq_mem hζ hz h
  rw [← norm_aFun_sq hζ hz] at hx
  obtain ⟨S1, e1, b1⟩ := h1 _ hx.1 hx.2
  obtain ⟨S2, e2, b2⟩ := h2 _ hx.1 hx.2
  rw [norm_aFun_sq hζ hz] at b1 b2 e1 e2
  rw [kernelH_of_ne_empty hα hJ (norm_aFun_lt_one hζ hz h), ← hm, norm_aFun_sq hζ hz, e1, e2,
    hMaj, norm_mul]
  set A := ‖1 - bdot ζ z‖ with hA
  set y := (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)
  have hA' : ‖1 - bdot z ζ‖ = A := norm_one_sub_bdot_comm ζ z
  have hy : 0 ≤ y := Real.rpow_nonneg (by linarith [(absASq_mem hζ hz h).2]) _
  have hP : 0 ≤ A ^ (-(n + α)) := Real.rpow_nonneg hA0.le _
  have hb : ‖(basisForm J : Finset (Fin n) → ℂ) K‖ ≤ 1 := by
    rw [basisForm, Pi.single_apply]
    split <;> simp
  have t1 : ‖(S1 : ℂ) / ((1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot z ζ) ^ #J) * basisForm J K‖ ≤
      2 * C1 * (A ^ (-(n + α)) * y) := by
    have e : -(m + #J) = -(n + α) + 1 := by rw [hm]; ring
    refine (norm_div_mul_le hA' hA0 _ _ hb _ _).trans ?_
    rw [← hA, e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul b1 (rpow_le_two_mul hA0 hA2) (Real.rpow_nonneg hA0.le _)
      (mul_nonneg hC1 hy)).trans_eq (by ring)
  have t2 : ‖((m / α : ℝ) : ℂ) * (S2 : ℂ) /
        ((1 - bdot ζ z) ^ ((m + 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ #J) * hW J ζ z K‖ ≤
      ‖((m / α : ℝ) : ℂ)‖ * C2 * (n * n) * (A ^ (-(n + α)) * y) := by
    have e : -(m + 1 + #J) = -(n + α) := by rw [hm]; ring
    refine (norm_div_mul_le hA' hA0 _ _ (norm_hW_le hζ hz J K) _ _).trans ?_
    rw [← hA, e, norm_mul, Complex.norm_real (r := S2), Real.norm_eq_abs S2]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b2 (norm_nonneg _)) hP) (by positivity)).trans_eq (by ring)
  refine ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add t1 t2))
    (norm_nonneg (c : ℂ))).trans_eq ?_)
  ring

private theorem exists_norm_kernelH_empty_le (hn : 0 < n) (hα : 1 < α) (K : Finset (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ ζ z : Fin n → ℂ, ζ ∈ dom (rhoBall n) → z ∈ dom (rhoBall n) → ζ ≠ z →
      ‖kernelH α ∅ ζ z K‖ ≤ C * hMaj n α ζ z := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Φ, ⟨Q, hQ⟩, hΦ⟩ := exists_kernelH_empty hn hα
  obtain ⟨C1, hC1, h1⟩ := exists_phi_bound hn hQ
  set c : ℂ := -(Real.Gamma (α + n - 1) / Real.Gamma (n + α) : ℝ)
  refine ⟨‖c‖ * (16 + 2 * C1), by positivity, fun ζ z hζ hz h ↦ ?_⟩
  obtain ⟨hA0, hA2⟩ := norm_one_sub_bdot_mem hζ hz
  have hx := absASq_mem hζ hz h
  have b1 := h1 _ hx
  rw [hΦ ζ z (norm_aFun_lt_one hζ hz h), norm_aFun_sq hζ hz, hMaj]
  set A := ‖1 - bdot ζ z‖ with hA
  set y := (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)
  have hA' : ‖1 - bdot z ζ‖ = A := norm_one_sub_bdot_comm ζ z
  have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hx.2])
    (by linarith [hx.1]) (by linarith)
  have hb : ‖(basisForm ∅ : Finset (Fin n) → ℂ) K‖ ≤ 1 := by
    rw [basisForm, Pi.single_apply]
    split <;> simp
  have hlog : ‖Complex.log (1 - bdot z ζ) + (Φ (absASq ζ z) : ℂ)‖ ≤ 16 / A + C1 * y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hA']
      exact norm_log_le_div (hA' ▸ hA0) (hA' ▸ hA2)
    · rwa [Complex.norm_real, Real.norm_eq_abs]
  set m : ℝ := α + n - 1 with hm
  have hpow : ‖(1 - bdot ζ z) ^ (m : ℂ)‖⁻¹ = A ^ (-(n + α) + 1) := by
    rw [Complex.norm_cpow_real, ← hA, ← Real.rpow_neg hA0.le, hm]
    ring_nf
  have hP : A ^ (-(n + α) + 1) * (16 / A + C1 * y) ≤
      (16 + 2 * C1) * (A ^ (-(n + α)) * y) := by
    have e1 : A ^ (-(n + α) + 1) * (16 / A) = 16 * A ^ (-(n + α)) := by
      rw [Real.rpow_add hA0, Real.rpow_one]
      field_simp
    have h2 := rpow_le_two_mul (e := -(n + α)) hA0 hA2
    have hP0 : 0 ≤ A ^ (-(n + α)) := Real.rpow_nonneg hA0.le _
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC1 (zero_le_one.trans hy1))
    have h4 := mul_le_mul_of_nonneg_left hy1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hP0)
    rw [mul_add, e1]
    linear_combination h3 + h4
  rw [norm_mul, norm_mul, norm_div, div_eq_mul_inv, hpow]
  refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
  have h5 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hA0.le _)).trans hP) (norm_nonneg c)
  exact (mul_assoc _ _ _).trans_le (h5.trans_eq (by ring))

/-- `|h_{J,K}(ζ,z)| ≤ C |1 - ζ̄·z|^{-(n+α)} (1 - |a|²)^{1/2-n}`. -/
theorem exists_norm_kernelH_le (hn : 0 < n) (hα : 1 < α) (J K : Finset (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ ζ z : Fin n → ℂ, ζ ∈ dom (rhoBall n) → z ∈ dom (rhoBall n) → ζ ≠ z →
      ‖kernelH α J ζ z K‖ ≤ C * hMaj n α ζ z := by
  rcases ne_or_eq J ∅ with hJ | rfl
  · exact exists_norm_kernelH_le_of_ne hn hα hJ K
  · exact exists_norm_kernelH_empty_le hn hα K

/-! ### Measurability and the integral of the majorant -/

theorem measurable_mInt (γ j k : ℝ) : Measurable (mInt γ j k) := by
  refine (StronglyMeasurable.const_mul ?_ _).measurable
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : ℂ × ℂ ↦ (((1 - ‖p.2‖ ^ 2) ^ γ : ℝ) : ℂ) *
      ((1 - p.1 * conj p.2) ^ (-j : ℂ) * (1 - conj p.1 * p.2) ^ (-k : ℂ)))
    (Measurable.stronglyMeasurable ?_)
  have : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  fun_prop

private theorem measurable_bdot₂ :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ bdot p.1 p.2 := by
  refine Continuous.measurable ?_
  unfold bdot
  fun_prop

private theorem measurable_bdot₂' :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ bdot p.2 p.1 :=
  measurable_bdot₂.comp measurable_swap

private theorem measurable_aFun :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ aFun p.1 p.2 := by
  have h : Continuous (rhoBall n) := (contDiff_rhoBall n).continuous
  have := h.measurable
  have := measurable_bdot₂ (n := n)
  unfold aFun
  fun_prop

private theorem measurable_contract_wedge (J K : Finset (Fin n)) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
      wedge (fun j ↦ conj (p.1 j)) (contract p.2 (basisForm J)) K := by
  refine Continuous.measurable ?_
  unfold wedge contract
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const.mul
    (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst))).mul
    (continuous_finsetSum _ fun k _ ↦ (continuous_const.mul
      ((continuous_apply k).comp continuous_snd)).mul continuous_const)

private theorem measurable_kernelH_empty (α : ℝ) (K : Finset (Fin n)) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ kernelH α ∅ p.1 p.2 K := by
  have h00 : #(∅ : Finset (Fin n)) = 0 := Finset.card_empty
  have := measurable_bdot₂ (n := n)
  have := measurable_bdot₂' (n := n)
  have ha := measurable_aFun (n := n)
  have hc : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
  have hI : ∀ m : ℝ, StronglyMeasurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
      ∫ τ in Metric.ball (0 : ℂ) 1, (((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
        ((Complex.log (1 - bdot p.2 p.1) + Complex.log (1 - conj (aFun p.1 p.2) * τ)) *
          (1 - aFun p.1 p.2 * conj τ) ^ (-m : ℂ)) := fun m ↦ by
    refine StronglyMeasurable.integral_prod_right'
      (f := fun q : ((Fin n → ℂ) × (Fin n → ℂ)) × ℂ ↦
        (((1 - ‖q.2‖ ^ 2) ^ (α - 2) : ℝ) : ℂ) *
          ((Complex.log (1 - bdot q.1.2 q.1.1) +
              Complex.log (1 - conj (aFun q.1.1 q.1.2) * q.2)) *
            (1 - aFun q.1.1 q.1.2 * conj q.2) ^ (-m : ℂ)))
      (Measurable.stronglyMeasurable ?_)
    fun_prop
  have := fun m ↦ (hI m).measurable
  simp only [kernelH, ite_eq_left h00, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem measurable_kernelH (α : ℝ) (J K : Finset (Fin n)) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ kernelH α J p.1 p.2 K := by
  rcases ne_or_eq J ∅ with hJ | rfl
  swap
  · exact measurable_kernelH_empty α K
  have h0 : #J ≠ 0 := by simpa using hJ
  have := measurable_bdot₂ (n := n)
  have := measurable_bdot₂' (n := n)
  have ha := measurable_aFun (n := n)
  have := fun γ j k ↦ (measurable_mInt γ j k).comp ha
  have := measurable_contract_wedge J K
  simp only [Function.comp_def] at *
  simp only [kernelH, ite_eq_right h0, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
    smul_eq_mul]
  fun_prop

/-- `∫ r_v^{α-1} |1 - w̄·v|^{-(n+α)} (1 - |a|²)^{1/2-n} dm(v) ≤ C r_w^{-α/2}`. -/
theorem exists_lintegral_hMaj_le (hα : 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ w : Fin n → ℂ, w ∈ dom (rhoBall n) →
      ∫⁻ v in dom (rhoBall n), ENNReal.ofReal ((1 - nsq v) ^ (α - 1) * hMaj n α w v) ≤
        ENNReal.ofReal (C * (1 - nsq w) ^ (-(α / 2))) := by
  obtain ⟨C, hC0, hC⟩ := exists_mul_lintegral_ball_le (n := n) α (δ := α / 2) (by linarith)
  refine ⟨C / (α / 2), by positivity, fun w hw ↦ ?_⟩
  have h := hC (α / 2) (α / 2) (by linarith) le_rfl (by ring) w (mem_dom_iff.1 hw)
  have hle : ∫⁻ v in dom (rhoBall n), ENNReal.ofReal ((1 - nsq v) ^ (α - 1) * hMaj n α w v) ≤
      ∫⁻ v in dom (rhoBall n), ENNReal.ofReal ((1 - nsq v) ^ (α / 2 - 1) *
        ‖1 - bdot w v‖ ^ (-(n + α)) * (1 - absASq w v) ^ (1 / 2 - n : ℝ)) := by
    refine setLIntegral_mono' measurableSet_domBall fun v hv ↦ ENNReal.ofReal_le_ofReal ?_
    have hr0 : 0 < 1 - nsq v := by linarith [mem_dom_iff.1 hv]
    have hr1 : 1 - nsq v ≤ 1 := by linarith [nsq_nonneg v]
    rw [hMaj, mul_assoc]
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)) ?_
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg ?_ _)
    rcases eq_or_ne w v with rfl | hne
    · rw [← norm_aFun_sq hw hw]
      have hw0 : 0 < 1 - nsq w := hr0
      have h1 : 1 - bdot w w = ((1 - nsq w : ℝ) : ℂ) := by
        rw [bdot_self]
        push_cast [nsq]
        rfl
      have h2 : aFun w w = 1 := by
        rw [aFun, h1, rhoBall_eq, neg_sub, Real.mul_self_sqrt hw0.le, div_self]
        exact_mod_cast hw0.ne'
      simp [h2]
    · exact (sub_pos.2 (absASq_mem hw hv hne).2).le
  have hα2 : 0 < α / 2 := by linarith
  have h2 := (mul_le_mul_right hle _).trans h
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos hα2, ENNReal.le_div_iff_mul_le
    (Or.inl (by simpa using hα2)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

end CH.Kernel
