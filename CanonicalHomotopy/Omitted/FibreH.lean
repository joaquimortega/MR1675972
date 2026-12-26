/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Omitted.Reflection
import CanonicalHomotopy.BoundaryKernel.Tangential

/-!
# The descent of `H^b_{α-1}` from the sphere of `ℂⁿ⁺¹`

The fibre integrals of the kernel `h^b_{α-1}` of `ℂⁿ⁺¹` give the kernel `h_α`: at the points
`(z, √(1 - |z|²) θ)` the tangential part of `H^b_{α-1} f̃` is `H'_α f`; see
`blueprint/M16_Omitted.md`, part E2.
-/

public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH.Kernel

variable {n : ℕ} {α : ℝ} {f : Form n} {z ζ : Fin n → ℂ} {τ : ℂ}

/-! ### The integrals over the disc -/

theorem integral_diskMeasure_mul (hα : 1 < α) (hτ : ‖τ‖ = 1) (F : ℂ → ℂ) :
    ∫ σ, F (σ * conj τ) ∂diskMeasure α = ∫ σ, F σ ∂diskMeasure α := by
  set c : Circle := ⟨conj τ, mem_sphere_zero_iff_norm.2 (by simpa using hτ)⟩
  have h1 : (rotation c : ℂ → ℂ) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
    ext σ
    rw [Set.mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  have h2 := (rotation c).measurePreserving.setIntegral_preimage_emb
    (rotation c).toHomeomorph.measurableEmbedding
    (fun σ ↦ ((α - 1) / π * (1 - ‖σ‖ ^ 2) ^ (α - 2)) • F σ) (Metric.ball 0 1)
  rw [h1] at h2
  rw [integral_diskMeasure hα, integral_diskMeasure hα, ← h2]
  refine setIntegral_congr_fun measurableSet_ball fun σ _ ↦ ?_
  have h3 : rotation c σ = σ * conj τ := by rw [rotation_apply, mul_comm]
  rw [LinearIsometryEquiv.norm_map, h3]

theorem mInt_eq (hα : 1 < α) (j k : ℝ) (a : ℂ) : mInt (α - 2) j k a =
    ∫ σ, (1 - a * conj σ) ^ (-j : ℂ) * (1 - conj a * σ) ^ (-k : ℂ) ∂diskMeasure α := by
  rw [mInt, integral_diskMeasure hα, show α - 2 + 1 = α - 1 by ring, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun σ _ ↦ ?_
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ### The kernel on the fibre -/

/-- The kernel of `ℂⁿ⁺¹` on the fibre over `ζ`, at the point over `z`, as a function of `σθ̄`. -/
noncomputable def gOne (α : ℝ) (q : ℕ) (ζ z : Fin n → ℂ) (s : ℂ) : ℂ := let m : ℝ := α + n - q - 1
  if q = 0 then -(Real.Gamma m / Real.Gamma (n + α) : ℝ) / (1 - bdot ζ z) ^ (m : ℂ) *
      ((Complex.log (1 - bdot z ζ) + Complex.log (1 - conj (aPar z ζ) * s)) * fibH (aPar z ζ) m 0 s)
  else ((q - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot z ζ) ^ q) * fibH (aPar z ζ) m q s

theorem re_one_sub_pos {a s : ℂ} (ha : ‖a‖ < 1) (hs : ‖s‖ ≤ 1) : 0 < (1 - a * s).re := by
  refine TauCeti.re_pos_of_norm_sub_one_lt_one ?_
  rw [sub_sub_cancel_left, norm_neg, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt ha

theorem log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  refine Complex.log_mul (fun h ↦ by simp [h] at hx) (fun h ↦ by simp [h] at hy) ⟨?_, ?_⟩
  · linarith [h1.1, h2.1]
  · linarith [h1.2, h2.2]

theorem hbScalar_snoc (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (q : ℕ) {σ : ℂ}
    (hσ : ‖σ‖ ≤ 1) (hτ : ‖τ‖ = 1) :
    hbScalar (n + 1) (α - 1) q (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * σ))
        (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ)) = gOne α q ζ z (σ * conj τ) := by
  set s := σ * conj τ with hs
  set a := aPar z ζ with haa
  have ha : ‖a‖ < 1 := norm_aPar_lt_one hz hζ.le h
  have hs1 : ‖s‖ ≤ 1 := by rwa [hs, norm_mul, Complex.norm_conj, hτ, mul_one]
  have hA := re_pos hζ.le hz
  have hB : 0 < (1 - bdot z ζ).re := by rw [← conj_bdot]; simpa using hA
  have hB0 : 1 - bdot z ζ ≠ 0 := fun h' ↦ by simp [h'] at hB
  have h1 : 0 < (1 - conj a * s).re := re_one_sub_pos (by simpa using ha) hs1
  have h2 : 0 < (1 - a * conj s).re := re_one_sub_pos ha (by simpa using hs1)
  have e1 : 1 - bdot (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ))
      (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * σ)) = (1 - bdot z ζ) * (1 - conj a * s) := by
    rw [bdot_snoc, haa, hs, aPar]
    simp only [map_div₀, map_mul, Complex.conj_ofReal, map_sub, map_one, conj_bdot]
    field_simp
    ring
  have e2 : 1 - bdot (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * σ))
      (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ)) = (1 - bdot ζ z) * (1 - a * conj s) := by
    have := congrArg conj e1
    simpa only [map_sub, map_mul, map_one, conj_bdot, Complex.conj_conj] using this
  have em : α - 1 + ((n + 1 : ℕ) : ℝ) - q - 1 = α + n - q - 1 := by push_cast; ring
  have eG : ((n + 1 : ℕ) : ℝ) + (α - 1) = n + α := by push_cast; ring
  simp only [hbScalar, gOne, fibH, em, eG, e1, e2, ← haa, TauCeti.mul_cpow_of_re_pos hA h2,
    Complex.cpow_neg, Nat.cast_zero, neg_zero, Complex.cpow_zero, mul_one]
  split_ifs with hq
  · rw [log_mul_of_re_pos hB h1]
    field_simp
  · rw [Complex.cpow_natCast, mul_pow]
    field_simp

theorem continuousOn_gOne (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (q : ℕ) :
    ContinuousOn (gOne α q ζ z) (Metric.closedBall 0 1) := by
  have ha := norm_aPar_lt_one hz hζ.le h
  have hlog : ContinuousOn (fun s ↦ Complex.log (1 - conj (aPar z ζ) * s))
      (Metric.closedBall 0 1) :=
    ContinuousOn.clog (by fun_prop) fun s hs ↦
      Or.inl (re_one_sub_pos (by simpa using ha) (by simpa using hs))
  unfold gOne
  split_ifs
  · exact continuousOn_const.mul ((continuousOn_const.add hlog).mul (continuousOn_fibH ha _ _))
  · exact continuousOn_const.mul (continuousOn_fibH ha _ _)

/-! ### The fibre integrals -/

/-- The combination of the components of `H^b f̃` in `fibreForm`. -/
noncomputable def tForm (z : Fin n → ℂ) (τ : ℂ) (J : Finset (Fin n)) : Finset (Fin (n + 1)) → ℂ :=
  basisForm (lowSet J) + ∑ j ∈ J,
    (-(τ / (√(1 - nsq z) : ℂ) * (-1) ^ (#J - 1) * (sgn j J * conj (z j)))) •
      basisForm (insert (Fin.last n) (lowSet (J.erase j)))

theorem tForm_lowSet (J I : Finset (Fin n)) : tForm z τ J (lowSet I) = basisForm J I := by
  have h1 : basisForm (lowSet J) (lowSet I) = basisForm J I := by
    have : lowSet I = lowSet J ↔ I = J := (Finset.map_injective Fin.castSuccEmb).eq_iff
    simp only [basisForm, Pi.single_apply, this]
  have h2 (L : Finset (Fin n)) : basisForm (insert (Fin.last n) (lowSet L)) (lowSet I) = 0 := by
    have : lowSet I ≠ insert (Fin.last n) (lowSet L) := fun h ↦
      last_notMem_lowSet I (h ▸ Finset.mem_insert_self _ _)
    simp [basisForm, this]
  simp [tForm, h1, h2]

theorem tForm_insert (J : Finset (Fin n)) :
    (fun L ↦ (-1 : ℂ) ^ #L * tForm z τ J (insert (Fin.last n) (lowSet L))) =
      (-(τ / (√(1 - nsq z) : ℂ))) • contract (fun j ↦ conj (z j)) (basisForm J) := by
  ext L
  have h1 : basisForm (lowSet J) (insert (Fin.last n) (lowSet L)) = 0 := by
    have : insert (Fin.last n) (lowSet L) ≠ lowSet J := fun h ↦
      last_notMem_lowSet J (h ▸ Finset.mem_insert_self _ _)
    simp [basisForm, this]
  have h2 (K : Finset (Fin n)) : basisForm (insert (Fin.last n) (lowSet K))
      (insert (Fin.last n) (lowSet L)) = basisForm K L := by
    have : insert (Fin.last n) (lowSet L) = insert (Fin.last n) (lowSet K) ↔ L = K := by
      refine ⟨fun h ↦ (Finset.map_injective Fin.castSuccEmb) ?_, fun h ↦ h ▸ rfl⟩
      have := congrArg (·.erase (Fin.last n)) h
      rw [erase_insert (last_notMem_lowSet _), erase_insert (last_notMem_lowSet _)] at this
      exact this
    simp only [basisForm, Pi.single_apply, this]
  simp only [tForm, contract_basisForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, h1, h2, zero_add, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have h3 := pow_card_basisForm (J.erase j) L
  rw [card_erase_of_mem hj] at h3
  have h4 : ((-1 : ℂ) ^ (#J - 1)) * (-1) ^ (#J - 1) = 1 := by rw [← mul_pow]; simp
  linear_combination (-(τ / (√(1 - nsq z) : ℂ) * (-1) ^ (#J - 1) * (sgn j J * conj (z j)))) * h3 -
    (τ / (√(1 - nsq z) : ℂ) * sgn j J * conj (z j) * basisForm (J.erase j) L) * h4

/-- The kernel of `ℂⁿ⁺¹` at the point over `z`, contracted with `tForm`. -/
noncomputable def upKernel (α : ℝ) (z : Fin n → ℂ) (τ : ℂ) (J : Finset (Fin n)) : Form (n + 1) :=
  fun K ζ ↦ conj (hbScalar (n + 1) (α - 1) #J ζ (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ))) *
    tForm z τ J K

theorem fibreForm_upKernel (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z) (hτ : ‖τ‖ = 1)
    (J I : Finset (Fin n)) {σ : ℂ} (hσ : ‖σ‖ ≤ 1) :
    fibreForm (rhoBall n) (upKernel α z τ J) ζ σ I =
      conj (gOne α #J ζ z (σ * conj τ)) * basisForm J I +
        conj (σ * conj τ * gOne α #J ζ z (σ * conj τ)) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
          wedge ζ (contract (fun j ↦ conj (z j)) (basisForm J)) I := by
  have hr : -rhoBall n ζ = 1 - nsq ζ := by rw [rhoBall_eq]; ring
  set G := conj (gOne α #J ζ z (σ * conj τ))
  have hk (K) : upKernel α z τ J K (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * σ)) = G * tForm z τ J K := by
    rw [upKernel, hbScalar_snoc hz hζ h _ hσ hτ]
  have h2 : (fun L ↦ (-1 : ℂ) ^ #L * upKernel α z τ J (insert (Fin.last n) (L.map Fin.castSuccEmb))
      (Fin.snoc ζ ((√(1 - nsq ζ) : ℂ) * σ))) =
      (G * -(τ / (√(1 - nsq z) : ℂ))) • contract (fun j ↦ conj (z j)) (basisForm J) := by
    ext L
    have h3 := congrFun (tForm_insert (z := z) (τ := τ) J) L
    simp only [Pi.smul_apply, smul_eq_mul, lowSet] at h3 ⊢
    rw [hk, mul_left_comm, h3, mul_assoc]
  rw [fibreForm, hr, h2, dbarRho_rhoBall, wedge_smul, hk,
    show I.map Fin.castSuccEmb = lowSet I from rfl, tForm_lowSet]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, G, mul_inv]
  ring

theorem integrable_fibreForm_upKernel (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (hτ : ‖τ‖ = 1) (J I : Finset (Fin n)) :
    Integrable (fun σ ↦ fibreForm (rhoBall n) (upKernel α z τ J) ζ σ I) (diskMeasure α) := by
  have hm : MapsTo (fun σ ↦ σ * conj τ) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun σ hσ ↦ by simpa [hτ] using hσ
  have hg : ContinuousOn (fun σ ↦ gOne α #J ζ z (σ * conj τ)) (Metric.closedBall 0 1) :=
    (continuousOn_gOne hz hζ h _).comp (by fun_prop) hm
  have hi := integrable_diskMeasure hα (F := fun σ ↦
      conj (gOne α #J ζ z (σ * conj τ)) * basisForm J I +
        conj (σ * conj τ * gOne α #J ζ z (σ * conj τ)) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
          wedge ζ (contract (fun j ↦ conj (z j)) (basisForm J)) I) (by fun_prop)
  refine hi.congr ?_
  filter_upwards [ae_diskMeasure α] with σ hσ
  exact (fibreForm_upKernel hz hζ h hτ J I (mem_ball_zero_iff.1 hσ).le).symm

theorem integral_fibreForm_upKernel (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (hτ : ‖τ‖ = 1) (J I : Finset (Fin n)) :
    ∫ σ, fibreForm (rhoBall n) (upKernel α z τ J) ζ σ I ∂diskMeasure α =
      conj (∫ s, gOne α #J ζ z s ∂diskMeasure α) * basisForm J I +
        conj (∫ s, s * gOne α #J ζ z s ∂diskMeasure α) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
          wedge ζ (contract (fun j ↦ conj (z j)) (basisForm J)) I := by
  set F : ℂ → ℂ := fun s ↦ conj (gOne α #J ζ z s) * basisForm J I +
    conj (s * gOne α #J ζ z s) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
      wedge ζ (contract (fun j ↦ conj (z j)) (basisForm J)) I with hF
  have h1 : ∫ σ, fibreForm (rhoBall n) (upKernel α z τ J) ζ σ I ∂diskMeasure α =
      ∫ σ, F (σ * conj τ) ∂diskMeasure α := by
    refine integral_congr_ae ?_
    filter_upwards [ae_diskMeasure α] with σ hσ
    exact fibreForm_upKernel hz hζ h hτ J I (mem_ball_zero_iff.1 hσ).le
  have hg := continuousOn_gOne (α := α) hz hζ h #J
  have i1 : Integrable (fun s ↦ conj (gOne α #J ζ z s)) (diskMeasure α) :=
    integrable_diskMeasure hα (by fun_prop)
  have i2 : Integrable (fun s ↦ conj (s * gOne α #J ζ z s)) (diskMeasure α) :=
    integrable_diskMeasure hα (by fun_prop)
  rw [h1, integral_diskMeasure_mul hα hτ, hF,
    integral_add (i1.mul_const _) ((i2.mul_const _).mul_const _), integral_mul_const,
    integral_mul_const, integral_mul_const, integral_conj, integral_conj]

theorem aFun_eq_aPar (ζ z : Fin n → ℂ) : aFun ζ z = aPar z ζ := by
  rw [aFun, aPar, rhoBall_eq, rhoBall_eq, neg_sub, neg_sub, Complex.ofReal_mul]

theorem kernelH_eq_integral_zero (hα : 1 < α) (J I : Finset (Fin n)) (hq : #J = 0) :
    kernelH α J ζ z I = (∫ s, gOne α #J ζ z s ∂diskMeasure α) * basisForm J I +
      (∫ s, s * gOne α #J ζ z s ∂diskMeasure α) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
        wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)) I := by
  have hJ := card_eq_zero.1 hq
  subst hJ
  have hc : contract z (basisForm (∅ : Finset (Fin n))) = 0 := by
    rw [contract_basisForm, sum_empty]
  have hw : wedge (fun j ↦ conj (ζ j)) (0 : Finset (Fin n) → ℂ) I = 0 := by simp [wedge]
  rw [hc, hw, mul_zero, add_zero]
  simp only [kernelH, Finset.card_empty, ↓reduceIte, Pi.smul_apply, smul_eq_mul, gOne, aFun_eq_aPar,
    Nat.cast_zero]
  congr 1
  rw [integral_const_mul, integral_diskMeasure hα, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun s _ ↦ ?_
  simp only [fibH, Complex.real_smul, Nat.cast_zero, neg_zero, Complex.cpow_zero, mul_one]
  push_cast
  ring

theorem kernelH_eq_integral_pos (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (J I : Finset (Fin n)) (hq : ¬#J = 0) :
    kernelH α J ζ z I = (∫ s, gOne α #J ζ z s ∂diskMeasure α) * basisForm J I +
      (∫ s, s * gOne α #J ζ z s ∂diskMeasure α) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
        wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)) I := by
  have ha := norm_aPar_lt_one hz hζ.le h
  have hr : (√(1 - nsq ζ) : ℂ) * √(1 - nsq z) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hA0 : 1 - bdot ζ z ≠ 0 := fun h' ↦ by
    have := re_pos hζ.le hz
    simp [h'] at this
  have h1 : mInt (α - 2) (α + n - #J - 1) #J (aPar z ζ) =
      ∫ s, fibH (aPar z ζ) (α + n - #J - 1) #J s ∂diskMeasure α := by
    rw [mInt_eq hα]
    simp only [fibH, Complex.ofReal_natCast]
  have h2 : mInt (α - 1) (α + n - #J - 1 + 1) #J (aPar z ζ) =
      ∫ s, fibH (aPar z ζ) (α + n - #J - 1 + 1) #J s ∂diskMeasure (α + 1) := by
    rw [show α - 1 = α + 1 - 2 by ring, mInt_eq (by linarith)]
    simp only [fibH, Complex.ofReal_natCast]
  have h3 : ∫ s, s * fibH (aPar z ζ) (α + n - #J - 1) #J s ∂diskMeasure α =
      aPar z ζ * ((α + n - #J - 1 : ℝ) : ℂ) / α *
        ∫ s, fibH (aPar z ζ) (α + n - #J - 1 + 1) #J s ∂diskMeasure (α + 1) := by
    rw [integral_mul_fibH hα ha, integral_fibH (by linarith) ha, Complex.ofReal_add,
      Complex.ofReal_add, Complex.ofReal_one]
  have h4 : (1 - bdot ζ z) ^ ((α + n - #J - 1 + 1 : ℝ) : ℂ) =
      (1 - bdot ζ z) ^ ((α + n - #J - 1 : ℝ) : ℂ) * (1 - bdot ζ z) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hA0, Complex.cpow_one]
  have i1 (d : ℂ) : ∫ s, d * fibH (aPar z ζ) (α + n - #J - 1) #J s ∂diskMeasure α =
      d * ∫ s, fibH (aPar z ζ) (α + n - #J - 1) #J s ∂diskMeasure α := integral_const_mul _ _
  have i2 (d : ℂ) : ∫ s, s * (d * fibH (aPar z ζ) (α + n - #J - 1) #J s) ∂diskMeasure α =
      d * (aPar z ζ * ((α + n - #J - 1 : ℝ) : ℂ) / α *
        ∫ s, fibH (aPar z ζ) (α + n - #J - 1 + 1) #J s ∂diskMeasure (α + 1)) := by
    simp only [mul_left_comm _ d, integral_const_mul, h3]
  simp only [kernelH, hq, ↓reduceIte, gOne, aFun_eq_aPar, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Complex.real_smul, i1, i2, h1, h2, h4]
  have h5 : aPar z ζ = (√(1 - nsq ζ) : ℂ) * √(1 - nsq z) / (1 - bdot ζ z) := rfl
  have h6 : aPar z ζ * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ = (1 - bdot ζ z)⁻¹ := by
    rw [h5, div_mul_eq_mul_div, mul_inv_cancel₀ hr, one_div]
  set F₁ := ∫ s, fibH (aPar z ζ) (α + n - #J - 1) #J s ∂diskMeasure α
  set F₂ := ∫ s, fibH (aPar z ζ) (α + n - #J - 1 + 1) #J s ∂diskMeasure (α + 1)
  set r := (√(1 - nsq ζ) : ℂ) * √(1 - nsq z)
  set A := 1 - bdot ζ z
  set B := 1 - bdot z ζ
  set W := wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)) I
  set m : ℝ := α + n - #J - 1
  set c : ℝ := (#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α)
  set P := A ^ (m : ℂ)
  clear_value A B P F₁ F₂ W m
  simp only [c, Complex.ofReal_div, Complex.ofReal_mul]
  linear_combination (-((((#J - 1).factorial : ℝ) : ℂ) * (Real.Gamma m : ℂ) /
    (Real.Gamma (n + α) : ℂ) /
    (P * B ^ #J) * ((m : ℂ) / α) * F₂ * W)) * h6

/-- The integrals of `gOne` are the coefficients of the kernel `h_α`. -/
theorem kernelH_eq_integral (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (J I : Finset (Fin n)) :
    kernelH α J ζ z I = (∫ s, gOne α #J ζ z s ∂diskMeasure α) * basisForm J I +
      (∫ s, s * gOne α #J ζ z s ∂diskMeasure α) * ((√(1 - nsq ζ) : ℂ) * √(1 - nsq z))⁻¹ *
        wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)) I := by
  by_cases hq : #J = 0
  · exact kernelH_eq_integral_zero hα J I hq
  · exact kernelH_eq_integral_pos hα hz hζ h J I hq

theorem integral_fibreForm_eq_conj (hα : 1 < α) (hz : nsq z < 1) (hζ : nsq ζ < 1) (h : ζ ≠ z)
    (hτ : ‖τ‖ = 1) (J I : Finset (Fin n)) :
    ∫ σ, fibreForm (rhoBall n) (upKernel α z τ J) ζ σ I ∂diskMeasure α =
      conj (kernelH α J ζ z I) := by
  rw [integral_fibreForm_upKernel hα hz hζ h hτ, kernelH_eq_integral hα hz hζ h]
  simp only [map_add, map_mul, map_inv₀, Complex.conj_ofReal, conj_basisForm, conj_wedge,
    conj_contract, Complex.conj_conj]

/-! ### The descent -/

theorem nsq_snoc_sqrt (hz : nsq z ≤ 1) (hτ : ‖τ‖ = 1) :
    nsq (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ) : Fin (n + 1) → ℂ) = 1 := by
  rw [nsq_snoc, norm_mul, hτ, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  ring

theorem continuousOn_lift_of_smooth (hf : SmoothUpTo (rhoBall n) f) (K : Finset (Fin (n + 1))) :
    ContinuousOn (lift f K) {ζ | nsq ζ ≤ 1} :=
  continuousOn_lift (fun J ↦ closure_domBall (n := n) ▸ (hf J).continuousOn) K

/-- The combination of the components of `H^b f̃` is the pairing of `f̃` with `upKernel`. -/
theorem fibreForm_opHBdry_eq_ip (hα : 1 < α) (hf : SmoothUpTo (rhoBall n) f) (hz : nsq z < 1)
    (hτ : ‖τ‖ = 1) (J : Finset (Fin n)) :
    fibreForm (rhoBall n) (opHBdry (α - 1) (lift f)) z τ J =
      ip (rhoBall (n + 1)) (α - 1) (lift f) (upKernel α z τ J) := by
  set w : Fin (n + 1) → ℂ := Fin.snoc z ((√(1 - nsq z) : ℂ) * τ) with hw
  have hw1 : nsq w = 1 := nsq_snoc_sqrt hz.le hτ
  set G : Finset (Fin (n + 1)) → (Fin (n + 1) → ℂ) → ℂ := fun K ζ ↦
    (ballW (n + 1) (α - 1) ζ : ℂ) * hbScalar (n + 1) (α - 1) #J ζ w *
      ballInner ζ (lift f · ζ) (basisForm K)
  have hi (K) : IntegrableOn (G K) (dom (rhoBall (n + 1))) :=
    integrableOn_ballW_hbScalar_mul (by linarith) hw1 _
      (continuousOn_ballInner (continuousOn_lift_of_smooth hf) _)
  have hH (K : Finset (Fin (n + 1))) (hK : #K = #J) (hKu : K ≠ Finset.univ) :
      opHBdry (α - 1) (lift f) K w = ∫ ζ in dom (rhoBall (n + 1)), G K ζ := by
    have h1 : (fun L (ζ : Fin (n + 1) → ℂ) ↦ conj (kernelHBdry (α - 1) K ζ w L)) =
        fun L ζ ↦ conj (hbScalar (n + 1) (α - 1) #J ζ w) * basisForm K L := by
      funext L ζ
      rw [kernelHBdry_eq, hK, Pi.smul_apply, smul_eq_mul, map_mul, conj_basisForm]
    rw [opHBdry, ite_eq_right hKu, pairing, h1, ip_conj_mul]
  have hne (K : Finset (Fin (n + 1))) (hK : #K ≤ n) : K ≠ Finset.univ := fun h ↦ by
    rw [h, card_univ, Fintype.card_fin] at hK
    omega
  have hJn : #J ≤ n := (card_le_univ J).trans_eq (Fintype.card_fin n)
  have hlow := hH (lowSet J) (card_lowSet J) (hne _ ((card_lowSet J).trans_le hJn))
  have htop (j) (hj : j ∈ J) : opHBdry (α - 1) (lift f) (insert (Fin.last n) (lowSet (J.erase j)))
      w = ∫ ζ in dom (rhoBall (n + 1)), G (insert (Fin.last n) (lowSet (J.erase j))) ζ := by
    have h1 : #(insert (Fin.last n) (lowSet (J.erase j))) = #J := by
      rw [card_insert_last, card_erase_add_one hj]
    exact hH _ h1 (hne _ (h1.trans_le hJn))
  set c : Fin n → ℂ := fun j ↦ -(τ / (√(1 - nsq z) : ℂ) * (-1) ^ (#J - 1) * (sgn j J * conj (z j)))
  have hsum : ip (rhoBall (n + 1)) (α - 1) (lift f) (upKernel α z τ J) =
      ∫ ζ in dom (rhoBall (n + 1)), (G (lowSet J) ζ + ∑ j ∈ J,
        conj (c j) * G (insert (Fin.last n) (lowSet (J.erase j))) ζ) := by
    unfold upKernel
    rw [ip_conj_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp only [tForm, ballInner_add, ballInner_sum, ballInner_smul, G, mul_add, mul_sum, c, ← hw]
    exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)
  rw [hsum, integral_add (hi _) (integrable_finsetSum _ fun j _ ↦ (hi _).const_mul _),
    integral_finsetSum _ fun j _ ↦ (hi _).const_mul _]
  have hr : √(-rhoBall n z) = √(1 - nsq z) := by rw [rhoBall_eq, neg_sub]
  rw [fibreForm, hr, dbarRho_rhoBall, ← hw, show J.map Fin.castSuccEmb = lowSet J from rfl,
    hlow, sub_eq_add_neg, wedge, mul_sum, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
  rw [show (J.erase j).map Fin.castSuccEmb = lowSet (J.erase j) from rfl, htop j hj,
    integral_const_mul, card_erase_of_mem hj]
  simp only [c, map_neg, map_mul, map_div₀, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_conj, conj_sgn]
  ring

theorem integrableOn_density_upKernel (hα : 1 < α) (hf : SmoothUpTo (rhoBall n) f) (hz : nsq z < 1)
    (hτ : ‖τ‖ = 1) (J : Finset (Fin n)) :
    IntegrableOn (density (rhoBall (n + 1)) (α - 1) (lift f) (upKernel α z τ J))
      (dom (rhoBall (n + 1))) := by
  set c : ℝ := Real.Gamma ((n + 1 : ℕ) + (α - 1)) /
    (2 ^ (n + 1) * Real.pi ^ (n + 1) * Real.Gamma (α - 1))
  have hc : (c : ℂ) ≠ 0 := by
    have : 0 < c := div_pos (Real.Gamma_pos_of_pos (by push_cast; positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
    exact_mod_cast this.ne'
  refine ((integrableOn_ballW_hbScalar_mul (α := α - 1) (by linarith) (nsq_snoc_sqrt hz.le hτ) #J
    (continuousOn_ballInner (continuousOn_lift_of_smooth hf) (tForm z τ J))).const_mul
    (c : ℂ)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_domBall] with ζ hζ
  have h1 : (fun K ↦ upKernel α z τ J K ζ) = conj (hbScalar (n + 1) (α - 1) #J ζ
      (Fin.snoc z ((√(1 - nsq z) : ℂ) * τ))) • tForm z τ J := rfl
  rw [mul_assoc, ← Complex.conj_conj (hbScalar _ _ _ _ _), ← ballInner_smul, ← h1,
    ← const_mul_density (lift f) (upKernel α z τ J) hζ, inv_mul_cancel_left₀ hc]

/-- **The descent**: the tangential part of `H^b_{α-1} f̃` over `z` is `H'_α f (z)`. -/
theorem fibreForm_opHBdry (hn : 0 < n) (hα : 1 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hz : nsq z < 1) (hτ : ‖τ‖ = 1) (J : Finset (Fin n)) :
    fibreForm (rhoBall n) (opHBdry (α - 1) (lift f)) z τ J = opH α f J z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h6 : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ≠ z :=
    ae_restrict_of_ae (Measure.ae_ne volume z)
  have h5 : ip (rhoBall (n + 1)) (α - 1) (lift f) (upKernel α z τ J) =
      ip (rhoBall n) α f (opM (rhoBall n) α (upKernel α z τ J)) := by
    rw [← rhoUp_rhoBall]
    refine ip_lift_eq_ip_opM_of_integrable (isDefining_rhoBall n) hα ?_ ?_
    · rw [rhoUp_rhoBall]
      exact integrableOn_density_upKernel hα hf hz hτ J
    · filter_upwards [h6, ae_restrict_mem measurableSet_domBall] with ζ hζz hζ I
      exact integrable_fibreForm_upKernel hα hz (mem_dom_iff.1 hζ) hζz hτ J I
  rw [fibreForm_opHBdry_eq_ip hα hf hz hτ, h5, opH, pairing]
  refine ip_congr_ae (fun _ ↦ .rfl) fun I ↦ ?_
  filter_upwards [h6, ae_restrict_mem measurableSet_domBall] with ζ hζz hζ
  rw [opM_eq_integral hα]
  exact integral_fibreForm_eq_conj hα hz (mem_dom_iff.1 hζ) hζz hτ J I

end CH.Kernel
