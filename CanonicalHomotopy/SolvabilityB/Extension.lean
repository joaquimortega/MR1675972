/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Limit
public import CanonicalHomotopy.SolvabilityB.Restrict
public import CanonicalHomotopy.SolvabilityB.Trace
import CanonicalHomotopy.Solvability.ThreeWeight

/-!
# From the equation on `∂D` to the equation in `D`

A form `f ∈ L²_b` of degree `p` is the boundary value of a `∂̄`-closed form `F ∈ L²(D)`, if `f` is
orthogonal to `Ker ∂̄*_b`, or if `∂̄_b f = 0` and `p ≤ n - 2` (module M15, part B; see
`blueprint/M15_SolvabilityB.md`, section 4).

By the theorem of Riesz it is enough to prove `|∫_{∂D} f ∧ w| ≤ C ‖∂̄w‖_{L²(D)}` for the smooth
forms `w` of degree `m = n - p - 1`. On a neighbourhood `U_s` of `closure D`, `w = v + (w - v)`,
where `v` is the solution of `∂̄v = ∂̄w` given by the estimate `E(m)`, which has small norm near
`∂D`, and `w - v` is closed. After a regularization of radius comparable to `s` the closed part
does not contribute, and the part of `v` is estimated by the bound of the trace.

## Main definitions

* `pairTop a b`: the pairing `a ∧ b` of forms of complementary degrees.
* `KillsClosed`: `f` is orthogonal, for this pairing, to the regularizations of the closed forms.

## Main statements

* `pairTop_wedge`: `(c ∧ a, b) = (a, c ∧ b)`.
* `IsWeakDbarB.integral_pairTop`: if `∂̄_b u = v`, then `∫ (∂̄ρ ∧ v, K) = ∫ (∂̄ρ ∧ u, ∂̄K)`.
* `killsClosed_of_orthogonal`, `killsClosed_of_isClosedB`: the two cases.
* `KillsClosed.exists_hasTrace`: the form `F`.

## Implementation notes

The signs of `pairTop` are `(-1)^(∑_{j ∈ J} j)`. They differ from those of `a ∧ b` by a sign that
depends only on the degree of `a`, and with them the adjoint of `c ∧` is `c ∧` without a sign, for
forms of mixed degree. No Hodge star is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n p m : ℕ} {ρ : (Fin n → ℂ) → ℝ} {N : Set (Fin n → ℂ)} {c s s₀ : ℝ} {f u v w K : Form n}

/-! ## The pairing of complementary degrees -/

/-- The sign `(-1)^(∑_{j ∈ J} j)`. -/
def topSign (J : Finset (Fin n)) : ℂ := ∏ j ∈ J, (-1) ^ (j : ℕ)

/-- The coefficient of `dz̄_1 ∧ … ∧ dz̄_n` in `a ∧ b`, up to a sign that depends only on the degree
of `a`. -/
def pairTop (a b : Finset (Fin n) → ℂ) : ℂ := ∑ J, topSign J * a J * b Jᶜ

theorem topSign_mul_self (J : Finset (Fin n)) : topSign J * topSign J = 1 := by
  rw [topSign, ← prod_mul_distrib]
  exact prod_eq_one fun j _ ↦ by rw [← mul_pow]; simp

theorem topSign_insert_mul_sgn {j : Fin n} {J : Finset (Fin n)} (hj : j ∉ J) :
    topSign (insert j J) * sgn j (insert j J) = topSign J * sgn j Jᶜ := by
  have hc : #{i ∈ J | i < j} + #{i ∈ Jᶜ | i < j} = (j : ℕ) := by
    rw [← card_union_of_disjoint, ← Fin.card_Iio j]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
      tauto
    · exact disjoint_left.2 fun i hi hi' ↦
        (mem_compl.1 (mem_filter.1 hi').1) (mem_filter.1 hi).1
  have h : sgn j J * sgn j Jᶜ = (-1) ^ (j : ℕ) := by
    rw [sgn, sgn, ← pow_add, hc]
  have hp : topSign (insert j J) = (-1) ^ (j : ℕ) * topSign J := prod_insert hj
  rw [sgn_insert_self, hp, ← h]
  linear_combination (topSign J * sgn j Jᶜ) * sgn_mul_self j J

/-- The summation by parts of the pairing. -/
theorem sum_topSign_mul_sgn (G : Fin n → Finset (Fin n) → Finset (Fin n) → ℂ) :
    ∑ J, ∑ j ∈ J, topSign J * sgn j J * G j (J.erase j) Jᶜ =
      ∑ J, ∑ j ∈ Jᶜ, topSign J * sgn j Jᶜ * G j J (Jᶜ.erase j) := by
  have h := sum_sum_compl_insert fun k I J ↦ topSign J * sgn k J * G k I Jᶜ
  rw [← h]
  refine sum_congr rfl fun J _ ↦ sum_congr rfl fun k hk ↦ ?_
  rw [compl_insert, topSign_insert_mul_sgn (mem_compl.1 hk)]

/-- `(a ∧ x, y) = (x, a ∧ y)`. -/
theorem pairTop_wedge (a : Fin n → ℂ) (x y : Finset (Fin n) → ℂ) :
    pairTop (wedge a x) y = pairTop x (wedge a y) := by
  have h := sum_topSign_mul_sgn fun j I L ↦ a j * x I * y L
  have h1 : pairTop (wedge a x) y =
      ∑ J, ∑ j ∈ J, topSign J * sgn j J * (a j * x (J.erase j) * y Jᶜ) := by
    refine sum_congr rfl fun J _ ↦ ?_
    rw [wedge, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  have h2 : pairTop x (wedge a y) =
      ∑ J, ∑ j ∈ Jᶜ, topSign J * sgn j Jᶜ * (a j * x J * y (Jᶜ.erase j)) := by
    refine sum_congr rfl fun J _ ↦ ?_
    rw [wedge, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h]

theorem pairTop_add_left (x x' y : Finset (Fin n) → ℂ) :
    pairTop (x + x') y = pairTop x y + pairTop x' y := by
  simp only [pairTop, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_smul_left (a : ℂ) (x y : Finset (Fin n) → ℂ) :
    pairTop (a • x) y = a * pairTop x y := by
  simp only [pairTop, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_sub_left (x x' y : Finset (Fin n) → ℂ) :
    pairTop (x - x') y = pairTop x y - pairTop x' y := by
  simp only [pairTop, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_add_right (x y y' : Finset (Fin n) → ℂ) :
    pairTop x (y + y') = pairTop x y + pairTop x y' := by
  simp only [pairTop, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_smul_right (a : ℂ) (x y : Finset (Fin n) → ℂ) :
    pairTop x (a • y) = a * pairTop x y := by
  simp only [pairTop, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_sub_right (x y y' : Finset (Fin n) → ℂ) :
    pairTop x (y - y') = pairTop x y - pairTop x y' := by
  simp only [pairTop, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem pairTop_single_right (x : Finset (Fin n) → ℂ) (J : Finset (Fin n)) (a : ℂ) :
    pairTop x (Pi.single Jᶜ a) = topSign J * x J * a := by
  rw [pairTop, sum_eq_single J]
  · rw [Pi.single_eq_same]
  · intro I _ h
    rw [Pi.single_eq_of_ne (compl_injective.ne h), mul_zero]
  · simp

/-- The pairing of forms with coefficients in `L²(σ₀)`. -/
theorem integrable_pairTop {μ : Measure (Fin n → ℂ)} {X Y : Form n} (hX : ∀ J, MemLp (X J) 2 μ)
    (hY : ∀ J, MemLp (Y J) 2 μ) : Integrable (fun x ↦ pairTop (X · x) (Y · x)) μ := by
  refine integrable_finsetSum _ fun J _ ↦ ?_
  refine (((hX J).integrable_mul (hY Jᶜ)).const_mul (topSign J)).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.mul_apply, mul_assoc]

theorem sq_norm_integral_pairTop_le {μ : Measure (Fin n → ℂ)} {X Y : Form n}
    (hX : ∀ J, MemLp (X J) 2 μ) (hY : ∀ J, MemLp (Y J) 2 μ) :
    ‖∫ x, pairTop (X · x) (Y · x) ∂μ‖ ^ 2 ≤
      (∫ x, normSum (X · x) ∂μ) * ∫ x, normSum (Y · x) ∂μ := by
  have ht (J : Finset (Fin n)) : ‖topSign J‖ = 1 := by simp [topSign, norm_prod]
  set a : Finset (Fin n) → ℝ := fun J ↦ ∫ x, ‖X J x‖ ^ 2 ∂μ
  set b : Finset (Fin n) → ℝ := fun J ↦ ∫ x, ‖Y J x‖ ^ 2 ∂μ
  have ha0 (J) : 0 ≤ a J := integral_nonneg fun _ ↦ by positivity
  have hb0 (J) : 0 ≤ b J := integral_nonneg fun _ ↦ by positivity
  have hi (J : Finset (Fin n)) : Integrable (fun x ↦ ‖X J x‖ * ‖Y Jᶜ x‖) μ :=
    (hX J).norm.integrable_mul (hY Jᶜ).norm
  have h1 : ‖∫ x, pairTop (X · x) (Y · x) ∂μ‖ ≤ ∑ J, √(a J) * √(b Jᶜ) := by
    have h2 : ‖∫ x, pairTop (X · x) (Y · x) ∂μ‖ ≤ ∫ x, ∑ J, ‖X J x‖ * ‖Y Jᶜ x‖ ∂μ := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun J _ ↦ hi J)
        (Eventually.of_forall fun x ↦ ?_)
      refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun J _ ↦ ?_)
      rw [norm_mul, norm_mul, ht, one_mul]
    rw [integral_finsetSum _ fun J _ ↦ hi J] at h2
    refine h2.trans (sum_le_sum fun J _ ↦ ?_)
    rw [← Real.sqrt_mul (ha0 J)]
    exact Real.le_sqrt_of_sq_le (sq_integral_norm_mul_le (hX J) (hY Jᶜ))
  have h3 : ∑ J, a J = ∫ x, normSum (X · x) ∂μ :=
    (integral_finsetSum _ fun J _ ↦ (hX J).norm.integrable_sq).symm
  have h4 : ∑ J, b Jᶜ = ∫ x, normSum (Y · x) ∂μ :=
    (Equiv.sum_comp (compl_involutive.toPerm _) b).trans
      (integral_finsetSum _ fun J _ ↦ (hY J).norm.integrable_sq).symm
  rw [← h3, ← h4]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  congr 1
  · exact sum_congr rfl fun J _ ↦ Real.sq_sqrt (ha0 J)
  · exact sum_congr rfl fun J _ ↦ Real.sq_sqrt (hb0 _)

theorem memLp_bdryMeasure_of_continuous (hρ : IsDefining ρ) {a : (Fin n → ℂ) → ℂ}
    (ha : Continuous a) : MemLp a 2 (bdryMeasure ρ) := by
  exact (memLp_top_bdryMeasure hρ ha.continuousOn).mono_exponent le_top

/-- The norm of `L²_b` bounds the norm of `∂̄ρ ∧ f` in `L²(σ₀)`. -/
theorem exists_integral_normSum_tang_le (hρ : IsDefining ρ) : ∃ A, 0 ≤ A ∧ ∀ f : Form n,
    MemL2B ρ f → ∫ x, normSum (tang ρ f x) ∂bdryMeasure ρ ≤ A * (ipB ρ f f).re := by
  obtain ⟨A, B, hA, -, h⟩ := exists_re_ipB_equiv hρ
  refine ⟨Fintype.card (Finset (Fin n)) * A, mul_nonneg (Nat.cast_nonneg _) hA, fun f hf ↦ ?_⟩
  have hm : MemLp (fun x ↦ tang ρ f x) 2 (bdryMeasure ρ) :=
    MemLp.of_eval fun K ↦ hf.memLp_tang hρ K
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h1 : ∫ x, normSum (tang ρ f x) ∂bdryMeasure ρ ≤
      ∫ x, (Fintype.card (Finset (Fin n)) : ℝ) * ‖tang ρ f x‖ ^ 2 ∂bdryMeasure ρ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ normSum_nonneg _)
      (hi.const_mul _) (Eventually.of_forall fun x ↦ ?_)
    refine (sum_le_card_nsmul _ _ (‖tang ρ f x‖ ^ 2) fun J _ ↦ ?_).trans_eq ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) 2
    · rw [nsmul_eq_mul, card_univ]
  rw [integral_const_mul] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (h f hf).1 (Nat.cast_nonneg _))

/-! ## The pairing with a closed form -/

/-- Duality: if `∂̄_b u = v`, then `∫_{∂D} (∂̄ρ ∧ v, K) dσ₀ = ∫_{∂D} (∂̄ρ ∧ u, ∂̄K) dσ₀` for smooth
`K`. -/
theorem IsWeakDbarB.integral_pairTop (hρ : IsDefining ρ) (h : IsWeakDbarB ρ u v)
    (hu : MemL2B ρ u) (hv : MemL2B ρ v) (hK : ∀ J, ContDiff ℝ ∞ (K J)) :
    ∫ x, pairTop (tang ρ v x) (K · x) ∂bdryMeasure ρ =
      ∫ x, pairTop (tang ρ u x) (dbar K · x) ∂bdryMeasure ρ := by
  have hKm (J) : MemLp (K J) 2 (bdryMeasure ρ) :=
    memLp_bdryMeasure_of_continuous hρ (hK J).continuous
  have hp (x : Fin n → ℂ) :
      ∑ J, topSign J * wedge (fun j ↦ dzbar j (K Jᶜ) x) (tang ρ u x) J =
        pairTop (tang ρ u x) (dbar K · x) := by
    have e := sum_topSign_mul_sgn fun j I L ↦ dzbar j (K L) x * tang ρ u x I
    refine (sum_congr rfl fun J _ ↦ ?_).trans (e.trans (sum_congr rfl fun J _ ↦ ?_))
    · rw [wedge, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    · change _ = topSign J * tang ρ u x J * dbar K Jᶜ x
      rw [dbar, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
  have hL (J : Finset (Fin n)) : Integrable
      (fun x ↦ topSign J * (tang ρ v x J * K Jᶜ x)) (bdryMeasure ρ) :=
    ((hv.memLp_tang hρ J).integrable_mul (hKm Jᶜ)).const_mul _
  have hR (J : Finset (Fin n)) : Integrable
      (fun x ↦ topSign J * wedge (fun j ↦ dzbar j (K Jᶜ) x) (tang ρ u x) J) (bdryMeasure ρ) :=
    (integrable_wedge_dzbar_tang hρ hu (hK Jᶜ) J).const_mul _
  have e1 : (fun x ↦ pairTop (tang ρ v x) (K · x)) =
      fun x ↦ ∑ J, topSign J * (tang ρ v x J * K Jᶜ x) := by
    funext x
    exact sum_congr rfl fun J _ ↦ mul_assoc _ _ _
  simp_rw [e1, ← hp]
  rw [integral_finsetSum _ fun J _ ↦ hL J, integral_finsetSum _ fun J _ ↦ hR J]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, h (K Jᶜ) (hK _) J]

/-- The functional `f ↦ ∫_{∂D} (∂̄ρ ∧ f, K) dσ₀` is continuous on `L²_b`. -/
theorem integral_pairTop_eq_zero_of_tendsto (hρ : IsDefining ρ) {F : ℕ → Form n}
    (hF : ∀ k, MemL2B ρ (F k)) (hf : MemL2B ρ f) (hK : ∀ J, Continuous (K J))
    (h : Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0))
    (h0 : ∀ k, ∫ x, pairTop (tang ρ (F k) x) (K · x) ∂bdryMeasure ρ = 0) :
    ∫ x, pairTop (tang ρ f x) (K · x) ∂bdryMeasure ρ = 0 := by
  obtain ⟨A, -, hbound⟩ := exists_integral_normSum_tang_le hρ
  have hKm (J) : MemLp (K J) 2 (bdryMeasure ρ) := memLp_bdryMeasure_of_continuous hρ (hK J)
  have htm (g : Form n) (hg : MemL2B ρ g) (J) :
      MemLp (fun x ↦ tang ρ g x J) 2 (bdryMeasure ρ) := hg.memLp_tang hρ J
  set I := ∫ x, pairTop (tang ρ f x) (K · x) ∂bdryMeasure ρ
  set W := ∫ x, normSum (K · x) ∂bdryMeasure ρ
  have hW : 0 ≤ W := integral_nonneg fun _ ↦ normSum_nonneg _
  have hle (k : ℕ) : ‖I‖ ^ 2 ≤ A * (ipB ρ (F k - f) (F k - f)).re * W := by
    have hX := (hF k).sub hρ hf
    have e : ∫ x, pairTop (tang ρ (F k - f) x) (K · x) ∂bdryMeasure ρ = -I := by
      have e1 : (fun x ↦ pairTop (tang ρ (F k - f) x) (K · x)) =
          fun x ↦ pairTop (tang ρ (F k) x) (K · x) - pairTop (tang ρ f x) (K · x) := by
        funext x
        rw [tang_sub, pairTop_sub_left]
      have i1 : Integrable (fun x ↦ pairTop (tang ρ (F k) x) (K · x)) (bdryMeasure ρ) :=
        integrable_pairTop (htm _ (hF k)) hKm
      have i2 : Integrable (fun x ↦ pairTop (tang ρ f x) (K · x)) (bdryMeasure ρ) :=
        integrable_pairTop (htm _ hf) hKm
      rw [e1, integral_sub i1 i2, h0 k, zero_sub]
    have h1 : ‖∫ x, pairTop (tang ρ (F k - f) x) (K · x) ∂bdryMeasure ρ‖ ^ 2 ≤
        (∫ x, normSum (tang ρ (F k - f) x) ∂bdryMeasure ρ) * W :=
      sq_norm_integral_pairTop_le (htm _ hX) hKm
    rw [e, norm_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hbound _ hX) hW)
  have hlim := (h.const_mul A).mul_const W
  rw [mul_zero, zero_mul] at hlim
  have h2 : ‖I‖ ^ 2 ≤ 0 := ge_of_tendsto' hlim hle
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (by positivity)))

/-- The pairing with `f` is continuous for the uniform convergence on `∂D`. -/
theorem tendsto_integral_pairTop (hρ : IsDefining ρ) (hf : MemL2B ρ f) {F : ℕ → Form n}
    (hF : ∀ k J, Continuous (F k J)) (hK : ∀ J, Continuous (K J))
    (h : ∀ η > 0, ∀ᶠ k in atTop, ∀ x ∈ frontier (dom ρ), ∀ J, ‖F k J x - K J x‖ ≤ η) :
    Tendsto (fun k ↦ ∫ x, pairTop (tang ρ f x) (F k · x) ∂bdryMeasure ρ) atTop
      (𝓝 (∫ x, pairTop (tang ρ f x) (K · x) ∂bdryMeasure ρ)) := by
  have htm (J) : MemLp (fun x ↦ tang ρ f x J) 2 (bdryMeasure ρ) := hf.memLp_tang hρ J
  have hFm (k J) : MemLp (F k J) 2 (bdryMeasure ρ) :=
    memLp_bdryMeasure_of_continuous hρ (hF k J)
  have hKm (J) : MemLp (K J) 2 (bdryMeasure ρ) := memLp_bdryMeasure_of_continuous hρ (hK J)
  set a := ∫ x, normSum (tang ρ f x) ∂bdryMeasure ρ
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ normSum_nonneg _
  set M := (bdryMeasure ρ).real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set d : ℝ := (Fintype.card (Finset (Fin n)) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set B := a * (d * M)
  have hB : 0 ≤ B := mul_nonneg ha (mul_nonneg hd hM0)
  set η := √(ε ^ 2 / (B + 1))
  have hη0 : 0 < η := Real.sqrt_pos.2 (div_pos (pow_pos hε 2) (by linarith))
  have hη2 : η ^ 2 = ε ^ 2 / (B + 1) := Real.sq_sqrt (by positivity)
  filter_upwards [h η hη0] with k hk
  have i1 : Integrable (fun x ↦ pairTop (tang ρ f x) (F k · x)) (bdryMeasure ρ) :=
    integrable_pairTop htm (hFm k)
  have i2 : Integrable (fun x ↦ pairTop (tang ρ f x) (K · x)) (bdryMeasure ρ) :=
    integrable_pairTop htm hKm
  have h1 : ‖∫ x, pairTop (tang ρ f x) ((F k - K) · x) ∂bdryMeasure ρ‖ ^ 2 ≤
      a * ∫ x, normSum ((F k - K) · x) ∂bdryMeasure ρ :=
    sq_norm_integral_pairTop_le htm fun J ↦ (hFm k J).sub (hKm J)
  have h2 : ∫ x, normSum ((F k - K) · x) ∂bdryMeasure ρ ≤ d * η ^ 2 * M := by
    have h3 : ∫ x, normSum ((F k - K) · x) ∂bdryMeasure ρ ≤
        ∫ _, d * η ^ 2 ∂bdryMeasure ρ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ normSum_nonneg _)
        (integrable_const _) ?_
      filter_upwards [ae_mem_frontier ρ] with x hx
      refine (sum_le_card_nsmul _ _ (η ^ 2) fun J _ ↦ ?_).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _) (hk x hx J) 2
      · rw [nsmul_eq_mul, card_univ]
    rw [integral_const, smul_eq_mul, ← hM] at h3
    exact h3.trans_eq (mul_comm _ _)
  have e : ∫ x, pairTop (tang ρ f x) ((F k - K) · x) ∂bdryMeasure ρ =
      (∫ x, pairTop (tang ρ f x) (F k · x) ∂bdryMeasure ρ) -
        ∫ x, pairTop (tang ρ f x) (K · x) ∂bdryMeasure ρ := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ pairTop_sub_right _ _ _)
  rw [dist_eq_norm, ← e]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt ?_)
  refine (mul_le_mul_of_nonneg_left h2 ha).trans_lt ?_
  have e2 : a * (d * η ^ 2 * M) = B * η ^ 2 := by ring
  rw [e2, hη2, mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith [pow_pos hε 2]

/-- A form that is orthogonal to `Ker ∂̄*_b` is orthogonal, for the pairing, to the smooth forms
that are closed on `∂D`. -/
theorem integral_pairTop_eq_zero_of_orthogonal (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (h : ∀ s, IsAdjointDbarB ρ s 0 → ipB ρ f s = 0) (hK : ∀ J, ContDiff ℝ ∞ (K J))
    (h0 : ∀ x ∈ frontier (dom ρ), ∀ J, dbar K J x = 0) :
    ∫ x, pairTop (tang ρ f x) (K · x) ∂bdryMeasure ρ = 0 := by
  have hKm (J) : MemLp (K J) 2 (bdryMeasure ρ) :=
    memLp_bdryMeasure_of_continuous hρ (hK J).continuous
  have hint (g : Form n) (hg : MemL2B ρ g) :
      Integrable (fun x ↦ pairTop (tang ρ g x) (K · x)) (bdryMeasure ρ) :=
    integrable_pairTop (X := fun J x ↦ tang ρ g x J) (fun J ↦ hg.memLp_tang hρ J) hKm
  set P : Form n → Prop := fun g ↦
    MemL2B ρ g ∧ ∫ x, pairTop (tang ρ g x) (K · x) ∂bdryMeasure ρ = 0
  have h00 : P 0 := ⟨MemL2B.zero, by simp [tang_zero, pairTop]⟩
  have hadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb ↦ by
    refine ⟨ha.1.add hρ hb.1, ?_⟩
    simp_rw [tang_add, pairTop_add_left]
    rw [integral_add (hint a ha.1) (hint b hb.1), ha.2, hb.2, add_zero]
  have hsmul : ∀ (c : ℂ) a, P a → P (c • a) := fun c a ha ↦ by
    refine ⟨ha.1.const_smul c, ?_⟩
    simp_rw [tang_smul, pairTop_smul_left]
    rw [integral_const_mul, ha.2, mul_zero]
  obtain ⟨p, hp, hpo⟩ := exists_projB hρ (P := P) (fun _ h ↦ h.1) h00 hadd hsmul
    (fun F g hF hg ht ↦ ⟨hg, integral_pairTop_eq_zero_of_tendsto hρ (fun k ↦ (hF k).1) hg
      (fun J ↦ (hK J).continuous) ht fun k ↦ (hF k).2⟩) hf
  have he := hf.sub hρ hp.1
  have hrange (a v : Form n) (ha : MemL2B ρ a) (hv : MemL2B ρ v) (hav : IsWeakDbarB ρ a v) :
      P v := by
    refine ⟨hv, ?_⟩
    rw [hav.integral_pairTop hρ ha hv hK]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_frontier ρ] with x hx
    refine sum_eq_zero fun J _ ↦ ?_
    change _ * dbar K Jᶜ x = 0
    rw [h0 x hx, mul_zero]
  have hek : IsAdjointDbarB ρ (f - p) 0 := by
    refine (isAdjointDbarB_zero_iff hρ).2 ⟨he, fun a v ha hv hav ↦ ?_⟩
    rw [← ipB_conj_symm hρ, hpo v (hrange a v ha hv hav), map_zero]
  have h1 : ipB ρ f (f - p) = 0 := h _ hek
  have h2 : ipB ρ p (f - p) = 0 := by rw [← ipB_conj_symm hρ, hpo p hp, map_zero]
  have h3 : ipB ρ (f - p) (f - p) = 0 := by
    rw [ipB_sub_left hρ hf hp.1 he, h1, h2, sub_zero]
  have h4 := tangEq_zero_of_ipB_self hρ he h3
  rw [← hp.2]
  refine integral_congr_ae (h4.mono fun x hx ↦ ?_)
  rw [tang_sub, tang_zero, sub_eq_zero] at hx
  simp only [hx]

/-- `f` is orthogonal, for the pairing, to the regularizations of the closed forms of degree `m` in
`L²(U_s)`, for all `s < s₀`. -/
def KillsClosed (ρ : (Fin n → ℂ) → ℝ) (N : Set (Fin n → ℂ)) (s₀ : ℝ) (m : ℕ) (f : Form n) : Prop :=
  ∀ s, 0 < s → s < s₀ → ∀ g : Form n, IsDegree m g →
    (∀ J, MemLp (g J) 2 (volume.restrict (collar ρ N s))) → IsWeakDbar (collar ρ N s) g 0 →
      ∀ b : ContDiffBump (0 : Fin n → ℂ),
        (∀ x ∈ frontier (dom ρ), Metric.closedBall x b.rOut ⊆ collar ρ N s) →
          ∫ x, pairTop (tang ρ f x) (fun J ↦ moll b ((collar ρ N s).indicator (g J)) x)
            ∂bdryMeasure ρ = 0

/-- First case: `f` is orthogonal to `Ker ∂̄*_b`. -/
theorem killsClosed_of_orthogonal (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀) (hf : MemL2B ρ f)
    (h : ∀ s, IsAdjointDbarB ρ s 0 → ipB ρ f s = 0) (m : ℕ) : KillsClosed ρ N s₀ m f := by
  intro s _ _ g _ hg hgc b hb
  set U := collar ρ N s
  have hU : IsOpen U := hN.isOpen_collar hρ s
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (hN.volume_collar_lt_top s).ne
  have hgi (J) : IntegrableOn (g J) U := (hg J).integrable one_le_two
  have hK (J) : ContDiff ℝ ∞ (moll b (U.indicator (g J))) :=
    contDiff_moll b ((hgi J).integrable_indicator hU.measurableSet).locallyIntegrable
  refine integral_pairTop_eq_zero_of_orthogonal hρ hf h
    (K := fun J ↦ moll b (U.indicator (g J))) hK fun x hx J ↦ ?_
  rw [dbar_moll_indicator hU hgc hgi b (hb x hx) J]
  simp [moll]

/-- Second case: `∂̄_b f = 0`, and the degree `m + 1` is positive. -/
theorem killsClosed_of_isClosedB (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀) (hf : IsClosedB ρ f)
    (m : ℕ) : KillsClosed ρ N s₀ (m + 1) f := by
  intro s _ hs g hgm hg hgc b hb
  obtain ⟨w, -, hw, hwg, -⟩ := hN.exists_isWeakDbar hρ hs hgm hg hgc one_pos
  set U := collar ρ N s
  have hU : IsOpen U := hN.isOpen_collar hρ s
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (hN.volume_collar_lt_top s).ne
  have hwi (J) : IntegrableOn (w J) U := (hw J).integrable one_le_two
  set W : Form n := fun J ↦ moll b (U.indicator (w J))
  have hW (J) : ContDiff ℝ ∞ (W J) :=
    contDiff_moll b ((hwi J).integrable_indicator hU.measurableSet).locallyIntegrable
  have h1 := hf.2.integral_pairTop hρ hf.1 MemL2B.zero hW
  have h2 : ∫ x, pairTop (tang ρ (0 : Form n) x) (W · x) ∂bdryMeasure ρ = 0 := by
    simp [tang_zero, pairTop]
  rw [h2] at h1
  refine Eq.trans (integral_congr_ae ?_) h1.symm
  filter_upwards [ae_mem_frontier ρ] with x hx
  congr 1
  funext J
  exact (dbar_moll_indicator hU hwg hwi b (hb x hx) J).symm

/-! ## The estimate -/

private theorem isDegree_dbar (hw : IsDegree m w) : IsDegree (m + 1) (dbar w) := by
  intro J hJ
  funext z
  refine sum_eq_zero fun j hj ↦ ?_
  have hc : #(J.erase j) ≠ m := fun h ↦ hJ (by rw [← card_erase_add_one hj, h])
  have e : dzbar j (w (J.erase j)) z = 0 := by
    rw [hw _ hc]
    exact dzbar_const 0
  rw [e, mul_zero]

/-- On `U_s`, a smooth form `w` is the sum of a closed form and of a form `v` that is small near
`∂D`. -/
theorem exists_isWeakDbar_sub_closed (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀) (hs0 : 0 < s)
    (hs : s < s₀) (hw : IsDegree m w) (hwc : ∀ J, ContDiff ℝ ∞ (w J)) :
    ∃ v : Form n, IsDegree m v ∧ (∀ J, MemLp (v J) 2 (volume.restrict (collar ρ N s))) ∧
      IsWeakDbar (collar ρ N s) (w - v) 0 ∧
      ∫ z in {z ∈ collar ρ N s | -s < ρ z}, normSum (v · z) ≤
        100 / c * s * ∫ z in collar ρ N s, normSum (dbar w · z) := by
  have hU : IsOpen (collar ρ N s) := hN.isOpen_collar hρ s
  have hwm (J) : MemLp (w J) 2 (volume.restrict (collar ρ N s)) :=
    hN.memLp_of_continuous s (hwc J).continuous
  have hdw (J) : MemLp (dbar w J) 2 (volume.restrict (collar ρ N s)) :=
    hN.memLp_of_continuous s (contDiff_dbar hwc J).continuous
  have h : IsWeakDbar (collar ρ N s) w (dbar w) :=
    IsWeakDbar.of_contDiffOn hU fun J ↦ (contDiff_infty.1 (hwc J) 1).contDiffOn
  obtain ⟨v, hvm, hv2, hvw, hv⟩ := hN.exists_isWeakDbar hρ hs (isDegree_dbar hw) hdw
    h.isWeakDbar_zero (ε := 2 * s) (by positivity)
  refine ⟨v, hvm, hv2, ?_, ?_⟩
  · have h' := IsWeakDbar.sub hU h hvw (fun J ↦ locallyIntegrableOn_of_memLp_two (hwm J))
      (fun J ↦ locallyIntegrableOn_of_memLp_two (hdw J))
      (fun J ↦ locallyIntegrableOn_of_memLp_two (hv2 J))
      (fun J ↦ locallyIntegrableOn_of_memLp_two (hdw J))
    rwa [sub_self] at h'
  · rw [show s - 2 * s = -s by ring] at hv
    exact hv.trans_eq (by ring)

/-- The bound of the trace for all the coefficients of the regularization of a form `v` of
`L²(U)`. -/
private theorem integral_normSum_moll_indicator_le {C : ℝ}
    (htr : ∀ b : ContDiffBump (0 : Fin n → ℂ), b.rOut ≤ 1 → b.rOut ≤ 2 * b.rIn →
      ∀ V : (Fin n → ℂ) → ℂ, MemLp V 2 → ∀ S,
        (∀ x ∈ frontier (dom ρ), Metric.closedBall x b.rOut ⊆ S) →
          ∫ x, ‖moll b V x‖ ^ 2 ∂bdryMeasure ρ ≤ C / b.rOut * ∫ w in S, ‖V w‖ ^ 2)
    {U S : Set (Fin n → ℂ)} (hU : MeasurableSet U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hv : ∀ J, MemLp (v J) 2 (volume.restrict U)) (b : ContDiffBump (0 : Fin n → ℂ))
    (h1 : b.rOut ≤ 1) (h2 : b.rOut ≤ 2 * b.rIn)
    (hball : ∀ x ∈ frontier (dom ρ), Metric.closedBall x b.rOut ⊆ S)
    (hm : ∀ J, MemLp (moll b (U.indicator (v J))) 2 (bdryMeasure ρ)) :
    ∫ x, normSum (fun J ↦ moll b (U.indicator (v J)) x) ∂bdryMeasure ρ ≤
      C / b.rOut * ∫ z in S, normSum (v · z) := by
  have hvS (J) : IntegrableOn (fun z ↦ ‖v J z‖ ^ 2) S := by
    have h4 : Integrable (fun z ↦ ‖v J z‖ ^ 2) (volume.restrict U) := (hv J).norm.integrable_sq
    exact IntegrableOn.mono_set h4 hSU
  have h3 (J) : ∫ x, ‖moll b (U.indicator (v J)) x‖ ^ 2 ∂bdryMeasure ρ ≤
      C / b.rOut * ∫ z in S, ‖v J z‖ ^ 2 := by
    have e : ∫ z in S, ‖U.indicator (v J) z‖ ^ 2 = ∫ z in S, ‖v J z‖ ^ 2 :=
      setIntegral_congr_fun hS fun z hz ↦ by simp only [Set.indicator_of_mem (hSU hz)]
    rw [← e]
    exact htr b h1 h2 _ ((memLp_indicator_iff_restrict hU.nullMeasurableSet).2 (hv J)) S hball
  have e2 : ∫ z in S, normSum (v · z) = ∑ J, ∫ z in S, ‖v J z‖ ^ 2 :=
    integral_finsetSum _ fun J _ ↦ hvS J
  have e3 : ∫ x, normSum (fun J ↦ moll b (U.indicator (v J)) x) ∂bdryMeasure ρ =
      ∑ J, ∫ x, ‖moll b (U.indicator (v J)) x‖ ^ 2 ∂bdryMeasure ρ :=
    integral_finsetSum _ fun J _ ↦ (hm J).norm.integrable_sq
  rw [e2, e3, mul_sum]
  exact sum_le_sum fun J _ ↦ h3 J

/-- The estimate for the regularizations of `w`, with a constant that does not depend on `s`. -/
theorem KillsClosed.exists_sq_norm_integral_moll_le (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀)
    (hf : MemL2B ρ f) (h : KillsClosed ρ N s₀ m f) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ * s₀ ≤ 1)
    (hr : ∀ s, 0 < s → s < s₀ → ∀ x ∈ closure (dom ρ),
      ∀ y ∈ Metric.closedBall x (κ * s), y ∈ N ∧ |ρ y - ρ x| < s) :
    ∃ C, 0 ≤ C ∧ ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) → ∀ s, 0 < s → s < s₀ →
      ∀ b : ContDiffBump (0 : Fin n → ℂ), b.rOut = κ * s → b.rOut ≤ 2 * b.rIn →
        ‖∫ x, pairTop (tang ρ f x) (fun J ↦ moll b ((collar ρ N s).indicator (w J)) x)
            ∂bdryMeasure ρ‖ ^ 2 ≤
          C * ∫ z in collar ρ N s, normSum (dbar w · z) := by
  obtain ⟨Ct, hCt, htr⟩ := exists_integral_sq_moll_le hρ
  set a := ∫ x, normSum (tang ρ f x) ∂bdryMeasure ρ
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ normSum_nonneg _
  have hc := hN.c_pos
  refine ⟨a * Ct * 100 / (κ * c), by positivity, fun w hw hwc s hs hs' b hb hb2 ↦ ?_⟩
  obtain ⟨v, hvm, hv2, hvc, hv⟩ := exists_isWeakDbar_sub_closed hρ hN hs hs' hw hwc
  have hwm (J) : MemLp (w J) 2 (volume.restrict (collar ρ N s)) :=
    hN.memLp_of_continuous s (hwc J).continuous
  set U := collar ρ N s with hUdef
  have hU : IsOpen U := hN.isOpen_collar hρ s
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (hN.volume_collar_lt_top s).ne
  set S := {z ∈ U | -s < ρ z}
  have hSm : MeasurableSet S :=
    hU.measurableSet.inter (isOpen_lt continuous_const hρ.contDiff.continuous).measurableSet
  have hδ1 : b.rOut ≤ 1 :=
    hb.le.trans ((mul_le_mul_of_nonneg_left hs'.le hκ.le).trans hκ1)
  have hball : ∀ x ∈ frontier (dom ρ), Metric.closedBall x b.rOut ⊆ S := fun x hx y hy ↦ by
    obtain ⟨hyN, hyr⟩ := hr s hs hs' x (frontier_subset_closure hx) y (hb ▸ hy)
    rw [rho_eq_zero_of_mem_frontier hρ hx, sub_zero, abs_lt] at hyr
    exact ⟨⟨hyN, hyr.2⟩, hyr.1⟩
  have hsub : ∀ x ∈ frontier (dom ρ), Metric.closedBall x b.rOut ⊆ U :=
    fun x hx y hy ↦ (hball x hx hy).1
  have hi (u : Form n) (hu : ∀ J, MemLp (u J) 2 (volume.restrict U)) (J) :
      LocallyIntegrable (U.indicator (u J)) := by
    have h1 : IntegrableOn (u J) U := (hu J).integrable one_le_two
    exact (h1.integrable_indicator hU.measurableSet).locallyIntegrable
  set MW : Form n := fun J ↦ moll b (U.indicator (w J))
  set MV : Form n := fun J ↦ moll b (U.indicator (v J))
  have hMW (J) : MemLp (MW J) 2 (bdryMeasure ρ) :=
    memLp_bdryMeasure_of_continuous hρ (contDiff_moll b (hi w hwm J)).continuous
  have hMV (J) : MemLp (MV J) 2 (bdryMeasure ρ) :=
    memLp_bdryMeasure_of_continuous hρ (contDiff_moll b (hi v hv2 J)).continuous
  have htm (J) : MemLp (fun x ↦ tang ρ f x J) 2 (bdryMeasure ρ) := hf.memLp_tang hρ J
  have h0 := h s hs hs' (w - v) (fun J hJ ↦ by rw [Pi.sub_apply, hw J hJ, hvm J hJ, sub_zero])
    (fun J ↦ (hwm J).sub (hv2 J)) hvc b hsub
  have eg : ∀ x, (fun J ↦ moll b (U.indicator ((w - v) J)) x) = (MW · x) - (MV · x) := by
    intro x
    funext J
    have e : U.indicator ((w - v) J) =
        fun y ↦ U.indicator (w J) y - U.indicator (v J) y := by
      rw [← Set.indicator_sub]
      rfl
    rw [e]
    exact moll_sub b (hi w hwm J) (hi v hv2 J) x
  have e1 : ∫ x, pairTop (tang ρ f x) (MW · x) ∂bdryMeasure ρ =
      ∫ x, pairTop (tang ρ f x) (MV · x) ∂bdryMeasure ρ := by
    have i1 : Integrable (fun x ↦ pairTop (tang ρ f x) (MW · x)) (bdryMeasure ρ) :=
      integrable_pairTop htm hMW
    have i2 : Integrable (fun x ↦ pairTop (tang ρ f x) (MV · x)) (bdryMeasure ρ) :=
      integrable_pairTop htm hMV
    rw [← sub_eq_zero, ← integral_sub i1 i2, ← h0]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [← hUdef, eg, pairTop_sub_right]
  have h1 : ‖∫ x, pairTop (tang ρ f x) (MV · x) ∂bdryMeasure ρ‖ ^ 2 ≤
      a * ∫ x, normSum (MV · x) ∂bdryMeasure ρ := sq_norm_integral_pairTop_le htm hMV
  have h2 : ∫ x, normSum (MV · x) ∂bdryMeasure ρ ≤
      Ct / b.rOut * ∫ z in S, normSum (v · z) :=
    integral_normSum_moll_indicator_le htr hU.measurableSet hSm (fun _ h ↦ h.1) hv2 b hδ1 hb2
      hball hMV
  change ‖∫ x, pairTop (tang ρ f x) (MW · x) ∂bdryMeasure ρ‖ ^ 2 ≤ _
  rw [e1]
  refine h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hv
    (div_nonneg hCt b.rOut_pos.le))) ha).trans_eq ?_)
  rw [hb]
  field_simp

/-- The functional `w ↦ ∫_{∂D} f ∧ w` is bounded by the norm of `∂̄w` in `L²(D)`. -/
theorem KillsClosed.exists_sq_norm_integral_le (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀)
    (hf : MemL2B ρ f) (h : KillsClosed ρ N s₀ m f) :
    ∃ C, 0 ≤ C ∧ ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
      ‖∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ‖ ^ 2 ≤
        C * ∫ z in dom ρ, normSum (dbar w · z) := by
  obtain ⟨κ, hκ, hκ1, hr⟩ := hN.exists_radius hρ
  obtain ⟨C, hC, h1⟩ := h.exists_sq_norm_integral_moll_le hρ hN hf hκ hκ1 hr
  refine ⟨C, hC, fun w hw hwc ↦ ?_⟩
  have hs₀ := hN.s₀_pos
  set s : ℕ → ℝ := fun k ↦ s₀ / (k + 2)
  have hsp (k) : 0 < s k := by positivity
  have hsl (k) : s k < s₀ := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_lt_self hs₀ (by linarith)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbk (k) : 0 < κ * s k := mul_pos hκ (hsp k)
  let b : ℕ → ContDiffBump (0 : Fin n → ℂ) := fun k ↦
    ⟨κ * s k / 2, κ * s k, half_pos (hbk k), half_lt_self (hbk k)⟩
  have hball (k) : ∀ x ∈ closure (dom ρ),
      Metric.closedBall x (b k).rOut ⊆ collar ρ N (s k) := fun x hx y hy ↦ by
    obtain ⟨h2, h3⟩ := hr (s k) (hsp k) (hsl k) x hx y hy
    exact ⟨h2, by linarith [(abs_lt.1 h3).2, rho_nonpos hρ hx]⟩
  set F : ℕ → Form n := fun k J ↦ moll (b k) ((collar ρ N (s k)).indicator (w J))
  have hF (k J) : Continuous (F k J) := by
    have : IsFiniteMeasure (volume.restrict (collar ρ N (s k))) :=
      isFiniteMeasure_restrict.2 (hN.volume_collar_lt_top _).ne
    have h2 : IntegrableOn (w J) (collar ρ N (s k)) :=
      (hN.memLp_of_continuous (s k) (hwc J).continuous).integrable one_le_two
    exact (contDiff_moll (b k) (h2.integrable_indicator
      (hN.isOpen_collar hρ _).measurableSet).locallyIntegrable).continuous
  have hL : Tendsto (fun k ↦ ∫ x, pairTop (tang ρ f x) (F k · x) ∂bdryMeasure ρ) atTop
      (𝓝 (∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ)) := by
    refine tendsto_integral_pairTop hρ hf hF (fun J ↦ (hwc J).continuous) fun η hη ↦ ?_
    have h2 (J) := exists_norm_moll_indicator_sub_le (hwc J).continuous
      (isCompact_closure_dom hρ) hη
    choose δ hδ hδm using h2
    have h3 : ∀ᶠ k in atTop, ∀ J, κ * s k ≤ δ J := by
      refine eventually_all.2 fun J ↦ ?_
      have h4 := hs0.const_mul κ
      rw [mul_zero] at h4
      exact h4.eventually (ge_mem_nhds (hδ J))
    filter_upwards [h3] with k hk x hx J
    exact hδm J (b k) _ (hk J) x (frontier_subset_closure hx)
      (hball k x (frontier_subset_closure hx))
  have hg : Continuous fun z ↦ normSum (dbar w · z) :=
    continuous_finsetSum _ fun J _ ↦ ((contDiff_dbar hwc J).continuous.norm).pow 2
  have hR := (hN.tendsto_integral_collar hρ hg).comp
    (tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall fun k ↦ hsp k⟩)
  exact le_of_tendsto_of_tendsto' (hL.norm.pow 2) (hR.const_mul C) fun k ↦
    h1 w hw hwc (s k) (hsp k) (hsl k) (b k) rfl
      (by change κ * s k ≤ 2 * (κ * s k / 2); linarith)

/-! ## The form `F` -/

/-- The theorem of Riesz, for the functional `w ↦ ∫_{∂D} f ∧ w` and the norm of `∂̄w`. -/
theorem exists_sum_integral_conj_mul_dbar_eq (hρ : IsDefining ρ) (hf : MemL2B ρ f) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
      ‖∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ‖ ^ 2 ≤
        C * ∫ z in dom ρ, normSum (dbar w · z)) :
    ∃ g : Form n, (∀ J, MemLp (g J) 2 (volume.restrict (dom ρ))) ∧
      ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
        ∑ J, ∫ z in dom ρ, conj (g J z) * dbar w J z =
          ∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ := by
  let E : Submodule ℂ (Form n) :=
    { carrier := {w | IsDegree m w ∧ ∀ J, ContDiff ℝ ∞ (w J)}
      zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ contDiff_const⟩
      add_mem' := fun ha hb ↦ ⟨fun J hJ ↦ by rw [Pi.add_apply, ha.1 J hJ, hb.1 J hJ, add_zero],
        fun J ↦ (ha.2 J).add (hb.2 J)⟩
      smul_mem' := fun c _ ha ↦ ⟨fun J hJ ↦ by rw [Pi.smul_apply, ha.1 J hJ, smul_zero],
        fun J ↦ (ha.2 J).const_smul c⟩ }
  have hd (w : E) (J : Finset (Fin n)) (z : Fin n → ℂ) : DifferentiableAt ℝ (w.val J) z :=
    ((w.property.2 J).differentiable (by simp)).differentiableAt
  let Θ : E →ₗ[ℂ] (Finset (Fin n) → (Fin n → ℂ) → ℂ) :=
    { toFun := fun w ↦ dbar w.val
      map_add' := fun v w ↦ by
        funext J z
        change dbar (v.val + w.val) J z = dbar v.val J z + dbar w.val J z
        simp only [dbar, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← mul_add]
        exact congrArg _ (dzbar_add (hd v _ z) (hd w _ z))
      map_smul' := fun c w ↦ by
        funext J z
        change dbar (c • w.val) J z = c * dbar w.val J z
        simp only [dbar, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_left_comm]
        exact congrArg _ (dzbar_const_mul c (hd w _ z)) }
  have htm (J) : MemLp (fun x ↦ tang ρ f x J) 2 (bdryMeasure ρ) := hf.memLp_tang hρ J
  have hint (w : E) : Integrable (fun x ↦ pairTop (tang ρ f x) (w.val · x)) (bdryMeasure ρ) :=
    integrable_pairTop htm fun J ↦ memLp_bdryMeasure_of_continuous hρ (w.property.2 J).continuous
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ ∫ x, pairTop (tang ρ f x) (w.val · x) ∂bdryMeasure ρ
      map_add' := fun v w ↦ by
        rw [← integral_add (hint v) (hint w)]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ pairTop_add_right _ _ _)
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ pairTop_smul_right c _ _) }
  have hΘ (w : E) (J) : MemLp (Θ w J) 2 (volume.restrict (dom ρ)) :=
    memLp_dom_of_continuous hρ (contDiff_dbar w.property.2 J).continuous
  have hnorm (w : E) : ∑ J, ‖(hΘ w J).toLp (Θ w J)‖ ^ 2 =
      ∫ z in dom ρ, normSum (dbar w.val · z) := by
    simp_rw [norm_toLp_sq]
    exact (integral_finsetSum _ fun J _ ↦ (hΘ w J).norm.integrable_sq).symm
  have hL (w : E) : ‖L w‖ ≤ √C * √(∑ J, ‖(hΘ w J).toLp (Θ w J)‖ ^ 2) := by
    rw [hnorm, ← Real.sqrt_mul hC]
    exact Real.le_sqrt_of_sq_le (h w.val w.property.1 w.property.2)
  obtain ⟨x, -, hx⟩ := ThreeWeight.exists_riesz_pi (volume.restrict (dom ρ)) Θ hΘ L
    (Real.sqrt_nonneg C) hL
  refine ⟨fun J ↦ x J, fun J ↦ Lp.memLp (x J), fun w hw hwc ↦ ?_⟩
  refine (sum_congr rfl fun J _ ↦ ?_).trans (hx ⟨w, hw, hwc⟩)
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hΘ ⟨w, hw, hwc⟩ J).coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply, mul_comm]
  rfl

/-- Riesz: a functional of `w` that is bounded by `‖∂̄w‖` is of the form `w ↦ ∫_D (F, ∂̄w)`. -/
theorem exists_integral_pairTop_dbar_eq (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hpm : p + m + 1 = n)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
      ‖∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ‖ ^ 2 ≤
        C * ∫ z in dom ρ, normSum (dbar w · z)) :
    ∃ F : Form n, IsDegree p F ∧ (∀ J, MemLp (F J) 2 (volume.restrict (dom ρ))) ∧
      ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
        ∫ z in dom ρ, pairTop (F · z) (dbar w · z) =
          ∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ := by
  obtain ⟨g, hg, hgw⟩ := exists_sum_integral_conj_mul_dbar_eq hρ hf hC h
  set F : Form n := fun J z ↦ if #J = p then topSign J * conj (g Jᶜ z) else 0
  have hF2 (J) : MemLp (F J) 2 (volume.restrict (dom ρ)) := by
    by_cases hJ : #J = p
    · have e : F J = fun z ↦ topSign J * conj (g Jᶜ z) := funext fun z ↦ ite_eq_left hJ
      rw [e]
      exact (hg Jᶜ).star.const_mul _
    · have e : F J = 0 := funext fun z ↦ ite_eq_right hJ
      rw [e]
      exact MemLp.zero
  refine ⟨F, fun J hJ ↦ funext fun z ↦ ite_eq_right hJ, hF2, fun w hw hwc ↦ ?_⟩
  have hdw (J) : MemLp (dbar w J) 2 (volume.restrict (dom ρ)) :=
    memLp_dom_of_continuous hρ (contDiff_dbar hwc J).continuous
  have hi (J : Finset (Fin n)) :
      Integrable (fun z ↦ conj (g J z) * dbar w J z) (volume.restrict (dom ρ)) :=
    (hg J).star.integrable_mul (hdw J)
  have hpt (z : Fin n → ℂ) :
      pairTop (F · z) (dbar w · z) = ∑ J, conj (g J z) * dbar w J z := by
    rw [← Equiv.sum_comp (compl_involutive.toPerm _) fun J ↦ conj (g J z) * dbar w J z]
    refine sum_congr rfl fun J _ ↦ ?_
    change topSign J * F J z * dbar w Jᶜ z = conj (g Jᶜ z) * dbar w Jᶜ z
    by_cases hJ : #J = p
    · have e : F J z = topSign J * conj (g Jᶜ z) := ite_eq_left hJ
      rw [e, ← mul_assoc (topSign J), topSign_mul_self, one_mul]
    · have hc : #Jᶜ ≠ m + 1 := by
        have h1 : #J ≤ n := by simpa using card_le_univ J
        rw [card_compl, Fintype.card_fin]
        omega
      have e : dbar w Jᶜ z = 0 := congrFun (isDegree_dbar hw Jᶜ hc) z
      rw [e, mul_zero, mul_zero]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun J _ ↦ hi J]
  exact hgw w hw hwc

/-- `∂̄(φ dz̄_J) = ∂̄φ ∧ dz̄_J`. -/
theorem dbar_ite_eq (φ : (Fin n → ℂ) → ℂ) (J : Finset (Fin n)) (z : Fin n → ℂ) :
    (dbar (fun I y ↦ if I = J then φ y else 0) · z) =
      wedge (fun j ↦ dzbar j φ z) (Pi.single J 1) := by
  funext K
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Pi.single_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [dzbar_const, mul_zero, mul_zero]

/-- The identity of `exists_integral_pairTop_dbar_eq` says that `F` has the boundary values `f`. -/
theorem hasTrace_of_integral_pairTop (hfp : IsDegree p f) {F : Form n} (hFp : IsDegree p F)
    (hpm : p + m + 1 = n) (h : ∀ w : Form n, IsDegree m w → (∀ J, ContDiff ℝ ∞ (w J)) →
      ∫ z in dom ρ, pairTop (F · z) (dbar w · z) =
        ∫ x, pairTop (tang ρ f x) (w · x) ∂bdryMeasure ρ) : HasTrace ρ F f := by
  intro φ hφ J
  by_cases hJ : #J = p + 1
  · set w : Form n := fun I y ↦ if I = Jᶜ then φ y else 0 with hwdef
    have hwm : IsDegree m w := fun I hI ↦ by
      have hIJ : I ≠ Jᶜ := fun e ↦ hI (by rw [e, card_compl, Fintype.card_fin]; omega)
      exact funext fun y ↦ ite_eq_right hIJ
    have hwc (I) : ContDiff ℝ ∞ (w I) := by
      by_cases hI : I = Jᶜ
      · have e : w I = φ := funext fun y ↦ ite_eq_left hI
        rwa [e]
      · have e : w I = fun _ ↦ 0 := funext fun y ↦ ite_eq_right hI
        rw [e]
        exact contDiff_const
    have h1 := h w hwm hwc
    have e1 (z : Fin n → ℂ) : pairTop (F · z) (dbar w · z) =
        topSign J * wedge (fun j ↦ dzbar j φ z) (F · z) J := by
      rw [hwdef, dbar_ite_eq φ Jᶜ z, ← pairTop_wedge, pairTop_single_right, mul_one]
    have e2 (x : Fin n → ℂ) : pairTop (tang ρ f x) (w · x) =
        topSign J * (tang ρ f x J * φ x) := by
      have e : (w · x) = Pi.single Jᶜ (φ x) := funext fun I ↦ by
        rw [Pi.single_apply]
      rw [e, pairTop_single_right, mul_assoc]
    simp_rw [e1, e2] at h1
    rw [integral_const_mul, integral_const_mul] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (topSign_mul_self J)) h1
  · have e1 (z : Fin n → ℂ) : wedge (fun j ↦ dzbar j φ z) (F · z) J = 0 :=
      wedge_eq_zero_of_card (q := p) (fun I hI ↦ by rw [hFp I hI]; rfl) _ _ hJ
    have e2 (x : Fin n → ℂ) : tang ρ f x J = 0 :=
      wedge_eq_zero_of_card (q := p) (fun I hI ↦ by rw [hfp I hI]; rfl) _ _ hJ
    simp [e1, e2]

/-- A form `f ∈ L²_b` of degree `p` that is orthogonal to the closed forms of degree `n - p - 1` is
the boundary value of a closed form `F ∈ L²(D)`. -/
theorem KillsClosed.exists_hasTrace (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀) (hf : MemL2B ρ f)
    (hfp : IsDegree p f) (hpm : p + m + 1 = n) (h : KillsClosed ρ N s₀ m f) :
    ∃ F : Form n, IsDegree p F ∧ (∀ J, MemLp (F J) 2 (volume.restrict (dom ρ))) ∧
      HasTrace ρ F f := by
  obtain ⟨C, hC, h1⟩ := h.exists_sq_norm_integral_le hρ hN hf
  obtain ⟨F, hFp, hF, h2⟩ := exists_integral_pairTop_dbar_eq hρ hf hpm hC h1
  exact ⟨F, hFp, hF, hasTrace_of_integral_pairTop hfp hFp hpm h2⟩

end CH
