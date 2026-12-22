/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Basic

/-!
# The divergence identity behind Proposition 3.1

For a Kähler metric with inverse matrix `H` and a weight `W` such that `∑_j ∂_j (W H_{qj}) =
-W c_q`, the pointwise identity `∑_j ∂̄_j (W ⟨dz̄_j ∧ v, g⟩) = -W ⟨v, T g⟩` for constant `v`, where
`T g = -∑_k (H e_k)⌟∂_k g + c⌟g`; and its instance for `ω = Ω/(-ρ) = ∂∂̄ log(1/(-ρ))` and the weight
of `(,)_α` (module M02, part 2; see `blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {g : Form n} {z : Fin n → ℂ}

/-! ### Derivatives of matrix functions -/

/-- The entrywise derivative `∂A/∂z_i`. -/
noncomputable def dzMat (i : Fin n) (A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ dz i (fun w ↦ A w j k) z

theorem differentiableAt_prod {ι : Type*} (s : Finset ι)
    {G : ι → (Fin n → ℂ) → ℂ} (hG : ∀ i, DifferentiableAt ℝ (G i) z) :
    DifferentiableAt ℝ (fun w ↦ ∏ i ∈ s, G i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hG a).fun_mul ih

theorem dz_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {G : ι → (Fin n → ℂ) → ℂ}
    (hG : ∀ i, DifferentiableAt ℝ (G i) z) (j : Fin n) :
    dz j (fun w ↦ ∏ i ∈ s, G i w) z = ∑ i ∈ s, (∏ k ∈ s.erase i, G k z) * dz j (G i) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [dz_mul (hG a) (differentiableAt_prod s hG), ih, sum_insert ha,
      erase_insert ha, mul_comm (dz j (G a) z), mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [erase_insert_of_ne hia, prod_insert (by simp [ha]), mul_assoc]

/-- **Jacobi's formula** `∂ det A = tr (adj A · ∂A)`. -/
theorem dz_det {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k, DifferentiableAt ℝ (fun w ↦ A w j k) z) (i : Fin n) :
    dz i (fun w ↦ (A w).det) z = ((A z).adjugate * dzMat i A z).trace := by
  have h1 (r : Fin n) : ((A z).adjugate * dzMat i A z) r r =
      ((A z).updateCol r fun j ↦ dzMat i A z j r).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  have hd (σ : Equiv.Perm (Fin n)) : DifferentiableAt ℝ (fun w ↦ ∏ k, A w (σ k) k) z :=
    differentiableAt_prod _ fun k ↦ hA (σ k) k
  simp only [trace, diag_apply, h1, det_apply']
  rw [dz_sum _ fun σ _ ↦ (hd σ).const_mul _, sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [dz_const_mul _ (hd σ), dz_prod _ fun k ↦ hA (σ k) k, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ r), updateCol_self, mul_comm]
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [updateCol_ne (ne_of_mem_erase hk)]

/-- `∂(A⁻¹) = -A⁻¹ ∂A A⁻¹`. -/
theorem dzMat_inv {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k, ContDiffAt ℝ 1 (fun w ↦ A w j k) z) (h0 : (A z).det ≠ 0) (i : Fin n) :
    dzMat i (fun w ↦ (A w)⁻¹) z = -((A z)⁻¹ * dzMat i A z * (A z)⁻¹) := by
  have hAd (j k) := (hA j k).differentiableAt one_ne_zero
  have hId (j k) := (contDiffAt_inv_apply hA h0 j k).differentiableAt one_ne_zero
  have hdet : ∀ᶠ w in 𝓝 z, (A w).det ≠ 0 :=
    (contDiffAt_det hA).continuousAt.eventually_ne h0
  have h1 : dzMat i (fun w ↦ (A w)⁻¹) z * A z + (A z)⁻¹ * dzMat i A z = 0 := by
    ext j k
    have h2 : (fun w ↦ ∑ l, (A w)⁻¹ j l * A w l k) =ᶠ[𝓝 z]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) j k := by
      filter_upwards [hdet] with w hw
      rw [← nonsing_inv_mul (A w) (isUnit_iff_ne_zero.mpr hw), Matrix.mul_apply]
    have h3 := dz_congr (j := i) h2
    rw [dz_const, dz_sum _ fun l _ ↦ (hId j l).fun_mul (hAd l k)] at h3
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, dzMat, of_apply]
    rw [← h3, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ (dz_mul (hId j l) (hAd l k)).symm
  have h4 := congrArg (· * (A z)⁻¹) h1
  simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0), Matrix.mul_one] at h4
  rw [eq_neg_of_add_eq_zero_left h4, Matrix.mul_assoc]

/-! ### The abstract identity -/

/-- A symmetric sum of double contractions vanishes. -/
theorem sum_contract_contract_eq_zero {S : Fin n → Fin n → ℂ} (hS : ∀ p q, S p q = S q p)
    (v : Finset (Fin n) → ℂ) :
    ∑ p, ∑ q, S p q • contract (Pi.single p 1) (contract (Pi.single q 1) v) = 0 := by
  rw [← self_eq_neg]
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [contract_single_contract_single, hS, smul_neg]

section Abstract

variable {W : (Fin n → ℂ) → ℂ} {H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {c : Fin n → ℂ}

/-- The operator `T g = -∑_k (H e_k)⌟∂_k g + c⌟g` at the point `z`. -/
noncomputable def adjOp (H : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (g : Form n)
    (z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  contract c (g · z) - ∑ k, contract (H *ᵥ Pi.single k 1) (fun J ↦ dz k (g J) z)

/-- The contraction of `g` with the variable vector `H e_k`. -/
def contractCol (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (g : Form n) :
    Form n := fun J w ↦ contract (H w *ᵥ Pi.single k 1) (g · w) J

theorem contractCol_eq (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (g : Form n)
    (J : Finset (Fin n)) : contractCol H k g J =
      fun w ↦ ∑ j ∈ Jᶜ, sgn j J * H w j k * g (insert j J) w := by
  ext w
  simp only [contractCol, contract, mulVec_single_one, col_apply]

theorem differentiableAt_contractCol (hH : ∀ j k, DifferentiableAt ℝ (fun w ↦ H w j k) z)
    (hg : ∀ J, DifferentiableAt ℝ (g J) z) (k : Fin n) (J : Finset (Fin n)) :
    DifferentiableAt ℝ (contractCol H k g J) z := by
  rw [contractCol_eq]
  exact DifferentiableAt.fun_sum fun j _ ↦ ((hH j k).const_mul _).fun_mul (hg _)

theorem dz_contractCol (hH : ∀ j k, DifferentiableAt ℝ (fun w ↦ H w j k) z)
    (hg : ∀ J, DifferentiableAt ℝ (g J) z) (i k : Fin n) :
    (fun J ↦ dz i (contractCol H k g J) z) =
      contract (dzMat i H z *ᵥ Pi.single k 1) (g · z) +
        contract (H z *ᵥ Pi.single k 1) (fun J ↦ dz i (g J) z) := by
  ext J
  simp only [contractCol_eq, contract, mulVec_single_one, col_apply, Pi.add_apply]
  rw [dz_sum _ fun j _ ↦ ((hH j k).const_mul _).fun_mul (hg _), ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dz_mul ((hH j k).const_mul _) (hg _), dz_const_mul _ (hH j k)]
  rfl

/-- The Kähler identity: `T` anticommutes with the contractions `(H e_k)⌟`. -/
theorem adjOp_contractCol (hH : ∀ j k, DifferentiableAt ℝ (fun w ↦ H w j k) z)
    (hg : ∀ J, DifferentiableAt ℝ (g J) z)
    (hK : ∀ p q k, ∑ i, H z p i * dz i (fun w ↦ H w q k) z =
      ∑ i, H z q i * dz i (fun w ↦ H w p k) z) (k : Fin n) :
    adjOp (H z) c (contractCol H k g) z =
      -contract (H z *ᵥ Pi.single k 1) (adjOp (H z) c g z) := by
  have h0 : ∑ i, contract (H z *ᵥ Pi.single i 1)
      (contract (dzMat i H z *ᵥ Pi.single k 1) (g · z)) = 0 := by
    rw [← sum_contract_contract_eq_zero (S := fun p q ↦ ∑ i, H z p i *
      dz i (fun w ↦ H w q k) z) (fun p q ↦ hK p q k) (g · z)]
    simp_rw [sum_smul]
    rw [sum_congr rfl fun p _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [contract_eq_sum (H z *ᵥ _)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [contract_eq_sum (dzMat i H z *ᵥ _), contract_sum, smul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [contract_smul, smul_smul, mulVec_single_one, mulVec_single_one]
    rfl
  have h1 : (contractCol H k g · z) = contract (H z *ᵥ Pi.single k 1) (g · z) := rfl
  simp only [adjOp, h1, dz_contractCol hH hg, contract_add, sum_add_distrib, h0, zero_add]
  rw [contract_contract c, sub_eq_add_neg, sub_eq_add_neg, contract_add, contract_neg,
    contract_sum, neg_add, neg_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [contract_contract, neg_neg]

theorem differentiableAt_formInner (hW : DifferentiableAt ℝ W z)
    (hH : ∀ j k, ContDiffAt ℝ 1 (fun w ↦ H w j k) z) (hg : ∀ J, DifferentiableAt ℝ (g J) z)
    (v : Finset (Fin n) → ℂ) :
    DifferentiableAt ℝ (fun w ↦ W w * formInner (H w) v (g · w)) z := by
  simp only [formInner_eq_sum]
  refine hW.mul (DifferentiableAt.fun_sum fun I _ ↦ DifferentiableAt.fun_sum fun J _ ↦
    (((contDiffAt_gramMatrix hH I J).differentiableAt one_ne_zero).mul_const _).mul ?_)
  exact Complex.conjCLE.differentiableAt.comp z (hg J)

/-- The divergence identity for `v = 1`. -/
theorem sum_dzbar_formInner_single_empty (hW : DifferentiableAt ℝ W z)
    (hWr : ∀ᶠ w in 𝓝 z, conj (W w) = W w) (hHr : ∀ᶠ w in 𝓝 z, (H w).IsHermitian)
    (hH : ∀ j k, DifferentiableAt ℝ (fun w ↦ H w j k) z)
    (hg : ∀ J, DifferentiableAt ℝ (g J) z)
    (hdiv : ∀ q, ∑ j, dz j (fun w ↦ W w * H w q j) z = -W z * c q) :
    ∑ j, dzbar j (fun w ↦ W w * formInner (H w)
      (wedge (Pi.single j 1) (Pi.single ∅ 1)) (g · w)) z =
        -W z * formInner (H z) (Pi.single ∅ 1) (adjOp (H z) c g z) := by
  have h1 (j : Fin n) : (fun w ↦ W w * formInner (H w)
      (wedge (Pi.single j 1) (Pi.single ∅ 1)) (g · w)) =ᶠ[𝓝 z]
        fun w ↦ conj (∑ q, W w * H w q j * g {q} w) := by
    filter_upwards [hWr, hHr] with w h2 h3
    rw [formInner_wedge_left h3, formInner_single_empty_left]
    simp only [map_sum, map_mul, h2, contract, mul_sum, Finset.compl_empty, conj_sgn]
    refine sum_congr rfl fun q _ ↦ ?_
    have : star (Pi.single j 1 : Fin n → ℂ) = Pi.single j 1 := by
      ext i; simp [Pi.single_apply, apply_ite]
    rw [this, mulVec_single_one]
    simp [sgn, mul_assoc]
  have hd (j q : Fin n) : DifferentiableAt ℝ (fun w ↦ W w * H w q j) z :=
    hW.fun_mul (hH q j)
  simp_rw [fun j ↦ dzbar_congr (j := j) (h1 j), dzbar_conj]
  rw [formInner_single_empty_left, ← map_sum]
  have h4 : ∑ j, dz j (fun w ↦ ∑ q, W w * H w q j * g {q} w) z =
      -W z * adjOp (H z) c g z ∅ := by
    simp_rw [fun j ↦ dz_sum (j := j) Finset.univ fun q _ ↦ (hd j q).fun_mul (hg {q}),
      fun j q ↦ dz_mul (j := j) (hd j q) (hg {q}), sum_add_distrib]
    rw [sum_comm]
    simp_rw [← sum_mul, hdiv]
    simp only [adjOp, Pi.sub_apply, Finset.sum_apply, contract, Finset.compl_empty,
      mulVec_single_one, col_apply, insert_empty_eq, mul_sub, mul_sum, sgn, Finset.filter_empty,
      Finset.card_empty, pow_zero,
      one_mul]
    simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add, mul_assoc]
  rw [h4, map_mul, map_neg, hWr.self_of_nhds]

/-- **The divergence identity**. -/
theorem sum_dzbar_formInner (hW : DifferentiableAt ℝ W z)
    (hWr : ∀ᶠ w in 𝓝 z, conj (W w) = W w) (hHr : ∀ᶠ w in 𝓝 z, (H w).IsHermitian)
    (hH : ∀ j k, ContDiffAt ℝ 1 (fun w ↦ H w j k) z)
    (hK : ∀ p q k, ∑ i, H z p i * dz i (fun w ↦ H w q k) z =
      ∑ i, H z q i * dz i (fun w ↦ H w p k) z)
    (hdiv : ∀ q, ∑ j, dz j (fun w ↦ W w * H w q j) z = -W z * c q)
    (v : Finset (Fin n) → ℂ) (g : Form n) (hg : ∀ J, DifferentiableAt ℝ (g J) z) :
    ∑ j, dzbar j (fun w ↦ W w * formInner (H w) (wedge (Pi.single j 1) v) (g · w)) z =
      -W z * formInner (H z) v (adjOp (H z) c g z) := by
  have hHd (j k) := (hH j k).differentiableAt one_ne_zero
  have hst (k : Fin n) : star (Pi.single k 1 : Fin n → ℂ) = Pi.single k 1 := by
    ext i; simp [Pi.single_apply, apply_ite]
  induction v using form_induction generalizing g with
  | h0 => exact sum_dzbar_formInner_single_empty hW hWr hHr hHd hg hdiv
  | hadd v v' hv hv' =>
    rw [formInner_add_left, mul_add, ← hv g hg, ← hv' g hg, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← dzbar_add (differentiableAt_formInner hW hH hg _)
      (differentiableAt_formInner hW hH hg _)]
    simp only [wedge_add, formInner_add_left, mul_add]
  | hsmul a v hv =>
    rw [formInner_smul_left, mul_left_comm, ← hv g hg, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← dzbar_const_mul _ (differentiableAt_formInner hW hH hg _)]
    simp only [wedge_smul, formInner_smul_left, mul_left_comm]
  | hw k v hv =>
    have h1 (j : Fin n) : (fun w ↦ W w * formInner (H w)
        (wedge (Pi.single j 1) (wedge (Pi.single k 1) v)) (g · w)) =ᶠ[𝓝 z]
          fun w ↦ -(W w * formInner (H w) (wedge (Pi.single j 1) v)
            (contractCol H k g · w)) := by
      filter_upwards [hHr] with w hw
      rw [wedge_single_wedge_single, formInner_neg_left, formInner_wedge_left hw, hst, mul_neg]
      rfl
    simp_rw [fun j ↦ dzbar_congr (j := j) (h1 j), dzbar_neg, sum_neg_distrib]
    rw [hv _ (differentiableAt_contractCol hHd hg k), adjOp_contractCol hHd hg hK,
      formInner_neg_right, formInner_wedge_left hHr.self_of_nhds, hst]
    ring

end Abstract

/-! ### The metric `ω = ∂∂̄ log(1/(-ρ))` -/

/-- The matrix of `ω = i∂∂̄ log(1/(-ρ)) = Ω/(-ρ)`. -/
noncomputable def kahlerMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ dz j (dzbar k fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) z

theorem omegaMatrix_eq_smul_kahlerMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    omegaMatrix ρ z = ((-ρ z : ℝ) : ℂ) • kahlerMatrix ρ z := by
  ext j k; simp [omegaMatrix, kahlerMatrix]

theorem contDiffAt_log (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    ContDiffAt ℝ ∞ (fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) z := by
  have h0 : -ρ z ≠ 0 := (neg_pos.mpr hz).ne'
  exact contDiffAt_ofReal (ρ := fun w ↦ Real.log (1 / -ρ w))
    ((contDiffAt_const.div hρ.contDiff.contDiffAt.neg h0).log (one_div_ne_zero h0))

theorem contDiffAt_kahlerMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ kahlerMatrix ρ w j k) z :=
  contDiffAt_dz (contDiffAt_dzbar (contDiffAt_log hρ hz) (m := ∞) le_rfl) le_rfl

theorem kahlerMatrix_eq (hz : z ∈ dom ρ) :
    kahlerMatrix ρ z = ((-ρ z : ℝ) : ℂ)⁻¹ • omegaMatrix ρ z := by
  have h0 : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_pos.mpr hz).ne'
  rw [omegaMatrix_eq_smul_kahlerMatrix, smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem posDef_kahlerMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : (kahlerMatrix ρ z).PosDef := by
  rw [kahlerMatrix_eq hz]
  refine (posDef_omegaMatrix hρ hz).smul ?_
  rw [← Complex.ofReal_inv]
  exact_mod_cast inv_pos.mpr (neg_pos.mpr hz)

/-- `∂_i ω_{lm} = ∂_l ω_{im}`: the metric is Kähler. -/
theorem dzMat_kahlerMatrix_symm (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (i l m : Fin n) :
    dzMat i (kahlerMatrix ρ) z l m = dzMat l (kahlerMatrix ρ) z i m :=
  dz_dz_comm ((contDiffAt_dzbar (contDiffAt_log hρ hz) (m := ∞) le_rfl).of_le (by simp))

theorem dz_kahlerMatrix_inv (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (i q k : Fin n) :
    dz i (fun w ↦ (kahlerMatrix ρ w)⁻¹ q k) z = -∑ l, ∑ m, (kahlerMatrix ρ z)⁻¹ q l *
      dzMat i (kahlerMatrix ρ) z l m * (kahlerMatrix ρ z)⁻¹ m k := by
  have h := congrFun (congrFun (dzMat_inv (i := i)
    (fun j k ↦ (contDiffAt_kahlerMatrix hρ hz j k).of_le (by simp))
    (posDef_kahlerMatrix hρ hz).det_pos.ne') q) k
  rw [dzMat, of_apply] at h
  rw [h, Matrix.neg_apply, Matrix.mul_apply]
  congr 1
  simp_rw [Matrix.mul_apply, sum_mul]
  exact sum_comm

/-- The Kähler identity for the inverse matrix. -/
theorem sum_kahlerMatrix_inv_symm (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (p q k : Fin n) :
    ∑ i, (kahlerMatrix ρ z)⁻¹ p i * dz i (fun w ↦ (kahlerMatrix ρ w)⁻¹ q k) z =
      ∑ i, (kahlerMatrix ρ z)⁻¹ q i * dz i (fun w ↦ (kahlerMatrix ρ w)⁻¹ p k) z := by
  simp_rw [dz_kahlerMatrix_inv hρ hz, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun m _ ↦ ?_
  rw [dzMat_kahlerMatrix_symm hρ hz i l m]
  ring

/-- `∑_j ∂_j (det ω · ω⁻¹_{qj}) = 0`. -/
theorem sum_dz_det_mul_inv (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (q : Fin n) :
    ∑ j, (dz j (fun w ↦ (kahlerMatrix ρ w).det) z * (kahlerMatrix ρ z)⁻¹ q j +
      (kahlerMatrix ρ z).det * dz j (fun w ↦ (kahlerMatrix ρ w)⁻¹ q j) z) = 0 := by
  have hdet := (posDef_kahlerMatrix hρ hz).det_pos.ne'
  have h1 (j : Fin n) : dz j (fun w ↦ (kahlerMatrix ρ w).det) z = (kahlerMatrix ρ z).det *
      ∑ m, ∑ l, (kahlerMatrix ρ z)⁻¹ m l * dzMat j (kahlerMatrix ρ) z l m := by
    rw [dz_det fun j k ↦ (contDiffAt_kahlerMatrix hρ hz j k).differentiableAt (by simp)]
    have h2 : (kahlerMatrix ρ z).adjugate = (kahlerMatrix ρ z).det • (kahlerMatrix ρ z)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
    rw [h2, Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp [trace, Matrix.mul_apply]
  simp_rw [h1, dz_kahlerMatrix_inv hρ hz, sum_add_distrib, mul_neg, sum_neg_distrib, mul_sum,
    sum_mul]
  rw [add_neg_eq_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [dzMat_kahlerMatrix_symm hρ hz j l m]
  ring

/-- The divergence condition for the weight `t^ℓ det ω`, `t = -ρ`. -/
theorem sum_dz_weight_mul_inv (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (l : ℝ) (C : ℂ) (q : Fin n) :
    ∑ j, dz j (fun w ↦ (C * (((-ρ w) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ w).det) *
      (kahlerMatrix ρ w)⁻¹ q j) z =
        -(C * (((-ρ z) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ z).det) *
          (((l / -ρ z : ℝ) : ℂ) • ((kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))) q := by
  have hz0 : 0 < -ρ z := neg_pos.mpr hz
  have hdiff := hρ.contDiff.contDiffAt (x := z) |>.differentiableAt (by simp)
  have hp (j : Fin n) : dz j (fun w ↦ (((-ρ w) ^ l : ℝ) : ℂ)) z =
      -(((-ρ z) ^ l * (l / -ρ z) : ℝ) : ℂ) * conj (dbarRho ρ z j) := by
    rw [← dz_rho]
    refine (dz_ofReal_comp (φ := fun r ↦ (-r) ^ l) (φ' := -((-ρ z) ^ l * (l / -ρ z))) ?_
      hdiff).trans (by push_cast; ring)
    convert (hasDerivAt_neg (ρ z)).rpow_const (p := l) (Or.inl hz0.ne') using 1
    rw [Real.rpow_sub_one hz0.ne']; ring
  have hP : DifferentiableAt ℝ (fun w ↦ (((-ρ w) ^ l : ℝ) : ℂ)) z :=
    (contDiffAt_ofReal (m := 1) ((hρ.contDiff.contDiffAt.neg.rpow_const_of_ne
      hz0.ne').of_le (by simp))).differentiableAt one_ne_zero
  have hK (j k) := (contDiffAt_kahlerMatrix hρ hz j k).of_le (m := 1) (by simp)
  have hd : DifferentiableAt ℝ (fun w ↦ (kahlerMatrix ρ w).det) z :=
    (contDiffAt_det hK).differentiableAt one_ne_zero
  have hI (j k) : DifferentiableAt ℝ (fun w ↦ (kahlerMatrix ρ w)⁻¹ j k) z :=
    (contDiffAt_inv_apply hK (posDef_kahlerMatrix hρ hz).det_pos.ne' j k).differentiableAt
      one_ne_zero
  have h1 (j : Fin n) : dz j (fun w ↦ (C * (((-ρ w) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ w).det) *
      (kahlerMatrix ρ w)⁻¹ q j) z =
        -(C * (((-ρ z) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ z).det) * (((l / -ρ z : ℝ) : ℂ) *
          ((kahlerMatrix ρ z)⁻¹ q j * conj (dbarRho ρ z j))) +
        C * (((-ρ z) ^ l : ℝ) : ℂ) * (dz j (fun w ↦ (kahlerMatrix ρ w).det) z *
          (kahlerMatrix ρ z)⁻¹ q j +
            (kahlerMatrix ρ z).det * dz j (fun w ↦ (kahlerMatrix ρ w)⁻¹ q j) z) := by
    rw [dz_mul ((hP.const_mul C).fun_mul hd) (hI q j), dz_mul (hP.const_mul C) hd,
      dz_const_mul C hP, hp]
    push_cast
    ring
  simp_rw [h1]
  have h2 := congrArg (C * (((-ρ z) ^ l : ℝ) : ℂ) * ·) (sum_dz_det_mul_inv hρ hz q)
  simp only [mul_sum, mul_zero] at h2
  rw [sum_add_distrib, h2, add_zero, ← mul_sum, ← mul_sum]
  rfl

/-! ### The identity for the weight of `(,)_α` -/

theorem formInner_smul_metric {q : ℕ} (c : ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    {v : Finset (Fin n) → ℂ} (hv : ∀ J, #J ≠ q → v J = 0) (w : Finset (Fin n) → ℂ) :
    formInner (c • G) v w = c ^ q * formInner G v w := by
  rw [formInner_eq_sum, formInner_eq_sum, mul_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ ↦ ?_
  by_cases hI : #I = q
  · rw [gramMatrix_smul_apply, hI]; ring
  · simp [hv I hI]

/-- `formInner G v w` depends only on the components of `w` of the degree of `v`. -/
theorem formInner_congr_right {q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) {v w w' : Finset (Fin n) → ℂ}
    (hv : ∀ J, #J ≠ q → v J = 0) (hw : ∀ J, #J = q → w J = w' J) :
    formInner G v w = formInner G v w' := by
  rw [formInner_eq_sum, formInner_eq_sum]
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
  by_cases hI : #I = q
  · by_cases hJ : #J = q
    · rw [hw J hJ]
    · rw [gramMatrix_eq_zero _ (by rwa [hI])]; simp
  · simp [hv I hI]

theorem wedge_eq_zero_of_card {q : ℕ} {v : Finset (Fin n) → ℂ} (hv : ∀ J, #J ≠ q → v J = 0)
    (a : Fin n → ℂ) (J : Finset (Fin n)) (hJ : #J ≠ q + 1) : wedge a v J = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  rw [hv, mul_zero]
  have := card_erase_add_one hj
  omega

theorem kahlerMatrix_inv_eq (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    (kahlerMatrix ρ z)⁻¹ = ((-ρ z : ℝ) : ℂ) • (omegaMatrix ρ z)⁻¹ := by
  have h0 : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_pos.mpr hz).ne'
  have hdet := (isUnit_iff_isUnit_det _).mp (posDef_omegaMatrix hρ hz).isUnit
  refine inv_eq_right_inv ?_
  rw [kahlerMatrix_eq hz, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h0,
    one_smul, mul_nonsing_inv _ hdet]

/-- On the components of degree `q`, `T g = (-ρ) ∂̄*_α g`. -/
theorem adjOp_kahlerMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (g : Form n)
    (J : Finset (Fin n)) :
    adjOp (kahlerMatrix ρ z)⁻¹ ((((α + n - (#J + 1)) / -ρ z : ℝ) : ℂ) •
      ((kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))) g z J =
        ((-ρ z : ℝ) : ℂ) * dbarStar ρ α g J z := by
  have h0 : (ρ z : ℂ) ≠ 0 := by exact_mod_cast (show ρ z < 0 from hz).ne
  have hB : (bigB ρ z : ℂ) ≠ 0 := by exact_mod_cast (bigB_pos hρ hz).ne'
  have hc : (kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z) =
      (((-ρ z) * (-ρ z / bigB ρ z) : ℝ) : ℂ) • gradVec ρ z := by
    rw [kahlerMatrix_inv_eq hρ hz, smul_mulVec, omegaMatrix_inv_mulVec hρ hz, smul_smul,
      ← Complex.ofReal_mul]
  rw [hc, adjOp, Pi.sub_apply, Finset.sum_apply, smul_smul, smul_contract, Pi.smul_apply,
    smul_eq_mul]
  simp only [contract, mulVec_single_one, col_apply]
  rw [sum_comm, mul_sum, ← sum_sub_distrib, dbarStar, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hk (k : Fin n) : (kahlerMatrix ρ z)⁻¹ j k = ((-ρ z : ℝ) : ℂ) *
      ((betaMatrix ρ z)⁻¹ j k - gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z) := by
    rw [kahlerMatrix_inv_eq hρ hz, omegaMatrix_inv_eq hρ hz]
    simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply,
      RCLike.star_def, Complex.ofReal_inv]
    ring
  simp only [hk]
  have hs : ∑ k, sgn j J * (((-ρ z : ℝ) : ℂ) * ((betaMatrix ρ z)⁻¹ j k -
      gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z)) * dz k (g (insert j J)) z =
      ((-ρ z : ℝ) : ℂ) * (sgn j J * ∑ k, ((betaMatrix ρ z)⁻¹ j k -
        gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z) * dz k (g (insert j J)) z) := by
    simp only [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hs]
  push_cast
  field_simp
  ring

theorem weight_mul_formInner (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ) {q : ℕ}
    {v : Finset (Fin n) → ℂ} (hv : ∀ J, #J ≠ q → v J = 0) (w : Finset (Fin n) → ℂ) :
    weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ v w =
      (2 ^ n * (((-ρ z) ^ (α + n - q) : ℝ) : ℂ) * (kahlerMatrix ρ z).det) *
        formInner (kahlerMatrix ρ z)⁻¹ v w := by
  have hz0 : 0 < -ρ z := neg_pos.mpr hz
  have h0 : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  rw [kahlerMatrix_inv_eq hρ hz, formInner_smul_metric _ _ hv, weight,
    omegaMatrix_eq_smul_kahlerMatrix, det_smul, Fintype.card_fin, Real.rpow_sub hz0,
    Real.rpow_add hz0, Real.rpow_natCast, Real.rpow_natCast]
  push_cast at h0 ⊢
  field_simp

/-- **The divergence identity for `(,)_α`**: the pointwise form of Proposition 3.1. -/
theorem sum_dzbar_weight_mul_formInner (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ)
    (I : Finset (Fin n)) (hg : ∀ J, DifferentiableAt ℝ (g J) z) :
    ∑ j, dzbar j (fun w ↦ weight ρ α w * formInner (omegaMatrix ρ w)⁻¹
      (wedge (Pi.single j 1) (Pi.single I 1)) (g · w)) z =
        -(weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ (Pi.single I 1)
          (dbarStar ρ α g · z)) := by
  set l : ℝ := α + n - (#I + 1) with hl
  set W : (Fin n → ℂ) → ℂ := fun w ↦
    2 ^ n * (((-ρ w) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ w).det with hWdef
  have hz0 : 0 < -ρ z := neg_pos.mpr hz
  have hev : ∀ᶠ w in 𝓝 z, w ∈ dom ρ := (isOpen_dom hρ).mem_nhds hz
  have hv (J : Finset (Fin n)) (hJ : #J ≠ #I) : (Pi.single I 1 : Finset (Fin n) → ℂ) J = 0 :=
    Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h])) _
  have hK (j k) := (contDiffAt_kahlerMatrix hρ hz j k).of_le (m := 1) (by simp)
  have hW : DifferentiableAt ℝ W z :=
    ((contDiffAt_const.mul (contDiffAt_ofReal ((hρ.contDiff.contDiffAt.neg.rpow_const_of_ne
      hz0.ne').of_le (m := 1) (by simp)))).mul (contDiffAt_det hK)).differentiableAt one_ne_zero
  have hWr : ∀ᶠ w in 𝓝 z, conj (W w) = W w := by
    filter_upwards [hev] with w hw
    have h1 : conj (kahlerMatrix ρ w).det = (kahlerMatrix ρ w).det := by
      rw [← RCLike.star_def, ← det_conjTranspose, (posDef_kahlerMatrix hρ hw).isHermitian.eq]
    simp only [hWdef, map_mul, h1, Complex.conj_ofReal, map_pow, Complex.conj_ofNat]
  have key := sum_dzbar_formInner hW hWr
    (hev.mono fun w hw ↦ (posDef_kahlerMatrix hρ hw).inv.isHermitian)
    (fun j k ↦ contDiffAt_inv_apply hK (posDef_kahlerMatrix hρ hz).det_pos.ne' j k)
    (sum_kahlerMatrix_inv_symm hρ hz) (sum_dz_weight_mul_inv hρ hz l (2 ^ n))
    (Pi.single I 1) g hg
  have h1 (j : Fin n) : (fun w ↦ weight ρ α w * formInner (omegaMatrix ρ w)⁻¹
      (wedge (Pi.single j 1) (Pi.single I 1)) (g · w)) =ᶠ[𝓝 z] fun w ↦ W w *
        formInner (kahlerMatrix ρ w)⁻¹ (wedge (Pi.single j 1) (Pi.single I 1)) (g · w) := by
    filter_upwards [hev] with w hw
    rw [weight_mul_formInner hρ α hw (q := #I + 1) (wedge_eq_zero_of_card hv _)]
    simp only [hWdef, hl, Nat.cast_add, Nat.cast_one]
  simp_rw [fun j ↦ dzbar_congr (j := j) (h1 j)]
  have h2 : formInner (kahlerMatrix ρ z)⁻¹ (Pi.single I 1)
      (adjOp (kahlerMatrix ρ z)⁻¹ (((l / -ρ z : ℝ) : ℂ) •
        ((kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))) g z) =
      ((-ρ z : ℝ) : ℂ) * formInner (kahlerMatrix ρ z)⁻¹ (Pi.single I 1)
        (dbarStar ρ α g · z) := by
    conv_rhs => rw [← Complex.conj_ofReal, ← formInner_smul_right]
    refine formInner_congr_right _ hv fun J hJ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, ← adjOp_kahlerMatrix hρ hz, hJ]
  rw [key, h2, weight_mul_formInner hρ α hz hv]
  have h3 : (-ρ z) ^ (α + n - #I) = (-ρ z) ^ l * -ρ z := by
    rw [← Real.rpow_add_one hz0.ne', hl]; congr 1; ring
  rw [h3]
  simp only [hWdef]
  push_cast
  ring

end CH
