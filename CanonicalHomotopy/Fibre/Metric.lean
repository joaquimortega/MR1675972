/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Fibre.Algebra
public import CanonicalHomotopy.Fibre.Wirtinger

/-!
# The metric `Ω`

The matrix `Ω = β + ∂ρ ⊗ ∂̄ρ / (-ρ)`, its inverse and determinant, Lemma 2.1 and the working formula
for the integrand of `(f, g)_α` (module M01, part 3; see `blueprint/M01_Fibre.md`).
-/

@[expose] public section

open Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}

/-! ### Rank-one updates of a positive matrix -/

section RankOne

variable {β : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → ℂ} {t : ℝ}

/-- `|a|²_β` is a nonnegative real number. -/
theorem dotProduct_inv_mulVec_star_nonneg (hβ : β.PosDef) (a : Fin n → ℂ) :
    0 ≤ a ⬝ᵥ (β⁻¹ *ᵥ star a) := by
  simpa using hβ.inv.posSemidef.dotProduct_mulVec_nonneg (star a)

/-- The matrix determinant lemma for `β + ā aᵀ / t`. -/
theorem det_add_smul_vecMulVec (hβ : IsUnit β.det) (ht : t ≠ 0) :
    t * (β + (t : ℂ)⁻¹ • vecMulVec (star a) a).det =
      (t + a ⬝ᵥ (β⁻¹ *ᵥ star a)) * β.det := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [← smul_vecMulVec, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow hβ, det_unique (_ : Matrix Unit Unit ℂ),
    Matrix.add_apply, one_apply_eq, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]
  field_simp

/-- The Sherman–Morrison formula for `β + ā aᵀ / t`. -/
theorem inv_add_smul_vecMulVec (hβ : β.PosDef) (ht : 0 < t) :
    (β + (t : ℂ)⁻¹ • vecMulVec (star a) a)⁻¹ =
      β⁻¹ - (t + a ⬝ᵥ (β⁻¹ *ᵥ star a))⁻¹ •
        vecMulVec (β⁻¹ *ᵥ star a) (star (β⁻¹ *ᵥ star a)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs : (t : ℂ) + a ⬝ᵥ (β⁻¹ *ᵥ star a) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by exact_mod_cast ht)
      (dotProduct_inv_mulVec_star_nonneg hβ a)).ne'
  have hdet := (isUnit_iff_isUnit_det β).mp hβ.isUnit
  have hc : star (β⁻¹ *ᵥ star a) = a ᵥ* β⁻¹ := by
    rw [star_mulVec, star_star, hβ.inv.isHermitian.eq]
  have h1 : β *ᵥ (β⁻¹ *ᵥ star a) = star a := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine inv_eq_right_inv ?_
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, mul_nonsing_inv _ hdet, hc,
    Matrix.mul_smul, mul_vecMulVec, h1, Matrix.smul_mul, vecMulVec_mul, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec]
  set d := a ⬝ᵥ (β⁻¹ *ᵥ star a)
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Pi.smul_apply]
  field_simp
  ring

theorem posDef_add_smul_vecMulVec (hβ : β.PosDef) (ht : 0 ≤ t) :
    (β + (t : ℂ)⁻¹ • vecMulVec (star a) a).PosDef := by
  refine hβ.add_posSemidef (PosSemidef.smul (posSemidef_vecMulVec_star_self a) ?_)
  exact_mod_cast inv_nonneg.mpr ht

end RankOne

/-! ### Smoothness of matrix functions -/

section Smooth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : WithTop ℕ∞}
  {A : (Fin n → ℂ) → Matrix ι ι ℂ}

theorem contDiffAt_det (hA : ∀ i j, ContDiffAt ℝ m (fun w ↦ A w i j) z) :
    ContDiffAt ℝ m (fun w ↦ (A w).det) z := by
  simp only [det_apply]
  exact ContDiffAt.sum fun σ _ ↦ (contDiffAt_prod fun i _ ↦ hA _ _).const_smul _

theorem contDiffAt_inv_apply (hA : ∀ i j, ContDiffAt ℝ m (fun w ↦ A w i j) z)
    (h0 : (A z).det ≠ 0) (i j : ι) : ContDiffAt ℝ m (fun w ↦ (A w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine ((contDiffAt_det hA).inv h0).mul (contDiffAt_det fun k l ↦ ?_)
  by_cases hk : k = j
  · subst hk; simpa using contDiffAt_const
  · simpa [updateRow_ne hk] using hA k l

theorem contDiffAt_gramMatrix {G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ i j, ContDiffAt ℝ m (fun w ↦ G w i j) z) (I J : Finset (Fin n)) :
    ContDiffAt ℝ m (fun w ↦ gramMatrix (G w) I J) z := by
  by_cases h : #J = #I
  · simp only [gramMatrix_eq_det _ rfl h]
    exact contDiffAt_det fun i j ↦ hG _ _
  · simp only [gramMatrix_eq_zero _ h]
    exact contDiffAt_const

end Smooth

/-! ### The matrices `β` and `Ω` -/

theorem dz_rho (ρ : (Fin n → ℂ) → ℝ) (j : Fin n) :
    dz j (fun w ↦ (ρ w : ℂ)) z = conj (dbarRho ρ z j) := dz_ofReal ρ

theorem contDiffAt_ofReal {m : WithTop ℕ∞} (hρ : ContDiffAt ℝ m ρ z) :
    ContDiffAt ℝ m (fun w ↦ (ρ w : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hρ

theorem contDiffAt_dbarRho {m m' : WithTop ℕ∞} (hρ : ContDiffAt ℝ m' ρ z) (hm : m + 1 ≤ m')
    (j : Fin n) : ContDiffAt ℝ m (fun w ↦ dbarRho ρ w j) z :=
  contDiffAt_dzbar (contDiffAt_ofReal hρ) hm

theorem contDiffAt_betaMatrix {m m' : WithTop ℕ∞} (hρ : ContDiffAt ℝ m' ρ z)
    (hm : m + 1 + 1 ≤ m') (j k : Fin n) : ContDiffAt ℝ m (fun w ↦ betaMatrix ρ w j k) z :=
  contDiffAt_dz (contDiffAt_dzbar (contDiffAt_ofReal hρ) hm) le_rfl

theorem contDiff_dbarRho (hρ : ContDiff ℝ ∞ ρ) (j : Fin n) :
    ContDiff ℝ ∞ (fun w ↦ dbarRho ρ w j) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_dbarRho hρ.contDiffAt le_rfl j

theorem contDiff_betaMatrix (hρ : ContDiff ℝ ∞ ρ) (j k : Fin n) :
    ContDiff ℝ ∞ (fun w ↦ betaMatrix ρ w j k) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_betaMatrix hρ.contDiffAt le_rfl j k

theorem isHermitian_betaMatrix (hρ : ContDiffAt ℝ 2 ρ z) : (betaMatrix ρ z).IsHermitian := by
  ext j k
  rw [conjTranspose_apply, betaMatrix, of_apply, of_apply, RCLike.star_def, ← dzbar_conj,
    dz_dzbar_comm (contDiffAt_ofReal hρ)]
  congr 1
  ext w
  rw [← dz_conj]; simp

/-- `Ω = β + ∂ρ ⊗ ∂̄ρ / (-ρ)`, formula (2.2). -/
theorem omegaMatrix_eq (hρ : ContDiffAt ℝ 2 ρ z) (hz : ρ z < 0) :
    omegaMatrix ρ z = betaMatrix ρ z +
      ((-ρ z : ℝ) : ℂ)⁻¹ • vecMulVec (star (dbarRho ρ z)) (dbarRho ρ z) := by
  have hz' : (ρ z : ℂ) ≠ 0 := by exact_mod_cast hz.ne
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 ρ w ∧ ρ w < 0 :=
    (hρ.eventually (by simp)).and (hρ.continuousAt.eventually_lt_const hz)
  ext j k
  have h1 : dzbar k (fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (((-ρ w)⁻¹ : ℝ) : ℂ) * dbarRho ρ w k := by
    filter_upwards [hev] with w hw
    refine dzbar_ofReal_comp (φ := fun r ↦ Real.log (1 / -r)) ?_
      (hw.1.differentiableAt (by norm_num))
    have hw0 : -ρ w ≠ 0 := (neg_pos.mpr hw.2).ne'
    have := ((hasDerivAt_neg (ρ w)).fun_inv hw0).log (inv_ne_zero hw0)
    simp only [one_div]
    convert this using 1
    field_simp
  have h2 : dz j (fun w ↦ (((-ρ w)⁻¹ : ℝ) : ℂ)) z =
      (((-ρ z) ^ 2)⁻¹ : ℝ) * conj (dbarRho ρ z j) := by
    rw [← dz_rho]
    refine dz_ofReal_comp (φ := fun r ↦ (-r)⁻¹) ?_ (hρ.differentiableAt (by norm_num))
    convert (hasDerivAt_neg (ρ z)).fun_inv (neg_pos.mpr hz).ne' using 1
    simp
  have hd1 : DifferentiableAt ℝ (fun w ↦ (((-ρ w)⁻¹ : ℝ) : ℂ)) z :=
    (contDiffAt_ofReal (ρ := fun w ↦ (-ρ w)⁻¹)
      (hρ.neg.inv (neg_pos.mpr hz).ne')).differentiableAt (by norm_num)
  rw [omegaMatrix, of_apply, dz_congr h1, dz_mul hd1
    ((contDiffAt_dbarRho (m := 1) hρ (by norm_num) k).differentiableAt (by norm_num)), h2]
  have h3 : dz j (fun w ↦ dbarRho ρ w k) z = betaMatrix ρ z j k := rfl
  rw [h3]
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, RCLike.star_def,
    smul_eq_mul]
  push_cast
  field_simp
  ring

theorem gradVec_eq (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) :
    gradVec ρ z = (betaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z) := by
  ext j; simp [gradVec, mulVec, dotProduct]

theorem bigB_eq (hβ : (betaMatrix ρ z).PosDef) :
    (bigB ρ z : ℂ) = ((-ρ z : ℝ) : ℂ) +
      dbarRho ρ z ⬝ᵥ ((betaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z)) := by
  have h := dotProduct_inv_mulVec_star_nonneg hβ (dbarRho ρ z)
  have h2 : ∑ j, ∑ k, (betaMatrix ρ z)⁻¹ j k * dbarRho ρ z j * conj (dbarRho ρ z k) =
      dbarRho ρ z ⬝ᵥ ((betaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z)) := by
    simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, RCLike.star_def]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [bigB, h2, Complex.ofReal_add, ← Complex.eq_re_of_ofReal_le (r := 0) (by simpa using h)]

theorem posDef_betaMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : (betaMatrix ρ z).PosDef :=
  hρ.posDef z (subset_closure hz)

theorem bigB_pos (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : 0 < bigB ρ z := by
  have h := dotProduct_inv_mulVec_star_nonneg (posDef_betaMatrix hρ hz) (dbarRho ρ z)
  have h1 := bigB_eq (posDef_betaMatrix hρ hz)
  have hz' : 0 < -ρ z := neg_pos.mpr hz
  have : (0 : ℂ) < bigB ρ z := by
    rw [h1]; exact add_pos_of_pos_of_nonneg (by exact_mod_cast hz') h
  exact_mod_cast this

theorem posDef_omegaMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : (omegaMatrix ρ z).PosDef := by
  rw [omegaMatrix_eq (hρ.contDiff.contDiffAt.of_le (by simp)) hz]
  exact posDef_add_smul_vecMulVec (posDef_betaMatrix hρ hz) (neg_pos.mpr hz).le

/-- `Ω⁻¹ = β⁻¹ - c c* / B`, `c = gradVec ρ z`. -/
theorem omegaMatrix_inv_eq (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    (omegaMatrix ρ z)⁻¹ = (betaMatrix ρ z)⁻¹ -
      (((bigB ρ z)⁻¹ : ℝ) : ℂ) • vecMulVec (gradVec ρ z) (star (gradVec ρ z)) := by
  rw [omegaMatrix_eq (hρ.contDiff.contDiffAt.of_le (by simp)) hz,
    inv_add_smul_vecMulVec (posDef_betaMatrix hρ hz) (neg_pos.mpr hz), Complex.ofReal_inv,
    bigB_eq (posDef_betaMatrix hρ hz), gradVec_eq]

theorem dotProduct_gradVec (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    dbarRho ρ z ⬝ᵥ gradVec ρ z = ((bigB ρ z + ρ z : ℝ) : ℂ) := by
  rw [Complex.ofReal_add, bigB_eq (posDef_betaMatrix hρ hz), gradVec_eq]
  push_cast; ring

theorem star_gradVec_dotProduct (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    star (gradVec ρ z) ⬝ᵥ star (dbarRho ρ z) = ((bigB ρ z + ρ z : ℝ) : ℂ) := by
  have h : star (gradVec ρ z) ⬝ᵥ star (dbarRho ρ z) =
      conj (dbarRho ρ z ⬝ᵥ gradVec ρ z) := by
    simp [dotProduct, mul_comm]
  rw [h, dotProduct_gradVec hρ hz, Complex.conj_ofReal]

/-- `Ω⁻¹ ∂ρ = (-ρ / B) c`. -/
theorem omegaMatrix_inv_mulVec (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    (omegaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z) = ((-ρ z / bigB ρ z : ℝ) : ℂ) • gradVec ρ z := by
  have hB : (bigB ρ z : ℂ) ≠ 0 := by exact_mod_cast (bigB_pos hρ hz).ne'
  rw [omegaMatrix_inv_eq hρ hz, sub_mulVec, ← gradVec_eq, smul_mulVec, vecMulVec_mulVec,
    star_gradVec_dotProduct hρ hz]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  push_cast
  field_simp
  ring

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1**, first formula. -/
theorem lemma21_inner (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0)
    (v w : Finset (Fin n) → ℂ) :
    formInner (omegaMatrix ρ z)⁻¹ v w = (-ρ z * formInner (betaMatrix ρ z)⁻¹ v w +
      formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) v) (wedge (dbarRho ρ z) w)) /
        bigB ρ z := by
  have hz' : z ∈ dom ρ := hz
  have hH := (posDef_betaMatrix hρ hz').inv.isHermitian
  have hB : (bigB ρ z : ℂ) ≠ 0 := by exact_mod_cast (bigB_pos hρ hz').ne'
  have h : formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) v) (wedge (dbarRho ρ z) w) =
      ((bigB ρ z + ρ z : ℝ) : ℂ) * formInner (betaMatrix ρ z)⁻¹ v w -
        formInner (betaMatrix ρ z)⁻¹ (contract (gradVec ρ z) v) (contract (gradVec ρ z) w) := by
    have h1 : ∑ j, gradVec ρ z j * dbarRho ρ z j = ((bigB ρ z + ρ z : ℝ) : ℂ) := by
      rw [← dotProduct_gradVec hρ hz', dotProduct_comm]; rfl
    rw [formInner_wedge_left hH, ← gradVec_eq, contract_wedge, h1, formInner_sub_right,
      formInner_smul_right, Complex.conj_ofReal, formInner_wedge_right hH, ← gradVec_eq]
  rw [omegaMatrix_inv_eq hρ hz', formInner_sub_vecMulVec hH, h]
  push_cast
  field_simp
  ring

/-- **Lemma 2.1**, second formula: `(-ρ) dV = B βⁿ/n!`. -/
theorem lemma21_volume (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    -ρ z * (omegaMatrix ρ z).det = bigB ρ z * (betaMatrix ρ z).det := by
  have hz' : z ∈ dom ρ := hz
  rw [omegaMatrix_eq (hρ.contDiff.contDiffAt.of_le (by simp)) hz, bigB_eq
    (posDef_betaMatrix hρ hz'),
    ← det_add_smul_vecMulVec (posDef_betaMatrix hρ hz').det_pos.ne'.isUnit (neg_pos.mpr hz).ne']
  simp

/-- The real differential of `ρ` in terms of `∂̄ρ`. -/
theorem fderiv_eq_re_sum (hρ : DifferentiableAt ℝ ρ z) (v : Fin n → ℂ) :
    fderiv ℝ ρ z v = 2 * (∑ j, dbarRho ρ z j * conj (v j)).re := by
  have hC (u : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ ((ρ w : ℝ) : ℂ)) z u = ((fderiv ℝ ρ z u : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z hρ.hasFDerivAt).fderiv
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
    rw [h]; rfl
  have hv : v = ∑ j, ((v j).re • (Pi.single j 1 : Fin n → ℂ) +
      (v j).im • (Pi.single j Complex.I : Fin n → ℂ)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    simp [Complex.re_add_im]
  conv_lhs => rw [hv]
  rw [map_sum, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_add, map_smul, map_smul, dbarRho, dzbar, hC, hC]
  simp [Complex.mul_re]
  ring

theorem dbarRho_ne_zero (hρ : IsDefining ρ) (hz : z ∈ frontier (dom ρ)) : dbarRho ρ z ≠ 0 := by
  intro h
  refine hρ.fderiv_ne_zero z hz ?_
  ext v
  rw [fderiv_eq_re_sum (hρ.contDiff.contDiffAt.differentiableAt (by simp)), h]
  simp

theorem rho_nonpos (hρ : IsDefining ρ) (hz : z ∈ closure (dom ρ)) : ρ z ≤ 0 :=
  closure_minimal (fun _ h ↦ le_of_lt h)
    (isClosed_le hρ.contDiff.continuous continuous_const) hz

/-- The entries of `β⁻¹` are smooth up to the boundary. -/
theorem contDiffAt_betaMatrix_inv (hρ : IsDefining ρ) (hz : z ∈ closure (dom ρ)) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun w ↦ (betaMatrix ρ w)⁻¹ j k) z :=
  contDiffAt_inv_apply (fun j k ↦ contDiffAt_betaMatrix hρ.contDiff.contDiffAt le_rfl j k)
    (hρ.posDef z hz).det_pos.ne' j k

theorem contDiffAt_bigB (hρ : IsDefining ρ) (hz : z ∈ closure (dom ρ)) :
    ContDiffAt ℝ ∞ (bigB ρ) z := by
  have h1 (j) := (contDiff_dbarRho hρ.contDiff j).contDiffAt (x := z)
  have h2 := contDiffAt_betaMatrix_inv hρ hz
  refine hρ.contDiff.contDiffAt.neg.add (Complex.reCLM.contDiff.contDiffAt.comp z ?_)
  exact ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ((h2 j k).mul (h1 j)).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp z (h1 k))

/-- **Lemma 2.1**: `B` is smooth up to the boundary and positive. -/
theorem lemma21_bigB (hρ : IsDefining ρ) :
    ContDiffOn ℝ ∞ (bigB ρ) (closure (dom ρ)) ∧ ∀ z ∈ closure (dom ρ), 0 < bigB ρ z := by
  refine ⟨fun z hz ↦ (contDiffAt_bigB hρ hz).contDiffWithinAt, fun z hz ↦ ?_⟩
  by_cases hzD : z ∈ dom ρ
  · exact bigB_pos hρ hzD
  have ha : star (dbarRho ρ z) ≠ 0 := by
    rw [ne_eq, star_eq_zero]
    exact dbarRho_ne_zero hρ ⟨hz, fun h ↦ hzD (interior_subset h)⟩
  have h : (0 : ℂ) < bigB ρ z := by
    rw [bigB_eq (hρ.posDef z hz)]
    refine add_pos_of_nonneg_of_pos ?_ ?_
    · exact_mod_cast neg_nonneg.mpr (rho_nonpos hρ hz)
    · simpa using (hρ.posDef z hz).inv.dotProduct_mulVec_pos ha
  exact_mod_cast h

/-- The coefficients of `∂̄*_α` are smooth up to the boundary. -/
theorem contDiffAt_gradVec (hρ : IsDefining ρ) (hz : z ∈ closure (dom ρ)) (j : Fin n) :
  ContDiffAt ℝ ∞ (fun w ↦ gradVec ρ w j) z :=
  ContDiffAt.sum fun k _ ↦ (contDiffAt_betaMatrix_inv hρ hz j k).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiff_dbarRho hρ.contDiff k).contDiffAt)

theorem contDiffAt_bigB_inv (hρ : IsDefining ρ) (hz : z ∈ closure (dom ρ)) :
    ContDiffAt ℝ ∞ (fun w ↦ ((bigB ρ w : ℝ) : ℂ)⁻¹) z :=
  (contDiffAt_ofReal (contDiffAt_bigB hρ hz)).inv
    (by exact_mod_cast ((lemma21_bigB hρ).2 z hz).ne')

/-- The working formula for the integrand of `(f, g)_α`: the factor `B` cancels. -/
theorem density_eq (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) (hz : z ∈ dom ρ) :
    density ρ α f g z = 2 ^ n * ((-ρ z) ^ (α - 1) : ℝ) * (betaMatrix ρ z).det *
      (-ρ z * formInner (betaMatrix ρ z)⁻¹ (f · z) (g · z) +
        formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) (f · z))
          (wedge (dbarRho ρ z) (g · z))) := by
  have hz0 : 0 < -ρ z := neg_pos.mpr hz
  have hz' : ((-ρ z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hB : (bigB ρ z : ℂ) ≠ 0 := by exact_mod_cast (bigB_pos hρ hz).ne'
  have hvol : (omegaMatrix ρ z).det = bigB ρ z * (betaMatrix ρ z).det / ((-ρ z : ℝ) : ℂ) := by
    rw [eq_div_iff hz', ← lemma21_volume hρ hz]; push_cast; ring
  rw [density, lemma21_inner hρ hz, hvol, Real.rpow_sub_one hz0.ne']
  push_cast at hz' ⊢
  field_simp

/-! ### Regularity of `Ω⁻¹` and of the integrand -/

/-- The entries of `Ω⁻¹` are smooth in `D`. -/
theorem contDiffOn_omegaMatrix_inv (hρ : IsDefining ρ) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z ↦ (omegaMatrix ρ z)⁻¹ j k) (dom ρ) := by
  intro z hz
  have hzc : z ∈ closure (dom ρ) := subset_closure hz
  have hc (x : (Fin n → ℂ) → ℂ) (hx : ContDiffAt ℝ ∞ x z) :
      ContDiffAt ℝ ∞ (fun w ↦ conj (x w)) z := Complex.conjCLE.contDiff.contDiffAt.comp z hx
  have h3 := contDiffAt_gradVec hρ hzc
  refine ContDiffWithinAt.congr (f := fun w ↦ (betaMatrix ρ w)⁻¹ j k -
    ((bigB ρ w : ℝ) : ℂ)⁻¹ * (gradVec ρ w j * conj (gradVec ρ w k))) ?_ ?_ ?_
  · exact ((contDiffAt_betaMatrix_inv hρ hzc j k).sub
      ((contDiffAt_bigB_inv hρ hzc).mul ((h3 j).mul (hc _ (h3 k))))).contDiffWithinAt
  · intro w hw; rw [omegaMatrix_inv_eq hρ hw]; simp [vecMulVec_apply]
  · rw [omegaMatrix_inv_eq hρ hz]; simp [vecMulVec_apply]

theorem contDiffOn_gramMatrix_omegaMatrix_inv (hρ : IsDefining ρ) (I J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (fun z ↦ gramMatrix (omegaMatrix ρ z)⁻¹ I J) (dom ρ) := fun _ hz ↦
  (contDiffAt_gramMatrix (fun j k ↦ (contDiffOn_omegaMatrix_inv hρ j k).contDiffAt
    ((isOpen_lt hρ.contDiff.continuous continuous_const).mem_nhds hz)) I J).contDiffWithinAt

/-- The weight `(-ρ)^α 2ⁿ det Ω` of the integrand of `(f, g)_α` is smooth in `D`. -/
theorem contDiffOn_weight (hρ : IsDefining ρ) (α : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ (((-ρ z) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ z).det))
      (dom ρ) := by
  intro z hz
  have hz0 : -ρ z ≠ 0 := (neg_pos.mpr hz).ne'
  have h1 : ContDiffAt ℝ ∞ (fun w ↦ (((-ρ w) ^ α : ℝ) : ℂ)) z :=
    contDiffAt_ofReal (hρ.contDiff.contDiffAt.neg.rpow_const_of_ne hz0)
  have h2 : ContDiffAt ℝ ∞ (fun w ↦ (betaMatrix ρ w).det) z :=
    contDiffAt_det fun j k ↦ contDiffAt_betaMatrix (m := ∞) hρ.contDiff.contDiffAt le_rfl j k
  have h3 : ContDiffAt ℝ ∞ (fun w ↦ (((-ρ w)⁻¹ * bigB ρ w : ℝ) : ℂ)) z :=
    contDiffAt_ofReal ((hρ.contDiff.contDiffAt.neg.inv hz0).mul
      (contDiffAt_bigB hρ (subset_closure hz)))
  have h (w) (hw : w ∈ dom ρ) : (omegaMatrix ρ w).det =
      (((-ρ w)⁻¹ * bigB ρ w : ℝ) : ℂ) * (betaMatrix ρ w).det := by
    have hw0 : (ρ w : ℂ) ≠ 0 := by exact_mod_cast (show ρ w < 0 from hw).ne
    have := lemma21_volume hρ hw
    push_cast
    rw [mul_assoc, ← this]
    field_simp
  refine ContDiffWithinAt.congr (h1.mul (contDiffAt_const.mul (h3.mul h2))).contDiffWithinAt
    (fun w hw ↦ by rw [h w hw]) (by rw [h z hz])

open MeasureTheory in
/-- The integrand of `(f, g)_α` is measurable. -/
theorem aestronglyMeasurable_density (hρ : IsDefining ρ) (α : ℝ) {f g : Form n}
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ)))
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom ρ))) :
    AEStronglyMeasurable (density ρ α f g) (volume.restrict (dom ρ)) := by
  have hD : MeasurableSet (dom ρ) :=
    (isOpen_lt hρ.contDiff.continuous continuous_const).measurableSet
  have hW := (contDiffOn_weight hρ α).continuousOn.aestronglyMeasurable (μ := volume) hD
  have hG (I J) := (contDiffOn_gramMatrix_omegaMatrix_inv hρ I J).continuousOn.aestronglyMeasurable
    (μ := volume) hD
  have h : density ρ α f g = fun z ↦ (((-ρ z) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ z).det) *
      ∑ I, ∑ J, gramMatrix (omegaMatrix ρ z)⁻¹ I J * f I z * conj (g J z) := by
    ext z; rw [density, formInner_eq_sum]; ring
  rw [h]
  refine hW.mul (Finset.aestronglyMeasurable_fun_sum _ fun I _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦ ((hG I J).mul (hf I)).mul ?_)
  exact Complex.continuous_conj.comp_aestronglyMeasurable (hg J)

end CH
