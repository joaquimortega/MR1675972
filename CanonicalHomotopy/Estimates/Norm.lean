/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Estimates.Basic

/-!
# The norm of `Ω` on forms (task T1)
-/

@[expose] public section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal

namespace CH.Kernel

variable {n : ℕ} {z ζ : Fin n → ℂ} {u v w g : Finset (Fin n) → ℂ}
  {F G : Finset (Fin n) → Finset (Fin n) → ℂ} {f f' : PQForm n}

/-! ### The two Euclidean embeddings -/

/-- The vector whose Euclidean length is `nrm z v`. -/
private noncomputable def nrmVec (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    EuclideanSpace ℂ (Finset (Fin n) ⊕ Finset (Fin n)) :=
  WithLp.toLp 2 (Sum.elim (fun J ↦ (√(1 - nsq z) : ℂ) * v J) (wedge z v))

private theorem norm_nrmVec_sq (hz : nsq z ≤ 1) (v : Finset (Fin n) → ℂ) :
    ‖nrmVec z v‖ ^ 2 = nrmSq z v := by
  have hs : 0 ≤ 1 - nsq z := sub_nonneg.2 hz
  simp only [EuclideanSpace.norm_sq_eq, nrmVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hs, nrmSq,
    mul_sum]

private theorem nrm_eq_norm (hz : nsq z ≤ 1) (v : Finset (Fin n) → ℂ) :
    nrm z v = ‖nrmVec z v‖ := by
  rw [nrm, ← norm_nrmVec_sq hz, Real.sqrt_sq (norm_nonneg _)]

private theorem nrmVec_add (z : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    nrmVec z (v + w) = nrmVec z v + nrmVec z w := by
  ext (J | J) <;> simp [nrmVec, CH.wedge_add, mul_add]

private theorem inner_nrmVec (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    inner ℂ (nrmVec z w) (nrmVec z v) = ballInner z v w := by
  have hs : (√(1 - nsq z) : ℂ) * (√(1 - nsq z) : ℂ) = ((1 - nsq z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 hz)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, nrmVec, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, map_mul, Complex.conj_ofReal, ballInner, mul_sum]
  congr 1
  refine sum_congr rfl fun J _ ↦ ?_
  rw [← hs]; ring

/-- The linear map whose Euclidean length is `√(pqNrmSq z F)`. -/
private noncomputable def pqVecLin (z : Fin n → ℂ) :
    (Finset (Fin n) → Finset (Fin n) → ℂ) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 4 × Finset (Fin n) × Finset (Fin n)) where
  toFun F := WithLp.toLp 2 fun x ↦
    ![((1 - nsq z : ℝ) : ℂ) * F x.2.1 x.2.2,
      (√(1 - nsq z) : ℂ) * wedge (fun j ↦ conj (z j)) (F · x.2.2) x.2.1,
      (√(1 - nsq z) : ℂ) * wedge z (F x.2.1) x.2.2,
      wedge (fun j ↦ conj (z j)) (fun I' ↦ wedge z (F I') x.2.2) x.2.1] x.1
  map_add' F F' := by
    ext ⟨i, I, J⟩
    fin_cases i <;> simp [wedge, mul_add, sum_add_distrib]
  map_smul' c F := by
    ext ⟨i, I, J⟩
    fin_cases i <;> simp [wedge, mul_sum, mul_left_comm]

private noncomputable def pqVec (z : Fin n → ℂ) :
    (Finset (Fin n) → Finset (Fin n) → ℂ) →L[ℂ]
      EuclideanSpace ℂ (Fin 4 × Finset (Fin n) × Finset (Fin n)) :=
  (pqVecLin z).toContinuousLinearMap

private theorem norm_pqVec (hz : nsq z ≤ 1) (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    ‖pqVec z F‖ = √(pqNrmSq z F) := by
  have hs : 0 ≤ 1 - nsq z := sub_nonneg.2 hz
  rw [← Real.sqrt_sq (norm_nonneg (pqVec z F))]
  congr 1
  have h : ∀ x, pqVec z F x = pqVecLin z F x := fun _ ↦ rfl
  simp only [EuclideanSpace.norm_sq_eq, h, pqVecLin, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type (α₁ := Fin 4), Fin.sum_univ_four, Matrix.cons_val]
  simp only [Fintype.sum_prod_type, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt hs, ← mul_sum, pqNrmSq, neg_rhoBall]
  ring

/-! ### `(0,q)`-forms -/

theorem nrmSq_nonneg (hz : nsq z ≤ 1) (v : Finset (Fin n) → ℂ) : 0 ≤ nrmSq z v := by
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hz) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem ofReal_nrmSq (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = ballInner z v v := by
  simp [nrmSq, ballInner, Complex.mul_conj']

/-- `nrm` is the norm of `Ω`. -/
theorem nrmSq_eq_formInner (hz : z ∈ dom (rhoBall n)) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = formInner (omegaMatrix (rhoBall n) z)⁻¹ v v := by
  rw [ofReal_nrmSq, lemma21_inner (isDefining_rhoBall n) hz v v, bigB_rhoBall,
    betaMatrix_rhoBall, dbarRho_rhoBall, inv_one, formInner_one, formInner_one, Complex.ofReal_one,
    div_one]
  simp only [ballInner, rhoBall_eq]
  push_cast
  ring

theorem norm_ballInner_le_nrm (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    ‖ballInner z v w‖ ≤ nrm z v * nrm z w := by
  rw [← inner_nrmVec hz, nrm_eq_norm hz, nrm_eq_norm hz, mul_comm]
  exact norm_inner_le_norm _ _

theorem nrm_add_le (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    nrm z (v + w) ≤ nrm z v + nrm z w := by
  simp only [nrm_eq_norm hz, nrmVec_add]
  exact norm_add_le _ _

theorem nrm_smul (c : ℂ) (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    nrm z (c • v) = ‖c‖ * nrm z v := by
  have h : nrmSq z (c • v) = ‖c‖ ^ 2 * nrmSq z v := by
    simp only [nrmSq, CH.wedge_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
    ring
  rw [nrm, nrm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The Euclidean length of `a ∧ v`. -/
theorem sum_norm_wedge_sq_le (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge a v J‖ ^ 2 ≤ nsq a * ∑ J, ‖v J‖ ^ 2 := by
  set ab : Fin n → ℂ := fun j ↦ conj (a j) with hab
  have hsq (w : Finset (Fin n) → ℂ) : ∑ J, w J * conj (w J) = ((∑ J, ‖w J‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj']
  have hsum : ∑ j, ab j * a j = ((CH.Kernel.nsq a : ℝ) : ℂ) := by
    simp [hab, nsq, Complex.conj_mul']
  have h2 : ∑ J, v J * conj (wedge a (contract ab v) J) =
      ((∑ J, ‖contract ab v J‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg conj (sum_wedge_mul_conj a (contract ab v) v)
    simp only [map_sum, map_mul, Complex.conj_conj] at h
    rw [← hsq]
    simpa only [mul_comm] using h
  have h : ((∑ J, ‖wedge a v J‖ ^ 2 : ℝ) : ℂ) =
      ((CH.Kernel.nsq a * ∑ J, ‖v J‖ ^ 2 - ∑ J, ‖contract ab v J‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq, sum_wedge_mul_conj a v (wedge a v), ← hab, CH.contract_wedge ab a v, hsum]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal,
      mul_sub, sum_sub_distrib, mul_left_comm (v _), ← mul_sum, hsq, h2]
    push_cast
    ring
  have h' := Complex.ofReal_injective h
  have h0 : 0 ≤ ∑ J, ‖contract ab v J‖ ^ 2 := by positivity
  linarith

/-! ### The operator `G_z` -/

theorem ballInner_eq_sum_opG (z : Fin n → ℂ) (u g : Finset (Fin n) → ℂ) :
    ballInner z u g = ∑ J, u J * conj (opG z g J) := by
  simp only [ballInner, opG, sum_wedge_mul_conj z u (wedge z g), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, mul_add, sum_add_distrib, mul_sum,
    mul_left_comm (u _)]

private theorem sum_conj_mul_self (z : Fin n → ℂ) :
    ∑ j, conj (z j) * z j = ((nsq z : ℝ) : ℂ) := by
  simp [nsq, Complex.conj_mul']

theorem wedge_opG (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) : wedge z (opG z g) = wedge z g := by
  have h := CH.contract_wedge (fun j ↦ conj (z j)) z (wedge z g)
  rw [wedge_self, sum_conj_mul_self] at h
  have h0 : contract (fun j ↦ conj (z j)) (0 : Finset (Fin n) → ℂ) = 0 := by
    ext; simp [contract]
  rw [h0, eq_comm, sub_eq_zero] at h
  rw [opG, CH.wedge_add, CH.wedge_smul, ← h, ← add_smul]
  push_cast
  rw [sub_add_cancel, one_smul]

/-- `s G g + z ∧ (z̄ ⌟ G g) = s g`. -/
theorem smul_opG_add_wedge (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    ((1 - nsq z : ℝ) : ℂ) • opG z g + wedge z (contract (fun j ↦ conj (z j)) (opG z g)) =
      ((1 - nsq z : ℝ) : ℂ) • g := by
  have h : contract (fun j ↦ conj (z j)) (opG z g) =
      ((1 - nsq z : ℝ) : ℂ) • contract (fun j ↦ conj (z j)) g := by
    rw [opG, CH.contract_add, CH.contract_smul, contract_self, add_zero]
  rw [h, CH.wedge_smul, opG, CH.contract_wedge, sum_conj_mul_self]
  ext J
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

theorem opG_eq_zero_of_card {q : ℕ} (hg : ∀ J, #J ≠ q → g J = 0) {J : Finset (Fin n)}
    (hJ : #J ≠ q) : opG z g J = 0 := by
  have h : contract (fun j ↦ conj (z j)) (wedge z g) J = 0 :=
    contract_eq_zero_of_card (q := q + 1) (fun _ h ↦ wedge_eq_zero_of_card hg h) (by omega)
  simp [opG, h, hg J hJ]

/-! ### `(p,q)`-forms -/

private theorem wedge_comm_pq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ)
    (I J : Finset (Fin n)) :
    wedge z (fun J' ↦ wedge (fun j ↦ conj (z j)) (F · J') I) J =
      wedge (fun j ↦ conj (z j)) (fun I' ↦ wedge z (F I') J) I := by
  simp only [wedge, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem pqNrmSq_eq_mixNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    pqNrmSq z F = mixNrmSq z z F := by
  simp only [pqNrmSq, mixNrmSq, nrmSq, neg_rhoBall, wedge_comm_pq, sum_add_distrib, ← mul_sum]
  ring

theorem mixNrmSq_nonneg (hz : nsq z ≤ 1) (hζ : nsq ζ ≤ 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) : 0 ≤ mixNrmSq z ζ F := by
  have hs : 0 ≤ 1 - nsq z := sub_nonneg.2 hz
  exact add_nonneg (mul_nonneg hs (sum_nonneg fun _ _ ↦ nrmSq_nonneg hζ _))
    (sum_nonneg fun _ _ ↦ nrmSq_nonneg hζ _)

/-- On `(0,q)`-forms the tensor norm is `nrm`, whatever the first point is. -/
theorem mixNrmSq_of_eq_zero (hF : ∀ I, I ≠ ∅ → F I = 0) (z ζ : Fin n → ℂ) :
    mixNrmSq z ζ F = nrmSq ζ (F ∅) := by
  have h0 : nrmSq ζ (0 : Finset (Fin n) → ℂ) = 0 := by simp [nrmSq, wedge]
  have hsmul (c : ℂ) (v : Finset (Fin n) → ℂ) : nrmSq ζ (c • v) = ‖c‖ ^ 2 * nrmSq ζ v := by
    simp only [nrmSq, CH.wedge_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
    ring
  have h1 : ∑ I, nrmSq ζ (F I) = nrmSq ζ (F ∅) :=
    Fintype.sum_eq_single _ fun I hI ↦ by rw [hF I hI, h0]
  have hsing (j : Fin n) : (fun J ↦ wedge (fun k ↦ conj (z k)) (F · J) {j}) = conj (z j) • F ∅ := by
    ext J
    have : sgn j {j} = 1 := by simp [sgn, filter_singleton]
    simp [wedge, this]
  have h2 : ∑ I, nrmSq ζ (fun J ↦ wedge (fun k ↦ conj (z k)) (F · J) I) =
      nsq z * nrmSq ζ (F ∅) := by
    rw [← sum_subset (subset_univ (univ.image fun j : Fin n ↦ ({j} : Finset (Fin n)))),
      sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h), nsq, sum_mul]
    · exact sum_congr rfl fun j _ ↦ by rw [hsing, hsmul, RCLike.norm_conj]
    · intro I _ hI
      have : (fun J ↦ wedge (fun k ↦ conj (z k)) (F · J) I) = 0 := by
        ext J
        refine sum_eq_zero fun j hj ↦ ?_
        have he : I.erase j ≠ ∅ := fun he ↦ by
          refine hI (mem_image.2 ⟨j, mem_univ _, ?_⟩)
          rw [← insert_erase hj, he, insert_empty_eq]
        simp [hF _ he]
      rw [this, h0]
  rw [mixNrmSq, h1, h2]
  ring

private theorem wedge_eq_mul_conj {a b : Fin n → ℂ} (hab : ∀ j, b j = conj (a j))
    {v v' : Finset (Fin n) → ℂ} {c : ℂ} {J : Finset (Fin n)}
    (h : ∀ j ∈ J, v' (J.erase j) = c * conj (v (J.erase j))) :
    wedge b v' J = c * conj (wedge a v J) := by
  simp only [wedge, map_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [h j hj, hab, map_mul, map_mul, conj_sgn]
  ring

/-- The norm of a complex conjugate form. -/
theorem pqNrm_pqConj (f : PQForm n) (z : Fin n → ℂ) : pqNrm (pqConj f) z = pqNrm f z := by
  set F : Finset (Fin n) → Finset (Fin n) → ℂ := fun I J ↦ f I J z
  set G : Finset (Fin n) → Finset (Fin n) → ℂ := fun I J ↦ pqConj f I J z
  set zb : Fin n → ℂ := fun j ↦ conj (z j) with hzb
  have hz1 : ∀ j, z j = conj (zb j) := fun j ↦ by simp [hzb]
  have hz2 : ∀ j, zb j = conj (z j) := fun _ ↦ rfl
  have hGF (I J) : G I J = (-1) ^ (#I * #J) * conj (F J I) := rfl
  have hn (k : ℕ) (x : ℂ) : ‖(-1) ^ k * conj x‖ = ‖x‖ := by simp
  have h1 (I J) : ‖G I J‖ = ‖F J I‖ := by rw [hGF, hn]
  have h2 (I J) : ‖wedge zb (G · J) I‖ = ‖wedge z (F J) I‖ := by
    rw [wedge_eq_mul_conj (a := z) (v := F J) (c := (-1) ^ ((#I - 1) * #J)) hz2, hn]
    intro j hj
    rw [hGF, card_erase_of_mem hj]
  have h3 (I J) : ‖wedge z (G I) J‖ = ‖wedge zb (F · I) J‖ := by
    rw [wedge_eq_mul_conj (a := zb) (v := (F · I)) (c := (-1) ^ (#I * (#J - 1))) hz1, hn]
    intro j hj
    rw [hGF, card_erase_of_mem hj]
  have h4 (I J) : ‖wedge zb (fun I' ↦ wedge z (G I') J) I‖ =
      ‖wedge zb (fun J' ↦ wedge z (F J') I) J‖ := by
    have h : wedge zb (fun I' ↦ wedge z (G I') J) I =
        (-1) ^ ((#I - 1) * (#J - 1)) * conj (wedge z (fun I' ↦ wedge zb (F · I') J) I) := by
      refine wedge_eq_mul_conj hz2 fun i hi ↦ ?_
      refine wedge_eq_mul_conj hz1 fun j hj ↦ ?_
      rw [hGF, card_erase_of_mem hi, card_erase_of_mem hj]
    rw [h, hn, hzb, wedge_comm_pq z F J I]
  have e : pqNrmSq z G = pqNrmSq z F := by
    simp only [pqNrmSq, ← hzb, h1, h2, h3, h4]
    rw [sum_comm (f := fun I J ↦ ‖F J I‖ ^ 2), sum_comm (f := fun I J ↦ ‖wedge z (F J) I‖ ^ 2),
      sum_comm (f := fun I J ↦ ‖wedge zb (F · I) J‖ ^ 2),
      sum_comm (f := fun I J ↦ ‖wedge zb (fun J' ↦ wedge z (F J') I) J‖ ^ 2)]
    ring
  exact congrArg Real.sqrt e

theorem pqNrm_nonneg (f : PQForm n) (z : Fin n → ℂ) : 0 ≤ pqNrm f z := Real.sqrt_nonneg _

theorem pqNrm_smul (c : ℂ) (f : PQForm n) (z : Fin n → ℂ) :
    pqNrm (c • f) z = ‖c‖ * pqNrm f z := by
  have h : (pqNrmSq z fun I J ↦ (c • f) I J z) = ‖c‖ ^ 2 * pqNrmSq z fun I J ↦ f I J z := by
    have hw (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J) :
        wedge a (fun K ↦ c * v K) J = c * wedge a v J := by
      simp only [wedge, mul_sum, mul_left_comm c]
    simp only [pqNrmSq, Pi.smul_apply, smul_eq_mul, hw, norm_mul, mul_pow, ← mul_sum]
    ring
  rw [pqNrm, pqNrm, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem pqNrm_sub_le (hz : nsq z ≤ 1) (f f' : PQForm n) :
    pqNrm (f - f') z ≤ pqNrm f z + pqNrm f' z := by
  have h : (fun I J ↦ (f - f') I J z) = (fun I J ↦ f I J z) - fun I J ↦ f' I J z := rfl
  simp only [pqNrm, ← norm_pqVec hz, h, map_sub]
  exact norm_sub_le _ _

private theorem continuous_wedge {X : Type*} [TopologicalSpace X] {a : X → Fin n → ℂ}
    {v : X → Finset (Fin n) → ℂ} (ha : ∀ j, Continuous fun x ↦ a x j)
    (hv : ∀ J, Continuous fun x ↦ v x J) (J : Finset (Fin n)) :
    Continuous fun x ↦ wedge (a x) (v x) J :=
  continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (ha j)).mul (hv _)

private theorem continuous_sqrt_pqNrmSq :
    Continuous fun p : (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) ↦
      √(pqNrmSq p.1 p.2) := by
  have hz (j : Fin n) :
      Continuous fun p : (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) ↦ p.1 j :=
    (continuous_apply j).comp continuous_fst
  have hzb (j : Fin n) :
      Continuous fun p : (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) ↦ conj (p.1 j) :=
    Complex.continuous_conj.comp (hz j)
  have hF (I J : Finset (Fin n)) :
      Continuous fun p : (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) ↦ p.2 I J :=
    (continuous_apply J).comp ((continuous_apply I).comp continuous_snd)
  have hr : Continuous fun p : (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) ↦
      -rhoBall n p.1 := by
    simp only [neg_rhoBall, nsq]
    exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ (hz j).norm.pow 2)
  have hsum {g : Finset (Fin n) → Finset (Fin n) →
      (Fin n → ℂ) × (Finset (Fin n) → Finset (Fin n) → ℂ) → ℂ} (hg : ∀ I J, Continuous (g I J)) :
      Continuous fun p ↦ ∑ I, ∑ J, ‖g I J p‖ ^ 2 :=
    continuous_finsetSum _ fun I _ ↦ continuous_finsetSum _ fun J _ ↦ (hg I J).norm.pow 2
  refine Real.continuous_sqrt.comp ?_
  unfold pqNrmSq
  refine (((hr.pow 2).mul (hsum hF)).add (hr.mul ((hsum fun I J ↦ ?_).add
    (hsum fun I J ↦ ?_)))).add (hsum fun I J ↦ ?_)
  · exact continuous_wedge hzb (fun K ↦ hF K J) I
  · exact continuous_wedge hz (fun K ↦ hF I K) J
  · exact continuous_wedge hzb (fun K ↦ continuous_wedge hz (fun L ↦ hF K L) J) I

theorem continuousOn_pqNrm (hf : PQSmooth f) : ContinuousOn (pqNrm f) {z | nsq z ≤ 1} := by
  have h : ContinuousOn (fun z I J ↦ f I J z) {z : Fin n → ℂ | nsq z ≤ 1} :=
    continuousOn_pi.2 fun I ↦ continuousOn_pi.2 fun J ↦
      (hf I J).continuousOn.mono fun _ hz ↦ mem_closure_dom_iff.2 hz
  exact continuous_sqrt_pqNrmSq.comp_continuousOn
    (f := fun z ↦ (z, fun I J ↦ f I J z)) (continuousOn_id.prodMk h)

theorem aemeasurable_pqNrm
    (hf : ∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) :
    AEMeasurable (pqNrm f) (volume.restrict (dom (rhoBall n))) := by
  have h : AEMeasurable (fun z I J ↦ f I J z) (volume.restrict (dom (rhoBall n))) :=
    AEMeasurable.of_eval fun I ↦ AEMeasurable.of_eval fun J ↦ (hf I J).aemeasurable
  exact continuous_sqrt_pqNrmSq.measurable.comp_aemeasurable
    (f := fun z ↦ (z, fun I J ↦ f I J z)) (aemeasurable_id.prodMk h)

theorem integrableOn_rpow_mul_pqNrm {a : ℝ} (ha : -1 < a) (hf : PQSmooth f) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ a * pqNrm f z) (dom (rhoBall n)) := by
  have ha' : 0 < a + 1 := by linarith
  have h := (integrableOn_ballW_mul (n := n) ha'
    (F := fun z ↦ (pqNrm f z : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_pqNrm hf))).re.const_mul
      (ballC n (a + 1))⁻¹
  refine h.congr (ae_of_all _ fun z ↦ ?_)
  have hc := (ballC_pos n ha').ne'
  simp only [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, neg_rhoBall]
  rw [show ballW n (a + 1) z = ballC n (a + 1) * (1 - nsq z) ^ a by
    rw [ballW, ballC, add_sub_cancel_right], mul_assoc, inv_mul_cancel_left₀ hc]

/-- Minkowski's inequality for the norm at `z`. -/
theorem ofReal_sqrt_pqNrmSq_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hz : nsq z < 1) {W : X → Finset (Fin n) → Finset (Fin n) → ℂ}
    (hW : ∀ I J, AEStronglyMeasurable (fun x ↦ W x I J) μ) :
    ENNReal.ofReal √(pqNrmSq z fun I J ↦ ∫ x, W x I J ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal √(pqNrmSq z (W x)) ∂μ := by
  simp only [← norm_pqVec hz.le, ofReal_norm]
  rcases eq_or_ne (∫⁻ x, ‖pqVec z (W x)‖ₑ ∂μ) ∞ with htop | htop
  · rw [htop]; exact le_top
  have hs : 0 < 1 - nsq z := sub_pos.2 hz
  have hle (x : X) (I J : Finset (Fin n)) :
      ‖W x I J‖ₑ ≤ ENNReal.ofReal (1 - nsq z)⁻¹ * ‖pqVec z (W x)‖ₑ := by
    have h : ‖((1 - nsq z : ℝ) : ℂ) * W x I J‖ ≤ ‖pqVec z (W x)‖ :=
      PiLp.norm_apply_le (pqVec z (W x)) (0, I, J)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, ← le_inv_mul_iff₀ hs] at h
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    exact ENNReal.ofReal_le_ofReal h
  have hint (I J : Finset (Fin n)) : Integrable (fun x ↦ W x I J) μ := by
    refine ⟨hW I J, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono fun x ↦ hle x I J).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop.lt_top
  have hintI (I : Finset (Fin n)) : Integrable (fun x ↦ W x I) μ := Integrable.of_eval (hint I)
  have hintW : Integrable W μ := Integrable.of_eval hintI
  have e : (fun I J ↦ ∫ x, W x I J ∂μ) = ∫ x, W x ∂μ := by
    ext I J
    rw [eval_integral hintI, eval_integral (hint I)]
  rw [e, ← (pqVec z).integral_comp_comm hintW]
  exact eNorm_integral_le_lintegral_eNorm _

end CH.Kernel
