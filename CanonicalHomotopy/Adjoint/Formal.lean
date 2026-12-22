/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Divergence

/-!
# The formal adjoint of `∂̄`

Test functions, the weak operator `∂̄`, Propositions 3.1 and 3.2 (module M02, part 2; see
`blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}
  {φ : (Fin n → ℂ) → ℂ}

/-! ### Test functions -/

theorem IsTest.eq_zero {φ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) {z : Fin n → ℂ} (hz : z ∉ D) :
    φ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ.2.2 h)

theorem IsTest.zero : IsTest D 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem IsTest.add {φ ψ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) (hψ : IsTest D ψ) :
    IsTest D (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

theorem IsTest.sum {ι : Type*} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ i ∈ s, IsTest D (φ i)) : IsTest D (fun z ↦ ∑ i ∈ s, φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact IsTest.zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hφ i (mem_insert_self i s)).add (ih fun k hk ↦ hφ k (mem_insert_of_mem hk))

/-- The product of a test function and a function that is smooth on `D`. -/
theorem IsTest.mul_contDiffOn (hD : IsOpen D) {φ a : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ)
    (ha : ContDiffOn ℝ ∞ a D) : IsTest D (fun z ↦ a z * φ z) := by
  have hs : tsupport (fun z ↦ a z * φ z) ⊆ tsupport φ := tsupport_mul_subset_right
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_, hφ.2.1.mul_left, hs.trans hφ.2.2⟩
  by_cases hz : z ∈ tsupport φ
  · exact (ha.contDiffAt (hD.mem_nhds (hφ.2.2 hz))).mul hφ.1.contDiffAt
  · have : (fun z ↦ a z * φ z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      simp [hw]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem IsTest.conj {φ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) : IsTest D fun z ↦ conj (φ z) := by
  have hs : tsupport (fun z ↦ (starRingEnd ℂ) (φ z)) ⊆ tsupport φ :=
    closure_mono fun z hz h ↦ hz (by simp [h])
  exact ⟨Complex.conjCLE.contDiff.comp hφ.1, hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hφ.2.2⟩

theorem tsupport_dz_subset (φ : (Fin n → ℂ) → ℂ) (j : Fin n) :
    tsupport (CH.dz j φ) ⊆ tsupport φ := by
  refine (closure_mono fun z hz ↦ ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro h
  exact hz (by simp [CH.dz, h])

theorem tsupport_dzbar_subset (φ : (Fin n → ℂ) → ℂ) (j : Fin n) :
    tsupport (CH.dzbar j φ) ⊆ tsupport φ := by
  refine (closure_mono fun z hz ↦ ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro h
  exact hz (by simp [CH.dzbar, h])

theorem IsTest.dz {φ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) (j : Fin n) : IsTest D (dz j φ) :=
  ⟨contDiff_dz hφ.1 le_rfl, hφ.2.1.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_dz_subset φ j), (tsupport_dz_subset φ j).trans hφ.2.2⟩

theorem IsTest.dzbar {φ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) (j : Fin n) :
    IsTest D (dzbar j φ) :=
  ⟨contDiff_dzbar hφ.1 le_rfl, hφ.2.1.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_dzbar_subset φ j), (tsupport_dzbar_subset φ j).trans hφ.2.2⟩

theorem IsTest.const_mul {φ : (Fin n → ℂ) → ℂ} (hD : IsOpen D) (hφ : IsTest D φ) (c : ℂ) :
    IsTest D fun z ↦ c * φ z :=
  hφ.mul_contDiffOn hD contDiffOn_const

theorem isTest_dbar (hD : IsOpen D) (hg : ∀ J, IsTest D (g J)) (J : Finset (Fin n)) :
    IsTest D (dbar g J) :=
  IsTest.sum J fun j _ ↦ ((hg _).dzbar j).const_mul hD _

/-- The coefficients of `∂̄*_α` are smooth up to the boundary. -/
theorem contDiffAt_gradVec (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    (j : Fin n) : ContDiffAt ℝ ∞ (fun w ↦ gradVec ρ w j) z :=
  ContDiffAt.sum fun k _ ↦ (contDiffAt_inv_apply (fun j k ↦ contDiffAt_betaMatrix (m := ∞)
    (hρ.contDiff.contDiffAt (x := z)) le_rfl j k) (hρ.posDef z hz).det_pos.ne' j k).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp z
        (contDiffAt_dbarRho (m := ∞) hρ.contDiff.contDiffAt le_rfl k))

theorem contDiffAt_bigB_inv (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ)) :
    ContDiffAt ℝ ∞ (fun w ↦ ((bigB ρ w : ℝ) : ℂ)⁻¹) z :=
  (contDiffAt_ofReal (contDiffAt_bigB hρ hz)).inv
    (by exact_mod_cast ((lemma21_bigB hρ).2 z hz).ne')

/-- The coefficient of `∂_k (g_{J∪j})` in `∂̄*_α g`. -/
noncomputable def starCoef (ρ : (Fin n → ℂ) → ℝ) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  (betaMatrix ρ z)⁻¹ j k - gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z

theorem contDiffAt_starCoef (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ closure (dom ρ))
    (j k : Fin n) : ContDiffAt ℝ ∞ (starCoef ρ j k) z :=
  (contDiffAt_inv_apply (fun j k ↦ contDiffAt_betaMatrix (m := ∞)
    (hρ.contDiff.contDiffAt (x := z)) le_rfl j k) (hρ.posDef z hz).det_pos.ne' j k).sub
      (((contDiffAt_gradVec hρ hz j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z
        (contDiffAt_gradVec hρ hz k))).mul (contDiffAt_bigB_inv hρ hz))

/-- `∂̄*_α` as a sum of products (smooth coefficient) × (derivative of `g`). -/
theorem dbarStar_eq (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form n) (J : Finset (Fin n)) :
    dbarStar ρ α g J = fun z ↦ ∑ j ∈ Jᶜ, (∑ k, -(sgn j J * starCoef ρ j k z) *
      dz k (g (insert j J)) z + sgn j J * ((α + n - (#J + 1)) * ((bigB ρ z : ℝ) : ℂ)⁻¹ *
        gradVec ρ z j) * g (insert j J) z) := by
  ext z
  refine sum_congr rfl fun j _ ↦ ?_
  have : ∑ k, -(sgn j J * starCoef ρ j k z) * dz k (g (insert j J)) z =
      -(sgn j J * ∑ k, starCoef ρ j k z * dz k (g (insert j J)) z) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  rw [this]
  simp only [starCoef]
  ring

theorem isTest_dbarStar (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J))
    (J : Finset (Fin n)) : IsTest (dom ρ) (dbarStar ρ α g J) := by
  have hD := isOpen_dom hρ
  rw [dbarStar_eq]
  refine IsTest.sum _ fun j _ ↦ (IsTest.sum _ fun k _ ↦ ?_).add ?_
  · refine ((hg _).dz k).mul_contDiffOn hD fun z hz ↦ ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_const.mul (contDiffAt_starCoef hρ (subset_closure hz) j k)).neg
  · refine (hg _).mul_contDiffOn hD fun z hz ↦ ContDiffAt.contDiffWithinAt ?_
    exact contDiffAt_const.mul ((contDiffAt_const.mul
      (contDiffAt_bigB_inv hρ (subset_closure hz))).mul
        (contDiffAt_gradVec hρ (subset_closure hz) j))

theorem IsTest.integrable {φ : (Fin n → ℂ) → ℂ} (hφ : IsTest D φ) : Integrable φ :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

theorem contDiffOn_weightedGram (hρ : IsDefining ρ) (α : ℝ) (I J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (fun z ↦ weightedGram ρ α z I J) (dom ρ) :=
  (contDiffOn_weight hρ α).mul (contDiffOn_gramMatrix_omegaMatrix_inv hρ I J)

theorem density_eq_sum (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) (z : Fin n → ℂ) :
    density ρ α f g z = ∑ I, ∑ J, weightedGram ρ α z I J * (f I z * conj (g J z)) := by
  rw [density_eq_weight_mul, formInner_eq_sum, mul_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ ↦ ?_
  simp only [weightedGram, Matrix.smul_apply, smul_eq_mul]; ring

/-- Test forms are in `L²_α`, for every real `α`. -/
theorem MemL2.of_isTest (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J)) : MemL2 ρ α g := by
  refine ⟨fun J ↦ (hg J).1.continuous.aestronglyMeasurable, Integrable.integrableOn ?_⟩
  have h : density ρ α g g = fun z ↦ ∑ I, ∑ J, weightedGram ρ α z I J *
      (g I z * conj (g J z)) := funext (density_eq_sum ρ α g g)
  rw [h]
  refine IsTest.integrable (D := dom ρ) (IsTest.sum _ fun I _ ↦ IsTest.sum _ fun J _ ↦
    IsTest.mul_contDiffOn (isOpen_dom hρ) ?_ (contDiffOn_weightedGram hρ α I J))
  exact (hg J).conj.mul_contDiffOn (isOpen_dom hρ) (hg I).1.contDiffOn

/-- Forms in `L²_α` are locally integrable in `D`. -/
theorem MemL2.locallyIntegrableOn (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (J : Finset (Fin n)) :
    LocallyIntegrableOn (f J) (dom ρ) := by
  have hD := isOpen_dom hρ
  have h1 (K : Finset (Fin n)) :
      LocallyIntegrableOn (fun z ↦ matMul (trivMatrix ρ α) f z K) (dom ρ) := by
    refine locallyIntegrableOn_of_locallyIntegrable_restrict (MemLp.locallyIntegrable
      (p := 2) ?_ (by norm_num))
    exact (EuclideanSpace.proj (𝕜 := ℂ) K).comp_memLp' (hf.memLp hρ)
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro k hk hkc
  have h2 (K : Finset (Fin n)) : IntegrableOn (fun z ↦ matMul (trivMatrix ρ α) f z K *
      (trivMatrix ρ α z)⁻¹ K J) k :=
    (((locallyIntegrableOn_iff hD.isLocallyClosed).1 (h1 K)) k hk hkc).mul_continuousOn
      ((continuousOn_pi.1 (continuousOn_pi.1 (continuousOn_trivMatrix_inv hρ α) K) J).mono hk) hkc
  refine (integrable_finsetSum (μ := volume.restrict k) Finset.univ fun K _ ↦ h2 K).congr ?_
  filter_upwards [ae_restrict_mem hkc.measurableSet] with z hz
  have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_trivMatrix hρ α (hk hz)))
  have h3 : ((f · z) ᵥ* trivMatrix ρ α z) ᵥ* (trivMatrix ρ α z)⁻¹ = (f · z) := by
    rw [vecMul_vecMul, hu, vecMul_one]
  exact congrFun h3 J

/-! ### Integration against test functions -/

theorem setIntegral_mul_isTest (hφ : IsTest D φ) (u : (Fin n → ℂ) → ℂ) :
    ∫ z in D, u z * φ z = ∫ z, u z * φ z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hφ.eq_zero hz, mul_zero]

theorem integrableOn_mul_isTest (hD : IsOpen D) {w : (Fin n → ℂ) → ℂ}
    (hw : LocallyIntegrableOn w D) (hφ : IsTest D φ) :
    IntegrableOn (fun z ↦ w z * φ z) D := by
  have h1 : IntegrableOn (fun z ↦ w z * φ z) (tsupport φ) :=
    ((locallyIntegrableOn_iff hD.isLocallyClosed).1 hw _ hφ.2.2 hφ.2.1).mul_continuousOn
      hφ.1.continuous.continuousOn hφ.2.1
  refine (h1.integrable_of_forall_notMem_eq_zero fun z hz ↦ ?_).integrableOn
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem integral_fderiv_apply_eq_zero {ψ : (Fin n → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (v : Fin n → ℂ) : ∫ z, fderiv ℝ ψ z v = 0 := by
  have hi : Integrable (fun z ↦ fderiv ℝ ψ z v) :=
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : Fin n → ℂ ↦ (1 : ℂ)) (g := ψ) (by simp) (by simpa using hi)
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ (hψ.differentiable one_ne_zero) _)
  simpa using h

theorem integral_dzbar_eq_zero {ψ : (Fin n → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (j : Fin n) : ∫ z, dzbar j ψ z = 0 := by
  have hi (v : Fin n → ℂ) : Integrable (fun z ↦ fderiv ℝ ψ z v) :=
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  simp only [dzbar]
  rw [integral_div, integral_add (hi _) ((hi _).const_mul _), integral_const_mul,
    integral_fderiv_apply_eq_zero hψ hc, integral_fderiv_apply_eq_zero hψ hc]
  simp

/-- Integration by parts for a `C¹` function on `D` and a test function. -/
theorem integral_dzbar_mul_isTest (hD : IsOpen D) {w : (Fin n → ℂ) → ℂ}
    (hw : ContDiffOn ℝ 1 w D) (hφ : IsTest D φ) (j : Fin n) :
    ∫ z in D, dzbar j w z * φ z = -∫ z in D, w z * dzbar j φ z := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hs : tsupport (fun z ↦ w z * φ z) ⊆ tsupport φ := tsupport_mul_subset_right
  have hψ : ContDiff ℝ 1 fun z ↦ w z * φ z := by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ tsupport φ
    · exact (hw.contDiffAt (hD.mem_nhds (hφ.2.2 hz))).mul hφ1.contDiffAt
    · have : (fun z ↦ w z * φ z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have h0 := integral_dzbar_eq_zero hψ (hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs) j
  have h1 : ∫ z in D, dzbar j (fun z ↦ w z * φ z) z = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h0]
    intro z hz
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hz (hφ.2.2 (hs (tsupport_dzbar_subset _ j h)))
  have hw0 : ContinuousOn w D := hw.continuousOn
  have hw1 : ContinuousOn (dzbar j w) D :=
    (contDiffOn_dzbar (m := 0) hD hw (by simp)).continuousOn
  have hm := hD.measurableSet
  have e : EqOn (dzbar j fun z ↦ w z * φ z) (fun z ↦ dzbar j w z * φ z + w z * dzbar j φ z) D :=
    fun z hz ↦ dzbar_mul ((hw.contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero)
      (hφ1.differentiable one_ne_zero z)
  rw [setIntegral_congr_fun hm e, integral_add
    (integrableOn_mul_isTest hD (hw1.locallyIntegrableOn hm) hφ)
    (integrableOn_mul_isTest hD (hw0.locallyIntegrableOn hm) (hφ.dzbar j))] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-! ### The weak operator `∂̄` -/

/-- For `C¹` coefficients the weak and the classical `∂̄` coincide. -/
theorem IsWeakDbar.of_contDiffOn (hD : IsOpen D) (hf : ∀ J, ContDiffOn ℝ 1 (f J) D) :
    IsWeakDbar D f (dbar f) := by
  intro φ hφ J
  have hi (j : Fin n) : IntegrableOn (fun z ↦ dzbar j (f (J.erase j)) z * φ z) D :=
    integrableOn_mul_isTest hD (((contDiffOn_dzbar (m := 0) hD (hf _)
      (by simp)).continuousOn).locallyIntegrableOn hD.measurableSet) hφ
  simp only [dbar, sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ (hi j).const_mul _, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_dzbar_mul_isTest hD (hf _) hφ, mul_neg]

theorem IsWeakDbar.zero : IsWeakDbar D (0 : Form n) 0 := by
  intro φ _ J
  simp

theorem IsWeakDbar.congr_ae {u' f' : Form n} (h : IsWeakDbar D u f)
    (hu : ∀ J, u J =ᵐ[volume.restrict D] u' J) (hf : ∀ J, f J =ᵐ[volume.restrict D] f' J) :
    IsWeakDbar D u' f' := by
  intro φ hφ J
  have h1 : ∫ z in D, f' J z * φ z = ∫ z in D, f J z * φ z :=
    integral_congr_ae ((hf J).symm.mul (Filter.EventuallyEq.refl _ φ))
  have h2 (j : Fin n) : ∫ z in D, u' (J.erase j) z * dzbar j φ z =
      ∫ z in D, u (J.erase j) z * dzbar j φ z :=
    integral_congr_ae ((hu _).symm.mul (Filter.EventuallyEq.refl _ (dzbar j φ)))
  simp only [h1, h2]
  exact h φ hφ J

theorem IsWeakDbar.const_smul (h : IsWeakDbar D u f) (c : ℂ) : IsWeakDbar D (c • u) (c • f) := by
  intro φ hφ J
  have h1 (w ψ : (Fin n → ℂ) → ℂ) : ∫ z in D, (c • w) z * ψ z = c * ∫ z in D, w z * ψ z := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [mul_assoc])
  have h2 (w : Form n) (K : Finset (Fin n)) : (c • w) K = c • w K := rfl
  simp only [h2, h1, h φ hφ J, mul_neg, mul_sum]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)

theorem IsWeakDbar.add (hD : IsOpen D) (h : IsWeakDbar D u f) (h' : IsWeakDbar D v g)
    (hu : ∀ J, LocallyIntegrableOn (u J) D) (hf : ∀ J, LocallyIntegrableOn (f J) D)
    (hv : ∀ J, LocallyIntegrableOn (v J) D) (hg : ∀ J, LocallyIntegrableOn (g J) D) :
    IsWeakDbar D (u + v) (f + g) := by
  intro φ hφ J
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrableOn_mul_isTest hD (hf J) hφ) (integrableOn_mul_isTest hD (hg J) hφ),
    h φ hφ J, h' φ hφ J, ← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (integrableOn_mul_isTest hD (hu _) (hφ.dzbar j))
    (integrableOn_mul_isTest hD (hv _) (hφ.dzbar j)), mul_add]

theorem IsWeakDbar.sub (hD : IsOpen D) (h : IsWeakDbar D u f) (h' : IsWeakDbar D v g)
    (hu : ∀ J, LocallyIntegrableOn (u J) D) (hf : ∀ J, LocallyIntegrableOn (f J) D)
    (hv : ∀ J, LocallyIntegrableOn (v J) D) (hg : ∀ J, LocallyIntegrableOn (g J) D) :
    IsWeakDbar D (u - v) (f - g) := by
  have h1 := h.add hD (h'.const_smul (-1)) hu hf (fun J ↦ (hv J).smul (-1 : ℂ))
    (fun J ↦ (hg J).smul (-1 : ℂ))
  simpa [sub_eq_add_neg] using h1

/-- `∂̄² = 0`. -/
theorem IsWeakDbar.isWeakDbar_zero (h : IsWeakDbar D u f) :
    IsWeakDbar D f 0 := by
  intro φ hφ J
  have hL : ∫ z in D, (0 : Form n) J z * φ z = 0 := by simp
  rw [hL]
  have h1 (j : Fin n) : ∫ z in D, f (J.erase j) z * dzbar j φ z =
      -∑ k ∈ J.erase j, sgn k (J.erase j) *
        ∫ z in D, u ((J.erase j).erase k) z * dzbar k (dzbar j φ) z := h _ (hφ.dzbar j) _
  simp only [h1, mul_neg, sum_neg_distrib, neg_neg, mul_sum]
  symm
  have h2 : ∑ j ∈ J, ∑ k ∈ J.erase j, sgn j J * (sgn k (J.erase j) *
      ∫ z in D, u ((J.erase j).erase k) z * dzbar k (dzbar j φ) z) =
      ∑ k ∈ J, ∑ j ∈ J.erase k, sgn j J * (sgn k (J.erase j) *
        ∫ z in D, u ((J.erase j).erase k) z * dzbar k (dzbar j φ) z) :=
    Finset.sum_comm' fun j k ↦ by simp only [mem_erase]; tauto
  rw [← self_eq_neg]
  conv_lhs => rw [h2]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := ne_of_mem_erase hk
  have h3 : dzbar j (dzbar k φ) = dzbar k (dzbar j φ) :=
    funext fun z ↦ dzbar_dzbar_comm (hφ.1.contDiffAt.of_le (by simp))
  rw [h3, erase_right_comm, sgn_eq_erase (j := k) hj, sgn_eq_erase (j := j) (mem_of_mem_erase hk)]
  rcases lt_or_gt_of_ne hkj with hlt | hlt <;> simp [hlt, hlt.le, not_lt_of_ge] <;> ring

/-- `∂̄u` is unique. -/
theorem IsWeakDbar.ae_eq (hD : IsOpen D) (h : IsWeakDbar D u f) (h' : IsWeakDbar D u g)
    (hf : ∀ J, LocallyIntegrableOn (f J) D) (hg : ∀ J, LocallyIntegrableOn (g J) D)
    (J : Finset (Fin n)) : f J =ᵐ[volume.restrict D] g J := by
  have h1 := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hf J).sub (hg J)) (μ := volume) ?_
  · refine (ae_restrict_iff' hD.measurableSet).2 ?_
    filter_upwards [h1] with z hz hzD
    exact sub_eq_zero.1 (hz hzD)
  · intro ψ hψ hc hs
    have hs' : tsupport (fun z ↦ (ψ z : ℂ)) ⊆ tsupport ψ :=
      closure_mono fun z hz h ↦ hz (by simp [h])
    have ht : IsTest D fun z ↦ (ψ z : ℂ) := ⟨Complex.ofRealCLM.contDiff.comp hψ,
      hc.of_isClosed_subset (isClosed_tsupport _) hs', hs'.trans hs⟩
    have e : ∫ z in D, (f J z - g J z) * (ψ z : ℂ) = 0 := by
      simp only [sub_mul]
      rw [integral_sub (integrableOn_mul_isTest hD (hf J) ht)
        (integrableOn_mul_isTest hD (hg J) ht), h _ ht J, h' _ ht J, sub_self]
    rw [setIntegral_mul_isTest ht (fun z ↦ f J z - g J z)] at e
    rw [← e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [mul_comm]

/-- `∂̄` raises the degree by one. -/
theorem IsWeakDbar.degPart (h : IsWeakDbar D u f) (q : ℕ) :
    IsWeakDbar D (degPart q u) (degPart (q + 1) f) := by
  intro φ hφ J
  by_cases hJ : #J = q + 1
  · have h1 : CH.degPart (q + 1) f J = f J := by simp [CH.degPart, hJ]
    rw [h1, h φ hφ J]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have h2 : #(J.erase j) = q := by rw [card_erase_of_mem hj]; omega
    simp [CH.degPart, h2]
  · have h1 : CH.degPart (q + 1) f J = 0 := by simp [CH.degPart, hJ]
    rw [h1, sum_eq_zero]
    · simp
    intro j hj
    have h2 : #(J.erase j) ≠ q := by
      have := card_erase_add_one hj; omega
    simp [CH.degPart, h2]

/-- The component of degree `0` of `∂̄u` vanishes. -/
theorem IsWeakDbar.empty_ae_eq_zero (hD : IsOpen D) (h : IsWeakDbar D u f)
    (hf : LocallyIntegrableOn (f ∅) D) : f ∅ =ᵐ[volume.restrict D] 0 := by
  let f₀ : Form n := fun J ↦ if J = ∅ then f ∅ else 0
  have h0 (J) : LocallyIntegrableOn (f₀ J) D := by
    by_cases hJ : J = ∅
    · simpa [f₀, hJ] using hf
    · simp only [f₀, ite_eq_right hJ]
      exact locallyIntegrable_zero.locallyIntegrableOn D
  have h1 : IsWeakDbar D (0 : Form n) f₀ := by
    intro φ hφ J
    by_cases hJ : J = ∅
    · subst hJ; simpa [f₀] using h φ hφ ∅
    · simp [f₀, hJ]
  have h2 := h1.ae_eq hD IsWeakDbar.zero h0
    (fun _ ↦ locallyIntegrable_zero.locallyIntegrableOn D) ∅
  simpa [f₀] using h2

/-! ### Proposition 3.1 -/

/-- The test function `φ_J` with `density ρ α f g = ∑_J f_J φ_J`. -/
noncomputable def pairCoef (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form n) (J : Finset (Fin n))
    (z : Fin n → ℂ) : ℂ :=
  ∑ K, weightedGram ρ α z J K * conj (g K z)

theorem density_eq_sum_pairCoef (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) (z : Fin n → ℂ) :
    density ρ α f g z = ∑ J, f J z * pairCoef ρ α g J z := by
  rw [density_eq_sum]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [pairCoef, mul_sum]
  exact sum_congr rfl fun J _ ↦ by ring

theorem isTest_pairCoef (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J))
    (J : Finset (Fin n)) : IsTest (dom ρ) (pairCoef ρ α g J) :=
  IsTest.sum _ fun K _ ↦ (hg K).conj.mul_contDiffOn (isOpen_dom hρ)
    (contDiffOn_weightedGram hρ α J K)

theorem pairCoef_eq (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form n) (J : Finset (Fin n))
    (z : Fin n → ℂ) : pairCoef ρ α g J z =
      weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ (Pi.single J 1) (g · z) := by
  have h := density_eq_sum_pairCoef ρ α (fun K _ ↦ (Pi.single J 1 : Finset (Fin n) → ℂ) K) g z
  rw [density_eq_weight_mul] at h
  rw [h]
  simp [Pi.single_apply]

/-- The pointwise form of Proposition 3.1 for the test functions `φ_J`. -/
theorem sum_dzbar_pairCoef (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J))
    (I : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    ∑ j ∈ Iᶜ, sgn j (insert j I) * dzbar j (pairCoef ρ α g (insert j I)) z =
      -pairCoef ρ α (dbarStar ρ α g) I z := by
  have h := sum_dzbar_weight_mul_formInner hρ α hz I (g := g)
    fun J ↦ (hg J).1.contDiffAt.differentiableAt (by simp)
  rw [pairCoef_eq ρ α (dbarStar ρ α g), ← h, ← sum_compl_add_sum I, eq_comm]
  have hw (j : Fin n) : wedge (Pi.single j 1) (Pi.single I 1 : Finset (Fin n) → ℂ) =
      if j ∈ I then 0 else sgn j (insert j I) • Pi.single (insert j I) 1 := by
    ext J
    rw [wedge_single]
    by_cases hjI : j ∈ I
    · have : j ∈ J → J.erase j ≠ I := fun _ h ↦ by
        have := h ▸ hjI
        simp at this
      by_cases hjJ : j ∈ J <;> simp [hjI, hjJ, this]
    · rw [ite_eq_right hjI, Pi.smul_apply, smul_eq_mul]
      by_cases hJ : J = insert j I
      · subst hJ; simp [hjI]
      · rw [Pi.single_eq_of_ne hJ, mul_zero]
        by_cases hjJ : j ∈ J
        · have : J.erase j ≠ I := fun h ↦ hJ (by rw [← h, insert_erase hjJ])
          simp [this]
        · simp [hjJ]
  rw [add_eq_left.2]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ∉ I := by simpa using hj
    rw [← dzbar_const_mul _ ((isTest_pairCoef hρ hg _).1.contDiffAt.differentiableAt (by simp))]
    congr 1
    ext w
    rw [hw, ite_eq_right hj', formInner_smul_left, pairCoef_eq]; ring
  · refine sum_eq_zero fun j hj ↦ ?_
    simp [hw, hj]

theorem setIntegral_density_right (hρ : IsDefining ρ)
    (hv : ∀ J, LocallyIntegrableOn (v J) (dom ρ)) (hg : ∀ J, IsTest (dom ρ) (g J)) :
    ∫ z in dom ρ, density ρ α v g z = ∑ J, ∫ z in dom ρ, v J z * pairCoef ρ α g J z := by
  simp only [density_eq_sum_pairCoef]
  exact integral_finsetSum _ fun J _ ↦
    integrableOn_mul_isTest (isOpen_dom hρ) (hv J) (isTest_pairCoef hρ hg J)

theorem setIntegral_density_dbarStar (hρ : IsDefining ρ)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hg : ∀ J, IsTest (dom ρ) (g J)) :
    ∫ z in dom ρ, density ρ α u (dbarStar ρ α g) z = ∑ J, -∑ j ∈ J, sgn j J *
      ∫ z in dom ρ, u (J.erase j) z * dzbar j (pairCoef ρ α g J) z := by
  have hD := isOpen_dom hρ
  have hi (I : Finset (Fin n)) (j : Fin n) : IntegrableOn (fun z ↦ u I z *
      dzbar j (pairCoef ρ α g (insert j I)) z) (dom ρ) :=
    integrableOn_mul_isTest hD (hu I) ((isTest_pairCoef hρ hg _).dzbar j)
  rw [setIntegral_density_right hρ hu (isTest_dbarStar hρ hg), sum_neg_distrib,
    ← sum_sum_compl_insert (fun j I J ↦ sgn j J *
      ∫ z in dom ρ, u I z * dzbar j (pairCoef ρ α g J) z), ← sum_neg_distrib]
  refine sum_congr rfl fun I _ ↦ ?_
  have h1 : EqOn (fun z ↦ u I z * pairCoef ρ α (dbarStar ρ α g) I z)
      (fun z ↦ -∑ j ∈ Iᶜ, sgn j (insert j I) *
        (u I z * dzbar j (pairCoef ρ α g (insert j I)) z)) (dom ρ) := by
    intro z hz
    have := sum_dzbar_pairCoef (α := α) hρ hg I hz
    simp only
    rw [← neg_neg (pairCoef ρ α (dbarStar ρ α g) I z), ← this, mul_neg, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ ↦ by ring
  rw [setIntegral_congr_fun hD.measurableSet h1, integral_neg,
    integral_finsetSum _ fun j _ ↦ (hi I j).const_mul _]
  simp only [integral_const_mul]

/-- Proposition 3.1 for the weak `∂̄`; everything on the formal adjoint follows from it. -/
theorem ip_eq_ip_dbarStar_of_isTest (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hv : ∀ J, LocallyIntegrableOn (v J) (dom ρ))
    (hg : ∀ J, IsTest (dom ρ) (g J)) : ip ρ α v g = ip ρ α u (dbarStar ρ α g) := by
  rw [ip_eq, ip_eq, setIntegral_density_right hρ hv hg, setIntegral_density_dbarStar hρ hu hg]
  congr 1
  exact sum_congr rfl fun J _ ↦ h _ (isTest_pairCoef hρ hg J) J

/-- The test form whose functions `φ_K` are `φ` for `K = J` and `0` otherwise. -/
theorem exists_pairCoef_eq (hρ : IsDefining ρ) (α : ℝ) (hφ : IsTest (dom ρ) φ)
    (J : Finset (Fin n)) : ∃ g : Form n, (∀ K, IsTest (dom ρ) (g K)) ∧
      ∀ K, pairCoef ρ α g K = if K = J then φ else 0 := by
  have hD := isOpen_dom hρ
  have hs (L : Finset (Fin n)) :
      ContDiffOn ℝ ∞ (fun z ↦ (weightedGram ρ α z)⁻¹ L J) (dom ρ) := fun z hz ↦
    (contDiffAt_inv_apply (fun I K ↦ (contDiffOn_weightedGram hρ α I K).contDiffAt
      (hD.mem_nhds hz)) (posDef_weightedGram hρ α hz).det_pos.ne' L J).contDiffWithinAt
  refine ⟨fun L z ↦ conj ((weightedGram ρ α z)⁻¹ L J * φ z),
    fun L ↦ (hφ.mul_contDiffOn hD (hs L)).conj, fun K ↦ ?_⟩
  ext z
  simp only [pairCoef, Complex.conj_conj]
  by_cases hz : z ∈ dom ρ
  · have h1 := congrFun (congrFun (mul_nonsing_inv (weightedGram ρ α z)
      (isUnit_iff_ne_zero.2 (posDef_weightedGram hρ α hz).det_pos.ne')) K) J
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [← mul_assoc]
    rw [← sum_mul, h1]
    split_ifs <;> simp
  · rw [hφ.eq_zero hz]
    split_ifs <;> simp [hφ.eq_zero hz]

/-- `∂̄u = v` can be tested with the inner product of `L²_α`. The right-hand side is closed under
weak limits in `L²_α`; hence `∂̄` is a closed operator and `𝒦_α` a closed subspace. -/
theorem isWeakDbar_iff_ip (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    (hv : MemL2 ρ α v) : IsWeakDbar (dom ρ) u v ↔
      ∀ g : Form n, (∀ J, IsTest (dom ρ) (g J)) → ip ρ α v g = ip ρ α u (dbarStar ρ α g) := by
  have hu' := hu.locallyIntegrableOn hρ
  have hv' := hv.locallyIntegrableOn hρ
  refine ⟨fun h g hg ↦ ip_eq_ip_dbarStar_of_isTest hρ h hu' hv' hg, fun h φ hφ J ↦ ?_⟩
  obtain ⟨g, hg, hgφ⟩ := exists_pairCoef_eq hρ α hφ J
  have hc : (ipConst n α : ℂ) ≠ 0 := by exact_mod_cast (ipConst_pos n hα).ne'
  have h1 := h g hg
  rw [ip_eq, ip_eq, setIntegral_density_right hρ hv' hg, setIntegral_density_dbarStar hρ hu' hg]
    at h1
  have h2 := mul_left_cancel₀ hc h1
  have hz (j : Fin n) (z : Fin n → ℂ) : dzbar j (0 : (Fin n → ℂ) → ℂ) z = 0 :=
    dzbar_const (0 : ℂ)
  rw [sum_eq_single J (by intro K _ hK; simp [hgφ, hK]) (by simp),
    sum_eq_single J (by intro K _ hK; simp [hgφ, hK, hz]) (by simp)] at h2
  simpa [hgφ] using h2

/-- **Proposition 3.1** on `(0,q)`-forms: `dbarStar` is the formal adjoint of `∂̄`. The formula of
the paper is false on `(p,q)`-forms with `p, q ≥ 1` (NOTEBOOK N-20). -/
theorem prop31 (hρ : IsDefining ρ) (hf : ∀ J, ContDiffOn ℝ 1 (f J) (dom ρ))
    (hg : ∀ J, IsTest (dom ρ) (g J)) : ip ρ α (dbar f) g = ip ρ α f (dbarStar ρ α g) := by
  have hD := isOpen_dom hρ
  refine ip_eq_ip_dbarStar_of_isTest hρ (IsWeakDbar.of_contDiffOn hD hf)
    (fun J ↦ (hf J).continuousOn.locallyIntegrableOn hD.measurableSet) (fun J ↦ ?_) hg
  refine ContinuousOn.locallyIntegrableOn ?_ hD.measurableSet
  exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
    (contDiffOn_dzbar (m := 0) hD (hf _) (by simp)).continuousOn

/-! ### The ball -/

theorem ofReal_rhoBall (z : Fin n → ℂ) :
    ((rhoBall n z : ℝ) : ℂ) = ∑ j, z j * conj (z j) - 1 := by
  simp [rhoBall, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem dbarRho_rhoBall (z : Fin n → ℂ) : dbarRho (rhoBall n) z = z := by
  ext k
  have hc (j : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w j) z :=
    differentiableAt_apply j z
  have hc' (j : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w j)) z :=
    Complex.conjCLE.differentiableAt.comp z (hc j)
  simp only [dbarRho, ofReal_rhoBall]
  rw [dzbar_sub (DifferentiableAt.fun_sum fun j _ ↦ (hc j).fun_mul (hc' j))
    (differentiableAt_const _), dzbar_const, dzbar_sum _ fun j _ ↦ (hc j).fun_mul (hc' j)]
  simp only [dzbar_mul (hc _) (hc' _), dzbar_coord, dzbar_conj_coord]
  simp

theorem betaMatrix_rhoBall (z : Fin n → ℂ) : betaMatrix (rhoBall n) z = 1 := by
  ext j k
  have h : (dzbar k fun w ↦ ((rhoBall n w : ℝ) : ℂ)) = fun w ↦ w k :=
    funext fun w ↦ congrFun (dbarRho_rhoBall w) k
  rw [betaMatrix, of_apply, h, dz_coord, Matrix.one_apply]

theorem contDiff_rhoBall (n : ℕ) : ContDiff ℝ ∞ (rhoBall n) :=
  (ContDiff.sum fun j _ ↦ ContDiff.norm_sq ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).contDiff).sub contDiff_const

/-- `|z|² - 1` is a strictly plurisubharmonic defining function of the unit ball. -/
theorem isDefining_rhoBall (n : ℕ) : IsDefining (rhoBall n) where
  contDiff := contDiff_rhoBall n
  nonempty := ⟨0, by simp [rhoBall]⟩
  isBounded := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := 1)).subset fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : ‖z j‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 :=
      single_le_sum (f := fun i ↦ ‖z i‖ ^ 2) (fun i _ ↦ by positivity) (Finset.mem_univ j)
    have h2 : ∑ i, ‖z i‖ ^ 2 - 1 < 0 := hz
    nlinarith [norm_nonneg (z j)]
  posDef z _ := by rw [betaMatrix_rhoBall]; exact PosDef.one
  fderiv_ne_zero z hz h := by
    have h1 := fderiv_eq_re_sum ((contDiff_rhoBall n).contDiffAt.differentiableAt (by simp)
      (x := z)) z
    have h0 : rhoBall n z = 0 := by
      have h2 := frontier_lt_subset_eq (contDiff_rhoBall n).continuous continuous_const hz
      exact h2
    have h3 := ofReal_rhoBall z
    rw [h0, Complex.ofReal_zero, eq_comm, sub_eq_zero] at h3
    rw [h, dbarRho_rhoBall, h3] at h1
    simp at h1

/-- In the ball the formula of Proposition 3.1 is `dbarStarBall`. -/
theorem dbarStar_rhoBall (α : ℝ) (f : Form n) : dbarStar (rhoBall n) α f = dbarStarBall α f := by
  have hg (z : Fin n → ℂ) (j : Fin n) : gradVec (rhoBall n) z j = conj (z j) := by
    simp [gradVec, betaMatrix_rhoBall, dbarRho_rhoBall, Matrix.one_apply]
  have hB (z : Fin n → ℂ) : bigB (rhoBall n) z = 1 := by
    have h1 : (∑ j, z j * conj (z j)) = ((rhoBall n z + 1 : ℝ) : ℂ) := by
      push_cast; simp [ofReal_rhoBall]
    simp only [bigB, betaMatrix_rhoBall, dbarRho_rhoBall, inv_one, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1, Complex.ofReal_re]
    ring
  ext J z
  simp only [dbarStar, dbarStarBall, hg, hB, betaMatrix_rhoBall, inv_one, Matrix.one_apply,
    Complex.conj_conj, Complex.ofReal_one, div_one]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, Finset.mem_univ,
    ite_true, mul_assoc, ← mul_sum]
  ring

/-- **Proposition 3.2**. -/
theorem prop32 (j : Fin n) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ∀ J, ContDiffOn ℝ 2 (f J) U) (J : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ U) :
    lieDz j (dbarStarBall α f) J z = dbarStarBall (α + 1) (lieDz j f) J z := by
  have hf2 (K) : ContDiffAt ℝ 2 (f K) z := (hf K).contDiffAt (hU.mem_nhds hz)
  have h0 (K) : DifferentiableAt ℝ (f K) z := (hf2 K).differentiableAt two_ne_zero
  have h1 (K) (k : Fin n) : DifferentiableAt ℝ (dz k (f K)) z :=
    (contDiffAt_dz (m := 1) (hf2 K) (by norm_num)).differentiableAt one_ne_zero
  have hc (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k) z :=
    differentiableAt_apply k z
  have hc' (k : Fin n) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k)) z :=
    Complex.conjCLE.differentiableAt.comp z (hc k)
  have hs (K) : DifferentiableAt ℝ (fun w ↦ ∑ l, w l * dz l (f K) w) z :=
    DifferentiableAt.fun_sum fun l _ ↦ (hc l).fun_mul (h1 K l)
  have hin (K) : DifferentiableAt ℝ (fun w ↦ ∑ l, w l * dz l (f K) w +
      ((α : ℂ) + n - (#J + 1)) * f K w) z := (hs K).fun_add ((h0 K).const_mul _)
  have hout (k : Fin n) (K) : DifferentiableAt ℝ (fun w ↦ -dz k (f K) w + conj (w k) *
      (∑ l, w l * dz l (f K) w + ((α : ℂ) + n - (#J + 1)) * f K w)) z :=
    (h1 K k).fun_neg.fun_add ((hc' k).fun_mul (hin K))
  have h2 : lieDz j (dbarStarBall α f) J z = _ :=
    dz_sum (j := j) Jᶜ fun k _ ↦ (hout k (insert k J)).const_mul (sgn k J)
  rw [h2]
  simp only [lieDz, dbarStarBall]
  refine sum_congr rfl fun k _ ↦ ?_
  set K := insert k J
  rw [dz_const_mul _ (hout k K), dz_add (h1 K k).fun_neg ((hc' k).fun_mul (hin K)),
    dz_neg, dz_mul (hc' k) (hin K), dz_conj_coord, dz_add (hs K) ((h0 K).const_mul _),
    dz_const_mul _ (h0 K), dz_sum _ fun l _ ↦ (hc l).fun_mul (h1 K l)]
  simp only [dz_mul (hc _) (h1 K _), dz_coord]
  have h3 (l : Fin n) : dz j (dz l (f K)) z = dz l (dz j (f K)) z := dz_dz_comm (hf2 K)
  simp only [h3, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
    Finset.mem_univ, ite_true]
  push_cast
  ring

end CH
