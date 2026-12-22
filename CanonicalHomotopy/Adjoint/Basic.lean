/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Fibre

/-!
# The Hilbert spaces `L²_α`

The sesquilinear form `ip ρ α` on `MemL2 ρ α`, the Cauchy–Schwarz inequality, and the Hilbert
space `L2 ρ α` of classes of forms, realised as a plain `Lp` space through the square root of the
Gram matrix (module M02, part 1; see `blueprint/M02_Adjoint.md`).

Here and in all the files of M02 the first argument of `ip` is the linear one, whereas `inner ℂ`
is linear in the second argument: `inner_toL2` reads `⟪g, f⟫ = (f, g)_α`.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g h : Form n}

theorem isOpen_dom (hρ : IsDefining ρ) : IsOpen (dom ρ) :=
  isOpen_lt hρ.contDiff.continuous continuous_const

theorem measurableSet_dom (hρ : IsDefining ρ) : MeasurableSet (dom ρ) :=
  (isOpen_dom hρ).measurableSet

/-! ### The trivialization -/

/-- The weight `(-ρ)^α 2ⁿ det Ω` of the integrand of `(f, g)_α`. -/
noncomputable def weight (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) : ℂ :=
  (((-ρ z) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ z).det)

theorem density_eq_weight_mul (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) (z : Fin n → ℂ) :
    density ρ α f g z = weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ (f · z) (g · z) := by
  rw [density, weight]; ring

theorem weight_pos (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    0 < weight ρ α z := by
  have h1 : (0 : ℂ) < (((-ρ z) ^ α : ℝ) : ℂ) := by
    exact_mod_cast Real.rpow_pos_of_pos (neg_pos.mpr hz) α
  exact mul_pos h1 (mul_pos (by positivity) (posDef_omegaMatrix hρ hz).det_pos)

/-- The Gram matrix of the integrand of `(f, g)_α`. -/
noncomputable def weightedGram (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  weight ρ α z • gramMatrix (omegaMatrix ρ z)⁻¹

theorem posDef_weightedGram (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    (weightedGram ρ α z).PosDef :=
  (posDef_gramMatrix (posDef_omegaMatrix hρ hz).inv).smul (weight_pos hρ α hz)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The square root of the Gram matrix. -/
noncomputable def trivMatrix (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  CFC.sqrt (weightedGram ρ α z)

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem trivMatrix_mul_self (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    trivMatrix ρ α z * trivMatrix ρ α z = weightedGram ρ α z :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr (posDef_weightedGram hρ α hz).posSemidef)

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem isHermitian_trivMatrix (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) :
    (trivMatrix ρ α z).IsHermitian :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian

theorem isUnit_trivMatrix (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    IsUnit (trivMatrix ρ α z) := by
  have h := (isUnit_iff_isUnit_det _).mp (posDef_weightedGram hρ α hz).isUnit
  rw [← trivMatrix_mul_self hρ α hz, det_mul] at h
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left h)

theorem continuousOn_weightedGram (hρ : IsDefining ρ) (α : ℝ) :
    ContinuousOn (weightedGram ρ α) (dom ρ) := by
  refine continuousOn_pi.2 fun I ↦ continuousOn_pi.2 fun J ↦ ?_
  exact (contDiffOn_weight hρ α).continuousOn.mul
    (contDiffOn_gramMatrix_omegaMatrix_inv hρ I J).continuousOn

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem continuousOn_trivMatrix (hρ : IsDefining ρ) (α : ℝ) :
    ContinuousOn (trivMatrix ρ α) (dom ρ) :=
  CFC.continuousOn_sqrt.comp (continuousOn_weightedGram hρ α) fun _ hz ↦
    nonneg_iff_posSemidef.mpr (posDef_weightedGram hρ α hz).posSemidef

theorem continuousOn_trivMatrix_inv (hρ : IsDefining ρ) (α : ℝ) :
    ContinuousOn (fun z ↦ (trivMatrix ρ α z)⁻¹) (dom ρ) := by
  have h1 : Continuous fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ ↦ M.det :=
    Continuous.matrix_det continuous_id
  have h2 : Continuous fun M : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ ↦ M.adjugate :=
    Continuous.matrix_adjugate continuous_id
  have h : ContinuousOn (fun z ↦ (trivMatrix ρ α z).det⁻¹ • (trivMatrix ρ α z).adjugate)
      (dom ρ) := ((h1.comp_continuousOn (continuousOn_trivMatrix hρ α)).inv₀ fun z hz ↦
        ((isUnit_iff_isUnit_det _).mp (isUnit_trivMatrix hρ α hz)).ne_zero).smul
      (h2.comp_continuousOn (continuousOn_trivMatrix hρ α))
  exact h.congr fun z _ ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The multiplication of a form by a matrix function, with values in a Euclidean space. -/
def matMul (A : (Fin n → ℂ) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) (f : Form n)
    (z : Fin n → ℂ) : EuclideanSpace ℂ (Finset (Fin n)) :=
  WithLp.toLp 2 ((f · z) ᵥ* A z)

theorem aestronglyMeasurable_matMul (hρ : IsDefining ρ)
    {A : (Fin n → ℂ) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ} (hA : ContinuousOn A (dom ρ))
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) :
    AEStronglyMeasurable (matMul A f) (volume.restrict (dom ρ)) := by
  refine (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable ?_
  refine (aemeasurable_pi_iff.2 fun J ↦ AEStronglyMeasurable.aemeasurable ?_).aestronglyMeasurable
  exact Finset.aestronglyMeasurable_fun_sum univ fun I _ ↦ (hf I).mul
    ((continuousOn_pi.1 (continuousOn_pi.1 hA I) J).aestronglyMeasurable (measurableSet_dom hρ))

/-- The trivialization turns the integrand of `(f, g)_α` into the Euclidean inner product. -/
theorem inner_matMul_trivMatrix (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : inner ℂ (matMul (trivMatrix ρ α) g z) (matMul (trivMatrix ρ α) f z) =
      density ρ α f g z := by
  rw [matMul, matMul, EuclideanSpace.inner_toLp_toLp, star_vecMul,
    (isHermitian_trivMatrix ρ α z).eq, ← dotProduct_mulVec, mulVec_mulVec,
    trivMatrix_mul_self hρ α hz, density_eq_weight_mul, formInner_eq_dotProduct, weightedGram,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem memL2_iff_memLp (hρ : IsDefining ρ)
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) :
    MemL2 ρ α f ↔ MemLp (matMul (trivMatrix ρ α) f) 2 (volume.restrict (dom ρ)) := by
  have hm := aestronglyMeasurable_matMul hρ (continuousOn_trivMatrix hρ α) hf
  rw [memLp_two_iff_integrable_sq_norm hm]
  have h : EqOn (density ρ α f f)
      (fun z ↦ ((‖matMul (trivMatrix ρ α) f z‖ ^ 2 : ℝ) : ℂ)) (dom ρ) := fun z hz ↦ by
    rw [← inner_matMul_trivMatrix hρ α f f hz, inner_self_eq_norm_sq_to_K]; norm_cast
  constructor
  · intro hL
    have := (integrableOn_congr_fun h (measurableSet_dom hρ)).1 hL.integrable
    exact this.re
  · intro hL
    exact ⟨hf, (integrableOn_congr_fun h (measurableSet_dom hρ)).2 hL.ofReal⟩

theorem MemL2.memLp (hρ : IsDefining ρ) (hf : MemL2 ρ α f) :
    MemLp (matMul (trivMatrix ρ α) f) 2 (volume.restrict (dom ρ)) :=
  (memL2_iff_memLp hρ hf.aestronglyMeasurable).1 hf

theorem matMul_add (A : (Fin n → ℂ) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (f g : Form n) : matMul A (f + g) = matMul A f + matMul A g := by
  ext z J
  simp [matMul, vecMul, dotProduct, add_mul, sum_add_distrib]

theorem matMul_smul (A : (Fin n → ℂ) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (c : ℂ) (f : Form n) : matMul A (c • f) = c • matMul A f := by
  ext z J
  simp [matMul, vecMul, dotProduct, mul_sum, mul_assoc]

/-! ### Algebra of `ip` -/

/-- The constant in front of the integral `(f, g)_α`. -/
noncomputable def ipConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α)

theorem ipConst_pos (n : ℕ) (hα : 0 < α) : 0 < ipConst n α := by
  have h1 := Real.Gamma_pos_of_pos hα
  have h2 : 0 < Real.Gamma (n + α) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos h2 (mul_pos (by positivity) h1)

theorem ip_eq (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) :
    ip ρ α f g = ipConst n α * ∫ z in dom ρ, density ρ α f g z := rfl

theorem ip_smul_left (c : ℂ) (f g : Form n) : ip ρ α (c • f) g = c * ip ρ α f g := by
  have h (z) : density ρ α (c • f) g z = c * density ρ α f g z := by
    have : ((c • f) · z) = c • (f · z) := rfl
    rw [density, density, this, formInner_smul_left]; ring
  simp only [ip_eq, h, integral_const_mul]; ring

theorem ip_smul_right (c : ℂ) (f g : Form n) : ip ρ α f (c • g) = conj c * ip ρ α f g := by
  have h (z) : density ρ α f (c • g) z = conj c * density ρ α f g z := by
    have : ((c • g) · z) = c • (g · z) := rfl
    rw [density, density, this, formInner_smul_right]; ring
  simp only [ip_eq, h, integral_const_mul]; ring

@[simp]
theorem zero_ip (g : Form n) : ip ρ α (0 : Form n) g = 0 := by
  simpa using ip_smul_left (ρ := ρ) (α := α) 0 (0 : Form n) g

@[simp]
theorem ip_zero (f : Form n) : ip ρ α f (0 : Form n) = 0 := by
  simpa using ip_smul_right (ρ := ρ) (α := α) 0 f (0 : Form n)

theorem density_conj_symm (hρ : IsDefining ρ) (f g : Form n) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    conj (density ρ α f g z) = density ρ α g f z := by
  rw [← inner_matMul_trivMatrix hρ α f g hz, inner_conj_symm, inner_matMul_trivMatrix hρ α g f hz]

theorem ip_conj_symm (hρ : IsDefining ρ) (f g : Form n) : conj (ip ρ α f g) = ip ρ α g f := by
  rw [ip_eq, ip_eq, map_mul, Complex.conj_ofReal, ← integral_conj,
    setIntegral_congr_fun (measurableSet_dom hρ) fun z hz ↦ density_conj_symm hρ f g hz]

theorem ae_all_eq {f' : Form n} (hf : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] f' J) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (f · z) = (f' · z) := by
  filter_upwards [ae_all_iff.2 hf] with z hz
  exact funext hz

theorem density_congr_ae {f' g' : Form n} (hf : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] f' J)
    (hg : ∀ J, g J =ᵐ[volume.restrict (dom ρ)] g' J) :
    density ρ α f g =ᵐ[volume.restrict (dom ρ)] density ρ α f' g' := by
  filter_upwards [ae_all_eq hf, ae_all_eq hg] with z h1 h2
  rw [density, density, h1, h2]

theorem ip_congr_ae {f' g' : Form n} (hf : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] f' J)
    (hg : ∀ J, g J =ᵐ[volume.restrict (dom ρ)] g' J) : ip ρ α f g = ip ρ α f' g' := by
  rw [ip_eq, ip_eq, integral_congr_ae (density_congr_ae hf hg)]

/-! ### The space `MemL2` -/

theorem MemL2.zero : MemL2 ρ α (0 : Form n) := by
  have h : density ρ α (0 : Form n) 0 = 0 := by
    ext z
    have : ((0 : Form n) · z) = 0 := rfl
    rw [density, this, formInner_zero_left]; simp
  exact ⟨fun _ ↦ aestronglyMeasurable_zero, by rw [h]; exact integrableOn_zero⟩

theorem MemL2.const_smul (hf : MemL2 ρ α f) (c : ℂ) : MemL2 ρ α (c • f) := by
  refine ⟨fun J ↦ (hf.aestronglyMeasurable J).const_smul c, ?_⟩
  have h : density ρ α (c • f) (c • f) = fun z ↦ (c * conj c) * density ρ α f f z := by
    ext z
    have : ((c • f) · z) = c • (f · z) := rfl
    rw [density, density, this, formInner_smul_right, formInner_smul_left]; ring
  rw [h]
  exact hf.integrable.const_mul _

theorem MemL2.neg (hf : MemL2 ρ α f) : MemL2 ρ α (-f) := by
  simpa using hf.const_smul (-1)

theorem MemL2.add (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    MemL2 ρ α (f + g) := by
  refine (memL2_iff_memLp hρ (f := f + g) fun J ↦
    (hf.aestronglyMeasurable J).add (hg.aestronglyMeasurable J)).2 ?_
  rw [matMul_add]
  exact (hf.memLp hρ).add (hg.memLp hρ)

theorem MemL2.sub (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    MemL2 ρ α (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hρ hg.neg

theorem MemL2.congr_ae (hf : MemL2 ρ α f) (h : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J) :
    MemL2 ρ α g :=
  ⟨fun J ↦ (hf.aestronglyMeasurable J).congr (h J), hf.integrable.congr (density_congr_ae h h)⟩

/-- The integrand of `(f, g)_α` is integrable. -/
theorem MemL2.integrableOn_density (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IntegrableOn (density ρ α f g) (dom ρ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hg.memLp hρ).toLp (hf.memLp hρ).toLp).congr ?_
  filter_upwards [(hf.memLp hρ).coeFn_toLp, (hg.memLp hρ).coeFn_toLp,
    ae_restrict_mem (measurableSet_dom hρ)] with z h1 h2 hz
  rw [h1, h2, inner_matMul_trivMatrix hρ α f g hz]

theorem ip_add_left (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (hh : MemL2 ρ α h) : ip ρ α (f + g) h = ip ρ α f h + ip ρ α g h := by
  have h (z) : density ρ α (f + g) h z = density ρ α f h z + density ρ α g h z := by
    have : ((f + g) · z) = (f · z) + (g · z) := rfl
    rw [density, density, density, this, formInner_add_left]; ring
  simp only [ip_eq, h]
  rw [integral_add (hf.integrableOn_density hρ hh) (hg.integrableOn_density hρ hh), mul_add]

theorem ip_sub_left (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (hh : MemL2 ρ α h) : ip ρ α (f - g) h = ip ρ α f h - ip ρ α g h := by
  have : f - g = f + (-1 : ℂ) • g := by simp [sub_eq_add_neg]
  rw [this, ip_add_left hρ hf (hg.const_smul _) hh, ip_smul_left]; ring

theorem ip_add_right (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (hh : MemL2 ρ α h) : ip ρ α f (g + h) = ip ρ α f g + ip ρ α f h := by
  rw [← ip_conj_symm hρ, ip_add_left hρ hg hh hf, map_add, ip_conj_symm hρ, ip_conj_symm hρ]

theorem ip_sub_right (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (hh : MemL2 ρ α h) : ip ρ α f (g - h) = ip ρ α f g - ip ρ α f h := by
  rw [← ip_conj_symm hρ, ip_sub_left hρ hg hh hf, map_sub, ip_conj_symm hρ, ip_conj_symm hρ]

/-! ### The Hilbert space -/

/-- The Hilbert space `L²_α`. The class of a form `f` is represented by the function
`z ↦ √c T(z) f(z)`, where `T(z)` is the square root of the Gram matrix of the integrand of
`(,)_α` at `z` and `c` the constant; therefore the type itself does not depend on `α`. -/
abbrev L2 (ρ : (Fin n → ℂ) → ℝ) (_α : ℝ) : Type :=
  Lp (EuclideanSpace ℂ (Finset (Fin n))) 2 (volume.restrict (dom ρ))

/-- The class of `f ∈ L²_α`. -/
noncomputable def MemL2.toL2 (hρ : IsDefining ρ) (hf : MemL2 ρ α f) : L2 ρ α :=
  ((√(ipConst n α) : ℝ) : ℂ) • (hf.memLp hρ).toLp

/-- `⟪g, f⟫ = (f, g)_α`: Mathlib's inner product is linear in the second argument. -/
theorem inner_toL2 (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    inner ℂ (hg.toL2 hρ) (hf.toL2 hρ) = ip ρ α f g := by
  rw [MemL2.toL2, MemL2.toL2, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (ipConst_pos n hα).le, ip_eq, L2.inner_def]
  congr 1
  rw [← setIntegral_congr_fun (measurableSet_dom hρ)
    fun z hz ↦ inner_matMul_trivMatrix hρ α f g hz]
  refine integral_congr_ae ?_
  filter_upwards [(hf.memLp hρ).coeFn_toLp, (hg.memLp hρ).coeFn_toLp] with z h1 h2
  rw [h1, h2]

theorem toL2_add (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    (hf.add hρ hg).toL2 hρ = hf.toL2 hρ + hg.toL2 hρ := by
  simp only [MemL2.toL2, ← smul_add, ← MemLp.toLp_add, matMul_add]

theorem toL2_const_smul (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (c : ℂ) :
    (hf.const_smul c).toL2 hρ = c • hf.toL2 hρ := by
  simp only [MemL2.toL2, smul_comm c, ← MemLp.toLp_const_smul, matMul_smul]

theorem toL2_sub (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    (hf.sub hρ hg).toL2 hρ = hf.toL2 hρ - hg.toL2 hρ := by
  have h : matMul (trivMatrix ρ α) (f - g) =
      matMul (trivMatrix ρ α) f - matMul (trivMatrix ρ α) g := by
    have : f - g = f + (-1 : ℂ) • g := by simp [sub_eq_add_neg]
    rw [this, matMul_add, matMul_smul]; simp [sub_eq_add_neg]
  simp only [MemL2.toL2, ← smul_sub, ← MemLp.toLp_sub, h]

/-- The class of the zero form. -/
theorem toL2_zero (hρ : IsDefining ρ) : (MemL2.zero (ρ := ρ) (α := α)).toL2 hρ = 0 := by
  have key (f : Form n) (hf : MemL2 ρ α f) (h : f = 0) :
      hf.toL2 hρ = (MemL2.zero (ρ := ρ) (α := α)).toL2 hρ := by
    subst h; rfl
  rw [← key _ (MemL2.zero.const_smul 0) (zero_smul ℂ (0 : Form n)),
    toL2_const_smul hρ MemL2.zero, zero_smul]

/-- The form with a given trivialization. -/
theorem matMul_trivMatrix_inv (hρ : IsDefining ρ) (α : ℝ)
    (F : (Fin n → ℂ) → EuclideanSpace ℂ (Finset (Fin n))) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    matMul (trivMatrix ρ α) (fun J w ↦ matMul (fun w ↦ (trivMatrix ρ α w)⁻¹)
      (fun K w ↦ F w K) w J) z = F z := by
  have h := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_trivMatrix hρ α hz))
  change WithLp.toLp 2 (((F z).ofLp ᵥ* (trivMatrix ρ α z)⁻¹) ᵥ* trivMatrix ρ α z) = F z
  rw [vecMul_vecMul, h, vecMul_one]

theorem exists_rep (hρ : IsDefining ρ) (hα : 0 < α) (F : L2 ρ α) :
    ∃ (f : Form n) (hf : MemL2 ρ α f), hf.toL2 hρ = F := by
  set s : ℂ := ((√(ipConst n α) : ℝ) : ℂ)
  have hs : s ≠ 0 := by
    simpa [s] using (Real.sqrt_pos.2 (ipConst_pos n hα)).ne'
  set G : L2 ρ α := s⁻¹ • F
  let f : Form n := fun J w ↦ matMul (fun w ↦ (trivMatrix ρ α w)⁻¹) (fun K w ↦ G w K) w J
  have hG : AEStronglyMeasurable G (volume.restrict (dom ρ)) :=
    Lp.aestronglyMeasurable G
  have hfm (J) : AEStronglyMeasurable (f J) (volume.restrict (dom ρ)) :=
    (EuclideanSpace.proj (𝕜 := ℂ) J).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_matMul hρ (continuousOn_trivMatrix_inv hρ α) fun K ↦
        (EuclideanSpace.proj (𝕜 := ℂ) K).continuous.comp_aestronglyMeasurable hG)
  have hae : matMul (trivMatrix ρ α) f =ᵐ[volume.restrict (dom ρ)] G := by
    filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
    exact matMul_trivMatrix_inv hρ α G hz
  have hf : MemL2 ρ α f := (memL2_iff_memLp hρ hfm).2 ((memLp_congr_ae hae).2 (Lp.memLp G))
  refine ⟨f, hf, ?_⟩
  have : (hf.memLp hρ).toLp = G := by
    rw [← Lp.toLp_coeFn G (Lp.memLp G)]
    exact (MemLp.toLp_eq_toLp_iff _ _).2 hae
  rw [MemL2.toL2, this, smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem toL2_eq_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    hf.toL2 hρ = hg.toL2 hρ ↔ ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J := by
  have hs : ((√(ipConst n α) : ℝ) : ℂ) ≠ 0 := by
    simpa using (Real.sqrt_pos.2 (ipConst_pos n hα)).ne'
  rw [MemL2.toL2, MemL2.toL2, smul_right_inj hs, MemLp.toLp_eq_toLp_iff]
  constructor
  · intro h J
    filter_upwards [h, ae_restrict_mem (measurableSet_dom hρ)] with z h1 hz
    have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_trivMatrix hρ α hz))
    have h2 : (f · z) ᵥ* trivMatrix ρ α z = (g · z) ᵥ* trivMatrix ρ α z :=
      congrArg WithLp.ofLp h1
    have h3 := congrArg (· ᵥ* (trivMatrix ρ α z)⁻¹) h2
    simp only [vecMul_vecMul, hu, vecMul_one] at h3
    exact congrFun h3 J
  · intro h
    filter_upwards [ae_all_eq h] with z hz
    rw [matMul, matMul, hz]

theorem norm_toL2_sq (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    ((‖hf.toL2 hρ‖ ^ 2 : ℝ) : ℂ) = ip ρ α f f := by
  rw [← inner_toL2 hρ hα hf hf, inner_self_eq_norm_sq_to_K]; norm_cast

/-! ### Consequences -/

theorem ip_self_nonneg (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    0 ≤ ip ρ α f f := by
  rw [← norm_toL2_sq hρ hα hf, Complex.zero_le_real]; exact sq_nonneg _

theorem sqrt_ip_self (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    √(ip ρ α f f).re = ‖hf.toL2 hρ‖ := by
  rw [← norm_toL2_sq hρ hα hf, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- The Cauchy–Schwarz inequality. -/
theorem norm_ip_le (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    ‖ip ρ α f g‖ ≤ √(ip ρ α f f).re * √(ip ρ α g g).re := by
  rw [← inner_toL2 hρ hα hf hg, sqrt_ip_self hρ hα hf, sqrt_ip_self hρ hα hg, mul_comm]
  exact norm_inner_le_norm _ _

theorem ae_eq_zero_of_ip_self (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f)
    (h : ip ρ α f f = 0) (J : Finset (Fin n)) : f J =ᵐ[volume.restrict (dom ρ)] 0 := by
  have h0 : hf.toL2 hρ = 0 := by
    rw [← norm_eq_zero, ← sqrt_ip_self hρ hα hf, h]; simp
  exact (toL2_eq_iff hρ hα hf MemL2.zero).1 (h0.trans (toL2_zero hρ).symm) J

/-! ### Homogeneous components -/

theorem isDegree_degPart (q : ℕ) (f : Form n) : IsDegree q (degPart q f) := by
  intro J hJ
  simp [degPart, hJ]

theorem degPart_eq_self {q : ℕ} (hf : IsDegree q f) : degPart q f = f := by
  ext J : 1
  by_cases h : #J = q
  · simp [degPart, h]
  · simp [degPart, h, hf J h]

theorem sum_degPart (f : Form n) : ∑ q ∈ range (n + 1), degPart q f = f := by
  ext J : 1
  have hJ : #J < n + 1 := by simpa [Nat.lt_succ_iff] using card_le_univ J
  simp [degPart, Finset.sum_apply, hJ]

theorem density_degPart_left (q : ℕ) (f g : Form n) (z : Fin n → ℂ) :
    density ρ α (degPart q f) g z = density ρ α f (degPart q g) z := by
  have h : formInner (omegaMatrix ρ z)⁻¹ (degPart q f · z) (g · z) =
      formInner (omegaMatrix ρ z)⁻¹ (f · z) (degPart q g · z) := by
    rw [formInner_eq_sum, formInner_eq_sum]
    refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
    by_cases hIJ : #J = #I
    · simp only [degPart, hIJ]; split_ifs <;> simp
    · simp [gramMatrix_eq_zero _ hIJ]
  rw [density, density, h]

theorem degPart_degPart (q : ℕ) (f : Form n) : degPart q (degPart q f) = degPart q f :=
  degPart_eq_self (isDegree_degPart q f)

theorem MemL2.degPart (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (q : ℕ) :
    MemL2 ρ α (degPart q f) := by
  have hm (J) : AEStronglyMeasurable (CH.degPart q f J) (volume.restrict (dom ρ)) := by
    by_cases h : #J = q
    · simpa [CH.degPart, h] using hf.aestronglyMeasurable J
    · simpa [CH.degPart, h] using aestronglyMeasurable_zero
  refine ⟨hm, Integrable.mono hf.integrable (aestronglyMeasurable_density hρ α hm hm) ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz
  have h0 (u : Form n) : 0 ≤ density ρ α u u z := by
    rw [density_eq_weight_mul]
    exact mul_nonneg (weight_pos hρ α hz).le
      (formInner_self_nonneg (posDef_omegaMatrix hρ hz).inv.posSemidef _)
  have h1 : density ρ α f f z = density ρ α (CH.degPart q f) (CH.degPart q f) z +
      density ρ α (f - CH.degPart q f) (f - CH.degPart q f) z := by
    have e : ((f - CH.degPart q f) · z) = (f · z) - (CH.degPart q f · z) := rfl
    have e1 := density_degPart_left (ρ := ρ) (α := α) q f f z
    have e2 := density_degPart_left (ρ := ρ) (α := α) q f (CH.degPart q f) z
    rw [degPart_degPart] at e2
    simp only [density_eq_weight_mul, e, formInner_sub_left, formInner_sub_right] at e1 e2 ⊢
    linear_combination e1 - 2 * e2
  rw [h1]
  have h2 := h0 (CH.degPart q f)
  have h3 := h0 (f - CH.degPart q f)
  rw [← Complex.re_eq_norm.2 h2, ← Complex.re_eq_norm.2 (add_nonneg h2 h3), Complex.add_re]
  exact le_add_of_nonneg_right (Complex.le_def.1 h3).1

/-- Forms of different degrees are orthogonal. -/
theorem ip_degPart_left (q : ℕ) (f g : Form n) :
    ip ρ α (degPart q f) g = ip ρ α f (degPart q g) := by
  simp only [ip_eq, density_degPart_left]

theorem ip_eq_zero_of_isDegree {p q : ℕ} (hpq : p ≠ q) (hf : IsDegree p f) (hg : IsDegree q g) :
    ip ρ α f g = 0 := by
  have h : degPart p g = 0 := by
    ext J : 1
    by_cases h : #J = p
    · simp [CH.degPart, hg J (h ▸ hpq)]
    · simp [CH.degPart, h]
  rw [← degPart_eq_self hf, ip_degPart_left, h, ip_zero]

end CH
