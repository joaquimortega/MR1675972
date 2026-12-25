/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Solvability.Hormander

/-!
# The argument of Donnelly and Fefferman

The minimal solution for the weight `φ` is estimated in the weight `φ - ψ`, if
`|∂ψ⌟v|² ≤ κ · levi (φ + ψ) v` with `κ < 1` (module M14, part 3; see
`blueprint/M14_Solvability.md`).

## Implementation notes

* The minimal solution is found in the unweighted space: `u - e^{φ/2} P (e^{-φ/2} u)`, where `P` is
  the projection on the closed subspace of the `h` with `∂̄ (e^{φ/2} h) = 0`.
* In the estimate, the data of the second equation is bounded by
  `e^{2ψ} (H / (1 - √κ) + √κ |u|²)`. This is linear in `H` and `|u|²`, and no inequality of
  Minkowski is needed; the constant is the same.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff Topology InnerProductSpace

namespace CH

variable {n q : ℕ} {U : Set (Fin n → ℂ)} {Ψ φ ψ : (Fin n → ℂ) → ℝ} {f u v : Form n}

/-! ### Bounded weights and `L²` -/

private theorem integrableOn_bdd_mul {𝕜 : Type*} [NormedRing 𝕜] (hU : IsOpen U)
    {a g : (Fin n → ℂ) → 𝕜} (ha : ContinuousOn a U) {C : ℝ} (hC : ∀ z ∈ U, ‖a z‖ ≤ C)
    (hg : IntegrableOn g U) : IntegrableOn (fun z ↦ a z * g z) U :=
  Integrable.bdd_mul (c := C) hg (ha.aestronglyMeasurable hU.measurableSet)
    ((ae_restrict_mem hU.measurableSet).mono hC)

private theorem memLp_bdd_mul (hU : IsOpen U) {a g : (Fin n → ℂ) → ℂ} (ha : ContinuousOn a U)
    {C : ℝ} (hC : ∀ z ∈ U, ‖a z‖ ≤ C) (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun z ↦ a z * g z) 2 (volume.restrict U) := by
  refine hg.of_le_mul (c := C)
    ((ha.aestronglyMeasurable hU.measurableSet).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)

/-- A function of `L²(U)` is locally integrable on `U`. -/
theorem locallyIntegrableOn_of_memLp_two {g : (Fin n → ℂ) → ℂ}
    (hg : MemLp g 2 (volume.restrict U)) : LocallyIntegrableOn g U :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable one_le_two)

/-! ### The minimal solution -/

/-- The space of families of `L²(U)` functions, one for each set of indices. -/
private abbrev FormL2 (U : Set (Fin n → ℂ)) :=
  PiLp 2 (fun _ : Finset (Fin n) ↦ Lp ℂ 2 (volume.restrict U))

/-- The functional `v ↦ ∫_U v a ∂̄_jη`. -/
private theorem exists_inner_eq_integral (hU : IsOpen U) {a : (Fin n → ℂ) → ℂ}
    (ha : ContinuousOn a U) {C : ℝ} (hC : ∀ z ∈ U, ‖a z‖ ≤ C) {η : (Fin n → ℂ) → ℂ}
    (hη : IsTest U η) (j : Fin n) : ∃ k : Lp ℂ 2 (volume.restrict U),
      ∀ v : Lp ℂ 2 (volume.restrict U), ⟪k, v⟫_ℂ = ∫ z in U, v z * (a z * dzbar j η z) := by
  have h1 : MemLp (dzbar j η) 2 (volume.restrict U) :=
    ((hη.dzbar j).1.continuous.memLp_of_hasCompactSupport (hη.dzbar j).2.1).restrict U
  have h2 := (memLp_bdd_mul hU ha hC h1).star
  refine ⟨h2.toLp _, fun v ↦ ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae (h2.coeFn_toLp.mono fun z hz ↦ ?_)
  simp [hz, RCLike.inner_apply]

/-- The classes `h` of pure degree `q` such that `a h` is `∂̄`-closed weakly on `U`. -/
private theorem exists_closedSubmodule (hU : IsOpen U) (q : ℕ) {a : (Fin n → ℂ) → ℂ}
    (ha : ContinuousOn a U) {C : ℝ} (hC : ∀ z ∈ U, ‖a z‖ ≤ C) :
    ∃ N : Submodule ℂ (FormL2 U), IsClosed (N : Set (FormL2 U)) ∧ ∀ h, h ∈ N ↔
      (∀ J : Finset (Fin n), #J ≠ q → h J = 0) ∧ ∀ η, IsTest U η → ∀ J : Finset (Fin n),
        ∑ j ∈ J, sgn j J * ∫ z in U, h (J.erase j) z * (a z * dzbar j η z) = 0 := by
  choose k hk using fun (η : {η // IsTest U η}) (j : Fin n) ↦
    exists_inner_eq_integral hU ha hC η.property j
  let P (J : Finset (Fin n)) : FormL2 U →L[ℂ] Lp ℂ 2 (volume.restrict U) :=
    PiLp.proj 2 (fun _ : Finset (Fin n) ↦ Lp ℂ 2 (volume.restrict U)) J
  let L (η : {η // IsTest U η}) (J : Finset (Fin n)) : FormL2 U →L[ℂ] ℂ :=
    ∑ j ∈ J, sgn j J • (innerSL ℂ (k η j)).comp (P (J.erase j))
  refine ⟨(⨅ (J : Finset (Fin n)) (_ : #J ≠ q), LinearMap.ker (P J).toLinearMap) ⊓
    ⨅ (η : {η // IsTest U η}) (J : Finset (Fin n)), LinearMap.ker (L η J).toLinearMap, ?_, ?_⟩
  · simp only [Submodule.coe_inf, Submodule.coe_iInf]
    exact (isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦ (P J).isClosed_ker).inter
      (isClosed_iInter fun η ↦ isClosed_iInter fun J ↦ (L η J).isClosed_ker)
  · intro h
    have e (η : {η // IsTest U η}) (J : Finset (Fin n)) : L η J h =
        ∑ j ∈ J, sgn j J * ∫ z in U, h (J.erase j) z * (a z * dzbar j η.val z) := by
      simp [L, P, hk]
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, e, Subtype.forall]
    rfl

/-- The orthogonality of `u - a p` to the closed forms, where `p` is the projection of `u / a`
on the closed subspace. -/
private theorem integral_minimal (hU : IsOpen U) {a b : (Fin n → ℂ) → ℂ}
    (hab : ∀ z, a z * b z = 1) (hbc : ContinuousOn b U) {C : ℝ} (hbC : ∀ z ∈ U, ‖b z‖ ≤ C)
    (hbb : ∀ z, b z * conj (b z) = (Real.exp (-φ z) : ℂ)) {N : Submodule ℂ (FormL2 U)}
    [N.HasOrthogonalProjection] (hN : ∀ h : FormL2 U, h ∈ N ↔
      (∀ J : Finset (Fin n), #J ≠ q → h J = 0) ∧ ∀ η, IsTest U η → ∀ J : Finset (Fin n),
        ∑ j ∈ J, sgn j J * ∫ z in U, h (J.erase j) z * (a z * dzbar j η z) = 0)
    {G w g : Form n} (hbu : ∀ J, MemLp (fun z ↦ b z * u J z) 2 (volume.restrict U))
    {h0 : FormL2 U} (h0_eq : ∀ J, h0 J = (hbu J).toLp _)
    (hGae : ∀ J, G J =ᵐ[volume.restrict U] fun z ↦ a z * N.starProjection h0 J z)
    (hw : ∀ J z, w J z = u J z - G J z)
    (hg : ∀ J, MemLp (g J) 2 (volume.restrict U)) (hgq : IsDegree q g)
    (hgc : IsWeakDbar U g 0) :
    ∫ z in U, (∑ J, w J z * conj (g J z)) * (Real.exp (-φ z) : ℂ) = 0 := by
  have hbg (J) := memLp_bdd_mul hU hbc hbC (hg J)
  set h : FormL2 U := WithLp.toLp 2 fun J ↦ (hbg J).toLp _ 
  have hhN : h ∈ N := by
    refine (hN h).2 ⟨fun J hJ ↦ ?_, fun η hη J ↦ ?_⟩
    · refine (Lp.eq_zero_iff_ae_eq_zero).2 ((hbg J).coeFn_toLp.trans ?_)
      exact Filter.Eventually.of_forall fun z ↦ by simp [hgq J hJ]
    · have e (j : Fin n) : ∫ z in U, h (J.erase j) z * (a z * dzbar j η z) =
          ∫ z in U, g (J.erase j) z * dzbar j η z := by
        refine integral_congr_ae ?_
        filter_upwards [(hbg (J.erase j)).coeFn_toLp] with z hz
        change (hbg (J.erase j)).toLp _ z * _ = _
        rw [hz]
        linear_combination (g (J.erase j) z * dzbar j η z) * hab z
      have h1 := hgc η hη J
      simp only [e, Pi.zero_apply, zero_mul, integral_zero] at h1 ⊢
      exact neg_eq_zero.1 h1.symm
  set x : FormL2 U := h0 - N.starProjection h0
  have h1 : ⟪h, x⟫_ℂ = 0 :=
    inner_eq_zero_symm.1 (N.starProjection_inner_eq_zero h0 h hhN)
  have e (J : Finset (Fin n)) : ⟪h J, x J⟫_ℂ =
      ∫ z in U, w J z * conj (g J z) * (Real.exp (-φ z) : ℂ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hx : x J = h0 J - N.starProjection h0 J := rfl
    filter_upwards [(hbg J).coeFn_toLp, (hbu J).coeFn_toLp, hGae J,
      Lp.coeFn_sub (h0 J) (N.starProjection h0 J)] with z h2 h3 h4 h5
    have h6 : h J z = b z * g J z := h2
    have h7 : x J z = b z * w J z := by
      rw [hx, h5, Pi.sub_apply, h0_eq, h3, hw, h4]
      linear_combination (N.starProjection h0 J z) * hab z
    rw [RCLike.inner_apply, h6, h7, map_mul, ← hbb]
    ring
  have hi (J : Finset (Fin n)) :
      IntegrableOn (fun z ↦ w J z * conj (g J z) * (Real.exp (-φ z) : ℂ)) U := by
    refine (L2.integrable_inner (𝕜 := ℂ) (h J) (x J)).congr ?_
    have hx : x J = h0 J - N.starProjection h0 J := rfl
    filter_upwards [(hbg J).coeFn_toLp, (hbu J).coeFn_toLp, hGae J,
      Lp.coeFn_sub (h0 J) (N.starProjection h0 J)] with z h2 h3 h4 h5
    have h6 : h J z = b z * g J z := h2
    have h7 : x J z = b z * w J z := by
      rw [hx, h5, Pi.sub_apply, h0_eq, h3, hw, h4]
      linear_combination (N.starProjection h0 J z) * hab z
    rw [RCLike.inner_apply, h6, h7, map_mul, ← hbb]
    ring
  simp only [sum_mul]
  rw [integral_finsetSum _ fun J _ ↦ hi J]
  simp only [← e]
  rwa [PiLp.inner_apply] at h1

/-- The minimal solution of `∂̄u = f` in `L²(U, e^{-φ})`, `φ` bounded. -/
theorem exists_minimal_isWeakDbar (hU : IsOpen U) (hφ : ContinuousOn φ U) {B : ℝ}
    (hB : ∀ z ∈ U, |φ z| ≤ B) (huq : IsDegree q u)
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict U)) (hud : IsWeakDbar U u f) :
    ∃ w, IsDegree q w ∧ (∀ J, MemLp (w J) 2 (volume.restrict U)) ∧ IsWeakDbar U w f ∧
      ∀ g : Form n, IsDegree q g → (∀ J, MemLp (g J) 2 (volume.restrict U)) → IsWeakDbar U g 0 →
        ∫ z in U, (∑ J, w J z * conj (g J z)) * (Real.exp (-φ z) : ℂ) = 0 := by
  set a : (Fin n → ℂ) → ℂ := fun z ↦ (Real.exp (φ z / 2) : ℂ) with ha_def
  set b : (Fin n → ℂ) → ℂ := fun z ↦ (Real.exp (-(φ z / 2)) : ℂ) with hb_def
  have hac : ContinuousOn a U :=
    Complex.continuous_ofReal.comp_continuousOn (hφ.div_const 2).rexp
  have hbc : ContinuousOn b U :=
    Complex.continuous_ofReal.comp_continuousOn (hφ.div_const 2).neg.rexp
  have haC : ∀ z ∈ U, ‖a z‖ ≤ Real.exp (B / 2) := fun z hz ↦ by
    rw [ha_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [le_abs_self (φ z), hB z hz]
  have hbC : ∀ z ∈ U, ‖b z‖ ≤ Real.exp (B / 2) := fun z hz ↦ by
    rw [hb_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [neg_le_abs (φ z), hB z hz]
  have hab (z) : a z * b z = 1 := by
    simp only [ha_def, hb_def]
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  obtain ⟨N, hNc, hN⟩ := exists_closedSubmodule hU q hac haC
  have : CompleteSpace N := hNc.completeSpace_coe
  have hbu (J) := memLp_bdd_mul hU hbc hbC (hu J)
  set h0 : FormL2 U := WithLp.toLp 2 fun J ↦ (hbu J).toLp _
  set p := N.starProjection h0
  have hp := (hN p).1 (N.starProjection_apply_mem h0)
  set G : Form n := fun J z ↦ if #J = q then a z * p J z else 0 with G_def
  have hGae (J) : G J =ᵐ[volume.restrict U] fun z ↦ a z * p J z := by
    by_cases hJ : #J = q
    · simp [G_def, hJ]
    · have h1 : p J = 0 := hp.1 J hJ
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict U)] with z hz
      simp only [G_def, ite_eq_right hJ, h1, hz, Pi.zero_apply, mul_zero]
  have hG (J) : MemLp (G J) 2 (volume.restrict U) :=
    (memLp_bdd_mul hU hac haC (Lp.memLp (p J))).ae_eq (hGae J).symm
  have hGc (η) (hη : IsTest U η) (J : Finset (Fin n)) :
      ∑ j ∈ J, sgn j J * ∫ z in U, G (J.erase j) z * dzbar j η z = 0 := by
    rw [← hp.2 η hη J]
    refine sum_congr rfl fun j _ ↦ congrArg _ (integral_congr_ae ?_)
    filter_upwards [hGae (J.erase j)] with z hz
    rw [hz]; ring
  have hw (J) : MemLp (fun z ↦ u J z - G J z) 2 (volume.restrict U) := (hu J).sub (hG J)
  refine ⟨fun J z ↦ u J z - G J z, fun J hJ ↦ ?_, hw, fun η hη J ↦ ?_, fun g hgq hg hgc ↦ ?_⟩
  · funext z
    simp [G_def, hJ, huq J hJ]
  · have hi {w : (Fin n → ℂ) → ℂ} (hw : MemLp w 2 (volume.restrict U)) (j : Fin n) :
        IntegrableOn (fun z ↦ w z * dzbar j η z) U :=
      integrableOn_mul_isTest hU (locallyIntegrableOn_of_memLp_two hw) (hη.dzbar j)
    simp only [sub_mul, integral_sub (hi (hu _) _) (hi (hG _) _), mul_sub, sum_sub_distrib]
    rw [hGc η hη J, sub_zero]
    exact hud η hη J
  · have hbb (z) : b z * conj (b z) = (Real.exp (-φ z) : ℂ) := by
      simp only [hb_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    exact integral_minimal hU hab hbc hbC hbb hN hbu (fun J ↦ rfl) hGae (fun J z ↦ rfl)
      hg hgq hgc

/-! ### The argument of Donnelly and Fefferman -/

/-- `|w|²` is integrable for a form `w` with coefficients in `L²(U)`. -/
theorem integrableOn_normSum {w : Form n}
    (hw : ∀ J, MemLp (w J) 2 (volume.restrict U)) : IntegrableOn (fun z ↦ normSum (w · z)) U :=
  integrable_finsetSum _ fun J _ ↦ (hw J).norm.integrable_sq

private theorem sq_norm_sum_mul_conj_le (x y : Finset (Fin n) → ℂ) :
    ‖∑ J, x J * conj (y J)‖ ^ 2 ≤ normSum x * normSum y := by
  simpa only [formInner_one] using sq_norm_formInner_one_le x y

private theorem sum_wedge_mul_conj (a : Fin n → ℂ) (x v : Finset (Fin n) → ℂ) :
    ∑ J, wedge a x J * conj (v J) = ∑ J, x J * conj (contract (star a) v J) := by
  have h := formInner_wedge_left (Matrix.isHermitian_one (n := Fin n) (α := ℂ)) a x v
  rwa [formInner_one, formInner_one, Matrix.one_mulVec] at h

/-- The curvature bound of `e (f + a ∧ x)`, from the bounds of `f` and of `a⌟`. -/
private theorem sq_norm_pairing_add_wedge_le {a : Fin n → ℂ} {f x v : Finset (Fin n) → ℂ}
    {e H L κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hf : ‖∑ J, f J * conj (v J)‖ ^ 2 ≤ H * L)
    (ha : normSum (contract (star a) v) ≤ κ * L) :
    ‖∑ J, (e : ℂ) * (f J + wedge a x J) * conj (v J)‖ ^ 2 ≤
      e ^ 2 * (H / (1 - √κ) + √κ * normSum x) * L := by
  have hk0 : 0 < √κ := Real.sqrt_pos.2 hκ0
  have hk1 : 0 < 1 - √κ := by
    rw [sub_pos, Real.sqrt_lt' one_pos, one_pow]; exact hκ1
  have e1 : ∑ J, (e : ℂ) * (f J + wedge a x J) * conj (v J) =
      (e : ℂ) * ((∑ J, f J * conj (v J)) + ∑ J, x J * conj (contract (star a) v J)) := by
    rw [← sum_wedge_mul_conj, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun J _ ↦ by ring
  set s := ∑ J, f J * conj (v J)
  set t := ∑ J, x J * conj (contract (star a) v J)
  have ht : ‖t‖ ^ 2 ≤ √κ ^ 2 * (normSum x * L) := by
    rw [Real.sq_sqrt hκ0.le, mul_left_comm]
    exact (sq_norm_sum_mul_conj_le _ _).trans
      (mul_le_mul_of_nonneg_left ha (normSum_nonneg x))
  have h1 : ‖s + t‖ ^ 2 ≤ ‖s‖ ^ 2 / (1 - √κ) + ‖t‖ ^ 2 / √κ := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le s t) 2).trans ?_
    rw [div_add_div _ _ hk1.ne' hk0.ne', le_div_iff₀ (mul_pos hk1 hk0)]
    nlinarith [sq_nonneg (√κ * ‖s‖ - (1 - √κ) * ‖t‖)]
  have h2 : ‖s‖ ^ 2 / (1 - √κ) ≤ H * L / (1 - √κ) := div_le_div_of_nonneg_right hf hk1.le
  have h3 : ‖t‖ ^ 2 / √κ ≤ √κ * (normSum x * L) := by
    rw [div_le_iff₀ hk0]
    exact ht.trans_eq (by ring)
  rw [e1, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h1.trans (add_le_add h2 h3)).trans_eq ?_) (sq_nonneg e)
  ring

/-- `e^ψ u` has the smallest norm in `L²(e^{-φ-ψ})` if `u` is orthogonal in `L²(e^{-φ})`. -/
private theorem integral_normSum_le_of_orthogonal (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hψ : ContinuousOn ψ U) {B : ℝ} (hBφ : ∀ z ∈ U, |φ z| ≤ B) (hBψ : ∀ z ∈ U, |ψ z| ≤ B)
    {u g w : Form n} (hu : ∀ J, MemLp (u J) 2 (volume.restrict U))
    (hg : ∀ J, MemLp (g J) 2 (volume.restrict U))
    (hw : ∀ J z, w J z = (Real.exp (ψ z) : ℂ) * u J z + g J z)
    (hw2 : ∀ J, MemLp (w J) 2 (volume.restrict U))
    (horth : ∫ z in U, (∑ J, u J z * conj (g J z)) * (Real.exp (-φ z) : ℂ) = 0) :
    ∫ z in U, normSum (u · z) * Real.exp (ψ z - φ z) ≤
      ∫ z in U, normSum (w · z) * Real.exp (-(φ z + ψ z)) := by
  have hc1 : ContinuousOn (fun z ↦ Real.exp (ψ z - φ z)) U := (hψ.sub hφ).rexp
  have hc2 : ContinuousOn (fun z ↦ Real.exp (-(φ z + ψ z))) U := (hφ.add hψ).neg.rexp
  have hb1 : ∀ z ∈ U, ‖Real.exp (ψ z - φ z)‖ ≤ Real.exp (2 * B) := fun z hz ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [(abs_le.1 (hBψ z hz)).2, (abs_le.1 (hBφ z hz)).1]
  have hb2 : ∀ z ∈ U, ‖Real.exp (-(φ z + ψ z))‖ ≤ Real.exp (2 * B) := fun z hz ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [(abs_le.1 (hBψ z hz)).1, (abs_le.1 (hBφ z hz)).1]
  have hi1 : IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (ψ z - φ z)) U := by
    simpa only [mul_comm] using integrableOn_bdd_mul hU hc1 hb1 (integrableOn_normSum hu)
  have hi2 : IntegrableOn (fun z ↦ normSum (w · z) * Real.exp (-(φ z + ψ z))) U := by
    simpa only [mul_comm] using integrableOn_bdd_mul hU hc2 hb2 (integrableOn_normSum hw2)
  have hc3 : ContinuousOn (fun z ↦ (Real.exp (-φ z) : ℂ)) U :=
    Complex.continuous_ofReal.comp_continuousOn hφ.neg.rexp
  have hi3 : IntegrableOn
      (fun z ↦ (∑ J, u J z * conj (g J z)) * (Real.exp (-φ z) : ℂ)) U := by
    have h1 : IntegrableOn (fun z ↦ ∑ J, u J z * conj (g J z)) U :=
      integrable_finsetSum _ fun J _ ↦ (hu J).integrable_mul (hg J).star
    have h2 : ∀ z ∈ U, ‖(Real.exp (-φ z) : ℂ)‖ ≤ Real.exp B := fun z hz ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      linarith [(abs_le.1 (hBφ z hz)).1]
    simpa only [mul_comm] using integrableOn_bdd_mul hU hc3 h2 h1
  have hi4 := hi3.re.const_mul 2
  have h0 : ∫ z in U, ((∑ J, u J z * conj (g J z)) * (Real.exp (-φ z) : ℂ)).re = 0 := by
    have := integral_re hi3
    simp only [RCLike.re_to_complex] at this
    rw [this, horth, Complex.zero_re]
  have key (z) : normSum (u · z) * Real.exp (ψ z - φ z) +
      2 * ((∑ J, u J z * conj (g J z)) * (Real.exp (-φ z) : ℂ)).re ≤
        normSum (w · z) * Real.exp (-(φ z + ψ z)) := by
    have h1 : Real.exp (ψ z - φ z) = Real.exp (ψ z) ^ 2 * Real.exp (-(φ z + ψ z)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-φ z) = Real.exp (ψ z) * Real.exp (-(φ z + ψ z)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (ψ z) ^ 2 * normSum (u · z) +
        2 * (Real.exp (ψ z) * (∑ J, u J z * conj (g J z)).re) ≤ normSum (w · z) := by
      simp only [normSum, mul_sum, Complex.re_sum, ← sum_add_distrib]
      refine sum_le_sum fun J _ ↦ ?_
      simp only [hw, Complex.sq_norm]
      rw [Complex.normSq_add,
        Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc (Real.exp (ψ z) : ℂ),
        Complex.re_ofReal_mul]
      nlinarith [Complex.normSq_nonneg (g J z)]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(φ z + ψ z))).le)
    rw [Complex.re_mul_ofReal, h1, h2]
    ring
  refine le_trans (le_of_eq ?_) (integral_mono (hi1.add hi4) hi2 key)
  simp only [Pi.add_apply, RCLike.re_to_complex]
  rw [integral_add hi1 (by simpa using hi4), integral_const_mul, h0, mul_zero, add_zero]

/-- The absorption at the end of the argument. -/
private theorem le_of_forall_le_one_add_mul {X Y k : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hk0 : 0 ≤ k)
    (hk1 : k < 1) (h : ∀ δ, 0 < δ → X ≤ (1 + δ) * (Y / (1 - k) + k * X)) :
    X ≤ ((1 - k) ^ 2)⁻¹ * Y := by
  have hk : 0 < 1 - k := sub_pos.2 hk1
  set A := Y / (1 - k) + k * X with hA_def
  have hA : 0 ≤ A := add_nonneg (div_nonneg hY hk.le) (mul_nonneg hk0 hX)
  have h1 : X ≤ A := by
    have hA1 : 0 < A + 1 := by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ (h (ε / (A + 1)) (div_pos hε hA1)).trans ?_
    have h2 : ε / (A + 1) * A ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA1]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have h3 : (1 - k) * X ≤ Y / (1 - k) := by rw [hA_def] at h1; linarith
  rw [le_div_iff₀ hk] at h3
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hk 2)]
  linarith [show X * (1 - k) ^ 2 = (1 - k) * X * (1 - k) by ring]

/-- The `L²` bound and the equation for `e^ψ u`. -/
private theorem isWeakDbar_exp_mul (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) {B : ℝ}
    (hBψ : ∀ z ∈ U, |ψ z| ≤ B) (hdψ : ∀ z ∈ U, ∀ j, ‖dbarRho ψ z j‖ ≤ B)
    (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hu : ∀ J, MemLp (u J) 2 (volume.restrict U)) (hud : IsWeakDbar U u f) :
    (∀ J, MemLp (fun z ↦ (Real.exp (ψ z) : ℂ) * u J z) 2 (volume.restrict U)) ∧
      (∀ J, MemLp (fun z ↦ (Real.exp (ψ z) : ℂ) * (f J z + wedge (dbarRho ψ z) (u · z) J))
        2 (volume.restrict U)) ∧
      IsWeakDbar U (fun J z ↦ (Real.exp (ψ z) : ℂ) * u J z)
        (fun J z ↦ (Real.exp (ψ z) : ℂ) * (f J z + wedge (dbarRho ψ z) (u · z) J)) := by
  set ζ : (Fin n → ℂ) → ℂ := fun z ↦ (Real.exp (ψ z) : ℂ) with ζ_def
  have hζ : ContDiffOn ℝ ∞ ζ U := Complex.ofRealCLM.contDiff.comp_contDiffOn hψ.exp
  have hζB : ∀ z ∈ U, ‖ζ z‖ ≤ Real.exp B := fun z hz ↦ by
    rw [ζ_def, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (hBψ z hz)
  have hb (j : Fin n) : ContinuousOn (fun z ↦ dbarRho ψ z j) U :=
    (contDiffOn_dzbar (m := 0) hU (Complex.ofRealCLM.contDiff.comp_contDiffOn hψ)
      (by simp)).continuousOn
  have hw (J : Finset (Fin n)) :
      MemLp (fun z ↦ wedge (dbarRho ψ z) (u · z) J) 2 (volume.restrict U) := by
    refine memLp_finsetSum J fun j _ ↦
      memLp_bdd_mul hU (continuousOn_const.mul (hb j)) (C := ‖sgn j J‖ * B) (fun z hz ↦ ?_) (hu _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hdψ z hz j) (norm_nonneg _)
  refine ⟨fun J ↦ memLp_bdd_mul hU hζ.continuousOn hζB (hu J),
    fun J ↦ memLp_bdd_mul hU hζ.continuousOn hζB ((hf J).add (hw J)), ?_⟩
  refine (hud.contDiffOn_mul hU (fun J ↦ locallyIntegrableOn_of_memLp_two (hu J))
    (fun J ↦ locallyIntegrableOn_of_memLp_two (hf J)) hζ).congr_ae
    (fun _ ↦ Filter.EventuallyEq.rfl) fun J ↦ ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have hd (j : Fin n) : dzbar j ζ z = ζ z * dbarRho ψ z j :=
    dzbar_ofReal_comp (Real.hasDerivAt_exp (ψ z))
      ((hψ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  change ζ z * f J z + wedge (dzbar · ζ z) (u · z) J = ζ z * (f J z + wedge _ (u · z) J)
  simp only [hd, wedge, mul_add, mul_sum]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)

/-- **The estimate of Donnelly and Fefferman.** -/
theorem exists_isWeakDbar_of_levi_add (hU : IsPshExhaustion U Ψ) (hφ : ContDiffOn ℝ 2 φ U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {B : ℝ} (hBφ : ∀ z ∈ U, |φ z| ≤ B) (hBψ : ∀ z ∈ U, |ψ z| ≤ B)
    (hdψ : ∀ z ∈ U, ∀ j, ‖dbarRho ψ z j‖ ≤ B)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκ : ∀ z ∈ U, ∀ v, normSum (contract (star (dbarRho ψ z)) v) ≤ κ * levi (φ + ψ) z v)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) {H : (Fin n → ℂ) → ℝ} (hH0 : ∀ z ∈ U, 0 ≤ H z)
    (hHi : IntegrableOn H U)
    (hH : ∀ z ∈ U, ∀ v, ‖∑ J, f J z * conj (v J)‖ ^ 2 ≤ H z * levi (φ + ψ) z v) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict U)) ∧ IsWeakDbar U u f ∧
      ∫ z in U, normSum (u · z) * Real.exp (ψ z - φ z) ≤
        ((1 - √κ) ^ 2)⁻¹ * ∫ z in U, H z * Real.exp (ψ z - φ z) := by
  have hUo := hU.isOpen
  have hk0 : 0 < √κ := Real.sqrt_pos.2 hκ0
  have hk1 : √κ < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact hκ1
  have hW : ContDiffOn ℝ 2 (φ + ψ) U := hφ.add (hψ.of_le (WithTop.coe_le_coe.2 le_top))
  have hWB : ∀ z ∈ U, |(φ + ψ) z| ≤ B + B := fun z hz ↦
    (abs_add_le _ _).trans (add_le_add (hBφ z hz) (hBψ z hz))
  have hW0 : ∀ z ∈ U, ∀ v, 0 ≤ levi (φ + ψ) z v := fun z hz v ↦
    nonneg_of_mul_nonneg_right ((normSum_nonneg _).trans (hκ z hz v)) hκ0
  obtain ⟨u0, hu0q, hu0, hu0d, -⟩ :=
    exists_isWeakDbar_of_levi hU hW hWB hW0 hfq hf hfc hH0 hHi hH one_pos
  obtain ⟨u, huq, hu, hud, horth⟩ :=
    exists_minimal_isWeakDbar hUo hφ.continuousOn hBφ hu0q hu0 hu0d
  refine ⟨u, huq, hu, hud, ?_⟩
  obtain ⟨hv, hF, hvd⟩ := isWeakDbar_exp_mul hUo hψ hBψ hdψ hf hu hud
  set F : Form n := fun J z ↦ (Real.exp (ψ z) : ℂ) * (f J z + wedge (dbarRho ψ z) (u · z) J)
    with F_def
  have hFq : IsDegree (q + 1) F := fun J hJ ↦ by
    funext z
    have h1 : wedge (dbarRho ψ z) (u · z) J = 0 := sum_eq_zero fun j hj ↦ by
      have h2 : #(J.erase j) ≠ q := by have := card_erase_add_one hj; omega
      simp only [huq _ h2, Pi.zero_apply, mul_zero]
    simp only [F_def, hfq J hJ, h1, Pi.zero_apply, add_zero, mul_zero]
  set HF : (Fin n → ℂ) → ℝ := fun z ↦
    Real.exp (ψ z) ^ 2 * (H z / (1 - √κ) + √κ * normSum (u · z)) with HF_def
  have hHF0 : ∀ z ∈ U, 0 ≤ HF z := fun z hz ↦ mul_nonneg (sq_nonneg _)
    (add_nonneg (div_nonneg (hH0 z hz) (sub_pos.2 hk1).le)
      (mul_nonneg hk0.le (normSum_nonneg _)))
  have hHFi : IntegrableOn HF U := by
    refine integrableOn_bdd_mul hUo (hψ.continuousOn.rexp.pow 2) (C := Real.exp B ^ 2)
      (fun z hz ↦ ?_) ((hHi.div_const _).add ((integrableOn_normSum hu).const_mul _))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.2 ((le_abs_self _).trans (hBψ z hz))) 2
  have hHF : ∀ z ∈ U, ∀ v, ‖∑ J, F J z * conj (v J)‖ ^ 2 ≤ HF z * levi (φ + ψ) z v :=
    fun z hz v ↦ sq_norm_pairing_add_wedge_le hκ0 hκ1 (hH z hz v) (hκ z hz v)
  have hc : ContinuousOn (fun z ↦ Real.exp (ψ z - φ z)) U :=
    (hψ.continuousOn.sub hφ.continuousOn).rexp
  have hcB : ∀ z ∈ U, ‖Real.exp (ψ z - φ z)‖ ≤ Real.exp (B + B) := fun z hz ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [(abs_le.1 (hBψ z hz)).2, (abs_le.1 (hBφ z hz)).1]
  have hiX : IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (ψ z - φ z)) U := by
    simpa only [mul_comm] using integrableOn_bdd_mul hUo hc hcB (integrableOn_normSum hu)
  have hiY : IntegrableOn (fun z ↦ H z * Real.exp (ψ z - φ z)) U := by
    simpa only [mul_comm] using integrableOn_bdd_mul hUo hc hcB hHi
  have hHFint : ∫ z in U, HF z * Real.exp (-(φ + ψ) z) =
      (∫ z in U, H z * Real.exp (ψ z - φ z)) / (1 - √κ) +
        √κ * ∫ z in U, normSum (u · z) * Real.exp (ψ z - φ z) := by
    rw [← integral_div, ← integral_const_mul, ← integral_add (hiY.div_const _) (hiX.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have h1 : Real.exp (ψ z - φ z) = Real.exp (ψ z) ^ 2 * Real.exp (-(φ + ψ) z) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Pi.add_apply]; ring_nf
    simp only [HF_def, h1]
    ring
  refine le_of_forall_le_one_add_mul
    (setIntegral_nonneg hUo.measurableSet fun z _ ↦
      mul_nonneg (normSum_nonneg _) (Real.exp_pos _).le)
    (setIntegral_nonneg hUo.measurableSet fun z hz ↦ mul_nonneg (hH0 z hz) (Real.exp_pos _).le)
    hk0.le hk1 fun δ hδ ↦ ?_
  obtain ⟨w, hwq, hw, hwd, hwle⟩ := exists_isWeakDbar_of_levi hU hW hWB hW0 hFq hF
    hvd.isWeakDbar_zero hHF0 hHFi hHF hδ
  rw [hHFint] at hwle
  refine le_trans ?_ hwle
  set g : Form n := fun J z ↦ w J z - (Real.exp (ψ z) : ℂ) * u J z with g_def
  have hg (J) : MemLp (g J) 2 (volume.restrict U) := (hw J).sub (hv J)
  have hgq : IsDegree q g := fun J hJ ↦ by
    funext z
    simp only [g_def, hwq J hJ, huq J hJ, Pi.zero_apply, mul_zero, sub_zero]
  have hloc {a : Form n} (ha : ∀ J, MemLp (a J) 2 (volume.restrict U)) (J) :
      LocallyIntegrableOn (a J) U := locallyIntegrableOn_of_memLp_two (ha J)
  have hgc : IsWeakDbar U g 0 := by
    have h1 := hwd.sub hUo hvd (hloc hw) (hloc hF) (hloc hv) (hloc hF)
    rwa [sub_self F] at h1
  exact integral_normSum_le_of_orthogonal hUo hφ.continuousOn hψ.continuousOn hBφ hBψ hu hg
    (fun J z ↦ by simp only [g_def, add_sub_cancel]) hw (horth g hgq hg hgc)

end CH
