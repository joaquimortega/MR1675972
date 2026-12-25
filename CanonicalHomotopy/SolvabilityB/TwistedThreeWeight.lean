/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
-/
module

public import CanonicalHomotopy.SolvabilityB.CutoffEstimate
public import CanonicalHomotopy.SolvabilityB.Twist
import CanonicalHomotopy.Solvability.ThreeWeight

/-!
# The twisted Morrey–Kohn estimate for a fixed level of the exhaustion

For a twist `τ`, `A` (`IsTwist`) and weights `χ`, `ψ` with a sequence of cut-offs
(`IsCutoffWeights`), a closed form `g` whose adjoint `ϑ_χ g` is that of a test form satisfies
`c ∫ |g|² e^{-(χ + ψ)} ≤ 2 ∫ (τ + A) |ϑ_χ g|² e^{-(χ + ψ)}` (module M15, part A, section 3;
see `blueprint/M15_Twisted.md`). The degree of `g` is at least `1`.

The construction of the weights and the integrated inequality follow the method of
`exists_weak_dbar_three_weight_two_region` of the repository google-deepmind/formal-papers (The
Formal Papers Authors, Apache 2.0 license; commit da9b15a), file
`PaperLib/Analysis/SeveralComplexVariables/DbarNeumannCompactness/WeightedDbarSolvability.lean`,
in the form of `CanonicalHomotopy/Solvability/ThreeWeight.lean`.
-/

@[expose] public noncomputable section

open Complex Finset Filter MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Topology

namespace CH.Twisted

variable {n q : ℕ} {U : Set (Fin n → ℂ)} {τ A χ ψ Ψ : (Fin n → ℂ) → ℝ} {c e M B : ℝ}
  {z : Fin n → ℂ} {g h : Finset (Fin n) → (Fin n → ℂ) → ℂ}

/-! ### The weights -/

/-- Two weights `ψ ≤ χ` on `U` and a sequence of cut-offs `η_m → 1`: the curvature of `χ` absorbs
`4M |∂ψ|²`, and `e^{-ψ}` makes the gradients of the cut-offs small. -/
structure IsCutoffWeights (U : Set (Fin n → ℂ)) (M : ℝ) (χ ψ : (Fin n → ℂ) → ℝ)
    (η : ℕ → (Fin n → ℂ) → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 χ U
  contDiffOn_right : ContDiffOn ℝ 2 ψ U
  nonneg : ∀ z ∈ U, 0 ≤ ψ z
  le : ∀ z ∈ U, ψ z ≤ χ z
  levi_nonneg : ∀ z ∈ U, ∀ w : Fin n → ℂ, 0 ≤ (leviForm ψ z w w).re
  levi_ge : ∀ z ∈ U, ∀ w : Fin n → ℂ,
    4 * M * (∑ j, ‖wderivC (fun y ↦ (ψ y : ℂ)) j z‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 ≤
      (leviForm χ z w w).re
  cutoff_contDiff : ∀ m, ContDiff ℝ ∞ (η m)
  cutoff_mem : ∀ m z, 0 ≤ η m z ∧ η m z ≤ 1
  cutoff_compact : ∀ m, HasCompactSupport (η m)
  cutoff_tsupport : ∀ m, tsupport (η m) ⊆ U
  cutoff_tendsto : ∀ z ∈ U, Tendsto (fun m ↦ η m z) atTop (𝓝 1)
  cutoff_grad : ∀ (m : ℕ) (z), Real.exp (-ψ z) * gradSq (η m) z ≤ ((m : ℝ) + 1)⁻¹

theorem exp_neg_mul_le_inv {x G S L : ℝ} (hG : G ≤ S) (hS : 0 ≤ S) (hL : 0 < L)
    (hx : Real.log ((S + 1) * L) ≤ x) : Real.exp (-x) * G ≤ L⁻¹ := by
  have hD : 0 < (S + 1) * L := by positivity
  have h1 : Real.exp (-x) ≤ ((S + 1) * L)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hD ((Real.log_le_iff_le_exp hD).1 hx)
  calc Real.exp (-x) * G ≤ Real.exp (-x) * (S + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
    _ ≤ ((S + 1) * L)⁻¹ * (S + 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = L⁻¹ := by
        have : S + 1 ≠ 0 := by linarith
        field_simp

/-- The weights and the cut-offs for a level `k` of a strictly plurisubharmonic exhaustion. -/
theorem exists_isCutoffWeights (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hΨ_levi : ∀ z ∈ U, ∀ w : Fin n → ℂ, ∑ j, ‖w j‖ ^ 2 ≤ (leviForm Ψ z w w).re)
    (hΨ_cpt : ∀ m : ℕ, IsCompact {z ∈ U | Ψ z ≤ (m : ℝ)}) (hM : 0 ≤ M) (k : ℕ) :
    ∃ (χ ψ : (Fin n → ℂ) → ℝ) (η : ℕ → (Fin n → ℂ) → ℝ), IsCutoffWeights U M χ ψ η ∧
      ∀ z ∈ U, Ψ z ≤ k → χ z = 0 ∧ ψ z = 0 := by
  obtain ⟨η₀, S, hsm, h01, hone, hcpt, hts, hS0, hS⟩ :=
    ThreeWeight.exists_cutoff_seq hU hΨ.continuousOn hΨ_cpt
  obtain ⟨γ, r, R⟩ := ThreeWeight.exists_ramps hU hΨ hΨ_cpt S (b := 2 * M) (by positivity) k
  have low (ρ : ℝ → ℝ) (h1 : ContDiff ℝ ∞ ρ) (h2 : ∀ t, 0 ≤ ρ t ∧ 0 ≤ deriv ρ t ∧
      0 ≤ iteratedDeriv 2 ρ t) (z) (hz : z ∈ U) (w : Fin n → ℂ) :
      deriv ρ (Ψ z) * ∑ j, ‖w j‖ ^ 2 ≤ (leviForm (fun z ↦ ρ (Ψ z)) z w w).re :=
    (mul_le_mul_of_nonneg_left (hΨ_levi z hz w) (h2 (Ψ z)).2.1).trans
      (re_leviForm_comp_real_ge ((h1.of_le (by simp)).contDiffAt)
        ((hΨ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)) (h2 (Ψ z)).2.2 w)
  refine ⟨fun z ↦ r (Ψ z), fun z ↦ γ (Ψ z), fun m ↦ η₀ (k + m + 2),
    { contDiffOn := (R.r_smooth.comp_contDiffOn hΨ).of_le (by simp)
      contDiffOn_right := (R.γ_smooth.comp_contDiffOn hΨ).of_le (by simp)
      nonneg := fun z _ ↦ (R.γ_pos _).1
      le := fun z _ ↦ R.le _
      levi_nonneg := fun z hz w ↦ (mul_nonneg (R.γ_pos _).2.1 (by positivity)).trans
        (low γ R.γ_smooth R.γ_pos z hz w)
      levi_ge := fun z hz w ↦ ?_
      cutoff_contDiff := fun m ↦ hsm _
      cutoff_mem := fun m ↦ h01 _
      cutoff_compact := fun m ↦ hcpt _
      cutoff_tsupport := fun m ↦ (hts _).trans fun _ h ↦ h.1
      cutoff_tendsto := fun z hz ↦ ?_
      cutoff_grad := fun m z ↦ ?_ }, fun z _ hk ↦ ⟨R.r_zero _ hk, R.γ_zero _ (by linarith)⟩⟩
  · refine le_trans ?_ (low r R.r_smooth R.r_pos z hz w)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_of_eq_of_le ?_ (R.grad z hz)
    ring
  · obtain ⟨N, hN⟩ := exists_nat_ge (Ψ z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    refine ((hone (k + m + 2) z ⟨hz, ?_⟩).self_of_nhds).symm
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · by_cases hzS : z ∈ tsupport (η₀ (k + m + 2))
    swap
    · rw [gradSq_eq_zero hzS, mul_zero]; positivity
    have hzU := (hts _ hzS).1
    rcases le_or_gt (Ψ z) ((k + m + 2 : ℕ) : ℝ) with hle | hgt
    · rw [gradSq_eq_zero_of_eventuallyEq (b := 1) (hone (k + m + 2) z ⟨hzU, hle⟩), mul_zero]
      positivity
    have hγ := R.γ_ge m (Ψ z) (by push_cast at hgt; linarith)
    refine (exp_neg_mul_le_inv (hS (k + m + 2) z) (hS0 _) (by positivity) hγ).trans ?_
    exact inv_anti₀ (by positivity) (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-! ### The pointwise inequality -/

/-- The weight of the twisted estimate: `e^{-twWeight} = τ e^{-(χ + ψ)}`. -/
def twWeight (χ ψ τ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ := χ z + (ψ z - Real.log (τ z))

/-- The adjoint for the weight `twWeight χ ψ τ` of a form `g` with `ϑ_χ g = h`. -/
def twTheta (ψ τ : (Fin n → ℂ) → ℝ) (h g : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin n → ℂ) : ℂ :=
  h K z + ∑ j ∈ univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
    wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z * g (insert j K) z

theorem exp_neg_twWeight (hτ : 0 < τ z) :
    Real.exp (-twWeight χ ψ τ z) = τ z * Real.exp (-(χ z + ψ z)) := by
  rw [twWeight, show -(χ z + (ψ z - Real.log (τ z))) = Real.log (τ z) + -(χ z + ψ z) by ring,
    Real.exp_add, Real.exp_log hτ]

theorem contDiffOn_twWeight (hT : IsTwist U τ A c e M B) (hχ : ContDiffOn ℝ 2 χ U)
    (hψ : ContDiffOn ℝ 2 ψ U) : ContDiffOn ℝ 2 (twWeight χ ψ τ) U := by
  exact hχ.add (hψ.sub (hT.contDiffOn.log fun z hz ↦ (hT.pos z hz).ne'))

theorem hasWeakDelBarAdjOn_twTheta (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    (hχ : ContDiffOn ℝ 2 χ U) (hψ : ContDiffOn ℝ 2 ψ U)
    (hadj : HasWeakDelBarAdjOn (piMeasure n) U χ q g h) :
    HasWeakDelBarAdjOn (piMeasure n) U (twWeight χ ψ τ) q g (twTheta ψ τ h g) := by
  exact hasWeakDelBarAdjOn_add_weight hU hχ.continuousOn (ψ := fun z ↦ ψ z - Real.log (τ z))
    (hψ.sub (hT.contDiffOn.log fun z hz ↦ (hT.pos z hz).ne')) hadj

/-- The Levi form of `χ + ψ - log τ`. -/
theorem re_leviForm_twWeight (hχ : ContDiffAt ℝ 2 χ z) (hψ : ContDiffAt ℝ 2 ψ z)
    (hτ : ContDiffAt ℝ 2 τ z) (hτ0 : 0 < τ z) (w : Fin n → ℂ) :
    (leviForm (twWeight χ ψ τ) z w w).re = (leviForm χ z w w).re + (leviForm ψ z w w).re -
      (leviForm τ z w w).re / τ z +
        ‖∑ j, wderivC (fun y ↦ (τ y : ℂ)) j z * w j‖ ^ 2 / τ z ^ 2 := by
  have e : twWeight χ ψ τ = χ + (ψ + -(fun y ↦ Real.log (τ y))) := by
    funext y
    simp [twWeight, sub_eq_add_neg]
  have hl : ContDiffAt ℝ 2 (fun y ↦ Real.log (τ y)) z := hτ.log hτ0.ne'
  have h2 : iteratedDeriv 2 Real.log (τ z) = -(τ z ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
    exact deriv_inv
  have h23 : ContDiffAt ℝ 2 (ψ + -fun y ↦ Real.log (τ y)) z := hψ.add hl.neg
  have h3 : ContDiffAt ℝ 2 (-fun y ↦ Real.log (τ y)) z := hl.neg
  rw [e, TauCeti.leviForm_add hχ h23, TauCeti.leviForm_add hψ h3, TauCeti.leviForm_neg]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Complex.add_re, Complex.neg_re]
  rw [re_leviForm_comp (κ := Real.log) (Real.contDiffAt_log.2 hτ0.ne') hτ w, Real.deriv_log, h2]
  ring

/-- `twTheta = h + (∂ψ)⌟g - τ⁻¹ (∂τ)⌟g`. -/
theorem twTheta_eq (hψ : DifferentiableAt ℝ ψ z) (hτ : DifferentiableAt ℝ τ z) (hτ0 : 0 < τ z)
    (K : Finset (Fin n)) :
    twTheta ψ τ h g K z =
      h K z + ∑ j, wderivC (fun y ↦ (ψ y : ℂ)) j z * signedFormSlice g K z j -
        (∑ j, wderivC (fun y ↦ (τ y : ℂ)) j z * signedFormSlice g K z j) / (τ z : ℂ) := by
  have hlog : DifferentiableAt ℝ (fun y ↦ Real.log (τ y)) z := hτ.log hτ0.ne'
  have hd (j : Fin n) : wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z =
      wderivC (fun y ↦ (ψ y : ℂ)) j z - wderivC (fun y ↦ (τ y : ℂ)) j z / (τ z : ℂ) := by
    have e : (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) =
        (fun y ↦ (ψ y : ℂ)) - fun y ↦ (Real.log (τ y) : ℂ) := by
      funext y
      simp
    have h1 : wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z =
        wderivC (fun y ↦ (ψ y : ℂ)) j z - wderivC (fun y ↦ (Real.log (τ y) : ℂ)) j z := by
      rw [wderivC_def, e, TauCeti.wirtingerDeriv_sub
        (g₁ := fun y ↦ (ψ y : ℂ)) (g₂ := fun y ↦ (Real.log (τ y) : ℂ))
        (Complex.ofRealCLM.differentiableAt.comp z hψ)
        (Complex.ofRealCLM.differentiableAt.comp z hlog)]
      rfl
    rw [h1, wderivC_ofReal_comp_real (r := Real.log) (Real.differentiableAt_log hτ0.ne') hτ j,
      Real.deriv_log]
    push_cast
    ring
  have hs : ∑ j ∈ univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z * g (insert j K) z =
      ∑ j, wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z * signedFormSlice g K z j := by
    symm
    rw [← sum_subset (subset_univ (univ \ K)) (fun j _ hj ↦ by
      have hjK : j ∈ K := by
        by_contra h
        exact hj (mem_sdiff.2 ⟨mem_univ _, h⟩)
      simp [hjK])]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [signedFormSlice_def, ite_eq_right (mem_sdiff.1 hj).2]
    ring
  rw [twTheta, hs]
  simp only [hd, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div]
  ring

/-- The algebra of the twisted estimate: `X = (∂τ)⌟g`, `Y = (∂ψ)⌟g`, `S = |g|²`, `P = |∂ψ|²`, and
`l₁`, `l₂`, `l₃` are the Levi forms of `χ`, `ψ`, `τ`. -/
theorem twist_scalar_ineq {t a S P l₁ l₂ l₃ : ℝ} {x y v : ℂ} (ht : 0 < t) (ha : 0 < a)
    (he : 0 < e) (he1 : e ≤ 1 / 3) (hS : 0 ≤ S) (hP : 0 ≤ P) (hta : t + a ≤ M * t)
    (hy : ‖y‖ ^ 2 ≤ P * S) (h₁ : 4 * M * P * S ≤ l₁) (h₂ : 0 ≤ l₂)
    (h₃ : c * S + ((1 + e) / a + e / t) * ‖x‖ ^ 2 ≤ -l₃) :
    c * S + (1 + e) * (t * ‖v + y - x / (t : ℂ)‖ ^ 2) ≤
      t * (l₁ + l₂ - l₃ / t + ‖x‖ ^ 2 / t ^ 2) + 2 * ((t + a) * ‖v‖ ^ 2) := by
  have h1 := norm_sub_sq_le_eps (a := v + y) (b := x / (t : ℂ)) (ε := a / t) (div_pos ha ht)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_pow] at h1
  have h2 : ‖v + y‖ ^ 2 ≤ 3 / 2 * ‖v‖ ^ 2 + 3 * ‖y‖ ^ 2 := by
    have := norm_sub_sq_le_eps (a := v) (b := -y) (ε := 1 / 2) (by norm_num)
    rw [sub_neg_eq_add, norm_neg] at this
    norm_num at this
    linarith
  have h3 : t * ‖v + y - x / (t : ℂ)‖ ^ 2 ≤
      (t + a) * ‖v + y‖ ^ 2 + (‖x‖ ^ 2 / t + ‖x‖ ^ 2 / a) := by
    refine (mul_le_mul_of_nonneg_left h1 ht.le).trans_eq ?_
    field_simp
  have h4 : (1 + e) * ‖v + y‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 4 * ‖y‖ ^ 2 := by
    refine (mul_le_mul (show 1 + e ≤ 4 / 3 by linarith) h2 (sq_nonneg _) (by norm_num)).trans_eq ?_
    ring
  have h5 : 4 * ((t + a) * ‖y‖ ^ 2) ≤ t * l₁ := by
    have h6 : (t + a) * ‖y‖ ^ 2 ≤ M * t * (P * S) :=
      (mul_le_mul_of_nonneg_left hy (by linarith)).trans
        (mul_le_mul_of_nonneg_right hta (mul_nonneg hP hS))
    have h7 := mul_le_mul_of_nonneg_left h₁ ht.le
    linear_combination 4 * h6 + h7
  have h8 : t * (l₁ + l₂ - l₃ / t + ‖x‖ ^ 2 / t ^ 2) = t * l₁ + t * l₂ - l₃ + ‖x‖ ^ 2 / t := by
    field_simp
  have h9 : ((1 + e) / a + e / t) * ‖x‖ ^ 2 =
      (1 + e) * (‖x‖ ^ 2 / a) + e * (‖x‖ ^ 2 / t) := by ring
  have h10 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + e by linarith)
  have h11 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ t + a by linarith)
  have h12 := mul_nonneg ht.le h₂
  rw [h8]
  linear_combination h10 + h11 + h5 + h₃ + h12 + h9

/-- **The pointwise twisted inequality**, for one multi-index `K`. -/
theorem twisted_pointwise (hU : IsOpen U) (hT : IsTwist U τ A c e M B) {η : ℕ → (Fin n → ℂ) → ℝ}
    (hW : IsCutoffWeights U M χ ψ η) (hz : z ∈ U) (K : Finset (Fin n)) :
    c * ∑ j, ‖signedFormSlice g K z j‖ ^ 2 + (1 + e) * (τ z * ‖twTheta ψ τ h g K z‖ ^ 2) ≤
      τ z * (leviForm (twWeight χ ψ τ) z (signedFormSlice g K z) (signedFormSlice g K z)).re +
        2 * ((τ z + A z) * ‖h K z‖ ^ 2) := by
  have hn := hU.mem_nhds hz
  have h1 := hW.contDiffOn.contDiffAt hn
  have h2 := hW.contDiffOn_right.contDiffAt hn
  have h3 := hT.contDiffOn.contDiffAt hn
  rw [re_leviForm_twWeight h1 h2 h3 (hT.pos z hz),
    twTheta_eq (h2.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num))
      (hT.pos z hz)]
  exact twist_scalar_ineq (hT.pos z hz) (hT.pos_right z hz) hT.e_pos hT.e_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (hT.add_le z hz)
    (by simpa using norm_sum_sign_sq_le univ (fun _ ↦ 0)
          (fun j ↦ wderivC (fun y ↦ (ψ y : ℂ)) j z) (signedFormSlice g K z))
    (hW.levi_ge z hz _) (hW.levi_nonneg z hz _) (hT.curvature z hz _)

/-- `|g|² ≤ ∑_K ∑_j |g_{jK}|²` in degrees at least `1`. -/
theorem degSq_le_sum_slice (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    degSq (q + 1) g z ≤
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)), ∑ j, ‖signedFormSlice g K z j‖ ^ 2 := by
  let v : Finset (Fin n) → ℂ := fun J ↦ if #J = q + 1 then g J z else 0
  have h1 (K : Finset (Fin n)) (hK : #K = q) : slice v K = signedFormSlice g K z := by
    funext j
    rw [signedFormSlice_def, slice]
    split_ifs with hj
    · rfl
    simp only [v, ite_eq_left (show #(insert j K) = q + 1 by rw [card_insert_of_notMem hj, hK])]
    rfl
  have h0 (K : Finset (Fin n)) (hK : #K ≠ q) (j : Fin n) : slice v K j = 0 := by
    rw [slice]
    split_ifs with hj
    · rfl
    simp only [v, ite_eq_right (show #(insert j K) ≠ q + 1 by rw [card_insert_of_notMem hj]; omega),
      mul_zero]
  calc degSq (q + 1) g z
      ≤ ∑ J ∈ powersetCard (q + 1) (univ : Finset (Fin n)), (#J : ℝ) * ‖v J‖ ^ 2 := by
        refine sum_le_sum fun J hJ ↦ ?_
        have hc := (mem_powersetCard.1 hJ).2
        simp only [v, ite_eq_left hc]
        exact le_mul_of_one_le_left (sq_nonneg _) (by rw [hc]; simp)
    _ ≤ ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
    _ = ∑ K, ∑ j, ‖slice v K j‖ ^ 2 := (sum_normSq_slice v).symm
    _ = ∑ K ∈ powersetCard q (univ : Finset (Fin n)), ∑ j, ‖signedFormSlice g K z j‖ ^ 2 := by
        symm
        refine sum_subset_zero_on_sdiff (subset_univ _) (fun K hK ↦ ?_) fun K hK ↦ ?_
        · have hK' : #K ≠ q := fun hc ↦
            (mem_sdiff.1 hK).2 (mem_powersetCard.2 ⟨subset_univ _, hc⟩)
          simp [h0 K hK']
        · simp only [h1 K (mem_powersetCard.1 hK).2]

/-! ### The estimate with one cut-off -/

theorem memL2Loc_twTheta (hU : IsOpen U) (hT : IsTwist U τ A c e M B) (hψ : ContDiffOn ℝ 2 ψ U)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hh : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), ContinuousOn (h K) U)
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
    MemL2Loc U (twTheta ψ τ h g K) := by
  have hφ : ContDiffOn ℝ 1 (fun y ↦ ψ y - Real.log (τ y)) U :=
    (hψ.sub (hT.contDiffOn.log fun z hz ↦ (hT.pos z hz).ne')).of_le (by norm_num)
  exact (MemL2Loc.of_continuousOn (hh K hK)).add <| MemL2Loc.sum
    (F := fun j z ↦ (-1 : ℂ) ^ #{i ∈ K | i < j} *
      wderivC (fun y ↦ ((ψ y - Real.log (τ y) : ℝ) : ℂ)) j z * g (insert j K) z)
    fun j hj ↦ (hg (insert j K) (insert_mem_powersetCard hK (mem_sdiff.1 hj).2)).continuousOn_mul
      (continuousOn_const.mul (continuousOn_wderivC hU hφ j))

/-- The left side of the twisted estimate with a cut-off is integrable. -/
theorem integrable_cutoff_sum_slice {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) (m : ℕ) :
    Integrable (fun z ↦ η m z ^ 2 * (∑ j, ‖signedFormSlice g K z j‖ ^ 2) *
      Real.exp (-(χ z + ψ z))) (piMeasure n) := by
  refine (integrable_finsetSum univ fun j _ ↦ (memL2Loc_slice hg hK j).integrable_mul_sq
    (hW.cutoff_compact m) (hW.cutoff_tsupport m)
    (w := fun z ↦ η m z ^ 2 * Real.exp (-(χ z + ψ z))) ?_ fun z hz ↦ ?_).congr
    (.of_forall fun z ↦ ?_)
  · exact ((hW.cutoff_contDiff m).continuous.pow 2).continuousOn.mul
      ((Real.continuous_exp.comp_continuousOn (hW.contDiffOn.continuousOn.add
        hW.contDiffOn_right.continuousOn).neg).mono (hW.cutoff_tsupport m))
  · simp [image_eq_zero_of_notMem_tsupport hz]
  · simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring

/-- The other integrands of the estimate with one cut-off are integrable. -/
theorem integrable_cutoff_twTheta (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hh : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), ContinuousOn (h K) U)
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) (m : ℕ) :
    Integrable (fun z ↦ η m z ^ 2 * ‖twTheta ψ τ h g K z‖ ^ 2 * Real.exp (-twWeight χ ψ τ z))
        (piMeasure n) ∧
      Integrable (fun z ↦ η m z ^ 2 *
        (leviForm (twWeight χ ψ τ) z (signedFormSlice g K z) (signedFormSlice g K z)).re *
          Real.exp (-twWeight χ ψ τ z)) (piMeasure n) ∧
      Integrable (fun z ↦ η m z ^ 2 * ((τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))))
        (piMeasure n) := by
  have hc := hW.cutoff_compact m
  have hs := hW.cutoff_tsupport m
  have hη0 (z) (hz : z ∉ tsupport (η m)) : η m z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hηc := (hW.cutoff_contDiff m).continuous
  have hω : ContinuousOn (fun z ↦ Real.exp (-(χ z + ψ z))) U :=
    Real.continuous_exp.comp_continuousOn
      (hW.contDiffOn.continuousOn.add hW.contDiffOn_right.continuousOn).neg
  have hE : ContinuousOn (fun z ↦ Real.exp (-twWeight χ ψ τ z)) U :=
    Real.continuous_exp.comp_continuousOn
      (contDiffOn_twWeight hT hW.contDiffOn hW.contDiffOn_right).continuousOn.neg
  have hF2 : Integrable (fun z ↦ η m z ^ 2 * ‖twTheta ψ τ h g K z‖ ^ 2 *
      Real.exp (-twWeight χ ψ τ z)) (piMeasure n) :=
    ((memL2Loc_twTheta hU hT hW.contDiffOn_right hg hh hK).integrable_mul_sq hc hs
      (w := fun z ↦ η m z ^ 2 * Real.exp (-twWeight χ ψ τ z))
      ((hηc.pow 2).continuousOn.mul (hE.mono hs)) fun z hz ↦ by simp [hη0 z hz]).congr
      (.of_forall fun z ↦ by ring)
  have hF3 : Integrable (fun z ↦ η m z ^ 2 *
      (leviForm (twWeight χ ψ τ) z (signedFormSlice g K z) (signedFormSlice g K z)).re *
      Real.exp (-twWeight χ ψ τ z)) (piMeasure n) :=
    (integrable_mul_leviForm hU (contDiffOn_twWeight hT hW.contDiffOn hW.contDiffOn_right) hg hc hs
      (w := fun z ↦ η m z ^ 2 * Real.exp (-twWeight χ ψ τ z))
      ((hηc.pow 2).continuousOn.mul (hE.mono hs)) (fun z hz ↦ by simp [hη0 z hz]) hK).congr
      (.of_forall fun z ↦ by ring)
  have hF4 : Integrable (fun z ↦ η m z ^ 2 * ((τ z + A z) * ‖h K z‖ ^ 2 *
      Real.exp (-(χ z + ψ z)))) (piMeasure n) :=
    ((MemL2Loc.of_continuousOn (hh K hK)).integrable_mul_sq hc hs
      (w := fun z ↦ η m z ^ 2 * ((τ z + A z) * Real.exp (-(χ z + ψ z))))
      ((hηc.pow 2).continuousOn.mul (((hT.contDiffOn.continuousOn.add hT.continuousOn).mul
        hω).mono hs)) fun z hz ↦ by simp [hη0 z hz]).congr (.of_forall fun z ↦ by ring)
  exact ⟨hF2, hF3, hF4⟩

/-- The integrated pointwise inequality, for one multi-index `K` and one cut-off. -/
theorem twisted_integral_slice (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hh : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), ContinuousOn (h K) U)
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n)))
    (hhi : IntegrableOn (fun z ↦ (τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))) U
      (piMeasure n)) (m : ℕ) :
    c * ∫ z, η m z ^ 2 * (∑ j, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-(χ z + ψ z))
          ∂(piMeasure n) +
        (1 + e) * ∫ z, η m z ^ 2 * ‖twTheta ψ τ h g K z‖ ^ 2 * Real.exp (-twWeight χ ψ τ z)
          ∂(piMeasure n) ≤
      ∫ z, η m z ^ 2 *
          (leviForm (twWeight χ ψ τ) z (signedFormSlice g K z) (signedFormSlice g K z)).re *
          Real.exp (-twWeight χ ψ τ z) ∂(piMeasure n) +
        2 * ∫ z in U, (τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))
          ∂(piMeasure n) := by
  have hs := hW.cutoff_tsupport m
  have hη0 (z) (hz : z ∉ tsupport (η m)) : η m z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hF1 := integrable_cutoff_sum_slice hW hg hK m
  obtain ⟨hF2, hF3, hF4⟩ := integrable_cutoff_twTheta hU hT hW hg hh hK m
  have h4 : ∫ z, η m z ^ 2 * ((τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z)))
      ∂(piMeasure n) ≤ ∫ z in U, (τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))
        ∂(piMeasure n) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      fun z hz ↦ by simp [hη0 z fun h ↦ hz (hs h)]]
    refine setIntegral_mono_on hF4.integrableOn hhi hU.measurableSet fun z hz ↦ ?_
    have := (hT.pos z hz).le; have := (hT.pos_right z hz).le
    exact mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (hW.cutoff_mem m z).1 (hW.cutoff_mem m z).2)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h4 zero_le_two) _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hF1.const_mul _) (hF2.const_mul _), ← integral_add hF3 (hF4.const_mul _)]
  refine integral_mono ((hF1.const_mul _).add (hF2.const_mul _)) (hF3.add (hF4.const_mul _))
    fun z ↦ ?_
  dsimp only
  by_cases hz : z ∈ U
  swap
  · simp [hη0 z fun h ↦ hz (hs h)]
  have hp := mul_le_mul_of_nonneg_left (twisted_pointwise (g := g) (h := h) hU hT hW hz K)
    (by positivity : 0 ≤ η m z ^ 2 * Real.exp (-(χ z + ψ z)))
  rw [exp_neg_twWeight (hT.pos z hz)]
  linarith

/-- The twisted estimate with the cut-off `η m`. -/
theorem twisted_cutoff_estimate (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hh : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), ContinuousOn (h K) U)
    (hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0)
    (hadj : HasWeakDelBarAdjOn (piMeasure n) U χ q g h)
    (hhi : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), IntegrableOn
      (fun z ↦ (τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))) U (piMeasure n)) (m : ℕ) :
    c * ∫ z, η m z ^ 2 * degSq (q + 1) g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) ≤
      2 * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, (τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) +
        (1 + e⁻¹) * (2 ^ (n + 1) * n) * (B *
          ∫ z, gradSq (η m) z * degSq (q + 1) g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n)) := by
  have hc := hW.cutoff_compact m
  have hs := hW.cutoff_tsupport m
  have h1 := cutoff_estimate hU (contDiffOn_twWeight hT hW.contDiffOn hW.contDiffOn_right) hg
    (fun K hK ↦ memL2Loc_twTheta hU hT hW.contDiffOn_right hg hh hK) hcl
    (hasWeakDelBarAdjOn_twTheta hU hT hW.contDiffOn hW.contDiffOn_right hadj)
    (hW.cutoff_contDiff m) hc hs hT.e_pos
  have h2 := sum_le_sum fun K hK ↦ twisted_integral_slice hU hT hW hg hh hK (hhi K hK) m
  simp only [sum_add_distrib, ← mul_sum] at h2
  have hF1 : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), Integrable (fun z ↦ η m z ^ 2 *
      (∑ j, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-(χ z + ψ z))) (piMeasure n) := by
    exact fun K hK ↦ integrable_cutoff_sum_slice hW hg hK m
  have h3 : ∫ z, η m z ^ 2 * degSq (q + 1) g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) ≤
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)), ∫ z, η m z ^ 2 *
        (∑ j, ‖signedFormSlice g K z j‖ ^ 2) * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) := by
    rw [← integral_finsetSum _ hF1]
    refine integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
      (degSq_nonneg _ _ _)) (Real.exp_nonneg _)) (integrable_finsetSum _ hF1)
      (.of_forall fun z ↦ ?_)
    dsimp only
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (degSq_le_sum_slice g z)
      (sq_nonneg _)) (Real.exp_nonneg _)
  have h4 : ∫ z, gradSq (η m) z * degSq (q + 1) g z * Real.exp (-twWeight χ ψ τ z)
      ∂(piMeasure n) ≤ B * ∫ z, gradSq (η m) z * degSq (q + 1) g z * Real.exp (-(χ z + ψ z))
      ∂(piMeasure n) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (mul_nonneg (gradSq_nonneg _ _)
      (degSq_nonneg _ _ _)) (Real.exp_nonneg _))
      ((integrable_gradSq_mul_degSq (Φ := fun z ↦ χ z + ψ z) hg (hW.cutoff_contDiff m) hc hs
        (hW.contDiffOn.continuousOn.add hW.contDiffOn_right.continuousOn)).const_mul B)
      (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ U
    · rw [exp_neg_twWeight (hT.pos z hz)]
      have := mul_nonneg (mul_nonneg (gradSq_nonneg (η m) z) (degSq_nonneg (q + 1) g z))
        (Real.exp_nonneg (-(χ z + ψ z)))
      nlinarith [hT.le z hz]
    · simp [gradSq_eq_zero fun h ↦ hz (hs h)]
  have hC : 0 ≤ (1 + e⁻¹) * (2 ^ (n + 1) * (n : ℝ)) := by have := hT.e_pos; positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hC
  have h6 := mul_le_mul_of_nonneg_left h3 hT.c_pos.le
  linarith

/-! ### The limit -/

/-- `ϑ_φ` of a test form is continuous with compact support in `U`. -/
theorem weightedDelBarAdj_properties (hU : IsOpen U) (hχ : ContDiffOn ℝ 2 χ U)
    (α : c2CompactFormsOn U (q + 1)) {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
    Continuous (weightedDelBarAdj χ α.val K) ∧ HasCompactSupport (weightedDelBarAdj χ α.val K) ∧
      tsupport (weightedDelBarAdj χ α.val K) ⊆ U := by
  let S : Set (Fin n → ℂ) := ⋃ j ∈ Finset.univ \ K, tsupport (α.val (insert j K))
  have hmem (j) (hj : j ∈ Finset.univ \ K) := insert_mem_powersetCard hK (Finset.mem_sdiff.1 hj).2
  have hS_cpt : IsCompact S :=
    (Finset.univ \ K).isCompact_biUnion fun j hj ↦ (α.property _ (hmem j hj)).2.1
  have hS_sub : S ⊆ U := iUnion₂_subset fun j hj ↦ (α.property _ (hmem j hj)).2.2
  have hts : tsupport (weightedDelBarAdj χ α.val K) ⊆ S := by
    simpa only [S, one_mul] using
      ThreeWeight.tsupport_theta_subset α.val K hS_cpt.isClosed (fun _ ↦ 1) χ
  have hcontOn : ContinuousOn (weightedDelBarAdj χ α.val K) U := by
    rw [funext (weightedDelBarAdj_def χ α.val K)]
    refine (continuousOn_finsetSum _ fun j hj ↦ ?_).neg
    exact continuousOn_const.mul
      ((contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hχ
        ((α.property _ (hmem j hj)).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn)
  refine ⟨continuous_iff_continuousAt.2 fun z ↦ ?_,
    hS_cpt.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hS_sub⟩
  by_cases hz : z ∈ S
  · exact hcontOn.continuousAt (hU.mem_nhds (hS_sub hz))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun hm ↦ hz (hts hm))] with y hy
    exact hy.symm

theorem integrableOn_twist_adj (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    (hχ : ContDiffOn ℝ 2 χ U) (hψ : ContDiffOn ℝ 2 ψ U) (α : c2CompactFormsOn U (q + 1))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
    IntegrableOn (fun z ↦ (τ z + A z) * ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
      Real.exp (-(χ z + ψ z))) U (piMeasure n) := by
  obtain ⟨hc, hs, ht⟩ := weightedDelBarAdj_properties hU hχ α hK
  have hcont : ContinuousOn (fun z ↦ (τ z + A z) * ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
      Real.exp (-(χ z + ψ z))) U :=
    ((hT.contDiffOn.continuousOn.add hT.continuousOn).mul (hc.norm.pow 2).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hχ.continuousOn.add hψ.continuousOn).neg)
  refine (((integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1
    ((hcont.mono ht).integrableOn_compact hs))).integrableOn
  by_contra h
  exact hz (by simp [image_eq_zero_of_notMem_tsupport h])

theorem integrableOn_degSq (hU : IsOpen U) (hχ : ContinuousOn χ U) {p : ℕ}
    (hg : ∀ I ∈ powersetCard p (univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator χ))) :
    IntegrableOn (fun z ↦ degSq p g z * Real.exp (-χ z)) U (piMeasure n) := by
  simp only [degSq, sum_mul]
  exact integrable_finsetSum _ fun I hI ↦ (integrableOn_exp_neg_iff_indicator_open hU).2
    ((memLp_two_expWeightMeasure_iff
      (measurable_indicator_of_continuousOn_open hU hχ)).1 (hg I hI)).2

theorem integrableOn_degSq_add (hU : IsOpen U) (hχ : ContinuousOn χ U) (hψ : ContinuousOn ψ U)
    (hψ0 : ∀ z ∈ U, 0 ≤ ψ z) {p : ℕ}
    (hg : ∀ I ∈ powersetCard p (univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator χ))) :
    IntegrableOn (fun z ↦ degSq p g z * Real.exp (-(χ z + ψ z))) U (piMeasure n) := by
  have h := integrableOn_degSq hU hχ hg
  refine Integrable.mono' h ((h.aestronglyMeasurable.mul
    ((Real.continuous_exp.comp_continuousOn hψ.neg).aestronglyMeasurable
      hU.measurableSet)).congr (.of_forall fun z ↦ ?_))
    ((ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_))
  · simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply]
    rw [mul_assoc, ← Real.exp_add, neg_add]
  · rw [Real.norm_of_nonneg (mul_nonneg (degSq_nonneg _ _ _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hψ0 z hz]))
      (degSq_nonneg _ _ _)

/-- The error term tends to `0`. -/
theorem integral_gradSq_le {η : ℕ → (Fin n → ℂ) → ℝ}
    (hW : IsCutoffWeights U M χ ψ η)
    (hg : IntegrableOn (fun z ↦ degSq (q + 1) g z * Real.exp (-χ z)) U (piMeasure n)) (m : ℕ) :
    ∫ z, gradSq (η m) z * degSq (q + 1) g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) ≤
      ((m : ℝ) + 1)⁻¹ * ∫ z in U, degSq (q + 1) g z * Real.exp (-χ z) ∂(piMeasure n) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun z hz ↦ by
    simp [gradSq_eq_zero fun h ↦ hz (hW.cutoff_tsupport m h)], ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg (mul_nonneg (gradSq_nonneg _ _)
      (degSq_nonneg _ _ _)) (Real.exp_nonneg _)) (hg.const_mul _) (.of_forall fun z ↦ ?_)
  have h1 := mul_le_mul_of_nonneg_right (hW.cutoff_grad m z)
    (mul_nonneg (degSq_nonneg (q + 1) g z) (Real.exp_nonneg (-χ z)))
  dsimp only
  rw [neg_add, Real.exp_add]
  linarith

theorem tendsto_integral_cutoff (hU : IsOpen U) {η : ℕ → (Fin n → ℂ) → ℝ}
    (hW : IsCutoffWeights U M χ ψ η) {G : (Fin n → ℂ) → ℝ} (hG : IntegrableOn G U (piMeasure n)) :
    Tendsto (fun m ↦ ∫ z, η m z ^ 2 * G z ∂(piMeasure n)) atTop
      (𝓝 (∫ z in U, G z ∂(piMeasure n))) := by
  have e (m : ℕ) : ∫ z, η m z ^ 2 * G z ∂(piMeasure n) =
      ∫ z in U, η m z ^ 2 * G z ∂(piMeasure n) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hW.cutoff_tsupport m h)]).symm
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖G z‖)
    (fun m ↦ ((hW.cutoff_contDiff m).continuous.pow 2).aestronglyMeasurable.mul
      hG.aestronglyMeasurable) hG.norm (fun m ↦ .of_forall fun z ↦ ?_)
    ((ae_restrict_mem hU.measurableSet).mono fun z hz ↦ ?_)
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (hW.cutoff_mem m z).1 (hW.cutoff_mem m z).2)
  · simpa using ((hW.cutoff_tendsto z hz).pow 2).mul_const (G z)

/-- **The twisted Morrey–Kohn estimate** for a closed form `g` with the adjoint of a test form. -/
theorem twisted_apriori (hU : IsOpen U) (hT : IsTwist U τ A c e M B) {η : ℕ → (Fin n → ℂ) → ℝ}
    (hW : IsCutoffWeights U M χ ψ η) (α : c2CompactFormsOn U (q + 1))
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
      MemLp (g I) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator χ)))
    (hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0)
    (hadj : HasWeakDelBarAdjOn (piMeasure n) U χ q g (weightedDelBarAdj χ α.val)) :
    c * ∫ z in U, degSq (q + 1) g z * Real.exp (-(χ z + ψ z)) ∂(piMeasure n) ≤
      2 * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z in U, (τ z + A z) * ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
          Real.exp (-(χ z + ψ z)) ∂(piMeasure n) := by
  have hχc := hW.contDiffOn.continuousOn
  have hψc := hW.contDiffOn_right.continuousOn
  set H := ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z in U, (τ z + A z) * ‖weightedDelBarAdj χ α.val K z‖ ^ 2 *
          Real.exp (-(χ z + ψ z)) ∂(piMeasure n)
  set I₁ := ∫ z in U, degSq (q + 1) g z * Real.exp (-χ z) ∂(piMeasure n)
  have hm (m : ℕ) : c * ∫ z, η m z ^ 2 * (degSq (q + 1) g z * Real.exp (-(χ z + ψ z)))
      ∂(piMeasure n) ≤ 2 * H +
        (1 + e⁻¹) * (2 ^ (n + 1) * n) * (B * (((m : ℝ) + 1)⁻¹ * I₁)) := by
    have h1 := twisted_cutoff_estimate hU hT hW (fun I hI ↦ MemL2Loc.of_weighted hU hχc (hg I hI))
      (fun K hK ↦ (weightedDelBarAdj_properties hU hW.contDiffOn α hK).1.continuousOn) hcl hadj
      (fun K hK ↦ integrableOn_twist_adj hU hT hW.contDiffOn hW.contDiffOn_right α hK) m
    have h2 := integral_gradSq_le hW (integrableOn_degSq hU hχc hg) m
    have hC : 0 ≤ (1 + e⁻¹) * (2 ^ (n + 1) * (n : ℝ)) := by have := hT.e_pos; positivity
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hT.B_nonneg) hC
    simp only [← mul_assoc (_ ^ 2)]
    exact h1.trans (add_le_add_right h3 _)
  have hl := (tendsto_integral_cutoff hU hW
    (integrableOn_degSq_add hU hχc hψc hW.nonneg hg)).const_mul c
  have hr : Tendsto (fun m : ℕ ↦ 2 * H + (1 + e⁻¹) * (2 ^ (n + 1) * n) *
      (B * (((m : ℝ) + 1)⁻¹ * I₁))) atTop (𝓝 (2 * H)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const I₁ |>.const_mul B
      |>.const_mul ((1 + e⁻¹) * (2 ^ (n + 1) * n)) |>.const_add (2 * H)
    simpa [one_div] using this
  exact le_of_tendsto_of_tendsto' hl hr hm

end CH.Twisted
