/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundMollifier
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection

/-!
# The Morrey–Kohn inequality with a cut-off function

For a closed form `g`, locally in `L²`, with `ϑ_Φ g = θ` locally in `L²`, and a cut-off `η`:
`∫ η² L(Φ)(g) e^{-Φ} ≤ (1 + e) ∫ η² |θ|² e^{-Φ} + C_e ∫ |∇η|² |g|² e^{-Φ}` (module M15, part A,
section 2; see `blueprint/M15_Twisted.md`). It is `Complex.cutoff_compound_hormander_estimate` with
the two error terms estimated, for any weight `Φ` of class `C²`.

Some short steps are from `CompoundApriori.lean` in `PaperLib/Analysis/SeveralComplexVariablesDbar`
(repository google-deepmind/formal-papers, commit da9b15a).
-/

@[expose] public noncomputable section

open Complex Finset MeasureTheory Set TauCeti
open scoped ComplexConjugate ContDiff Topology

namespace CH.Twisted

variable {n q : ℕ} {U K₀ : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}

/-! ### Functions that are square integrable on compact sets -/

/-- `f` is square integrable on the compact subsets of `U`. -/
def MemL2Loc (U : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp f 2 ((piMeasure n).restrict K)

theorem MemL2Loc.zero : MemL2Loc U 0 := fun _ _ _ ↦ MemLp.zero

theorem MemL2Loc.continuousOn_mul (hf : MemL2Loc U f) {a : (Fin n → ℂ) → ℂ}
    (ha : ContinuousOn a U) : MemL2Loc U fun z ↦ a z * f z := by
  intro K hKU hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  refine MemLp.of_le_mul (c := C) (hf K hKU hK)
    (((ha.mono hKU).aestronglyMeasurable hK.measurableSet).mul (hf K hKU hK).aestronglyMeasurable)
    ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun z hz ↦ ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)

theorem MemL2Loc.of_continuousOn (hf : ContinuousOn f U) : MemL2Loc U f := by
  have h1 : MemL2Loc U fun _ ↦ (1 : ℂ) := fun K _ hK ↦ by
    have : IsFiniteMeasure ((piMeasure n).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact memLp_const 1
  simpa using h1.continuousOn_mul hf

theorem MemL2Loc.add {g : (Fin n → ℂ) → ℂ} (hf : MemL2Loc U f) (hg : MemL2Loc U g) :
    MemL2Loc U fun z ↦ f z + g z := by
  exact fun K hKU hK ↦ (hf K hKU hK).add (hg K hKU hK)

theorem MemL2Loc.sum {s : Finset (Fin n)} {F : Fin n → (Fin n → ℂ) → ℂ}
    (hF : ∀ j ∈ s, MemL2Loc U (F j)) : MemL2Loc U fun z ↦ ∑ j ∈ s, F j z := by
  exact fun K hKU hK ↦ memLp_finsetSum s fun j hj ↦ hF j hj K hKU hK

/-- Weighted `L²` on an open set, for a weight continuous on it, is contained in `L²_loc`. -/
theorem MemL2Loc.of_weighted (hU : IsOpen U) {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U)
    (hf : MemLp f 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    MemL2Loc U f := by
  intro K hKU hK
  have hfm := measurable_indicator_of_continuousOn_open hU hφ
  have h := (memLp_two_expWeightMeasure_iff hfm).1 hf
  have hm := h.1.mono_measure (Measure.restrict_mono (μ := piMeasure n) hKU le_rfl)
  have h2 := (integrableOn_exp_neg_iff_indicator_open hU).2 h.2
  have h3 := IntegrableOn.continuousOn_mul (g := fun z ↦ Real.exp (φ z))
    (Real.continuous_exp.comp_continuousOn (hφ.mono hKU)) (h2.mono_set hKU) hK
  refine (memLp_two_iff_integrable_sq_norm hm).2 (h3.congr (.of_forall fun z ↦ ?_))
  dsimp only
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The derivatives `∂_j` of a real `C¹` function are continuous. -/
theorem continuousOn_wderivC (hU : IsOpen U) {a : (Fin n → ℂ) → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (j : Fin n) : ContinuousOn (fun z ↦ wderivC (fun y ↦ (a y : ℂ)) j z) U := by
  have hdf : ContinuousOn (fderiv ℝ (fun y ↦ (a y : ℂ))) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).continuousOn_fderiv_of_isOpen hU le_rfl
  simp only [wderivC_def, wirtingerDeriv_apply]
  exact ((hdf.clm_apply continuousOn_const).sub
    ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- The integrability used for all terms with a cut-off. -/
theorem MemL2Loc.integrable_mul_sq (hf : MemL2Loc U f) (hK : IsCompact K₀) (hKU : K₀ ⊆ U)
    {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w K₀) (hw0 : ∀ z ∉ K₀, w z = 0) :
    Integrable (fun z ↦ w z * ‖f z‖ ^ 2) (piMeasure n) := by
  have h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) K₀ (piMeasure n) :=
    (memLp_two_iff_integrable_sq_norm (hf K₀ hKU hK).aestronglyMeasurable).1 (hf K₀ hKU hK)
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1
    (IntegrableOn.continuousOn_mul hw h hK)
  by_contra hz'
  exact hz (by simp [hw0 z hz'])

theorem insert_mem_powersetCard {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (univ : Finset (Fin n))) {j : Fin n} (hj : j ∉ K) :
    insert j K ∈ powersetCard (q + 1) (univ : Finset (Fin n)) := by
  rw [mem_powersetCard] at hK ⊢
  exact ⟨subset_univ _, by rw [card_insert_of_notMem hj, hK.2]⟩

/-- The components of the slices of an `L²_loc` form are in `L²_loc`. -/
theorem memL2Loc_slice {g : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) (j : Fin n) :
    MemL2Loc U fun z ↦ signedFormSlice g K z j := by
  by_cases hj : j ∈ K
  · have : (fun z ↦ signedFormSlice g K z j) = 0 := funext fun z ↦ by
      simp [signedFormSlice_of_mem, hj]
    rw [this]
    exact MemL2Loc.zero
  · simp only [signedFormSlice_of_notMem, hj, not_false_eq_true]
    exact (hg _ (insert_mem_powersetCard hK hj)).continuousOn_mul
      (a := fun _ ↦ (-1 : ℂ) ^ (K.filter (· < j)).card) continuousOn_const

/-- The Levi form of a `C²` function on an `L²_loc` form, times a cut-off, is integrable. -/
theorem integrable_mul_leviForm (hU : IsOpen U) {Φ : (Fin n → ℂ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    {g : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hK : IsCompact K₀) (hKU : K₀ ⊆ U) {w : (Fin n → ℂ) → ℝ} (hw : ContinuousOn w K₀)
    (hw0 : ∀ z ∉ K₀, w z = 0) {K : Finset (Fin n)}
    (hKq : K ∈ powersetCard q (univ : Finset (Fin n))) :
    Integrable (fun z ↦ w z * (leviForm Φ z (signedFormSlice g K z)
      (signedFormSlice g K z)).re) (piMeasure n) := by
  have h := integrableOn_re_leviForm_signedFormSlice hU hK hKU hΦ hw
    (fun I hI ↦ hg I hI K₀ hKU hK) hKq
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1
    (h.congr (.of_forall fun z ↦ mul_comm _ _))
  by_contra hz'
  exact hz (by simp [hw0 z hz'])

/-- The Levi form on the slices of a form multiplied by a real function. -/
theorem re_leviForm_slice_mul (Φ η : (Fin n → ℂ) → ℝ) (g : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin n → ℂ) :
    (leviForm Φ z (signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z)
      (signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z)).re =
      η z ^ 2 * (leviForm Φ z (signedFormSlice g K z) (signedFormSlice g K z)).re := by
  have h1 : signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z =
      (η z : ℂ) • signedFormSlice g K z := by
    ext j
    by_cases hj : j ∈ K
    · simp [hj]
    · simp [hj]
      ring
  rw [h1, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-! ### The two error terms -/

/-- `∑_j (|∂̄_j η|² + |∂_j η|²)`. -/
def gradSq (η : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  ∑ j, (‖dbarC (fun w ↦ (η w : ℂ)) j z‖ ^ 2 + ‖wderivC (fun w ↦ (η w : ℂ)) j z‖ ^ 2)

/-- `∑_I |g_I|²` over the indices of length `p`. -/
def degSq (p : ℕ) (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℝ :=
  ∑ I ∈ powersetCard p (univ : Finset (Fin n)), ‖g I z‖ ^ 2

variable {η : (Fin n → ℂ) → ℝ} {g θ : Finset (Fin n) → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}

theorem gradSq_nonneg (η : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : 0 ≤ gradSq η z :=
  sum_nonneg fun _ _ ↦ by positivity

theorem degSq_nonneg (p : ℕ) (g : Finset (Fin n) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    0 ≤ degSq p g z :=
  sum_nonneg fun _ _ ↦ by positivity

theorem continuous_gradSq (hη : ContDiff ℝ ∞ η) : Continuous (gradSq η) := by
  have h1 : ContDiff ℝ 1 fun w ↦ (η w : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hη.of_le (by exact WithTop.coe_le_coe.2 le_top))
  unfold gradSq
  refine continuous_finsetSum _ fun j _ ↦ ?_
  simp only [dbarC_def, wderivC_def]
  exact ((continuous_conjWirtingerDeriv_c1 h1 (Pi.single j 1)).norm.pow 2).add
    ((continuous_wirtingerDeriv_c1 h1 (Pi.single j 1)).norm.pow 2)

theorem gradSq_eq_zero_of_eventuallyEq {b : ℝ} (h : η =ᶠ[𝓝 z] fun _ ↦ b) : gradSq η z = 0 := by
  have h' : (fun w ↦ (η w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (b : ℂ) :=
    h.mono fun w hw ↦ by simp [hw]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [dbarC_def, wderivC_def, h'.conjWirtingerDeriv_eq, h'.wirtingerDeriv_eq,
    conjWirtingerDeriv_apply, wirtingerDeriv_apply]
  simp

theorem gradSq_eq_zero (hz : z ∉ tsupport η) : gradSq η z = 0 :=
  gradSq_eq_zero_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)

/-- Cauchy–Schwarz for the sums with signs. -/
theorem norm_sum_sign_sq_le (s : Finset (Fin n)) (k : Fin n → ℕ) (a b : Fin n → ℂ) :
    ‖∑ j ∈ s, (-1 : ℂ) ^ k j * a j * b j‖ ^ 2 ≤
      (∑ j ∈ s, ‖a j‖ ^ 2) * ∑ j ∈ s, ‖b j‖ ^ 2 := by
  have h : ‖∑ j ∈ s, (-1 : ℂ) ^ k j * a j * b j‖ ≤ ∑ j ∈ s, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The term `∂̄η ∧ g`. -/
theorem norm_curl_sq_le {M : Finset (Fin n)}
    (hM : M ∈ powersetCard (q + 2) (univ : Finset (Fin n))) :
    ‖∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
        conjWirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 ≤
      n * (gradSq η z * degSq (q + 1) g z) := by
  refine (norm_sum_sign_sq_le M _ (fun j ↦
    conjWirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1))
    (fun j ↦ g (M.erase j) z)).trans ?_
  have h1 : ∑ j ∈ M, ‖conjWirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1)‖ ^ 2 ≤
      gradSq η z := by
    refine (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (sum_le_sum fun j _ ↦ ?_)
    rw [dbarC_def]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ∑ j ∈ M, ‖g (M.erase j) z‖ ^ 2 ≤ n * degSq (q + 1) g z := by
    have h3 : ∀ j ∈ M, ‖g (M.erase j) z‖ ^ 2 ≤ degSq (q + 1) g z := fun j hj ↦ by
      have hm : M.erase j ∈ powersetCard (q + 1) (univ : Finset (Fin n)) := by
        rw [mem_powersetCard] at hM ⊢
        refine ⟨subset_univ _, ?_⟩
        rw [card_erase_of_mem hj, hM.2]
        omega
      exact single_le_sum (f := fun I ↦ ‖g I z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hm
    refine (sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (degSq_nonneg _ _ _)
    exact_mod_cast (card_le_univ M).trans_eq (Fintype.card_fin n)
  refine (mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ sq_nonneg _) (gradSq_nonneg _ _)).trans_eq ?_
  ring

/-- The term `∂η ⌟ g`. -/
theorem norm_div_sq_le {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
    ‖∑ j ∈ univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 ≤
      n * (gradSq η z * degSq (q + 1) g z) := by
  refine (norm_sum_sign_sq_le (univ \ K) _ (fun j ↦
    wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1))
    (fun j ↦ g (insert j K) z)).trans ?_
  have h1 : ∑ j ∈ univ \ K, ‖wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1)‖ ^ 2 ≤
      gradSq η z := by
    refine (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (sum_le_sum fun j _ ↦ ?_)
    rw [wderivC_def]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 : ∑ j ∈ univ \ K, ‖g (insert j K) z‖ ^ 2 ≤ n * degSq (q + 1) g z := by
    have h3 : ∀ j ∈ Finset.univ \ K, ‖g (insert j K) z‖ ^ 2 ≤ degSq (q + 1) g z := fun j hj ↦
      single_le_sum (f := fun I ↦ ‖g I z‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (insert_mem_powersetCard hK (mem_sdiff.1 hj).2)
    refine (sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (degSq_nonneg _ _ _)
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  refine (mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ sq_nonneg _) (gradSq_nonneg _ _)).trans_eq ?_
  ring

theorem integrable_gradSq_mul_degSq (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)),
    MemL2Loc U (g I)) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    {Φ : (Fin n → ℂ) → ℝ} (hΦ : ContinuousOn Φ U) :
    Integrable (fun z ↦ gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z)) (piMeasure n) := by
  have h (I) (hI : I ∈ powersetCard (q + 1) (univ : Finset (Fin n))) :
      Integrable (fun z ↦ gradSq η z * Real.exp (-Φ z) * ‖g I z‖ ^ 2) (piMeasure n) :=
    (hg I hI).integrable_mul_sq hηc hηU (w := fun z ↦ gradSq η z * Real.exp (-Φ z))
      ((continuous_gradSq hη).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hΦ.mono hηU).neg))
      (fun z hz ↦ by simp [gradSq_eq_zero hz])
  refine (integrable_finsetSum _ h).congr (.of_forall fun z ↦ ?_)
  simp only [degSq, mul_sum, sum_mul]
  exact sum_congr rfl fun I _ ↦ by ring

/-! ### The estimate -/

/-- The integral of the term with `∂̄η ∧ g`. -/
theorem sum_integral_curl_le {Φ : (Fin n → ℂ) → ℝ}
    (hint : Integrable (fun z ↦ gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z)) (piMeasure n)) :
    ∑ M ∈ powersetCard (q + 2) (univ : Finset (Fin n)),
        ∫ z, ‖(η z : ℂ) * (0 : Finset (Fin n) → (Fin n → ℂ) → ℂ) M z +
          ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            conjWirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
          Real.exp (-Φ z) ∂(piMeasure n) ≤
      2 ^ n * n * ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) := by
  set I0 := ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) with hI0
  have hI : 0 ≤ I0 := integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (gradSq_nonneg _ _) (degSq_nonneg _ _ _)) (Real.exp_nonneg _)
  refine (sum_le_card_nsmul _ _ (n * I0) fun M hM ↦ ?_).trans ?_
  · rw [hI0, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun z ↦ by positivity) (hint.const_mul _)
      (.of_forall fun z ↦ ?_)
    simp only [Pi.zero_apply, mul_zero, zero_add]
    refine (mul_le_mul_of_nonneg_right (norm_curl_sq_le hM) (Real.exp_nonneg _)).trans_eq ?_
    ring
  · rw [nsmul_eq_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg n.cast_nonneg hI)
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow n (q + 2)

/-- The integral of the term with `ηθ - ∂η ⌟ g`. -/
theorem sum_integral_div_le {Φ : (Fin n → ℂ) → ℝ} {e : ℝ} (he : 0 < e)
    (hθ : ∀ K ∈ powersetCard q (univ : Finset (Fin n)),
      Integrable (fun z ↦ η z ^ 2 * ‖θ K z‖ ^ 2 * Real.exp (-Φ z)) (piMeasure n))
    (hint : Integrable (fun z ↦ gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z)) (piMeasure n)) :
    ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z, ‖(η z : ℂ) * θ K z - ∑ j ∈ univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
          Real.exp (-Φ z) ∂(piMeasure n) ≤
      (1 + e) * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z, η z ^ 2 * ‖θ K z‖ ^ 2 * Real.exp (-Φ z) ∂(piMeasure n) +
        (1 + e⁻¹) * (2 ^ n * n) *
          ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) := by
  set I0 := ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) with hI0
  have hI : 0 ≤ I0 := integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (gradSq_nonneg _ _) (degSq_nonneg _ _ _)) (Real.exp_nonneg _)
  have : 0 < e⁻¹ := inv_pos.2 he
  have hK (K) (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
      ∫ z, ‖(η z : ℂ) * θ K z - ∑ j ∈ univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
          Real.exp (-Φ z) ∂(piMeasure n) ≤
        (1 + e) * ∫ z, η z ^ 2 * ‖θ K z‖ ^ 2 * Real.exp (-Φ z) ∂(piMeasure n) +
          (1 + e⁻¹) * n * I0 := by
    have hi1 := (hθ K hK).const_mul (1 + e)
    have hi2 := hint.const_mul ((1 + e⁻¹) * n)
    rw [hI0, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_mono_of_nonneg (.of_forall fun z ↦ by positivity) (hi1.add hi2)
      (.of_forall fun z ↦ ?_)
    have h1 : ‖(η z : ℂ) * θ K z‖ ^ 2 = η z ^ 2 * ‖θ K z‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 := (norm_sub_sq_le_eps (a := (η z : ℂ) * θ K z) (b := ∑ j ∈ Finset.univ \ K,
      (-1 : ℂ) ^ #{i ∈ K | i < j} * wirtingerDeriv (fun w ↦ (η w : ℂ)) z (Pi.single j 1) *
        g (insert j K) z) he).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (norm_div_sq_le (η := η) (g := g) (z := z) hK) (by positivity)))
    rw [h1] at h2
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-Φ z))).trans_eq ?_
    ring
  refine (sum_le_sum hK).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have h0 : (#(powersetCard q (univ : Finset (Fin n))) : ℝ) ≤ 2 ^ n := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow n q
  refine (mul_le_mul_of_nonneg_right h0 (by positivity)).trans_eq ?_
  ring

/-- **The Morrey–Kohn inequality with a cut-off**, for a closed form `g` and `θ = ϑ_Φ g`, both
locally in `L²`. -/
theorem cutoff_estimate (hU : IsOpen U) {Φ : (Fin n → ℂ) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hθ : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), MemL2Loc U (θ K))
    (hcl : HasWeakDelBarFormOn (piMeasure n) U (q + 1) g 0)
    (hadj : HasWeakDelBarAdjOn (piMeasure n) U Φ q g θ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    {e : ℝ} (he : 0 < e) :
    ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ∫ z, η z ^ 2 * (leviForm Φ z (signedFormSlice g K z) (signedFormSlice g K z)).re *
          Real.exp (-Φ z) ∂(piMeasure n) ≤
      (1 + e) * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z, η z ^ 2 * ‖θ K z‖ ^ 2 * Real.exp (-Φ z) ∂(piMeasure n) +
        (1 + e⁻¹) * (2 ^ (n + 1) * n) *
          ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) := by
  obtain ⟨V, hVo, hηV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hηc hU hηU
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hgV (I) (hI : I ∈ powersetCard (q + 1) (univ : Finset (Fin n))) :
      MemLp (g I) 2 ((piMeasure n).restrict V) :=
    (hg I hI (closure V) hVU hVc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hθV (K) (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
      MemLp (θ K) 2 ((piMeasure n).restrict V) :=
    (hθ K hK (closure V) hVU hVc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hcut := cutoff_compound_hormander_estimate (μ := piMeasure n) hVo (hΦ.mono hVU') q hgV
    (fun _ _ ↦ MemLp.zero) hθV (hcl.mono hVU') (hadj.mono hVU') hη hηc hηV
  dsimp only at hcut
  have hint := integrable_gradSq_mul_degSq hg hη hηc hηU hΦ.continuousOn
  have hθi (K) (hK : K ∈ powersetCard q (univ : Finset (Fin n))) :
      Integrable (fun z ↦ η z ^ 2 * ‖θ K z‖ ^ 2 * Real.exp (-Φ z)) (piMeasure n) := by
    refine ((hθ K hK).integrable_mul_sq hηc hηU (w := fun z ↦ η z ^ 2 * Real.exp (-Φ z))
      ?_ fun z hz ↦ ?_).congr (.of_forall fun z ↦ by ring)
    · exact (hη.continuous.pow 2).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn (hΦ.continuousOn.mono hηU).neg)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have h1 := sum_integral_curl_le hint
  have h2 := sum_integral_div_le he hθi hint
  simp only [re_leviForm_slice_mul] at hcut
  refine (hcut.trans (add_le_add h1 h2)).trans ?_
  have hI0 : 0 ≤ ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n) :=
    integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (gradSq_nonneg _ _) (degSq_nonneg _ _ _))
      (Real.exp_nonneg _)
  set I0 := ∫ z, gradSq η z * degSq (q + 1) g z * Real.exp (-Φ z) ∂(piMeasure n)
  have : 0 ≤ e⁻¹ * (2 ^ n * n * I0) := by positivity
  rw [pow_succ]
  nlinarith

end CH.Twisted
