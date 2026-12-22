/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint.Boundary

/-!
# The weak and the von Neumann adjoint

Density of test forms in `L²_α` and the identity of Proposition 3.4 for forms that are smooth up
to the boundary (module M02, part 4; see `blueprint/M02_Adjoint.md`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v : Form n} {D : Set (Fin n → ℂ)}

/-! ### Density of the test forms -/

theorem zero_ip (g : Form n) : ip ρ α (0 : Form n) g = 0 := by
  simpa using ip_smul_left (ρ := ρ) (α := α) 0 (0 : Form n) g

/-- A form in `L²_α` that is orthogonal to all test forms vanishes. -/
theorem ae_eq_zero_of_ip_isTest (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α u φ = 0) (J : Finset (Fin n)) :
    u J =ᵐ[volume.restrict (dom ρ)] 0 := by
  have hu' := hu.locallyIntegrableOn hρ
  have hw : IsWeakDbar (dom ρ) (0 : Form n) u := by
    intro ψ hψ K
    obtain ⟨g, hg, hgψ⟩ := exists_pairCoef_eq hρ α hψ K
    have h1 := h g hg
    rw [ip_eq, setIntegral_density_right hρ hu' hg] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (ipConst_pos n hα).ne')
    rw [sum_eq_single K (by intro L _ hL; simp [hgψ, hL]) (by simp)] at h2
    simpa [hgψ] using h2
  exact hw.ae_eq (isOpen_dom hρ) IsWeakDbar.zero hu'
    (fun _ ↦ locallyIntegrable_zero.locallyIntegrableOn _) J

theorem toL2_zero_form (hρ : IsDefining ρ) (h0 : MemL2 ρ α (0 : Form n)) : h0.toL2 hρ = 0 := by
  have key (f' : Form n) (hf' : MemL2 ρ α f') (h : f' = 0) : hf'.toL2 hρ = h0.toL2 hρ := by
    subst h; rfl
  rw [← key _ (h0.const_smul 0) (zero_smul ℂ _), toL2_const_smul hρ h0, zero_smul]

/-- The test forms in `L²_α`. -/
noncomputable def testSubmodule (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α) where
  carrier := {F | ∃ (φ : Form n) (hφ : ∀ J, IsTest (dom ρ) (φ J)),
    (MemL2.of_isTest hρ hφ).toL2 hρ = F}
  zero_mem' := ⟨0, fun _ ↦ IsTest.zero, toL2_zero_form hρ _⟩
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, fun J ↦ (hφ J).add (hψ J), toL2_add hρ _ _⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, fun J ↦ (hφ J).const_mul (isOpen_dom hρ) c, toL2_const_smul hρ _ c⟩

/-- Test forms are dense in `L²_α`. -/
theorem exists_isTest_approx (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) ∧
      (ip ρ α (u - φ) (u - φ)).re < ε := by
  have hperp : (testSubmodule hρ α)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro F hF
    obtain ⟨w, hw, rfl⟩ := exists_rep hρ hα F
    have h1 (J) := ae_eq_zero_of_ip_isTest hρ hα hw (fun φ hφ ↦ by
      rw [← inner_toL2 hρ hα hw (MemL2.of_isTest hρ hφ)]
      exact (Submodule.mem_orthogonal _ _).1 hF _ ⟨φ, hφ, rfl⟩) J
    have h2 : ip ρ α w w = 0 := by
      rw [ip_congr_ae (g := w) (g' := w) h1 fun _ ↦ Filter.EventuallyEq.rfl]
      exact zero_ip w
    have h3 := norm_toL2_sq hρ hα hw
    rw [h2] at h3
    have h4 : ‖hw.toL2 hρ‖ ^ 2 = 0 := by exact_mod_cast h3
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  have hdense : Dense (testSubmodule hρ α : Set (L2 ρ α)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2
      ((Submodule.topologicalClosure_eq_top_iff).2 hperp)
  obtain ⟨F, ⟨φ, hφ, rfl⟩, hF⟩ := hdense.exists_dist_lt (hu.toL2 hρ) (Real.sqrt_pos.2 hε)
  refine ⟨φ, hφ, ?_⟩
  have hφ2 := MemL2.of_isTest (α := α) hρ hφ
  rw [dist_eq_norm, ← toL2_sub hρ hu hφ2, ← sqrt_ip_self hρ hα (hu.sub hρ hφ2)] at hF
  exact (Real.sqrt_lt_sqrt_iff_of_pos hε).1 hF

/-- A bounded sequence in `L²_α` that converges on test forms converges weakly. -/
theorem tendsto_ip_of_bounded (hρ : IsDefining ρ) (hα : 0 < α) {w : ℕ → Form n}
    (hw : ∀ k, MemL2 ρ α (w k)) (hu : MemL2 ρ α u) {M : ℝ}
    (hM : ∀ k, (ip ρ α (w k) (w k)).re ≤ M)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) →
      Filter.Tendsto (fun k ↦ ip ρ α (w k) φ) Filter.atTop (𝓝 (ip ρ α u φ)))
    (hf : MemL2 ρ α f) :
    Filter.Tendsto (fun k ↦ ip ρ α (w k) f) Filter.atTop (𝓝 (ip ρ α u f)) := by
  set A := √M + √(ip ρ α u u).re + 1
  have hA : 0 < A := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, hφ, hφε⟩ := exists_isTest_approx hρ hα hf (ε := (ε / (2 * A)) ^ 2) (by positivity)
  have hφ2 := MemL2.of_isTest (α := α) hρ hφ
  have hd := hf.sub hρ hφ2
  have hs : √(ip ρ α (f - φ) (f - φ)).re ≤ ε / (2 * A) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hφε.le⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (h φ hφ)) (ε / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have e : ip ρ α (w k) f - ip ρ α u f = (ip ρ α (w k) φ - ip ρ α u φ) +
      (ip ρ α (w k) (f - φ) - ip ρ α u (f - φ)) := by
    rw [ip_sub_right hρ (hw k) hf hφ2, ip_sub_right hρ hu hf hφ2]; ring
  have h1 := hN k hk
  rw [dist_eq_norm] at h1 ⊢
  have h2 : ‖ip ρ α (w k) (f - φ)‖ ≤ √M * (ε / (2 * A)) :=
    (norm_ip_le hρ hα (hw k) hd).trans (mul_le_mul (Real.sqrt_le_sqrt (hM k)) hs
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h3 : ‖ip ρ α u (f - φ)‖ ≤ √(ip ρ α u u).re * (ε / (2 * A)) :=
    (norm_ip_le hρ hα hu hd).trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  have h4 : √M * (ε / (2 * A)) + √(ip ρ α u u).re * (ε / (2 * A)) < ε / 2 := by
    have h5 : A * (ε / (2 * A)) = ε / 2 := by field_simp
    have h6 : 0 < ε / (2 * A) := by positivity
    have h7 : √M + √(ip ρ α u u).re < A := lt_add_one _
    calc _ = (√M + √(ip ρ α u u).re) * (ε / (2 * A)) := by ring
      _ < A * (ε / (2 * A)) := mul_lt_mul_of_pos_right h7 h6
      _ = ε / 2 := h5
  rw [e]
  calc _ ≤ ‖ip ρ α (w k) φ - ip ρ α u φ‖ + ‖ip ρ α (w k) (f - φ) - ip ρ α u (f - φ)‖ :=
        norm_add_le _ _
    _ ≤ ‖ip ρ α (w k) φ - ip ρ α u φ‖ + (‖ip ρ α (w k) (f - φ)‖ + ‖ip ρ α u (f - φ)‖) := by
        gcongr; exact norm_sub_le _ _
    _ < ε := by linarith

/-! ### Forms smooth up to the boundary -/

/-- Test forms vanish near the boundary. -/
theorem exists_pos_forall_eq_zero (hρ : IsDefining ρ) {φ : Form n}
    (hφ : ∀ J, IsTest (dom ρ) (φ J)) :
    ∃ δ, 0 < δ ∧ ∀ z, -ρ z < δ → ∀ J, φ J z = 0 := by
  set K := ⋃ J, tsupport (φ J)
  have hK : IsCompact K := isCompact_iUnion fun J ↦ (hφ J).2.1
  have hKD : K ⊆ dom ρ := iUnion_subset fun J ↦ (hφ J).2.2
  have hmem (z J) (h : φ J z ≠ 0) : z ∈ K := mem_iUnion.2 ⟨J, subset_tsupport _ h⟩
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z _ J ↦ ?_⟩
    by_contra hz
    exact Set.notMem_empty z (h ▸ hmem z J hz)
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h hρ.contDiff.continuous.neg.continuousOn
    refine ⟨-ρ z₀, neg_pos.2 (hKD hz₀), fun z hz J ↦ ?_⟩
    by_contra hz'
    exact absurd hz (not_lt.2 (hmin (hmem z J hz')))

theorem tendsto_ip_left (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    {w : ℕ → Form n} {w₀ : Form n}
    (hm : ∀ k J, AEStronglyMeasurable (w k J) (volume.restrict (dom ρ)))
    {C : ℝ} (hb : ∀ k J, ∀ z ∈ dom ρ, ‖w k J z‖ ≤ C)
    (hw : ∀ J, ∀ z ∈ dom ρ, Filter.Tendsto (fun k ↦ w k J z) Filter.atTop (𝓝 (w₀ J z))) :
    Filter.Tendsto (fun k ↦ ip ρ α (w k) u) Filter.atTop (𝓝 (ip ρ α w₀ u)) := by
  have h := (Complex.continuous_conj.tendsto _).comp (tendsto_ip_right hρ hα hu hm hb hw)
  simpa only [Function.comp_def, ip_conj_symm hρ] using h

/-- `2ⁿ det β ⟨dz̄_I, dz̄_J⟩_β` is bounded on `D`. -/
theorem exists_norm_betaGram_le (hρ : IsDefining ρ) : ∃ K, 0 ≤ K ∧ ∀ z ∈ closure (dom ρ), ∀ I J,
    ‖2 ^ n * (betaMatrix ρ z).det * gramMatrix (betaMatrix ρ z)⁻¹ I J‖ ≤ K := by
  have hc (I J : Finset (Fin n)) : ContinuousOn
      (fun z ↦ 2 ^ n * (betaMatrix ρ z).det * gramMatrix (betaMatrix ρ z)⁻¹ I J)
      (closure (dom ρ)) := by
    intro z hz
    have hβ (j k) := (contDiffAt_betaMatrix (m := ∞)
      (hρ.contDiff.contDiffAt (x := z)) le_rfl j k)
    exact ((continuousAt_const.mul (contDiffAt_det hβ).continuousAt).mul
      (contDiffAt_gramMatrix (fun j k ↦ contDiffAt_inv_apply hβ (hρ.posDef z hz).det_pos.ne' j k)
        I J).continuousAt).continuousWithinAt
  choose K hK using fun I J ↦ (isCompact_closure_dom hρ).exists_bound_of_continuousOn (hc I J)
  refine ⟨∑ I, ∑ J, max (K I J) 0, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _,
    fun z hz I J ↦ ((hK I J z hz).trans (le_max_left _ 0)).trans ?_⟩
  exact (single_le_sum (f := fun J ↦ max (K I J) 0) (fun _ _ ↦ le_max_right _ _)
    (Finset.mem_univ J)).trans (single_le_sum (f := fun I ↦ ∑ J, max (K I J) 0)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ I))

theorem exists_norm_dbarRho_le (hρ : IsDefining ρ) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ closure (dom ρ), ∀ j, ‖dbarRho ρ z j‖ ≤ K := by
  have hc : Continuous fun z ↦ ∑ j, ‖dbarRho ρ z j‖ := continuous_finsetSum _ fun j _ ↦
    (contDiff_iff_contDiffAt.2 fun z ↦ contDiffAt_dbarRho (m := ∞)
      hρ.contDiff.contDiffAt le_rfl j).continuous.norm
  obtain ⟨K, hK⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z hz j ↦ le_max_of_le_left (le_trans ?_ (hK z hz))⟩
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact single_le_sum (f := fun j ↦ ‖dbarRho ρ z j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)

theorem norm_wedge_le {A C : ℝ} {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} (hA : 0 ≤ A)
    (ha : ∀ j, ‖a j‖ ≤ A) (hv : ∀ J, ‖v J‖ ≤ C) (J : Finset (Fin n)) :
    ‖wedge a v J‖ ≤ n * (A * C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hv ∅)
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ A * C) fun j _ ↦ ?_).trans ?_)
  · rw [norm_mul, norm_mul]
    have : ‖sgn j J‖ = 1 := by simp [sgn]
    rw [this, one_mul]
    exact mul_le_mul (ha j) (hv _) (norm_nonneg _) hA
  · rw [sum_const, nsmul_eq_mul]
    have : (#J : ℝ) ≤ n := by exact_mod_cast (card_le_univ J).trans (by simp)
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `|∂̄ρ∧u|²` is `O((-ρ)^α)` for bounded `u`: one power better than for a general form. -/
theorem exists_norm_density_wedge_le (hρ : IsDefining ρ) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ α, ∀ z ∈ dom ρ, ∀ E u : Form n, (∀ J, ‖u J z‖ ≤ C) →
      (∀ J, E J z = wedge (dbarRho ρ z) (u · z) J) →
        ‖density ρ α E E z‖ ≤ K * (-ρ z) ^ α := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_betaGram_le hρ
  obtain ⟨A, hA0, hA⟩ := exists_norm_dbarRho_le hρ
  refine ⟨∑ _I : Finset (Fin n), ∑ _J : Finset (Fin n), K * (n * (A * C)) ^ 2,
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity, fun α z hz E u hu hE ↦ ?_⟩
  have hz0 : 0 < -ρ z := neg_pos.2 hz
  have hE' : (E · z) = wedge (dbarRho ρ z) (u · z) := funext hE
  have hb (J) : ‖E J z‖ ≤ n * (A * C) := by
    rw [hE]; exact norm_wedge_le hA0 (hA z (subset_closure hz)) hu J
  have h0 : formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) (E · z))
      (wedge (dbarRho ρ z) (E · z)) = 0 := by
    rw [hE', wedge_self]; simp [formInner_eq_sum]
  have h1 : density ρ α E E z = (((-ρ z) ^ α : ℝ) : ℂ) * ∑ I, ∑ J,
      2 ^ n * (betaMatrix ρ z).det * gramMatrix (betaMatrix ρ z)⁻¹ I J *
        (E I z * conj (E J z)) := by
    have h2 : (-ρ z) ^ α = (-ρ z) ^ (α - 1) * -ρ z := by
      rw [← Real.rpow_add_one hz0.ne', sub_add_cancel]
    rw [density_eq hρ α E E hz, h0, add_zero, h2, formInner_eq_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
    push_cast; ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun I _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun J _ ↦ ?_))
  rw [norm_mul, norm_mul (E I z), RCLike.norm_conj, sq]
  exact mul_le_mul (hK z (subset_closure hz) I J)
    (mul_le_mul (hb I) (hb J) (norm_nonneg _) ((norm_nonneg _).trans (hb I)))
      (by positivity) hK0

theorem ip_self_re_le (α : ℝ) (hα : 0 < α) (f : Form n) :
    (ip ρ α f f).re ≤ ipConst n α * ‖∫ z in dom ρ, density ρ α f f z‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [ip_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ipConst_pos n hα).le]

/-- The commutator of `∂̄` with the cutoff is bounded in `L²_α` for `α ≥ 1`. -/
theorem exists_ip_commutator_le (hρ : IsDefining ρ) (hα : 1 ≤ α) (hu : SmoothUpTo ρ u) {A : ℝ}
    {η : ℝ → ℝ} (hη : ∀ s, |η s| ≤ A) (h1 : ∀ s < 1, η s = 0) (h2 : ∀ s, 2 < s → η s = 0) :
    ∃ M, ∀ k : ℕ, ∀ E : Form n, (∀ J, ∀ z ∈ dom ρ, E J z =
      (((k + 1) * η ((k + 1) * -ρ z) : ℝ) : ℂ) * wedge (dbarRho ρ z) (u · z) J) →
        (ip ρ α E E).re ≤ M := by
  have hα0 : 0 < α := by linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans (hη 0)
  obtain ⟨Cu, -, hCu⟩ := hu.exists_bound hρ
  obtain ⟨K, hK0, hK⟩ := exists_norm_density_wedge_le hρ (A * Cu)
  obtain ⟨V, hV⟩ := exists_volume_strip_le hρ
  refine ⟨ipConst n α * (K * 2 ^ α * V), fun k E hE ↦ ?_⟩
  refine (ip_self_re_le α hα0 E).trans (mul_le_mul_of_nonneg_left ?_ (ipConst_pos n hα0).le)
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  set S := {z | 1 / ((k : ℝ) + 1) ≤ -ρ z ∧ -ρ z ≤ 2 * (1 / ((k : ℝ) + 1))}
  have hS : S ⊆ dom ρ := fun z hz ↦ neg_pos.1 (lt_of_lt_of_le (by positivity) hz.1)
  have hz0 : ∀ z ∈ dom ρ \ S, density ρ α E E z = 0 := by
    rintro z ⟨hzD, hzS⟩
    have h3 : η ((k + 1) * -ρ z) = 0 := by
      rcases not_and_or.1 hzS with h | h
      · refine h1 _ ?_
        rw [not_le, lt_div_iff₀ hk] at h; linarith
      · refine h2 _ ?_
        rw [not_le, mul_one_div, div_lt_iff₀ hk] at h; linarith
    simp only [density_eq_sum, hE _ z hzD, h3]
    simp
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_dom hρ) hS hz0]
  have hSf : volume S < ⊤ := (measure_mono hS).trans_lt (volume_dom_lt_top hρ)
  have hb : ∀ z ∈ S, ‖density ρ α E E z‖ ≤
      (k + 1) ^ 2 * (K * (2 * (1 / ((k : ℝ) + 1))) ^ α) := by
    intro z hz
    have hzD := hS hz
    set F : Form n := fun J w ↦ wedge (dbarRho ρ w)
      (fun L ↦ ((η ((k + 1) * -ρ z) : ℝ) : ℂ) * u L z) J
    have hF : density ρ α E E z = (((k : ℝ) + 1 : ℝ) : ℂ) ^ 2 * density ρ α F F z := by
      have h3 (J) : E J z = (((k : ℝ) + 1 : ℝ) : ℂ) * F J z := by
        rw [hE J z hzD]
        have h4 : (fun L ↦ ((η ((k + 1) * -ρ z) : ℝ) : ℂ) * u L z) =
          ((η ((k + 1) * -ρ z) : ℝ) : ℂ) • (u · z) := rfl
        simp only [F]
        rw [h4, wedge_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
      simp only [density_eq_sum, h3, map_mul, Complex.conj_ofReal, mul_sum]
      exact sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ by ring
    rw [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
    refine mul_le_mul_of_nonneg_left ((hK α z hzD F (fun L _ ↦
      ((η ((k + 1) * -ρ z) : ℝ) : ℂ) * u L z) (fun J ↦ ?_) fun J ↦ rfl).trans ?_) (by positivity)
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hη _) (hCu J z (subset_closure hzD)) (norm_nonneg _) hA
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (neg_pos.2 hzD).le hz.2 hα0.le) hK0
  refine (norm_setIntegral_le_of_norm_le_const hSf hb).trans ?_
  have hV' : volume.real S ≤ V * (1 / ((k : ℝ) + 1)) := hV _ (by positivity)
  have hV0 : 0 ≤ V := by
    have h5 := measureReal_nonneg.trans hV'
    exact nonneg_of_mul_nonneg_left h5 (by positivity)
  refine (mul_le_mul_of_nonneg_left hV' (by positivity)).trans ?_
  rw [Real.mul_rpow zero_le_two (by positivity)]
  have h6 : (1 / ((k : ℝ) + 1)) ^ α ≤ 1 / ((k : ℝ) + 1) := by
    calc (1 / ((k : ℝ) + 1)) ^ α ≤ (1 / ((k : ℝ) + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by rw [div_le_one hk]; exact hk1) hα
      _ = _ := Real.rpow_one _
  calc (k + 1) ^ 2 * (K * (2 ^ α * (1 / ((k : ℝ) + 1)) ^ α)) * (V * (1 / ((k : ℝ) + 1)))
      ≤ (k + 1) ^ 2 * (K * (2 ^ α * (1 / ((k : ℝ) + 1)))) * (V * (1 / ((k : ℝ) + 1))) := by
        gcongr
    _ = K * 2 ^ α * V := by field_simp

/-- `∂̄(χ(-ρ) f) = χ(-ρ) ∂̄f - χ'(-ρ) ∂̄ρ∧f`. -/
theorem dbar_cutoff (hρ : IsDefining ρ) {χ : ℝ → ℝ} {χ' : ℝ} {z : Fin n → ℂ}
    (hχ : HasDerivAt χ χ' (-ρ z)) (hf : ∀ J, DifferentiableAt ℝ (f J) z) (J : Finset (Fin n)) :
    dbar (fun K w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) J z =
      ((χ (-ρ z) : ℝ) : ℂ) * dbar f J z - χ' * wedge (dbarRho ρ z) (f · z) J := by
  have hdρ := hρ.contDiff.differentiable (by simp) z
  have hχd : DifferentiableAt ℝ (fun w ↦ ((χ (-ρ w) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hχ.differentiableAt.comp z hdρ.neg)
  have h3 (j : Fin n) (K) : dzbar j (fun w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) z =
      -χ' * dbarRho ρ z j * f K z + ((χ (-ρ z) : ℝ) : ℂ) * dzbar j (f K) z := by
    rw [dzbar_mul hχd (hf K), dzbar_ofReal_comp (φ := fun r ↦ χ (-r)) (φ' := -χ') (by
      simpa [Function.comp_def] using hχ.comp (ρ z) (hasDerivAt_neg (ρ z))) hdρ]
    simp only [dbarRho]; push_cast; ring
  simp only [dbar, wedge, h3, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The identity of Proposition 3.4 for forms that are smooth up to the boundary. -/
theorem ip_eq_ip_dbar_of_smoothUpTo (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f)
    (hg : MemL2 ρ α g)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f)
    (hu : SmoothUpTo ρ u) : ip ρ α u g = ip ρ α (dbar u) f := by
  have hα0 : 0 < α := by linarith
  have hD := isOpen_dom hρ
  obtain ⟨χ, hχ, χ0, χ1, χb, dχ, dχ', C, -, hC⟩ := exists_step
  obtain ⟨b, hb, hub⟩ := hu.exists_dbar hρ
  obtain ⟨Cu, -, hCu⟩ := hu.exists_bound hρ
  obtain ⟨Cb, -, hCb⟩ := hb.exists_bound hρ
  have hk0 (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  set w : ℕ → Form n := fun k J z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * u J z with hw
  set w' : ℕ → Form n := fun k J z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * b J z
  have ht (a : Form n) (ha : SmoothUpTo ρ a) (k : ℕ) (J : Finset (Fin n)) :
      IsTest (dom ρ) fun z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * a J z := isTest_cutoff hρ ha
    (χ := fun t ↦ χ ((k + 1) * t)) (hχ.comp (contDiff_const.mul contDiff_id))
    (δ := 1 / (k + 1)) (by positivity) (fun t ht ↦ χ0 _ (by
      rwa [le_div_iff₀ (hk0 k), mul_comm] at ht)) J
  have hwt := ht u hu
  have hwt' := ht b hb
  have hχn (s) : ‖((χ s : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (χb s).1]; exact (χb s).2
  have hlim (a : Form n) (Ca : ℝ) (hCa : ∀ J, ∀ z ∈ closure (dom ρ), ‖a J z‖ ≤ Ca)
      (ha : SmoothUpTo ρ a) (G : Form n) (hG : MemL2 ρ α G) :
      Filter.Tendsto (fun k : ℕ ↦ ip ρ α (fun J z ↦ ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * a J z) G)
        Filter.atTop (𝓝 (ip ρ α a G)) := by
    refine tendsto_ip_left hρ hα0 hG (C := Ca)
      (fun k J ↦ (ht a ha k J).1.continuous.aestronglyMeasurable) (fun k J z hz ↦ ?_)
      fun J z hz ↦ tendsto_const_nhds.congr' ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχn _)).trans (hCa J z (subset_closure hz))
    · filter_upwards [eventually_two_lt_mul hz] with k hk
      rw [χ1 _ hk.le, Complex.ofReal_one, one_mul]
  set E : ℕ → Form n := fun k ↦ dbar (w k) - w' k with hE
  have hEt (k J) : IsTest (dom ρ) (E k J) := by
    have h1 := (isTest_dbar hD (hwt k) J).add ((hwt' k J).const_mul hD (-1))
    have h2 : E k J = dbar (w k) J + fun z ↦ -1 * w' k J z := by
      ext z; simp [hE, sub_eq_add_neg]
    rw [h2]; exact h1
  have hEz (k J z) (hz : z ∈ dom ρ) : E k J z =
      (((k + 1) * -deriv χ ((k + 1) * -ρ z) : ℝ) : ℂ) * wedge (dbarRho ρ z) (u · z) J := by
    have hd : HasDerivAt (fun t : ℝ ↦ χ ((k + 1) * t)) (deriv χ ((k + 1) * -ρ z) * (k + 1))
        (-ρ z) := by
      have h1 := (hχ.differentiable (by simp) ((k + 1) * -ρ z)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ (k + 1 : ℝ) * t) (k + 1) (-ρ z) := by
        simpa using (hasDerivAt_id (-ρ z)).const_mul (k + 1 : ℝ)
      exact h1.comp (-ρ z) h2
    have h3 := dbar_cutoff hρ hd (fun K ↦ ((hu K).contDiffAt
      (Filter.mem_of_superset (hD.mem_nhds hz) subset_closure)).differentiableAt (by simp)) J
    have h4 : E k J z = dbar (w k) J z - ((χ ((k + 1) * -ρ z) : ℝ) : ℂ) * dbar u J z := by
      rw [hub J hz]; rfl
    rw [h4]
    simp only [hw]
    rw [h3]
    push_cast; ring
  obtain ⟨M, hM⟩ := exists_ip_commutator_le hρ hα hu (A := C) (η := fun s ↦ -deriv χ s)
    (fun s ↦ by rw [abs_neg]; exact (hC s).1) (fun s hs ↦ by rw [dχ' s hs, neg_zero])
    (fun s hs ↦ by rw [dχ s hs, neg_zero])
  have hE0 : Filter.Tendsto (fun k ↦ ip ρ α (E k) f) Filter.atTop (𝓝 (ip ρ α 0 f)) := by
    refine tendsto_ip_of_bounded hρ hα0 (fun k ↦ MemL2.of_isTest hρ (hEt k)) MemL2.zero
      (fun k ↦ hM k (E k) (hEz k)) (fun φ hφ ↦ ?_) hf
    obtain ⟨δ, hδ, hφδ⟩ := exists_pos_forall_eq_zero hρ hφ
    have h0φ : ip ρ α (0 : Form n) φ = 0 := by
      exact zero_ip φ
    rw [h0φ]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hkδ : 2 < ((k : ℝ) + 1) * δ := by
      rw [← div_lt_iff₀ hδ]
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [ip_eq, setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_, mul_zero]
    rcases lt_or_ge (-ρ z) δ with hz' | hz'
    · simp [density_eq_sum, hφδ z hz']
    · have h3 : 2 < ((k : ℝ) + 1) * -ρ z :=
        hkδ.trans_le (mul_le_mul_of_nonneg_left hz' (hk0 k).le)
      simp only [density_eq_sum, hEz k _ z hz, dχ _ h3]
      simp
  have h0 : ip ρ α (0 : Form n) f = 0 := by
    exact zero_ip f
  have hsum (k) : ip ρ α (w k) g = ip ρ α (w' k) f + ip ρ α (E k) f := by
    rw [h _ (hwt k), ← ip_add_left hρ (MemL2.of_isTest hρ (hwt' k)) (MemL2.of_isTest hρ (hEt k))
      hf]
    simp only [hE]
    rw [add_sub_cancel]
  have l1 := hlim u Cu hCu hu g hg
  have l2 := (hlim b Cb hCb hb f hf).add hE0
  rw [h0, add_zero] at l2
  have e : ip ρ α (dbar u) f = ip ρ α b f :=
    ip_congr_ae (fun J ↦ by
      filter_upwards [ae_restrict_mem (measurableSet_dom hρ)] with z hz using hub J hz)
      fun _ ↦ Filter.EventuallyEq.rfl
  rw [e]
  exact tendsto_nhds_unique l1 (l2.congr fun k ↦ (hsum k).symm)

end CH
