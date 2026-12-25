/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Solvability.Curvature
import CanonicalHomotopy.Solvability.ThreeWeight
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness

/-!
# Hörmander's theorem with the full curvature of the weight

`L²` solvability of `∂̄` on an open set with a smooth strictly plurisubharmonic exhaustion, for a
bounded weight `φ`, with the norm of the data measured by the curvature of `φ` and with a constant
as close to `1` as needed (module M14, part 2; see `blueprint/M14_Solvability.md`).

First weak limits of solutions on an increasing sequence of open sets are taken (with the weak
compactness of `PaperLib`), then the solutions for a fixed level of the exhaustion
(`ThreeWeight.lean`, adapted from the repository google-deepmind/formal-papers, commit da9b15a) are
translated to the notation of this project, and the level tends to infinity.
-/

@[expose] public section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n q : ℕ} {U : Set (Fin n → ℂ)} {Ψ φ : (Fin n → ℂ) → ℝ} {f u : Form n}

/-- `Ψ` is a smooth exhaustion of the open set `U` with `i∂∂̄Ψ ≥ i∂∂̄|z|²`. -/
structure IsPshExhaustion (U : Set (Fin n → ℂ)) (Ψ : (Fin n → ℂ) → ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ Ψ U
  le_levi : ∀ z ∈ U, ∀ w : Fin n → ℂ,
    ∑ j, ‖w j‖ ^ 2 ≤ (∑ j, ∑ k, betaMatrix Ψ z j k * w j * conj (w k)).re
  isCompact : ∀ s : ℝ, IsCompact {z ∈ U | Ψ z ≤ s}

/-! ### The two forms of the weak equation -/

private theorem dzbar_eq_conjWirtingerDeriv (j : Fin n) (η : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dzbar j η z = TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
  have e : (Complex.I • Pi.single j 1 : Fin n → ℂ) = Pi.single j Complex.I := by
    rw [← Pi.single_smul]; simp
  rw [TauCeti.conjWirtingerDeriv_apply, dzbar, e, smul_eq_mul, smul_eq_mul]; ring

private theorem setIntegral_mul_of_tsupport_subset {g η : (Fin n → ℂ) → ℂ} (h : tsupport η ⊆ U) :
    ∫ z in U, g z * η z = ∫ z, g z * η z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (h hm), mul_zero]

private theorem setIntegral_mul_dzbar_of_tsupport_subset {g η : (Fin n → ℂ) → ℂ}
    (h : tsupport η ⊆ U) (j : Fin n) :
    ∫ z in U, g z * dzbar j η z =
      ∫ z, g z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
  simp_rw [dzbar_eq_conjWirtingerDeriv]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  have h0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (h hm)
  simp [h0.conjWirtingerDeriv_eq]

/-- The equation `IsWeakDbar` with integrals over the whole space. -/
theorem isWeakDbar_iff_integral :
    IsWeakDbar U u f ↔ ∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → ∀ J, ∫ z, f J z * η z = -∑ j ∈ J, (-1 : ℂ) ^ #{i ∈ J | i < j} *
        ∫ z, u (J.erase j) z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
  have key (η : (Fin n → ℂ) → ℂ) (h : tsupport η ⊆ U) (J : Finset (Fin n)) :
      (∫ z in U, f J z * η z = -∑ j ∈ J, sgn j J * ∫ z in U, u (J.erase j) z * dzbar j η z) ↔
        ∫ z, f J z * η z = -∑ j ∈ J, (-1 : ℂ) ^ #{i ∈ J | i < j} *
          ∫ z, u (J.erase j) z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) := by
    simp_rw [setIntegral_mul_of_tsupport_subset h, setIntegral_mul_dzbar_of_tsupport_subset h]
    rfl
  exact ⟨fun hw η h1 h2 h3 J ↦ (key η h3 J).1 (hw η ⟨h1, h2, h3⟩ J),
    fun hw η hη J ↦ (key η hη.2.2 J).2 (hw η hη.1 hη.2.1 hη.2.2 J)⟩

/-- A weak equation restricts to smaller sets. -/
theorem IsWeakDbar.mono {D : Set (Fin n → ℂ)} (h : IsWeakDbar D u f) (hUD : U ⊆ D) :
    IsWeakDbar U u f :=
  isWeakDbar_iff_integral.2 fun η h1 h2 h3 ↦
    isWeakDbar_iff_integral.1 h η h1 h2 (h3.trans hUD)

/-! ### Weak limits -/

/-- A compact exhaustion of `U` whose pieces lie eventually in the open sets `V k`. -/
private theorem exists_exhaustion_subset {V : ℕ → Set (Fin n → ℂ)} (hV : ∀ k, IsOpen (V k))
    (hVm : Monotone V) (hVU : ⋃ k, V k = U) :
    ∃ (K : ℕ → Set (Fin n → ℂ)) (N : ℕ → ℕ), Monotone K ∧ (∀ m, IsCompact (K m)) ∧
      (∀ m, K m ⊆ U) ∧ (⋃ m, K m) = U ∧ (∀ C ⊆ U, IsCompact C → ∃ m, C ⊆ K m) ∧
      ∀ m, ∀ k ≥ N m, K m ⊆ V k := by
  have hU : IsOpen U := hVU ▸ isOpen_iUnion hV
  obtain ⟨K, hKm, hKc, hKU, -, hKun, hKcov⟩ := Complex.exists_compact_exhaustion_open hU
  have hN (m : ℕ) : ∃ N, ∀ k ≥ N, K m ⊆ V k := by
    obtain ⟨N, hN⟩ := (hKc m).elim_directed_cover V hV (hVU ▸ hKU m) hVm.directed_le
    exact ⟨N, fun k hk ↦ hN.trans (hVm hk)⟩
  choose N hN using hN
  exact ⟨K, N, hKm, hKc, hKU, hKun, hKcov, hN⟩

/-- On a compact set the unweighted `L²` norm is controlled by the weighted one. -/
private theorem memLp_and_integral_le_of_weighted {V K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKV : K ⊆ V) {C B : ℝ} (hC : ∀ z ∈ K, φ z ≤ C)
    (hu : ∀ J, AEStronglyMeasurable (u J) (volume.restrict V))
    (hui : IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) V)
    (huB : ∫ z in V, normSum (u · z) * Real.exp (-φ z) ≤ B) (J : Finset (Fin n)) :
    MemLp (u J) 2 (volume.restrict K) ∧ ∫ z in K, ‖u J z‖ ^ 2 ≤ Real.exp C * B := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hm : AEStronglyMeasurable (u J) (volume.restrict K) :=
    (hu J).mono_measure (Measure.restrict_mono hKV le_rfl)
  have hle : ∀ᵐ z ∂volume.restrict K,
      ‖u J z‖ ^ 2 ≤ Real.exp C * (normSum (u · z) * Real.exp (-φ z)) := by
    refine (ae_restrict_iff' hKm).2 (.of_forall fun z hz ↦ ?_)
    have h1 : (1 : ℝ) ≤ Real.exp C * Real.exp (-φ z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hC z hz])
    calc ‖u J z‖ ^ 2 ≤ normSum (u · z) * 1 := by
          rw [mul_one]; exact sq_norm_le_normSum (u · z) J
      _ ≤ normSum (u · z) * (Real.exp C * Real.exp (-φ z)) :=
          mul_le_mul_of_nonneg_left h1 (normSum_nonneg _)
      _ = _ := by ring
  have hi : IntegrableOn (fun z ↦ Real.exp C * (normSum (u · z) * Real.exp (-φ z))) K :=
    (hui.mono_set hKV).const_mul _
  have hsq : IntegrableOn (fun z ↦ ‖u J z‖ ^ 2) K :=
    hi.mono' (hm.norm.pow 2) (hle.mono fun z hz ↦ by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hsq, (integral_mono_ae hsq hi hle).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set hui ?_ (Eventually.of_forall hKV)).trans
    huB) (Real.exp_nonneg _)
  exact .of_forall fun z ↦ mul_nonneg (normSum_nonneg _) (Real.exp_nonneg _)

private theorem sum_subtype_card_eq {M : Type*} [AddCommMonoid M] (g : Finset (Fin n) → M)
    (h : ∀ J, #J ≠ q → g J = 0) : ∑ a : {J : Finset (Fin n) // #J = q}, g a.val = ∑ J, g J := by
  rw [← sum_subtype (univ.filter fun J : Finset (Fin n) ↦ #J = q) (by simp) g]
  exact sum_filter_of_ne fun J _ hJ ↦ not_not.1 fun hc ↦ hJ (h J hc)

/-- The equation passes to the weak limit. -/
private theorem isWeakDbar_of_tendsto {V : ℕ → Set (Fin n → ℂ)} (hV : ∀ k, IsOpen (V k))
    (hVm : Monotone V) (hVU : ⋃ k, V k = U) (hf : ∀ J, LocallyIntegrableOn (f J) U)
    {v : ℕ → Form n} {w : Form n} (hvl : ∀ k J, LocallyIntegrableOn (v k J) (V k))
    (hvq : ∀ k, IsDegree q (v k)) (hvd : ∀ k, IsWeakDbar (V k) (v k) f)
    (hwq : IsDegree q w) (hwl : ∀ J, #J = q → LocallyIntegrableOn (w J) U)
    (hlim : ∀ J, #J = q → ∀ ψ : (Fin n → ℂ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → Tendsto (fun k ↦ ∫ z, v k J z * ψ z) atTop (𝓝 (∫ z, w J z * ψ z))) :
    IsWeakDbar U w f := by
  have hlimit : Complex.HasWeakDelBarFormOn volume U q w f := by
    refine Complex.hasWeakDelBarFormOn_of_weak_tendsto hV hVm hVU (u_seq := v)
      (fun k ↦ ⟨fun J _ ↦ hvl k J, fun J _ ↦ (hf J).mono_set (hVU ▸ subset_iUnion V k),
        fun η h1 h2 h3 J _ ↦ isWeakDbar_iff_integral.1 (hvd k) η h1 h2 h3 J⟩)
      (fun J hJ ↦ hwl J (mem_powersetCard.1 hJ).2) (fun J _ ↦ hf J)
      (fun J hJ ↦ hlim J (mem_powersetCard.1 hJ).2)
  refine isWeakDbar_iff_integral.2 fun η h1 h2 h3 J ↦ ?_
  by_cases hJ : #J = q + 1
  · exact hlimit.2.2 η h1 h2 h3 J (mem_powersetCard.2 ⟨subset_univ _, hJ⟩)
  obtain ⟨k, hk⟩ := h2.elim_directed_cover V hV (hVU ▸ h3) hVm.directed_le
  have h0 (g : Form n) (hg : IsDegree q g) : ∑ j ∈ J, (-1 : ℂ) ^ #{i ∈ J | i < j} *
      ∫ z, g (J.erase j) z * TauCeti.conjWirtingerDeriv η z (Pi.single j 1) = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    rw [hg (J.erase j) (by rw [card_erase_of_mem hj]; have := card_pos.2 ⟨j, hj⟩; omega)]
    simp
  rw [isWeakDbar_iff_integral.1 (hvd k) η h1 h2 hk J, h0 _ (hvq k), h0 _ hwq]

/-- Weak limits: a sequence of solutions on an increasing sequence of open sets, with a uniform
bound in `L²(e^{-φ})`, gives a solution on the union with the same bound. -/
theorem exists_isWeakDbar_of_forall_nat {V : ℕ → Set (Fin n → ℂ)} (hV : ∀ k, IsOpen (V k))
    (hVm : Monotone V) (hVU : ⋃ k, V k = U) (hφ : ContinuousOn φ U)
    (hf : ∀ J, LocallyIntegrableOn (f J) U) {B : ℝ}
    {u : ℕ → Form n} (hu : ∀ k J, AEStronglyMeasurable (u k J) (volume.restrict (V k)))
    (hui : ∀ k, IntegrableOn (fun z ↦ normSum (u k · z) * Real.exp (-φ z)) (V k))
    (huB : ∀ k, ∫ z in V k, normSum (u k · z) * Real.exp (-φ z) ≤ B)
    (huq : ∀ k, IsDegree q (u k)) (hud : ∀ k, IsWeakDbar (V k) (u k) f) :
    ∃ w, IsDegree q w ∧ (∀ J, AEStronglyMeasurable (w J) (volume.restrict U)) ∧
      IsWeakDbar U w f ∧ IntegrableOn (fun z ↦ normSum (w · z) * Real.exp (-φ z)) U ∧
      ∫ z in U, normSum (w · z) * Real.exp (-φ z) ≤ B := by
  have hU : IsOpen U := hVU ▸ isOpen_iUnion hV
  have hVsub (k : ℕ) : V k ⊆ U := hVU ▸ subset_iUnion V k
  have hB : 0 ≤ B := (setIntegral_nonneg (hV 0).measurableSet fun z _ ↦
    mul_nonneg (normSum_nonneg _) (Real.exp_nonneg _)).trans (huB 0)
  obtain ⟨K, N, hKm, hKc, hKU, hKun, hKcov, hN⟩ := exists_exhaustion_subset hV hVm hVU
  have hC (m : ℕ) : ∃ C, ∀ z ∈ K m, φ z ≤ C :=
    (hKc m).bddAbove_image (hφ.mono (hKU m)) |>.imp fun C hC z hz ↦ hC (mem_image_of_mem φ hz)
  choose C hC using hC
  have hbdd (m k : ℕ) (hk : N m ≤ k) (J : Finset (Fin n)) :=
    memLp_and_integral_le_of_weighted (hKc m) (hN m k hk) (hC m) (hu k) (hui k)
      (huB k) J
  obtain ⟨v, σ, hσ, hvl, hvm, hweak, hcpt⟩ :=
    Complex.exists_weak_l2_loc_subseq (α := {J : Finset (Fin n) // #J = q}) (μ := volume) hU hKm
      hKc hKU hKun hKcov (u := fun k a ↦ u k a.val) (M := fun m ↦ Real.exp (C m) * B) (N := N)
      (fun m k hk a ↦ hbdd m k hk a.val)
  let w : Form n := fun J z ↦ if h : #J = q then v ⟨J, h⟩ z else 0
  have hwa (a : {J : Finset (Fin n) // #J = q}) : w a.val = v a :=
    funext fun z ↦ dite_eq_left a.property
  have hwq : IsDegree q w := fun J hJ ↦ funext fun z ↦ dite_eq_right hJ
  have hwl (J : Finset (Fin n)) (hJ : #J = q) : LocallyIntegrableOn (w J) U :=
    hwa ⟨J, hJ⟩ ▸ hvl _
  have hsum (z : Fin n → ℂ) : ∑ a, ‖v a z‖ ^ 2 = normSum (w · z) := by
    simp_rw [← hwa]
    exact sum_subtype_card_eq (fun J ↦ ‖w J z‖ ^ 2) fun J hJ ↦ by simp [hwq J hJ]
  have hbound (m : ℕ) : ∑ a, ∫ z in K m, ‖v a z‖ ^ 2 * Real.exp (-φ z) ≤ B := by
    refine Complex.sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight (hKc m) (hφ.mono (hKU m))
      (ρ_seq := fun _ ↦ φ) (u_seq := fun k a ↦ u (σ k) a.val) (.of_forall fun _ ↦ hφ.mono (hKU m))
      (fun _ _ ↦ tendsto_const_nhds) (hvm m) ?_ (hweak m) hB ?_
    · filter_upwards [eventually_ge_atTop (N m)] with k hk a
      exact (hbdd m (σ k) (hk.trans (hσ.id_le k)) a.val).1
    filter_upwards [eventually_ge_atTop (N m)] with k hk
    have hKV : K m ⊆ V (σ k) := hN m _ (hk.trans (hσ.id_le k))
    have hint (a : {J : Finset (Fin n) // #J = q}) :
        IntegrableOn (fun z ↦ ‖u (σ k) a.val z‖ ^ 2 * Real.exp (-φ z)) (K m) := by
      have h1 := (hbdd m (σ k) (hk.trans (hσ.id_le k)) a.val).1
      have h2 : IntegrableOn (fun z ↦ ‖u (σ k) a.val z‖ ^ 2) (K m) :=
        (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1
      exact h2.mul_continuousOn
        (Real.continuous_exp.comp_continuousOn (hφ.mono (hKU m)).neg) (hKc m)
    rw [← integral_finsetSum _ fun a _ ↦ hint a]
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun z ↦ ?_)))
      ((setIntegral_mono_set (hui (σ k)) (.of_forall fun z ↦ mul_nonneg (normSum_nonneg _)
        (Real.exp_nonneg _)) (Eventually.of_forall hKV)).trans (huB (σ k)))
    dsimp only
    rw [← sum_mul, sum_subtype_card_eq (fun J ↦ ‖u (σ k) J z‖ ^ 2) fun J hJ ↦ by
      simp [huq (σ k) J hJ]]
    rfl
  obtain ⟨hint, hle⟩ :=
    Complex.integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion hU hKm hKc hKU
      hKun hφ hvm hB hbound
  simp only [hsum] at hint hle
  refine ⟨w, hwq, fun J ↦ ?_, ?_, hint, hle⟩
  · by_cases hJ : #J = q
    · exact (hwl J hJ).aestronglyMeasurable
    · rw [hwq J hJ]; exact aestronglyMeasurable_const
  refine isWeakDbar_of_tendsto (V := V ∘ σ) (v := fun k ↦ u (σ k)) (fun k ↦ hV _)
    (hVm.comp hσ.monotone) ?_ hf (fun k J ↦ ?_) (fun k ↦ huq _) (fun k ↦ hud _) hwq hwl
    fun J hJ ψ h1 h2 h3 ↦ ?_
  · rw [← hVU]; exact hVm.iUnion_comp_tendsto_atTop hσ.tendsto_atTop
  · exact Complex.locallyIntegrableOn_of_weighted_l2_open (hV _) (hφ.mono (hVsub _)) (hu _ J)
      ((hui (σ k)).mono' (((hu _ J).norm.pow 2).mul
        (((Real.continuous_exp.comp_continuousOn (hφ.mono (hVsub _)).neg)).aestronglyMeasurable
          (hV _).measurableSet)) (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_right (sq_norm_le_normSum (u (σ k) · z) J)
          (Real.exp_nonneg _)))
  · rw [hwa ⟨J, hJ⟩]; exact hcpt ⟨J, hJ⟩ ψ h1 h2 h3

/-! ### The dictionary with `PaperLib` -/

private theorem betaMatrix_eq_leviForm {z : Fin n → ℂ} (h : ContDiffAt ℝ 2 φ z) (j k : Fin n) :
    betaMatrix φ z j k = TauCeti.leviForm φ z (Pi.single k 1) (Pi.single j 1) := by
  rw [← TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm h]
  have e (i : Fin n) : (Complex.I • Pi.single i 1 : Fin n → ℂ) = Pi.single i Complex.I := by
    rw [← Pi.single_smul]; simp
  have e2 (g : (Fin n → ℂ) → ℂ) (i : Fin n) (w) :
      dz i g w = TauCeti.wirtingerDeriv g w (Pi.single i 1) := by
    rw [TauCeti.wirtingerDeriv_apply, dz, e, smul_eq_mul, smul_eq_mul]; ring
  have e3 : (dzbar k fun w ↦ (φ w : ℂ)) =
      fun y ↦ TauCeti.conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) y (Pi.single k 1) :=
    funext fun w ↦ dzbar_eq_conjWirtingerDeriv _ _ _
  rw [betaMatrix, Matrix.of_apply, e2, e3]

/-- The Levi form of `TauCeti` on the diagonal, in the coordinates of this project. -/
theorem leviForm_self_eq_sum {z : Fin n → ℂ} (h : ContDiffAt ℝ 2 φ z) (w : Fin n → ℂ) :
    TauCeti.leviForm φ z w w = ∑ j, ∑ k, betaMatrix φ z j k * w j * conj (w k) := by
  have hw : w = ∑ j, w j • Pi.single j (1 : ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    exact sum_congr rfl fun j _ ↦ by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul, Finset.mul_sum, betaMatrix_eq_leviForm h]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- Adding a constant to a weight does not change its complex Hessian. -/
theorem betaMatrix_add_const (B : ℝ) (z : Fin n → ℂ) :
    betaMatrix (fun w ↦ φ w + B) z = betaMatrix φ z := by
  have h (k : Fin n) : (dzbar k fun w ↦ ((φ w + B : ℝ) : ℂ)) = dzbar k fun w ↦ (φ w : ℂ) := by
    funext w
    simp only [dzbar, Complex.ofReal_add, fderiv_add_const]
  ext j k
  simp only [betaMatrix, Matrix.of_apply, h]

/-- The part of degree `q + 1` of `g` at `z`. -/
private def truncation (q : ℕ) (g : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) : ℂ :=
  if #J = q + 1 then g J z else 0

/-- The curvature term of `PaperLib` is `levi` of the part of degree `q + 1`. -/
private theorem levi_truncation {z : Fin n → ℂ} (h : ContDiffAt ℝ 2 φ z) (g : Form n) :
    ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        (TauCeti.leviForm φ z (Complex.signedFormSlice g K z)
          (Complex.signedFormSlice g K z)).re =
      levi φ z (truncation q g z) := by
  have h1 (K : Finset (Fin n)) (hK : #K = q) :
      slice (truncation q g z) K = Complex.signedFormSlice g K z := by
    funext j
    rw [Complex.signedFormSlice_def, slice]
    split_ifs with hj
    · rfl
    rw [truncation, ite_eq_left (by rw [card_insert_of_notMem hj, hK])]
    rfl
  have h0 (K : Finset (Fin n)) (hK : #K ≠ q) (j : Fin n) : slice (truncation q g z) K j = 0 := by
    rw [slice]
    split_ifs with hj
    · rfl
    rw [truncation, ite_eq_right (by rw [card_insert_of_notMem hj]; omega), mul_zero]
  rw [levi, Complex.re_sum]
  refine sum_subset_zero_on_sdiff (subset_univ _) (fun K hK ↦ ?_) fun K hK ↦ ?_
  · have hK' : #K ≠ q := fun hc ↦ (mem_sdiff.1 hK).2 (mem_powersetCard.2 ⟨subset_univ _, hc⟩)
    simp [h0 K hK']
  · rw [leviForm_self_eq_sum h, h1 K (mem_powersetCard.1 hK).2]

/-- The measure `piMeasure` is a multiple of `volume`. -/
theorem exists_piMeasure_eq_smul (n : ℕ) :
    ∃ c : NNReal, c ≠ 0 ∧ Complex.piMeasure n = c • (volume : Measure (Fin n → ℂ)) :=
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- A closed form in `L²` is closed in the sense of `PaperLib`, for a multiple of `volume`. -/
theorem hasWeakDelBarFormOn_closed (hfc : IsWeakDbar U f 0) (c : NNReal) (p : ℕ)
    (hl : ∀ J, LocallyIntegrableOn (f J) U (c • volume)) :
    Complex.HasWeakDelBarFormOn (c • volume) U p f 0 := by
  refine ⟨fun J _ ↦ hl J, fun I _ ↦ (locallyIntegrable_zero).locallyIntegrableOn _,
    fun η h1 h2 h3 I _ ↦ ?_⟩
  have h := isWeakDbar_iff_integral.1 hfc η h1 h2 h3 I
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h ⊢
  simp only [integral_smul_nnreal_measure, mul_smul_comm, ← smul_sum]
  rw [← smul_neg, ← h, smul_zero]

/-! ### The solution for a level of the exhaustion -/

/-- The core theorem of `ThreeWeight.lean` in the notation of this project, with `volume`. -/
private theorem exists_three_weight (hU : IsPshExhaustion U Ψ) (hφ : ContDiffOn ℝ 2 φ U) {B : ℝ}
    (hB : ∀ z ∈ U, |φ z| ≤ B) (hφ0 : ∀ z ∈ U, ∀ v, 0 ≤ levi φ z v)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) {H : (Fin n → ℂ) → ℝ} (hH0 : ∀ z ∈ U, 0 ≤ H z)
    (hHi : IntegrableOn H U)
    (hH : ∀ z ∈ U, ∀ v, ‖∑ J, f J z * conj (v J)‖ ^ 2 ≤ H z * levi φ z v) {δ : ℝ} (hδ : 0 < δ)
    {c : NNReal} (hc : Complex.piMeasure n = c • (volume : Measure (Fin n → ℂ))) (k : ℕ) :
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (u : Form n),
      (∀ z ∈ U, Ψ z ≤ k → φ₁ z = φ z + B) ∧
      Complex.HasWeakDelBarFormOn (Complex.piMeasure n) U q u f ∧
      (∀ K ∈ powersetCard q (univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖u K z‖ ^ 2 * Real.exp (-φ₁ z)) U (Complex.piMeasure n)) ∧
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ₁ z) ∂(Complex.piMeasure n) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-(φ z + B)) ∂(Complex.piMeasure n) := by
  have hat (g : (Fin n → ℂ) → ℝ) {m : WithTop ℕ∞} (hg : ContDiffOn ℝ m g U) (z) (hz : z ∈ U) :
      ContDiffAt ℝ m g z := hg.contDiffAt (hU.isOpen.mem_nhds hz)
  have hW : ContDiffOn ℝ 2 (fun w ↦ φ w + B) U := hφ.add contDiffOn_const
  have hQ (g : Form n) (z) (hz : z ∈ U) :
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          (TauCeti.leviForm (fun w ↦ φ w + B) z (Complex.signedFormSlice g K z)
            (Complex.signedFormSlice g K z)).re = levi φ z (truncation q g z) := by
    rw [levi_truncation (hat _ hW z hz)]
    simp only [levi, betaMatrix_add_const]
  have hmem (J : Finset (Fin n)) : MemLp (f J) 2 ((Complex.piMeasure n).restrict U) := by
    rw [hc, Measure.restrict_smul]
    exact (hf J).smul_measure ENNReal.coe_ne_top
  have hcl : Complex.HasWeakDelBarFormOn (Complex.piMeasure n) U (q + 1) f 0 := by
    have hl (J : Finset (Fin n)) : LocallyIntegrableOn (f J) U (Complex.piMeasure n) :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((hmem J).locallyIntegrable (by norm_num))
    rw [hc] at hl ⊢
    exact hasWeakDelBarFormOn_closed hfc c _ hl
  obtain ⟨φ₁, u, heq, hweak, hint, hsum⟩ :=
    ThreeWeight.exists_weak_dbar_three_weight (q := q) (vt := f) (H := H) hU.isOpen hU.contDiffOn
      (fun z hz w ↦ by
        rw [leviForm_self_eq_sum ((hat Ψ hU.contDiffOn z hz).of_le (by simp))]
        exact hU.le_levi z hz w)
      (fun m ↦ hU.isCompact m) hW (fun z hz ↦ by linarith [(abs_le.1 (hB z hz)).1]) hδ
      (fun g z hz ↦ (hQ g z hz).symm ▸ hφ0 z hz _) (fun J _ ↦ hmem J) hcl hH0
      (by rw [hc, IntegrableOn, Measure.restrict_smul]
          exact hHi.smul_measure ENNReal.coe_ne_top)
      (fun g z hz ↦ by
        rw [hQ g z hz]
        refine le_of_eq_of_le ?_ (hH z hz (truncation q g z))
        congr 1
        rw [← Complex.norm_conj, map_sum]
        congr 1
        refine (sum_congr rfl fun J hJ ↦ ?_).trans (sum_subset (subset_univ _) fun J _ hJ ↦ ?_)
        · rw [map_mul, Complex.conj_conj, truncation, ite_eq_left (mem_powersetCard.1 hJ).2]
        · rw [hfq J fun h ↦ hJ (mem_powersetCard.2 ⟨subset_univ _, h⟩)]
          simp) k
  exact ⟨φ₁, u, heq, hweak, hint, hsum⟩

/-- The solution on `{Ψ < k}`, with the bound for the weight `φ`. -/
private theorem exists_isWeakDbar_level (hU : IsPshExhaustion U Ψ) (hφ : ContDiffOn ℝ 2 φ U)
    {B : ℝ} (hB : ∀ z ∈ U, |φ z| ≤ B) (hφ0 : ∀ z ∈ U, ∀ v, 0 ≤ levi φ z v)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) {H : (Fin n → ℂ) → ℝ} (hH0 : ∀ z ∈ U, 0 ≤ H z)
    (hHi : IntegrableOn H U)
    (hH : ∀ z ∈ U, ∀ v, ‖∑ J, f J z * conj (v J)‖ ^ 2 ≤ H z * levi φ z v) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) :
    ∃ u : Form n, IsDegree q u ∧
      (∀ J, AEStronglyMeasurable (u J) (volume.restrict {z ∈ U | Ψ z < k})) ∧
      IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) {z ∈ U | Ψ z < k} ∧
      ∫ z in {z ∈ U | Ψ z < k}, normSum (u · z) * Real.exp (-φ z) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-φ z) ∧
      IsWeakDbar {z ∈ U | Ψ z < k} u f := by
  obtain ⟨c, hc0, hc⟩ := exists_piMeasure_eq_smul n
  obtain ⟨φ₁, v, heq, hweak, hint, hsum⟩ :=
    exists_three_weight hU hφ hB hφ0 hfq hf hfc hH0 hHi hH hδ hc k
  let V : Set (Fin n → ℂ) := {z ∈ U | Ψ z < k}
  have hVU : V ⊆ U := fun z hz ↦ hz.1
  have hVo : IsOpen V := hU.contDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Iio
  let u : Form n := fun J z ↦ if #J = q then v J z else 0
  have huv (J : Finset (Fin n)) (hJ : #J = q) : u J = v J := funext fun z ↦ ite_eq_left hJ
  have huq : IsDegree q u := fun J hJ ↦ funext fun z ↦ ite_eq_right hJ
  have hmem (J : Finset (Fin n)) (hJ : #J = q) : J ∈ powersetCard q (univ : Finset (Fin n)) :=
    mem_powersetCard.2 ⟨subset_univ _, hJ⟩
  have hint' (J : Finset (Fin n)) (hJ : J ∈ powersetCard q (univ : Finset (Fin n))) :
      IntegrableOn (fun z ↦ ‖v J z‖ ^ 2 * Real.exp (-φ₁ z)) U := by
    have h := hint J hJ
    rw [hc, IntegrableOn, Measure.restrict_smul] at h
    exact (integrable_smul_measure (ENNReal.coe_ne_zero.2 hc0) ENNReal.coe_ne_top).1 h
  have hsum' : ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ∫ z in U, ‖v K z‖ ^ 2 * Real.exp (-φ₁ z) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-(φ z + B)) := by
    simp only [hc, Measure.restrict_smul, integral_smul_nnreal_measure, ← smul_sum] at hsum
    rw [mul_smul_comm] at hsum
    exact le_of_smul_le_smul_of_pos_left hsum (pos_iff_ne_zero.2 hc0)
  have hpt : EqOn (fun z ↦ normSum (u · z) * Real.exp (-φ z))
      (fun z ↦ Real.exp B * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
        ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) V := fun z hz ↦ by
    have h1 : normSum (u · z) = ∑ K ∈ powersetCard q (univ : Finset (Fin n)), ‖v K z‖ ^ 2 := by
      rw [normSum, ← sum_subset (subset_univ (powersetCard q univ)) fun J _ hJ ↦ by
        rw [huq J fun h ↦ hJ (hmem J h)]; simp]
      exact sum_congr rfl fun J hJ ↦ by rw [huv J (mem_powersetCard.1 hJ).2]
    have h2 : Real.exp (-φ z) = Real.exp B * Real.exp (-φ₁ z) := by
      rw [← Real.exp_add, heq z (hVU hz) hz.2.le]; congr 1; ring
    dsimp only
    rw [h1, h2, mul_sum, sum_mul]
    exact sum_congr rfl fun K _ ↦ by ring
  have hsi : IntegrableOn (fun z ↦ ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) U := integrable_finsetSum _ hint'
  have hsiV : IntegrableOn (fun z ↦ Real.exp B * ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
      ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) V := (hsi.mono_set hVU).const_mul _
  refine ⟨u, huq, fun J ↦ ?_, IntegrableOn.congr_fun hsiV hpt.symm hVo.measurableSet, ?_, ?_⟩
  · by_cases hJ : #J = q
    · rw [huv J hJ]
      have h := (hweak.1 J (hmem J hJ)).aestronglyMeasurable
      rw [hc, Measure.restrict_smul] at h
      exact (h.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 hc0))).mono_set hVU
    · rw [huq J hJ]; exact aestronglyMeasurable_const
  · rw [setIntegral_congr_fun hVo.measurableSet hpt, integral_const_mul]
    have h1 : ∫ z in V, ∑ K ∈ powersetCard q (univ : Finset (Fin n)),
          ‖v K z‖ ^ 2 * Real.exp (-φ₁ z) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-(φ z + B)) := by
      refine (setIntegral_mono_set hsi (.of_forall fun z ↦ sum_nonneg fun _ _ ↦ by positivity)
        (Eventually.of_forall hVU)).trans ?_
      rw [integral_finsetSum _ hint']
      exact hsum'
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← integral_const_mul]
    congr 2
    funext z
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine isWeakDbar_iff_integral.2 fun η h1 h2 h3 J ↦ ?_
  by_cases hJ : #J = q + 1
  · have h := hweak.2.2 η h1 h2 (h3.trans hVU) J (mem_powersetCard.2 ⟨subset_univ _, hJ⟩)
    simp only [hc, integral_smul_nnreal_measure, mul_smul_comm, ← smul_sum] at h
    rw [← smul_neg] at h
    refine (smul_right_injective ℂ hc0 h).trans (congrArg _ (sum_congr rfl fun j hj ↦ ?_))
    rw [huv (J.erase j) (by rw [card_erase_of_mem hj, hJ]; rfl)]
  · rw [hfq J hJ, eq_comm, neg_eq_iff_eq_neg]
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [huq (J.erase j) (by rw [card_erase_of_mem hj]; have := card_pos.2 ⟨j, hj⟩; omega)]
    simp

/-- On an open set where the weight is bounded above, the weighted bound gives `L²`. -/
theorem memLp_of_weighted_open {C : ℝ} (hU : IsOpen U)
    (hC : ∀ z ∈ U, φ z ≤ C) {J : Finset (Fin n)}
    (hu : AEStronglyMeasurable (u J) (volume.restrict U))
    (hui : IntegrableOn (fun z ↦ normSum (u · z) * Real.exp (-φ z)) U) :
    MemLp (u J) 2 (volume.restrict U) := by
  refine (memLp_two_iff_integrable_sq_norm hu).2 ((hui.const_mul (Real.exp C)).mono' (hu.norm.pow 2)
    ((ae_restrict_iff' hU.measurableSet).2 (.of_forall fun z hz ↦ ?_)))
  have h1 : (1 : ℝ) ≤ Real.exp C * Real.exp (-φ z) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hC z hz])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖u J z‖ ^ 2 ≤ normSum (u · z) * 1 := by rw [mul_one]; exact sq_norm_le_normSum (u · z) J
    _ ≤ normSum (u · z) * (Real.exp C * Real.exp (-φ z)) :=
        mul_le_mul_of_nonneg_left h1 (normSum_nonneg _)
    _ = _ := by ring

/-! ### Hörmander's theorem -/

/-- **Hörmander's theorem**, bounded weight. If `|⟨f, v⟩|² ≤ H · levi φ v` at every point, then
`∂̄u = f` has a solution with `∫ |u|² e^{-φ} ≤ (1 + δ) ∫ H e^{-φ}`. -/
theorem exists_isWeakDbar_of_levi (hU : IsPshExhaustion U Ψ) (hφ : ContDiffOn ℝ 2 φ U) {B : ℝ}
    (hB : ∀ z ∈ U, |φ z| ≤ B) (hφ0 : ∀ z ∈ U, ∀ v, 0 ≤ levi φ z v)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) {H : (Fin n → ℂ) → ℝ} (hH0 : ∀ z ∈ U, 0 ≤ H z)
    (hHi : IntegrableOn H U)
    (hH : ∀ z ∈ U, ∀ v, ‖∑ J, f J z * conj (v J)‖ ^ 2 ≤ H z * levi φ z v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u, IsDegree q u ∧ (∀ J, MemLp (u J) 2 (volume.restrict U)) ∧ IsWeakDbar U u f ∧
      ∫ z in U, normSum (u · z) * Real.exp (-φ z) ≤
        (1 + δ) * ∫ z in U, H z * Real.exp (-φ z) := by
  choose v hvq hvm hvi hvB hvd using
    exists_isWeakDbar_level hU hφ hB hφ0 hfq hf hfc hH0 hHi hH hδ
  have hVo (k : ℕ) : IsOpen {z ∈ U | Ψ z < k} :=
    hU.contDiffOn.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Iio
  have hVm : Monotone fun k : ℕ ↦ {z ∈ U | Ψ z < k} := fun a b hab z hz ↦
    ⟨hz.1, hz.2.trans_le (Nat.cast_le.2 hab)⟩
  have hVU : ⋃ k : ℕ, {z ∈ U | Ψ z < k} = U :=
    Subset.antisymm (iUnion_subset fun _ _ hz ↦ hz.1) fun z hz ↦
      let ⟨k, hk⟩ := exists_nat_gt (Ψ z)
      mem_iUnion.2 ⟨k, hz, hk⟩
  have hfl (J : Finset (Fin n)) : LocallyIntegrableOn (f J) U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hf J).locallyIntegrable (by norm_num))
  obtain ⟨u, huq, hum, hud, hui, huB⟩ :=
    exists_isWeakDbar_of_forall_nat hVo hVm hVU hφ.continuousOn hfl hvm hvi hvB hvq hvd
  refine ⟨u, huq, fun J ↦ ?_, hud, huB⟩
  exact memLp_of_weighted_open hU.isOpen (fun z hz ↦ (abs_le.1 (hB z hz)).2)
    (hum J) hui

end CH
