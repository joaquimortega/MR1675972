/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Remarks.Sharp
public import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile

/-!
# Remark 2: `∂̄ : L²_{ℓ,ω} → 𝒦_α` is not surjective for `0 < α ≤ 1`

On functions the norm `‖u‖_{ℓ,ω}`, `ℓ = α + n - 1`, of (2.4) is `∫ (1-|z|²)^{α-2} |u|²`, which is
the norm of `L²_{α-1}` of the ball, by the same formula. For `0 < α ≤ 1` the form `dz̄_j ∈ 𝒦_α` is
not `∂̄u` for any `u` of finite norm. This is the form `∂̄h̄` of the paper with `h = z_j`.

We test `∂̄u = dz̄_j` with radial cut-off functions that vary in the shell `ε ≤ 1 - |z|² ≤ 2ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology Pointwise

namespace CH

variable {n : ℕ} {α ε A M : ℝ} {z : Fin n → ℂ}

/-- The shell `{0 < 1 - |z|² ≤ t}`. -/
def shell (n : ℕ) (t : ℝ) : Set (Fin n → ℂ) := {z | rhoBall n z < 0 ∧ -rhoBall n z ≤ t}

theorem shell_subset (t : ℝ) : shell n t ⊆ dom (rhoBall n) := fun _ h ↦ h.1

theorem measurableSet_shell (t : ℝ) : MeasurableSet (shell n t) :=
  measurableSet_domBall.inter
    (isClosed_le (rhoBall_contDiff (m := ∞)).continuous.neg continuous_const).measurableSet

theorem volume_dom_rhoBall_ne_top : volume (dom (rhoBall n)) ≠ ⊤ :=
  (isDefining_rhoBall n).isBounded.measure_lt_top.ne

theorem volume_real_dom_pos : 0 < volume.real (dom (rhoBall n)) :=
  ENNReal.toReal_pos (isOpen_domBall.measure_pos _ ⟨0, zero_mem_dom_rhoBall⟩).ne'
    volume_dom_rhoBall_ne_top

theorem volume_real_shell_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    volume.real (shell n t) ≤ n * t * volume.real (dom (rhoBall n)) := by
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hmem : ∀ z, z ∈ √(1 - t) • dom (rhoBall n) ↔ ∑ j, ‖z j‖ ^ 2 < 1 - t := fun z ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    simp only [dom, rhoBall, Set.mem_ofPred_eq, Pi.smul_apply, norm_smul, mul_pow,
      ← Finset.mul_sum, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, hsq, sub_neg]
    rw [inv_mul_lt_iff₀ (by linarith), mul_one]
  have he : shell n t = dom (rhoBall n) \ (√(1 - t) • dom (rhoBall n)) := by
    ext z
    rw [Set.mem_sdiff, hmem, not_lt]
    simp only [shell, dom, Set.mem_ofPred_eq, rhoBall]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsub : √(1 - t) • dom (rhoBall n) ⊆ dom (rhoBall n) := fun z hz ↦ by
    have := (hmem z).1 hz
    simp only [dom, rhoBall, Set.mem_ofPred_eq]; linarith
  have hv : volume.real (√(1 - t) • dom (rhoBall n)) =
      (1 - t) ^ n * volume.real (dom (rhoBall n)) := by
    have hd : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
      rw [Module.finrank_pi_fintype]; simp [mul_comm]
    rw [measureReal_def, Measure.addHaar_smul, hd, pow_mul, hsq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg (by linarith) _),
      measureReal_def]
  have hb := one_add_mul_le_pow (a := -t) (by linarith) n
  rw [he, measureReal_sdiff hsub (isOpen_domBall.smul₀ hs.ne').measurableSet
    volume_dom_rhoBall_ne_top, hv]
  have hV := volume_real_dom_pos (n := n)
  rw [← sub_eq_add_neg] at hb
  nlinarith

/-! ### The test functions -/

theorem deriv_smoothTransition_of_neg {t : ℝ} (h : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [gt_mem_nhds h] with s hs using
      Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [this.deriv_eq, deriv_const]

/-- The profile of the test function: `-1` for `s ≤ 1 - 2ε` and `0` for `s ≥ 1 - ε`. -/
def profile (ε : ℝ) (s : ℝ) : ℝ := Real.smoothTransition ((s - 1) / ε + 2) - 1

theorem contDiff_profile (ε : ℝ) : ContDiff ℝ ∞ (profile ε) :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)).sub contDiff_const

theorem deriv_profile (ε s : ℝ) :
    deriv (profile ε) s = deriv Real.smoothTransition ((s - 1) / ε + 2) / ε := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) / ε + 2) (1 / ε) s :=
    (((hasDerivAt_id s).sub_const 1).div_const ε).add_const 2
  have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((s - 1) / ε + 2)).hasDerivAt.comp s h1).sub_const 1
  rw [show profile ε = fun s ↦ (Real.smoothTransition ∘ fun s ↦ (s - 1) / ε + 2) s - 1 from rfl,
    h2.deriv]
  ring

/-- The test function. -/
def bump (n : ℕ) (ε : ℝ) (z : Fin n → ℂ) : ℂ := (profile ε (1 + rhoBall n z) : ℂ)

theorem isTest_bump (hε : 0 < ε) : IsTest (dom (rhoBall n)) (bump n ε) := by
  have hsub : tsupport (bump n ε) ⊆ {z | ε ≤ -rhoBall n z} := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_le continuous_const
      (rhoBall_contDiff (m := ∞)).continuous.neg)
    by_contra h
    rw [Set.mem_ofPred_eq, not_le] at h
    refine hz ?_
    have : 1 ≤ (1 + rhoBall n z - 1) / ε + 2 := by
      have : -1 ≤ (1 + rhoBall n z - 1) / ε := by rw [le_div_iff₀ hε]; linarith
      linarith
    rw [bump, profile, Real.smoothTransition.one_of_one_le this, sub_self, Complex.ofReal_zero]
  have hsub' : tsupport (bump n ε) ⊆ dom (rhoBall n) := fun z hz ↦ by
    have : ε ≤ -rhoBall n z := hsub hz
    change rhoBall n z < 0
    linarith
  exact ⟨Complex.ofRealCLM.contDiff.comp ((contDiff_profile ε).comp
      (contDiff_const.add (rhoBall_contDiff (m := ∞)))),
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      ((isDefining_rhoBall n).isBounded.subset hsub'), hsub'⟩

theorem norm_one_add_bump_le (hε : 0 < ε) (hz : z ∈ dom (rhoBall n)) :
    ‖1 + bump n ε z‖ ≤ (shell n (2 * ε)).indicator (fun _ ↦ 1) z := by
  have e : 1 + bump n ε z = (Real.smoothTransition ((1 + rhoBall n z - 1) / ε + 2) : ℂ) := by
    simp [bump, profile]
  rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  by_cases h : z ∈ shell n (2 * ε)
  · rw [Set.indicator_of_mem h]; exact Real.smoothTransition.le_one _
  · rw [Set.indicator_of_notMem h]
    have : 2 * ε < -rhoBall n z := not_le.1 fun h' ↦ h ⟨hz, h'⟩
    refine (Real.smoothTransition.zero_of_nonpos ?_).le
    have : (1 + rhoBall n z - 1) / ε ≤ -2 := by rw [div_le_iff₀ hε]; linarith
    linarith

theorem norm_dzbar_bump_le (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hε : 0 < ε)
    (j : Fin n) (hz : z ∈ dom (rhoBall n)) :
    ‖dzbar j (bump n ε) z‖ ≤ (shell n (2 * ε)).indicator (fun _ ↦ M / ε) z := by
  unfold bump
  rw [dzbar_radial ((contDiff_profile ε).differentiable (by simp) _), deriv_profile, norm_mul,
    Complex.norm_real, norm_div, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
  by_cases h : z ∈ shell n (2 * ε)
  · rw [Set.indicator_of_mem h]
    have h1 := norm_apply_le_one (le_of_lt hz) j
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    calc _ ≤ M / ε * 1 := by gcongr; exact hM _
      _ = _ := mul_one _
  · rw [Set.indicator_of_notMem h]
    have h1 : 2 * ε < -rhoBall n z := not_le.1 fun h' ↦ h ⟨hz, h'⟩
    have h2 : (1 + rhoBall n z - 1) / ε < -2 := by rw [div_lt_iff₀ hε]; linarith
    rw [deriv_smoothTransition_of_neg (by linarith)]
    simp

/-! ### The estimate -/

/-- Young's inequality in the shell. -/
theorem young_shell (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : 2 * ε < 1) (hA : 0 < A) {x r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 2 * ε) : x / ε ≤ A * (r ^ (α - 2) * x ^ 2) + 1 / (2 * A * ε) := by
  have hp : 0 < r ^ (α - 2) := Real.rpow_pos_of_pos hr0 _
  have h1 : (2 * ε)⁻¹ ≤ r ^ (α - 2) := by
    calc (2 * ε)⁻¹ ≤ r⁻¹ := by gcongr
      _ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
      _ ≤ r ^ (α - 2) := Real.rpow_le_rpow_of_exponent_ge hr0 (by linarith) (by linarith)
  set p := r ^ (α - 2)
  have h2 : A * ((2 * ε)⁻¹ * x ^ 2) ≤ A * (p * x ^ 2) := by gcongr
  have h3 : 0 ≤ (A * x - 1) ^ 2 / (2 * A * ε) := by positivity
  have h4 : (A * x - 1) ^ 2 / (2 * A * ε) =
      A * ((2 * ε)⁻¹ * x ^ 2) + 1 / (2 * A * ε) - x / ε := by
    field_simp; ring
  linarith

private theorem norm_volume_add_integral_bump_le (hε : 0 < ε) (hε1 : 2 * ε < 1) :
    ‖(volume.real (dom (rhoBall n)) : ℂ) + ∫ z in dom (rhoBall n), bump n ε z‖ ≤
      2 * ε * n * volume.real (dom (rhoBall n)) := by
  set D := dom (rhoBall n)
  set V := volume.real D
  set S := shell n (2 * ε)
  have hD : MeasurableSet D := measurableSet_domBall
  have hS : MeasurableSet S := measurableSet_shell _
  have hSD : S ⊆ D := shell_subset _
  have hvS : volume.real S ≤ n * (2 * ε) * V := volume_real_shell_le (by linarith) hε1
  have hφ := isTest_bump (n := n) hε
  have i1 : IntegrableOn (fun _ : Fin n → ℂ ↦ (1 : ℂ)) D :=
    integrableOn_const volume_dom_rhoBall_ne_top
  have i2 : IntegrableOn (bump n ε) D :=
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn
  have e : (V : ℂ) + ∫ z in D, bump n ε z = ∫ z in D, (1 + bump n ε z) := by
    rw [integral_add i1 i2]; simp [V]
  rw [e]
  calc _ ≤ ∫ z in D, S.indicator (fun _ ↦ (1 : ℝ)) z := norm_integral_le_of_norm_le
        ((integrableOn_const volume_dom_rhoBall_ne_top).indicator hS)
        ((ae_restrict_iff' hD).2 (.of_forall fun z hz ↦ norm_one_add_bump_le hε hz))
    _ = volume.real S := by
        rw [setIntegral_indicator hS, Set.inter_eq_self_of_subset_right hSD]; simp
    _ ≤ _ := hvS.trans_eq (by ring)

private theorem norm_integral_mul_dzbar_bump_le (hα1 : α ≤ 1)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hε : 0 < ε) (hε1 : 2 * ε < 1) (hA : 0 < A)
    (j : Fin n) {u : (Fin n → ℂ) → ℂ}
    (hu : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) (dom (rhoBall n))) :
    ‖∫ z in dom (rhoBall n), u z * dzbar j (bump n ε) z‖ ≤
      M * A * (∫ z in shell n (2 * ε), (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) +
        M * n * volume.real (dom (rhoBall n)) / A := by
  set D := dom (rhoBall n)
  set V := volume.real D
  set S := shell n (2 * ε)
  set g : (Fin n → ℂ) → ℝ := fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2
  have hD : MeasurableSet D := measurableSet_domBall
  have hS : MeasurableSet S := measurableSet_shell _
  have hSD : S ⊆ D := shell_subset _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hvS : volume.real S ≤ n * (2 * ε) * V := volume_real_shell_le (by linarith) hε1
  have hSfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSD volume_dom_rhoBall_ne_top
  have i3 : IntegrableOn (fun z ↦ M * (A * g z + 1 / (2 * A * ε))) S :=
    (((hu.mono_set hSD).const_mul A).add (integrableOn_const hSfin)).const_mul M
  calc _ ≤ ∫ z in D, S.indicator (fun z ↦ M * (A * g z + 1 / (2 * A * ε))) z := by
        refine norm_integral_le_of_norm_le ((integrable_indicator_iff hS).2 ?_)
          ((ae_restrict_iff' hD).2 (.of_forall fun z hz ↦ ?_))
        · rw [IntegrableOn, Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left hSD]
          exact i3
        · rw [norm_mul]
          have h1 := norm_dzbar_bump_le hM hε j hz
          by_cases h : z ∈ S
          · rw [Set.indicator_of_mem h] at h1 ⊢
            calc _ ≤ ‖u z‖ * (M / ε) := by gcongr
              _ = M * (‖u z‖ / ε) := by ring
              _ ≤ _ := by
                gcongr
                exact young_shell hα1 hε hε1 hA (neg_pos.2 h.1) h.2
          · rw [Set.indicator_of_notMem h] at h1 ⊢
            rw [le_antisymm h1 (norm_nonneg _), mul_zero]
    _ = M * (A * ∫ z in S, g z) + M / (2 * A * ε) * volume.real S := by
        rw [setIntegral_indicator hS, Set.inter_eq_self_of_subset_right hSD, integral_const_mul,
          integral_add ((hu.mono_set hSD).const_mul A) (integrableOn_const hSfin),
          integral_const_mul]
        simp
        ring
    _ ≤ M * (A * ∫ z in S, g z) + M / (2 * A * ε) * (n * (2 * ε) * V) := by gcongr
    _ = _ := by field_simp

theorem volume_le_of_weak (hα1 : α ≤ 1) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hε : 0 < ε) (hε1 : 2 * ε < 1) (hA : 0 < A) (j : Fin n) {u : (Fin n → ℂ) → ℂ}
    (hu : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) (dom (rhoBall n)))
    (hw : ∀ φ, IsTest (dom (rhoBall n)) φ →
      ∫ z in dom (rhoBall n), φ z = -∫ z in dom (rhoBall n), u z * dzbar j φ z) :
    volume.real (dom (rhoBall n)) ≤
      M * A * (∫ z in shell n (2 * ε), (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) +
        M * n * volume.real (dom (rhoBall n)) / A +
          2 * ε * n * volume.real (dom (rhoBall n)) := by
  set D := dom (rhoBall n)
  set V := volume.real D
  have hφ := isTest_bump (n := n) hε
  have b1 := norm_volume_add_integral_bump_le (n := n) hε hε1
  have b2 := norm_integral_mul_dzbar_bump_le hα1 hM hε hε1 hA j hu
  have hV : V = ‖(V : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
  have e : (V : ℂ) = ((V : ℂ) + ∫ z in D, bump n ε z) + ∫ z in D, u z * dzbar j (bump n ε) z := by
    rw [hw _ hφ]; ring
  calc V = ‖((V : ℂ) + ∫ z in D, bump n ε z) + ∫ z in D, u z * dzbar j (bump n ε) z‖ := by
        rw [← e]; exact hV
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- No function with `∫ (1-|z|²)^{α-2}|u|² < ∞` satisfies `∂̄u = dz̄_j + …`, when `α ≤ 1`. -/
theorem not_weak_of_integrableOn (hα1 : α ≤ 1) (j : Fin n) {u : (Fin n → ℂ) → ℂ}
    (hu : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) (dom (rhoBall n)))
    (hw : ∀ φ, IsTest (dom (rhoBall n)) φ →
      ∫ z in dom (rhoBall n), φ z = -∫ z in dom (rhoBall n), u z * dzbar j φ z) : False := by
  set M := TauCeti.logCutoffConst
  have hM0 : 0 < M := TauCeti.logCutoffConst_pos
  have hM := TauCeti.abs_deriv_smoothTransition_le_logCutoffConst
  set V := volume.real (dom (rhoBall n))
  have hV : 0 < V := volume_real_dom_pos
  set A : ℝ := M * n + 1
  have hA : 0 < A := by positivity
  set e : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) / 3
  have he : ∀ k, 0 < e k := fun k ↦ by positivity
  have he1 : ∀ k, 2 * e k < 1 := fun k ↦ by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    simp only [e]; linarith
  have hlim : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 3
    rwa [zero_div] at this
  have hanti : Antitone fun k ↦ shell n (2 * e k) := fun k l hkl z hz ↦ ⟨hz.1, hz.2.trans (by
    simp only [e]; gcongr)⟩
  have hempty : ⋂ k, shell n (2 * e k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
    rw [Set.mem_iInter] at hz
    have h1 : -rhoBall n z ≤ 2 * 0 := ge_of_tendsto' (hlim.const_mul 2) fun k ↦ (hz k).2
    linarith [(hz 0).1]
  have hT := tendsto_setIntegral_of_antitone (fun k ↦ measurableSet_shell (n := n) (2 * e k)) hanti
    ⟨0, hu.mono_set (shell_subset _)⟩
  rw [hempty, setIntegral_empty] at hT
  have hR := ((hT.const_mul (M * A)).add_const (M * n * V / A)).add
    (((hlim.const_mul 2).mul_const (n : ℝ)).mul_const V)
  have := ge_of_tendsto' hR fun k ↦ volume_le_of_weak hα1 hM (he k) (he1 k) hA j hu hw
  simp only [mul_zero, zero_mul, zero_add, add_zero] at this
  rw [le_div_iff₀ hA] at this
  simp only [A] at this
  nlinarith

/-- On functions the norm of `L²_{α-1}` of the ball dominates `∫ (1-|z|²)^{α-2} |u|²`. -/
theorem integrableOn_of_memL2 {u : Form n} (hu : MemL2 (rhoBall n) (α - 1) u) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u ∅ z‖ ^ 2) (dom (rhoBall n)) := by
  have hD := (isOpen_domBall (n := n)).measurableSet
  have hc : ContinuousOn (fun z ↦ (-rhoBall n z) ^ (α - 2)) (dom (rhoBall n)) :=
    (rhoBall_contDiff (m := ∞)).continuous.neg.continuousOn.rpow_const
      fun z hz ↦ .inl (neg_pos.2 hz).ne'
  refine Integrable.mono' (hu.integrable.norm.const_mul (2 ^ n)⁻¹)
    ((hc.aestronglyMeasurable hD).mul ((hu.aestronglyMeasurable ∅).norm.pow 2))
    ((ae_restrict_iff' hD).2 (.of_forall fun z hz ↦ ?_))
  have hr : 0 < -rhoBall n z := neg_pos.2 hz
  have h2 : ‖u ∅ z‖ ^ 2 ≤ ∑ J, ‖u J z‖ ^ 2 :=
    Finset.single_le_sum (f := fun J ↦ ‖u J z‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ ∅)
  have h3 : (∑ j, ‖z j‖ ^ 2) * ‖u ∅ z‖ ^ 2 ≤ ∑ J, ‖wedge z (u · z) J‖ ^ 2 := by
    calc _ = ∑ J ∈ Finset.univ.map ⟨singleton, Finset.singleton_injective⟩,
          ‖wedge z (u · z) J‖ ^ 2 := by
          rw [Finset.sum_map, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [wedge, sgn, mul_pow]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  have h4 : ‖u ∅ z‖ ^ 2 ≤ -rhoBall n z * ∑ J, ‖u J z‖ ^ 2 + ∑ J, ‖wedge z (u · z) J‖ ^ 2 := by
    calc _ = -rhoBall n z * ‖u ∅ z‖ ^ 2 + (∑ j, ‖z j‖ ^ 2) * ‖u ∅ z‖ ^ 2 := by
          simp only [rhoBall]; ring
      _ ≤ _ := by gcongr
  rw [density_ball_self u hz, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), show α - 1 - 1 = α - 2 by ring,
    inv_mul_cancel_left₀ (by positivity)]
  gcongr

/-- **Remark 2**: for `0 < α ≤ 1` the operator `∂̄`, from the functions with
`∫ (1-|z|²)^{α-2}|u|² < ∞` to the closed `(0,1)`-forms of `L²_α` of the ball, is not surjective. -/
theorem remark2_not_surjective (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n) : ∃ f : Form n,
    IsDegree 1 f ∧ IsClosedL2 (rhoBall n) α f ∧
      ∀ u, MemL2 (rhoBall n) (α - 1) u → ¬ IsWeakDbar (dom (rhoBall n)) u f := by
  have hρ := isDefining_rhoBall n
  let j : Fin n := ⟨0, hn⟩
  let f : Form n := fun J _ ↦ basisForm {j} J
  have hf : MemL2 (rhoBall n) α f := MemL2.of_bounded hρ hα0
    (fun _ ↦ aestronglyMeasurable_const) ⟨1, fun J _ _ ↦ norm_basisForm_le _ _⟩
  have h0 : dbar f = 0 := by
    ext J z
    exact Finset.sum_eq_zero fun k _ ↦ by simp [f, dzbar]
  refine ⟨f, fun J hJ ↦ ?_, ⟨hf, ?_⟩, fun u hu h ↦ ?_⟩
  · have : J ≠ {j} := fun e ↦ hJ (by rw [e, Finset.card_singleton])
    ext z
    simp [f, basisForm, this]
  · rw [← h0]
    exact IsWeakDbar.of_contDiffOn isOpen_domBall fun _ ↦ contDiffOn_const
  · refine not_weak_of_integrableOn hα1 j (integrableOn_of_memL2 hu) fun φ hφ ↦ ?_
    simpa [f, basisForm, sgn, Finset.filter_singleton] using h φ hφ {j}

end CH
