/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Hilbert
public import CanonicalHomotopy.Boundary.Weak
public import CanonicalHomotopy.SolvabilityB.Neighbourhood
import CanonicalHomotopy.Boundary.Existence
import CanonicalHomotopy.Solvability.ThreeWeight
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# From the equation in `D` to the equation on `∂D`

`HasTrace ρ F f` says that `F` is a `∂̄`-closed form on `D` whose boundary values are `f`, in the
sense of Stokes' formula. If `F ∈ L²(D)`, then `f` is in the range of `∂̄_b`: the solutions `u_k`
of `∂̄u_k = F` with `∫_{0 < -ρ < ε_k} |u_k|² = O(ε_k)` have weak limits on `∂D` (module M15, part
B; see `blueprint/M15_SolvabilityB.md`, section 3).

## Main statements

* `HasTrace.isWeakDbar`: `F` is closed.
* `integral_wedge_mul_cutoff`: Stokes' formula with a cutoff near `∂D`.
* `exists_memLp_tendsto_shell`: weak compactness of the normalized integrals over the shells.
* `HasTrace.exists_isWeakDbarB`: the solution on `∂D`.

## Implementation notes

The weak limits are taken along the ultrafilter `hyperfilter ℕ`, so that all the coefficients have a
limit along the same filter and no subsequence is chosen.
-/

@[expose] public section

open MeasureTheory Set Finset Filter
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f u F : Form n} {χ : ℝ → ℝ} {φ : (Fin n → ℂ) → ℂ}

/-! ## Closed forms with boundary values -/

/-- `F` is a closed form on `D` with the boundary values `f`, in the sense of distributions:
`∫_D ∂̄φ ∧ F dm = ∫_{∂D} (∂̄ρ ∧ f) φ dσ₀` for all smooth functions `φ` on `ℂⁿ`. -/
def HasTrace (ρ : (Fin n → ℂ) → ℝ) (F f : Form n) : Prop :=
  ∀ φ : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ φ → ∀ J,
    ∫ z in dom ρ, wedge (fun j ↦ dzbar j φ z) (F · z) J = ∫ x, tang ρ f x J * φ x ∂bdryMeasure ρ

/-- A form with boundary values is `∂̄`-closed in `D`. -/
theorem HasTrace.isWeakDbar (hρ : IsDefining ρ) (h : HasTrace ρ F f)
    (hF : ∀ J, LocallyIntegrableOn (F J) (dom ρ)) : IsWeakDbar (dom ρ) F 0 := by
  intro φ hφ J
  have hD := isOpen_dom hρ
  have h0 : ∫ x, tang ρ f x J * φ x ∂bdryMeasure ρ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_frontier ρ] with x hx
    rw [hD.frontier_eq] at hx
    simp [hφ.eq_zero hx.2]
  have h1 := h φ hφ.1 J
  rw [h0] at h1
  have h2 : ∫ z in dom ρ, wedge (fun j ↦ dzbar j φ z) (F · z) J =
      ∑ j ∈ J, sgn j J * ∫ z in dom ρ, F (J.erase j) z * dzbar j φ z := by
    have h3 (z : Fin n → ℂ) : wedge (fun j ↦ dzbar j φ z) (F · z) J =
        ∑ j ∈ J, sgn j J * (F (J.erase j) z * dzbar j φ z) :=
      sum_congr rfl fun j _ ↦ by ring
    simp only [h3]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · exact fun j _ ↦ (integrableOn_mul_isTest hD (hF _) (hφ.dzbar j)).const_mul _
  rw [← h2, h1]
  simp

/-! ## Stokes' formula with a cutoff -/

/-- `∂̄(∂̄φ) = 0`, multiplied by a form `v`. -/
theorem sum_sgn_mul_wedge_dzbar_dzbar (hφ : ContDiff ℝ ∞ φ) (z : Fin n → ℂ)
    (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ J, sgn j J * wedge (fun k ↦ dzbar k (dzbar j φ) z) v (J.erase j) = 0 := by
  set V : Fin n → Fin n → Finset (Fin n) → ℂ := fun j k ↦ dzbar k (dzbar j φ) z • v
  have hsym : ∀ j k, V j k = V k j := by
    intro j k
    have h2 : ContDiffAt ℝ 2 φ z := hφ.contDiffAt.of_le (by norm_cast)
    have h : dzbar k (dzbar j φ) z = dzbar j (dzbar k φ) z :=
      dzbar_dzbar_comm (j := k) (k := j) h2
    simp only [V, h]
  have hsum := congrFun (sum_wedge_wedge_eq_zero hsym) J
  have h1 (j : Fin n) : ∑ k, wedge (Pi.single j 1) (wedge (Pi.single k 1) (V j k)) =
      wedge (Pi.single j 1) (wedge (fun k ↦ dzbar k (dzbar j φ) z) v) := by
    rw [wedge_eq_sum (fun k ↦ dzbar k (dzbar j φ) z) v, wedge_sum]
    simp only [V, wedge_smul]
  simp only [h1, Finset.sum_apply, wedge_single, Pi.zero_apply] at hsum
  rwa [sum_ite_mem, Finset.univ_inter] at hsum

/-- If `∂̄u = F` in `D`, then `∫_D χ(-ρ/ε) ∂̄φ ∧ F = ∫_D ε⁻¹ χ'(-ρ/ε) ∂̄φ ∧ ∂̄ρ ∧ u`, for a cutoff
`χ` that vanishes near `0`. -/
theorem integral_wedge_mul_cutoff (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u F)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hF : ∀ J, LocallyIntegrableOn (F J) (dom ρ))
    (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ s ≤ 1, χ s = 0) {ε : ℝ} (hε : 0 < ε)
    (J : Finset (Fin n)) :
    ∫ z in dom ρ, wedge (fun j ↦ dzbar j φ z) (F · z) J * ((χ (-ρ z / ε) : ℝ) : ℂ) =
      ∑ j ∈ J, ∑ k ∈ J.erase j, sgn j J * sgn k (J.erase j) *
        ∫ z in dom ρ, ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) *
          (u ((J.erase j).erase k) z * (dbarRho ρ z k * dzbar j φ z)) := by
  have hD := isOpen_dom hρ
  set χe : (Fin n → ℂ) → ℂ := fun z ↦ ((χ (-ρ z / ε) : ℝ) : ℂ)
  set η : (Fin n → ℂ) → ℂ := fun z ↦ ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ)
  have hχt : IsTest (dom ρ) χe := by
    refine isTest_comp_rho hρ (h := fun t ↦ χ (t / ε)) (m := ∞)
      (hχ.comp (contDiff_id.div_const ε)) hε (fun t ht ↦ h0 _ ?_) le_rfl
    rwa [div_le_one hε]
  have hηt : IsTest (dom ρ) η := by
    have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
    refine isTest_comp_rho hρ (h := fun t ↦ deriv χ (t / ε) / ε) (m := ∞)
      ((hd.comp (contDiff_id.div_const ε)).div_const ε) (half_pos hε) (fun t ht ↦ ?_) le_rfl
    have h1 : t / ε < 1 := by
      rw [div_lt_one hε]
      linarith
    have h2 : χ =ᶠ[𝓝 (t / ε)] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds h1] with s hs using h0 s hs.le
    rw [h2.deriv_eq, deriv_const, zero_div]
  have hΦ (j : Fin n) : ContDiff ℝ ∞ (dzbar j φ) := contDiff_dzbar hφ le_rfl
  have hI (w : (Fin n → ℂ) → ℂ) (hw : LocallyIntegrableOn w (dom ρ)) (Φ : (Fin n → ℂ) → ℂ)
      (hΦ : ContDiff ℝ ∞ Φ) : IntegrableOn (fun z ↦ w z * (Φ z * χe z)) (dom ρ) :=
    integrableOn_mul_isTest hD hw (hχt.mul_contDiffOn hD hΦ.contDiffOn)
  have key (j : Fin n) := IsWeakDbar.integral_mul_cutoff hρ h hu (hΦ j).contDiffOn (J.erase j)
    hχ h0 hε
  have hL : ∫ z in dom ρ, wedge (fun j ↦ dzbar j φ z) (F · z) J * χe z =
      ∑ j ∈ J, sgn j J * ∫ z in dom ρ, F (J.erase j) z * dzbar j φ z * χe z := by
    have h1 (z : Fin n → ℂ) : wedge (fun j ↦ dzbar j φ z) (F · z) J * χe z =
        ∑ j ∈ J, sgn j J * (F (J.erase j) z * dzbar j φ z * χe z) := by
      rw [wedge, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring
    simp only [h1]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro j _
      simp only [mul_assoc (F _ _)]
      exact (hI _ (hF _) _ (hΦ j)).const_mul _
  have hZ : ∑ j ∈ J, sgn j J *
      ∫ z in dom ρ, wedge (fun k ↦ dzbar k (dzbar j φ) z) (u · z) (J.erase j) * χe z = 0 := by
    have hW (j : Fin n) : IntegrableOn
        (fun z ↦ wedge (fun k ↦ dzbar k (dzbar j φ) z) (u · z) (J.erase j) * χe z) (dom ρ) := by
      have h1 (z : Fin n → ℂ) :
          wedge (fun k ↦ dzbar k (dzbar j φ) z) (u · z) (J.erase j) * χe z =
          ∑ k ∈ J.erase j, sgn k (J.erase j) *
            (u ((J.erase j).erase k) z * (dzbar k (dzbar j φ) z * χe z)) := by
        rw [wedge, sum_mul]
        exact sum_congr rfl fun k _ ↦ by ring
      simp only [h1]
      exact integrable_finsetSum _ fun k _ ↦
        (hI _ (hu _) _ (contDiff_dzbar (hΦ j) le_rfl)).const_mul _
    have h2 : ∫ z in dom ρ, ∑ j ∈ J, sgn j J *
        (wedge (fun k ↦ dzbar k (dzbar j φ) z) (u · z) (J.erase j) * χe z) = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [← mul_assoc, ← sum_mul, sum_sgn_mul_wedge_dzbar_dzbar hφ z, zero_mul,
        Pi.zero_apply]
    rw [integral_finsetSum _ fun j _ ↦ (hW j).const_mul _] at h2
    simpa only [integral_const_mul] using h2
  have hR (j : Fin n) : ∫ z in dom ρ, η z * (tang ρ u z (J.erase j) * dzbar j φ z) =
      ∑ k ∈ J.erase j, sgn k (J.erase j) *
        ∫ z in dom ρ, η z * (u ((J.erase j).erase k) z * (dbarRho ρ z k * dzbar j φ z)) := by
    have h1 (z : Fin n → ℂ) : η z * (tang ρ u z (J.erase j) * dzbar j φ z) =
        ∑ k ∈ J.erase j, sgn k (J.erase j) *
          (η z * (u ((J.erase j).erase k) z * (dbarRho ρ z k * dzbar j φ z))) := by
      rw [tang, wedge, sum_mul, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    simp only [h1]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · intro k _
      refine Integrable.const_mul ?_ _
      have h2 := integrableOn_mul_isTest hD (hu ((J.erase j).erase k))
        (hηt.mul_contDiffOn hD ((contDiff_dbarRho hρ.contDiff k).mul (hΦ j)).contDiffOn)
      exact h2.congr (Eventually.of_forall fun z ↦ by ring)
  rw [hL]
  calc ∑ j ∈ J, sgn j J * ∫ z in dom ρ, F (J.erase j) z * dzbar j φ z * χe z
      = ∑ j ∈ J, (-(sgn j J * ∫ z in dom ρ,
            wedge (fun k ↦ dzbar k (dzbar j φ) z) (u · z) (J.erase j) * χe z) +
          sgn j J * ∫ z in dom ρ, η z * (tang ρ u z (J.erase j) * dzbar j φ z)) :=
        sum_congr rfl fun j _ ↦ by
          rw [(key j).2, mul_add, mul_neg]
    _ = ∑ j ∈ J, sgn j J * ∫ z in dom ρ, η z * (tang ρ u z (J.erase j) * dzbar j φ z) := by
        rw [sum_add_distrib, sum_neg_distrib, hZ, neg_zero, zero_add]
    _ = _ := sum_congr rfl fun j _ ↦ by
        rw [hR, mul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [mul_assoc]

/-! ## Weak limits on the boundary -/

/-- The inequality of Cauchy–Schwarz for integrals. -/
theorem sq_integral_norm_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ^ 2 ≤ (∫ x, ‖a x‖ ^ 2 ∂μ) * ∫ x, ‖b x‖ ^ 2 ∂μ :=
  TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha.norm hb.norm

/-- Cauchy–Schwarz for the normalized integral over a shell. -/
theorem sq_norm_integral_shell_le (hρ : IsDefining ρ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {a ψ : (Fin n → ℂ) → ℂ}
    (ha : MemLp a 2 (volume.restrict (dom ρ))) (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ‖∫ z in dom ρ, ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (a z * ψ z)‖ ^ 2 ≤
      C ^ 2 * (ε⁻¹ * ∫ z in {z | -(3 * ε) < ρ z ∧ ρ z < 0}, ‖a z‖ ^ 2) *
        (ε⁻¹ * ∫ z in {z | -(3 * ε) < ρ z ∧ ρ z < 0}, ‖ψ z‖ ^ 2) := by
  set S : Set (Fin n → ℂ) := {z | -(3 * ε) < ρ z ∧ ρ z < 0}
  have hSD : S ⊆ dom ρ := fun z hz ↦ hz.2
  have hmono := Measure.restrict_mono hSD (le_refl (volume : Measure (Fin n → ℂ)))
  have ha' := ha.mono_measure hmono
  have hψ' := (memLp_dom_of_continuous hρ hψ).mono_measure hmono
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_dom hρ) hSD fun z hz ↦ ?_]
  · have h1 : ‖∫ z in S, ((deriv χ (-ρ z / ε) / ε : ℝ) : ℂ) * (a z * ψ z)‖ ≤
        ∫ z in S, C / ε * (‖a z‖ * ‖ψ z‖) := by
      refine norm_integral_le_of_norm_le ((ha'.norm.integrable_mul hψ'.norm).const_mul _)
        (Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      gcongr
      exact hC _
    have h3 := sq_integral_norm_mul_le ha' hψ'
    rw [integral_const_mul] at h1
    calc _ ≤ (C / ε * ∫ z in S, ‖a z‖ * ‖ψ z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (C / ε) ^ 2 * (∫ z in S, ‖a z‖ * ‖ψ z‖) ^ 2 := by ring
      _ ≤ (C / ε) ^ 2 * ((∫ z in S, ‖a z‖ ^ 2) * ∫ z in S, ‖ψ z‖ ^ 2) := by gcongr
      _ = _ := by ring
  · have h4 : 3 ≤ -ρ z / ε := by
      rw [le_div_iff₀ hε]
      by_contra h
      exact hz.2 ⟨by linarith, hz.1⟩
    simp [h2 _ (by linarith : 2 < -ρ z / ε)]

/-- The limit along the ultrafilter of the normalized integrals over the shells, for one function
`ψ`. -/
theorem exists_tendsto_shell_hyperfilter (hρ : IsDefining ρ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) {a : ℕ → (Fin n → ℂ) → ℂ}
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict (dom ρ))) {B : ℝ}
    (hB : ∀ k, (ε k)⁻¹ * ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖a k z‖ ^ 2 ≤ B)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Continuous ψ) :
    ∃ l : ℂ, Tendsto (fun k ↦ ∫ z in dom ρ, ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) *
      (a k z * ψ z)) (hyperfilter ℕ) (𝓝 l) ∧
        ‖l‖ ^ 2 ≤ 3 * C ^ 2 * B * ∫ x, ‖ψ x‖ ^ 2 ∂bdryMeasure ρ := by
  set t : ℕ → ℂ := fun k ↦ ∫ z in dom ρ, ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) * (a k z * ψ z)
  set P : ℕ → ℝ := fun k ↦ (ε k)⁻¹ * ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖ψ z‖ ^ 2 with hP
  have hP0 (k) : 0 ≤ P k := mul_nonneg (inv_pos.2 (hε k)).le (by positivity)
  have h3 : Tendsto (fun k ↦ 3 * ε k) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using hε0.const_mul 3, Eventually.of_forall fun k ↦ by have := hε k; simpa⟩
  have hPt : Tendsto P atTop (𝓝 (3 * ∫ x, ‖ψ x‖ ^ 2 ∂bdryMeasure ρ)) := by
    refine ((((isLevelMeasure_bdryMeasure hρ).tendsto _ (hψ.norm.pow 2)).comp h3).const_mul
      3).congr fun k ↦ ?_
    have := (hε k).ne'
    simp only [hP, Function.comp]
    field_simp
    rfl
  have ht (k) : ‖t k‖ ^ 2 ≤ C ^ 2 * B * P k :=
    (sq_norm_integral_shell_le hρ hC h2 (ha k) hψ (hε k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB k) (sq_nonneg C)) (hP0 k))
  obtain ⟨M, hM⟩ := hPt.bddAbove_range
  have hB0 : 0 ≤ B := (mul_nonneg (inv_pos.2 (hε 0)).le (by positivity)).trans (hB 0)
  have hb (k) : t k ∈ Metric.closedBall (0 : ℂ) √(C ^ 2 * B * M) := by
    rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le ((ht k).trans
      (mul_le_mul_of_nonneg_left (hM ⟨k, rfl⟩) (by positivity)))
  obtain ⟨l, -, hl⟩ := (isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds
    ((hyperfilter ℕ).map t) (by
      rw [Ultrafilter.coe_map, le_principal_iff]; exact Filter.mem_map.2 (univ_mem' hb))
  rw [Ultrafilter.coe_map] at hl
  have hl' : Tendsto t (hyperfilter ℕ) (𝓝 l) := hl
  refine ⟨l, hl', ?_⟩
  have h5 := le_of_tendsto_of_tendsto' (hl'.norm.pow 2)
    ((hPt.const_mul (C ^ 2 * B)).mono_left Nat.hyperfilter_le_atTop) ht
  exact h5.trans_eq (by ring)

/-- The limits of the previous lemma are a linear function of `ψ`. -/
theorem exists_linearMap_tendsto_shell (hρ : IsDefining ρ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) {a : ℕ → (Fin n → ℂ) → ℂ}
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict (dom ρ))) {B : ℝ}
    (hB : ∀ k, (ε k)⁻¹ * ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖a k z‖ ^ 2 ≤ B) :
    ∃ Λ : C(Fin n → ℂ, ℂ) →ₗ[ℂ] ℂ, ∀ ψ : C(Fin n → ℂ, ℂ),
      Tendsto (fun k ↦ ∫ z in dom ρ, ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) * (a k z * ψ z))
        (hyperfilter ℕ) (𝓝 (Λ ψ)) ∧
        ‖Λ ψ‖ ^ 2 ≤ 3 * C ^ 2 * B * ∫ x, ‖ψ x‖ ^ 2 ∂bdryMeasure ρ := by
  choose Λ hΛ using fun ψ : C(Fin n → ℂ, ℂ) ↦
    exists_tendsto_shell_hyperfilter hρ hC h2 hε hε0 ha hB ψ.continuous
  have := isFiniteMeasure_restrict_dom hρ
  have hI (k : ℕ) (ψ : C(Fin n → ℂ, ℂ)) : IntegrableOn
      (fun z ↦ ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) * (a k z * ψ z)) (dom ρ) := by
    have hc : Continuous fun z ↦ ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) * ψ z :=
      (Complex.continuous_ofReal.comp (((hχ.continuous_deriv (by simp)).comp
        (hρ.contDiff.continuous.neg.div_const _)).div_const _)).mul ψ.continuous
    obtain ⟨M, hM⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hc.continuousOn
    have h1 := Integrable.mul_bdd ((ha k).integrable one_le_two) hc.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_dom hρ)).mono fun z hz ↦ hM z (subset_closure hz))
    exact h1.congr (Eventually.of_forall fun z ↦ by ring)
  refine ⟨{ toFun := Λ, map_add' := fun ψ₁ ψ₂ ↦ ?_, map_smul' := fun c ψ ↦ ?_ }, hΛ⟩
  · refine tendsto_nhds_unique (hΛ (ψ₁ + ψ₂)).1 (((hΛ ψ₁).1.add (hΛ ψ₂).1).congr fun k ↦ ?_)
    rw [← integral_add (hI k ψ₁) (hI k ψ₂)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [add_apply]; ring)
  · refine tendsto_nhds_unique (hΛ (c • ψ)).1 (((hΛ ψ).1.const_mul c).congr fun k ↦ ?_)
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [smul_apply, smul_eq_mul]; ring)

/-- The theorem of Riesz for a functional on the continuous functions that is bounded in the norm of
`L²(σ₀)`. -/
theorem exists_memLp_of_linearMap (hρ : IsDefining ρ) (Λ : C(Fin n → ℂ, ℂ) →ₗ[ℂ] ℂ) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ ψ, ‖Λ ψ‖ ^ 2 ≤ A * ∫ x, ‖ψ x‖ ^ 2 ∂bdryMeasure ρ) :
    ∃ w, MemLp w 2 (bdryMeasure ρ) ∧ ∀ ψ, Λ ψ = ∫ x, w x * ψ x ∂bdryMeasure ρ := by
  have hm (ψ : C(Fin n → ℂ, ℂ)) : MemLp ψ 2 (bdryMeasure ρ) :=
    (memLp_top_bdryMeasure hρ ψ.continuous.continuousOn).mono_exponent le_top
  let T : C(Fin n → ℂ, ℂ) →ₗ[ℂ] Lp ℂ 2 (bdryMeasure ρ) :=
    { toFun := fun ψ ↦ (hm ψ).toLp ψ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rfl)
      map_smul' := fun c ψ ↦ by
        change (hm (c • ψ)).toLp _ = c • (hm ψ).toLp _
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rfl) }
  have hT (ψ : C(Fin n → ℂ, ℂ)) : ‖Λ ψ‖ ≤ √A * ‖T ψ‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (T ψ)), ← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ((h ψ).trans_eq ?_)
    rw [show ‖T ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂bdryMeasure ρ from norm_toLp_sq (hm ψ)]
  obtain ⟨x, -, hx⟩ := ThreeWeight.exists_riesz T Λ (Real.sqrt_nonneg _) hT
  refine ⟨fun y ↦ conj (x y), (Lp.memLp x).star, fun ψ ↦ ?_⟩
  rw [← hx ψ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hm ψ).coeFn_toLp] with y hy
  change inner ℂ (x y) ((hm ψ).toLp ψ y) = _
  rw [hy, RCLike.inner_apply, mul_comm]

/-- Weak compactness: if `∫_{0 < -ρ < 3ε_k} |a_k|² ≤ B ε_k`, then the measures `ε_k⁻¹ χ'(-ρ/ε_k)
a_k dm` have a weak limit `w dσ₀` with `w ∈ L²(σ₀)`. -/
theorem exists_memLp_tendsto_shell (hρ : IsDefining ρ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) {a : ℕ → (Fin n → ℂ) → ℂ}
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict (dom ρ))) {B : ℝ}
    (hB : ∀ k, (ε k)⁻¹ * ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖a k z‖ ^ 2 ≤ B) :
    ∃ w, MemLp w 2 (bdryMeasure ρ) ∧ ∀ ψ : (Fin n → ℂ) → ℂ, Continuous ψ →
      Tendsto (fun k ↦ ∫ z in dom ρ, ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) * (a k z * ψ z))
        (hyperfilter ℕ) (𝓝 (∫ x, w x * ψ x ∂bdryMeasure ρ)) := by
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_tendsto_shell hρ hχ hC h2 hε hε0 ha hB
  have hB0 : 0 ≤ B := (mul_nonneg (inv_pos.2 (hε 0)).le (by positivity)).trans (hB 0)
  obtain ⟨w, hw, h⟩ := exists_memLp_of_linearMap hρ Λ (A := 3 * C ^ 2 * B) (by positivity)
    fun ψ ↦ (hΛ ψ).2
  exact ⟨w, hw, fun ψ hψ ↦ h ⟨ψ, hψ⟩ ▸ (hΛ ⟨ψ, hψ⟩).1⟩

/-! ## The solution on the boundary -/

/-- A form with coefficients in `L²(σ₀)` is in `L²_b`. -/
theorem memL2B_of_memLp (hρ : IsDefining ρ) (hu : ∀ J, MemLp (u J) 2 (bdryMeasure ρ)) :
    MemL2B ρ u := by
  refine (memL2B_iff_memLp_tang hρ).2 fun K ↦ ?_
  have h : (fun x ↦ tang ρ u x K) =
      fun x ↦ ∑ j ∈ K, sgn j K * (dbarRho ρ x j * u (K.erase j) x) :=
    funext fun x ↦ sum_congr rfl fun j _ ↦ by ring
  rw [h]
  refine memLp_finsetSum _ fun j _ ↦ MemLp.const_mul ?_ _
  exact MemLp.fun_mul (r := 2)
    (memLp_top_bdryMeasure hρ (contDiff_dbarRho hρ.contDiff j).continuous.continuousOn) (hu _)

/-- The integral of `∂̄φ ∧ ∂̄ρ ∧ u` over `∂D`, in terms of the coefficients of `u`. -/
theorem integral_wedge_tang_eq_sum (hρ : IsDefining ρ)
    (hu : ∀ J, MemLp (u J) 2 (bdryMeasure ρ)) (hφ : ContDiff ℝ ∞ φ) (J : Finset (Fin n)) :
    ∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ u x) J ∂bdryMeasure ρ =
      ∑ j ∈ J, ∑ k ∈ J.erase j, sgn j J * sgn k (J.erase j) *
        ∫ x, u ((J.erase j).erase k) x * (dbarRho ρ x k * dzbar j φ x) ∂bdryMeasure ρ := by
  have hI (j k : Fin n) (K : Finset (Fin n)) : Integrable
      (fun x ↦ u K x * (dbarRho ρ x k * dzbar j φ x)) (bdryMeasure ρ) := by
    have hc : Continuous fun x ↦ dbarRho ρ x k * dzbar j φ x :=
      (contDiff_dbarRho hρ.contDiff k).continuous.mul
        (contDiff_dzbar (m := 0) hφ (by simp)).continuous
    exact (MemLp.fun_mul (r := 2) (hu K)
      (memLp_top_bdryMeasure hρ hc.continuousOn)).integrable one_le_two |>.congr
        (Eventually.of_forall fun x ↦ by ring)
  have h (x : Fin n → ℂ) : wedge (fun j ↦ dzbar j φ x) (tang ρ u x) J =
      ∑ j ∈ J, ∑ k ∈ J.erase j, sgn j J * sgn k (J.erase j) *
        (u ((J.erase j).erase k) x * (dbarRho ρ x k * dzbar j φ x)) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [tang, wedge, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp only [h]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hI j k _).const_mul _]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hI j k _).const_mul _]
  exact sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- If `f` is the boundary value of a closed form `F ∈ L²(D)` of degree `q + 1`, then `f` is in the
range of `∂̄_b`. -/
theorem HasTrace.exists_isWeakDbarB (hρ : IsDefining ρ) (h : HasTrace ρ F f)
    (hFq : IsDegree (q + 1) F) (hF : ∀ J, MemLp (F J) 2 (volume.restrict (dom ρ))) :
    ∃ u, MemL2B ρ u ∧ IsWeakDbarB ρ u f := by
  obtain ⟨C₀, -, hE⟩ := exists_isWeakDbar_dom_shell hρ
  set I : ℝ := ∫ z in dom ρ, normSum (F · z)
  have hFl (J) : LocallyIntegrableOn (F J) (dom ρ) := locallyIntegrableOn_of_memLp_two (hF J)
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε (k) : 0 < ε k := Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u _ huL hud hus using fun k ↦
    hE q F hFq hF (h.isWeakDbar hρ hFl) (3 * ε k) (by linarith [hε k])
  have hB (J) (k : ℕ) : (ε k)⁻¹ * ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖u k J z‖ ^ 2 ≤
      3 * C₀ * I := by
    have hsub : {z | -(3 * ε k) < ρ z ∧ ρ z < 0} ⊆ dom ρ := fun z hz ↦ hz.2
    have h1 : ∫ z in {z | -(3 * ε k) < ρ z ∧ ρ z < 0}, ‖u k J z‖ ^ 2 ≤
        C₀ * (3 * ε k) * I := by
      refine le_trans (setIntegral_mono ?_ ?_ fun z ↦ sq_norm_le_normSum (u k · z) J) (hus k)
      · exact (huL k J).norm.integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)
      · exact (integrableOn_normSum (huL k)).mono_set hsub
    rw [inv_mul_le_iff₀ (hε k)]
    linarith
  obtain ⟨χ, hχ, h0, h1, h01, h2, -, C, -, hC⟩ := exists_step
  choose w hw hwt using fun J ↦ exists_memLp_tendsto_shell hρ hχ (fun s ↦ (hC s).1) h2 hε hε0
    (fun k ↦ huL k J) (hB J)
  refine ⟨w, memL2B_of_memLp hρ hw, fun φ hφ J ↦ ?_⟩
  have hFi (K) : IntegrableOn (F K) (dom ρ) := by
    have := isFiniteMeasure_restrict_dom hρ
    exact (hF K).integrable one_le_two
  have hG : IntegrableOn (fun z ↦ wedge (fun j ↦ dzbar j φ z) (F · z) J) (dom ρ) := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hc : Continuous (dzbar j φ) := (contDiff_dzbar (m := 0) hφ (by simp)).continuous
    obtain ⟨M, hM⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hc.continuousOn
    have h1 := Integrable.mul_bdd (hFi (J.erase j)) hc.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_dom hρ)).mono fun z hz ↦ hM z (subset_closure hz))
    exact (h1.const_mul (sgn j J)).congr (Eventually.of_forall fun z ↦ by ring)
  have hε1 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall hε⟩
  have hL := ((tendsto_integral_mul_cutoff hρ hχ.continuous h1 h01 hG).comp hε1).mono_left
    Nat.hyperfilter_le_atTop
  rw [← h φ hφ J, integral_wedge_tang_eq_sum hρ hw hφ J]
  refine tendsto_nhds_unique hL ?_
  have hR : Tendsto (fun k ↦ ∑ j ∈ J, ∑ l ∈ J.erase j, sgn j J * sgn l (J.erase j) *
      ∫ z in dom ρ, ((deriv χ (-ρ z / ε k) / ε k : ℝ) : ℂ) *
        (u k ((J.erase j).erase l) z * (dbarRho ρ z l * dzbar j φ z))) (hyperfilter ℕ)
      (𝓝 (∑ j ∈ J, ∑ l ∈ J.erase j, sgn j J * sgn l (J.erase j) *
        ∫ x, w ((J.erase j).erase l) x * (dbarRho ρ x l * dzbar j φ x) ∂bdryMeasure ρ)) := by
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun l _ ↦ Tendsto.const_mul _ ?_
    exact hwt _ (fun x ↦ dbarRho ρ x l * dzbar j φ x)
      ((contDiff_dbarRho hρ.contDiff l).continuous.mul
        (contDiff_dzbar (m := 0) hφ (by simp)).continuous)
  refine hR.congr fun k ↦ ?_
  exact (integral_wedge_mul_cutoff hρ (hud k)
    (fun K ↦ locallyIntegrableOn_of_memLp_two (huL k K)) hFl hφ hχ h0 (hε k) J).symm

end CH
