/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Hardy

/-!
# Regularity in the ball: families of functions that are null with all their derivatives

A *null class* is a notion of convergence to `0` on the ball that is stable under sums, constants
and multiplication by `z_k`, `z̄_k`. For a null class `Q` we consider the families `g i` such that
`D (g i)` is `Q`-null for every word `D`, and prove that they are stable under the operators of the
`∂̄`-complex. This is used for uniform convergence and for convergence in `L²(dm)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff ENNReal

namespace CH

variable {n : ℕ} {ι : Type*} {l : Filter ι}

/-- A notion of convergence to zero on the ball for families of functions. -/
structure IsNullClass (Q : (ι → (Fin n → ℂ) → ℂ) → Prop) : Prop where
  congr : ∀ {a b : ι → (Fin n → ℂ) → ℂ}, (∀ i, EqOn (a i) (b i) (dom (rhoBall n))) → Q a → Q b
  add : ∀ {a b : ι → (Fin n → ℂ) → ℂ}, (∀ i, ContinuousOn (a i) (dom (rhoBall n))) →
    (∀ i, ContinuousOn (b i) (dom (rhoBall n))) → Q a → Q b → Q fun i z ↦ a i z + b i z
  mul : ∀ {a : ι → (Fin n → ℂ) → ℂ} (c : (Fin n → ℂ) → ℂ), Continuous c →
    (∀ i, ContinuousOn (a i) (dom (rhoBall n))) → Q a → Q fun i z ↦ c z * a i z

/-- Uniform convergence to zero on the open ball. -/
def UnifNull (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ dom (rhoBall n), ‖a i z‖ ≤ ε

/-- Convergence to zero in `L²` of the ball for the Lebesgue measure. -/
def L2Null (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  Tendsto (fun i ↦ eLpNorm (a i) 2 (volume.restrict (dom (rhoBall n)))) l (𝓝 0)

/-- A continuous function is bounded on the ball. -/
theorem exists_bound_ball {c : (Fin n → ℂ) → ℂ} (hc : Continuous c) :
    ∃ C, 0 < C ∧ ∀ z ∈ dom (rhoBall n), ‖c z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_cball.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 1, by positivity, fun z hz ↦ (hC z (ball_subset hz)).trans (le_max_left _ _)⟩

theorem isNullClass_unif (l : Filter ι) : IsNullClass (n := n) (UnifNull l) where
  congr h ha ε hε := (ha ε hε).mono fun i hi z hz ↦ h i hz ▸ hi z hz
  add _ _ ha hb ε hε := by
    filter_upwards [ha (ε / 2) (by positivity), hb (ε / 2) (by positivity)] with i h1 h2 z hz
    linarith [norm_add_le (_ : ℂ) _ |>.trans (add_le_add (h1 z hz) (h2 z hz))]
  mul c hc _ ha ε hε := by
    obtain ⟨C, hC, hb⟩ := exists_bound_ball hc
    filter_upwards [ha (ε / C) (by positivity)] with i hi z hz
    calc _ = ‖c z‖ * _ := norm_mul _ _
      _ ≤ C * (ε / C) := mul_le_mul (hb z hz) (hi z hz) (norm_nonneg _) hC.le
      _ = ε := by field_simp

theorem isNullClass_L2 (l : Filter ι) : IsNullClass (n := n) (L2Null l) where
  congr h ha := ha.congr fun i ↦ eLpNorm_congr_ae
    ((ae_restrict_mem measurableSet_domBall).mono fun z hz ↦ h i hz)
  add {a b} _ _ ha hb := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha.add hb) (fun _ ↦ zero_le) fun i ↦ ?_
    exact eLpNorm_add_le (by norm_num)
  mul {a} c hc ca ha := by
    obtain ⟨C, _, hb⟩ := exists_bound_ball hc
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ha (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun i ↦ ?_
    have : ∀ᵐ z ∂volume.restrict (dom (rhoBall n)), ‖c z * a i z‖ ≤ C * ‖a i z‖ := by
      filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _)
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hc.continuousOn.mul (ca i)).aestronglyMeasurable measurableSet_domBall) this 2

theorem UnifNull.l2Null {a : ι → (Fin n → ℂ) → ℂ}
    (ca : ∀ i, ContinuousOn (a i) (dom (rhoBall n))) (ha : UnifNull l a) : L2Null l a := by
  set V := volume.restrict (dom (rhoBall n)) univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
    rw [Measure.restrict_apply_univ]; exact volume_ball_lt_top.ne)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun δ : ℝ ↦ V * ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h1 (.inr hVt)
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [ha δ hδ] with i hi
  have : ∀ᵐ z ∂volume.restrict (dom (rhoBall n)), ‖a i z‖ ≤ δ := by
    filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz using hi z hz
  exact (eLpNorm_le_of_ae_bound ((ca i).aestronglyMeasurable measurableSet_domBall) this).trans hδε

/-! ### Families null with all derivatives -/

/-- `D (g i)` is `Q`-null for every word `D`, and the `g i` are smooth on the ball. -/
structure AllNull (Q : (ι → (Fin n → ℂ) → ℂ) → Prop) (g : ι → (Fin n → ℂ) → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (g i) (dom (rhoBall n))
  null : ∀ D, Q fun i ↦ wd D (g i)

namespace AllNull

variable {Q : (ι → (Fin n → ℂ) → ℂ) → Prop} {g h : ι → (Fin n → ℂ) → ℂ}

theorem congr (hQ : IsNullClass Q) (hg : AllNull Q g)
    (e : ∀ i, EqOn (g i) (h i) (dom (rhoBall n))) : AllNull Q h :=
  ⟨fun i ↦ (hg.smooth i).congr fun _ hz ↦ (e i hz).symm,
    fun D ↦ hQ.congr (fun i ↦ wd_congr isOpen_domBall (e i) D) (hg.null D)⟩

theorem dz (hg : AllNull Q g) (j : Fin n) : AllNull Q fun i ↦ CH.dz j (g i) :=
  ⟨fun i ↦ ContDiffOn.dz j isOpen_domBall (hg.smooth i), fun D ↦ by
    have h := hg.null (D ++ [.inl j])
    simp only [wd_append] at h
    exact h⟩

theorem dzbar (hg : AllNull Q g) (j : Fin n) : AllNull Q fun i ↦ CH.dzbar j (g i) :=
  ⟨fun i ↦ ContDiffOn.dzbar j isOpen_domBall (hg.smooth i), fun D ↦ by
    have h := hg.null (D ++ [.inr j])
    simp only [wd_append] at h
    exact h⟩

theorem add (hQ : IsNullClass Q) (hg : AllNull Q g) (hh : AllNull Q h) :
    AllNull Q fun i z ↦ g i z + h i z := by
  refine ⟨fun i ↦ (hg.smooth i).add (hh.smooth i), fun D ↦ ?_⟩
  refine hQ.congr (fun i z hz ↦ ?_) (hQ.add
    (fun i ↦ (ContDiffOn.wd isOpen_domBall (hg.smooth i) D).continuousOn)
    (fun i ↦ (ContDiffOn.wd isOpen_domBall (hh.smooth i) D).continuousOn) (hg.null D) (hh.null D))
  exact (wd_add isOpen_domBall (hg.smooth i) (hh.smooth i) D hz).symm

/-- Multiplication by a globally smooth function. -/
theorem mul (hQ : IsNullClass Q) {c : (Fin n → ℂ) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hg : AllNull Q g) : AllNull Q fun i z ↦ c z * g i z := by
  refine ⟨fun i ↦ hc.contDiffOn.mul (hg.smooth i), fun D ↦ ?_⟩
  induction D using List.reverseRecOn generalizing c g with
  | nil => exact hQ.mul c hc.continuous (fun i ↦ (hg.smooth i).continuousOn) (hg.null [])
  | append_singleton D d ih =>
    have hd (i : ι) (z) (hz : z ∈ dom (rhoBall n)) : DifferentiableAt ℝ (g i) z :=
      ((hg.smooth i).contDiffAt (isOpen_domBall.mem_nhds hz)).differentiableAt (by simp)
    have cd := hc.differentiable (by simp)
    simp only [wd_append]
    rcases d with j | j
    · refine hQ.congr
        (a := fun i ↦ wd D fun z ↦ CH.dz j c z * g i z + c z * CH.dz j (g i) z)
        (fun i ↦ wd_congr isOpen_domBall (fun z hz ↦ ?_) D)
        (hQ.congr (fun i ↦ ?_) (hQ.add ?_ ?_
          (ih (contDiff_infty_dz j hc) hg) (ih hc (hg.dz j))))
      · exact (dz_mul (cd z) (hd i z hz)).symm
      · exact fun z hz ↦ (wd_add isOpen_domBall
          ((contDiff_infty_dz j hc).contDiffOn.mul (hg.smooth i))
          (hc.contDiffOn.mul ((hg.dz j).smooth i)) D hz).symm
      · exact fun i ↦ (ContDiffOn.wd isOpen_domBall
          ((contDiff_infty_dz j hc).contDiffOn.mul (hg.smooth i)) D).continuousOn
      · exact fun i ↦ (ContDiffOn.wd isOpen_domBall
          (hc.contDiffOn.mul ((hg.dz j).smooth i)) D).continuousOn
    · refine hQ.congr
        (a := fun i ↦ wd D fun z ↦ CH.dzbar j c z * g i z + c z * CH.dzbar j (g i) z)
        (fun i ↦ wd_congr isOpen_domBall (fun z hz ↦ ?_) D)
        (hQ.congr (fun i ↦ ?_) (hQ.add ?_ ?_
          (ih (contDiff_infty_dzbar j hc) hg) (ih hc (hg.dzbar j))))
      · exact (dzbar_mul (cd z) (hd i z hz)).symm
      · exact fun z hz ↦ (wd_add isOpen_domBall
          ((contDiff_infty_dzbar j hc).contDiffOn.mul (hg.smooth i))
          (hc.contDiffOn.mul ((hg.dzbar j).smooth i)) D hz).symm
      · exact fun i ↦ (ContDiffOn.wd isOpen_domBall
          ((contDiff_infty_dzbar j hc).contDiffOn.mul (hg.smooth i)) D).continuousOn
      · exact fun i ↦ (ContDiffOn.wd isOpen_domBall
          (hc.contDiffOn.mul ((hg.dzbar j).smooth i)) D).continuousOn

theorem const_mul (hQ : IsNullClass Q) (c : ℂ) (hg : AllNull Q g) :
    AllNull Q fun i z ↦ c * g i z := hg.mul hQ contDiff_const

theorem sub (hQ : IsNullClass Q) (hg : AllNull Q g) (hh : AllNull Q h) :
    AllNull Q fun i z ↦ g i z - h i z :=
  (hg.add hQ (hh.const_mul hQ (-1))).congr hQ fun i z _ ↦ by ring

theorem zero (hQ : IsNullClass Q) (hg : AllNull Q g) :
    AllNull Q fun (_ : ι) (_ : Fin n → ℂ) ↦ (0 : ℂ) :=
  (hg.const_mul hQ 0).congr hQ fun i z _ ↦ by ring

theorem sum (hQ : IsNullClass Q) {κ : Type*} (s : Finset κ) {G : κ → ι → (Fin n → ℂ) → ℂ}
    (h0 : AllNull Q fun (_ : ι) (_ : Fin n → ℂ) ↦ (0 : ℂ)) (hG : ∀ k ∈ s, AllNull Q (G k)) :
    AllNull Q fun i z ↦ ∑ k ∈ s, G k i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    refine ((hG a (by simp)).add hQ (ih fun k hk ↦ hG k (by simp [hk]))).congr hQ fun i z _ ↦ ?_
    simp [Finset.sum_insert ha]

theorem rot (hQ : IsNullClass Q) (hg : AllNull Q g) (j : Fin n) :
    AllNull Q fun i ↦ CH.rot j (g i) :=
  ((hg.dz j).mul hQ (contDiff_apply ℝ (fun _ ↦ ℂ) j)).sub hQ
    ((hg.dzbar j).mul hQ (contDiff_conj_coord j))

theorem starTerm (hQ : IsNullClass Q) (hg : AllNull Q g) (j : Fin n) (c : ℂ) :
    AllNull Q fun i ↦ CH.starTerm j c (g i) :=
  (((hg.dz j).const_mul hQ (-1)).add hQ ((((AllNull.sum hQ Finset.univ (hg.zero hQ) fun k _ ↦
    (hg.dz k).mul hQ (contDiff_apply ℝ (fun _ ↦ ℂ) k))).add hQ (hg.const_mul hQ c)).mul hQ
      (contDiff_conj_coord j))).congr hQ fun i z _ ↦ by simp only [CH.starTerm, eulerFn]; ring

/-- `lieRot j` preserves null families of forms. -/
theorem lieRot (hQ : IsNullClass Q) {F : ι → Form n} (hF : ∀ J, AllNull Q fun i ↦ F i J)
    (j : Fin n) (J : Finset (Fin n)) : AllNull Q fun i ↦ CH.lieRot j (F i) J :=
  ((hF J).rot hQ j).sub hQ ((hF J).const_mul hQ _)

theorem dbar (hQ : IsNullClass Q) {F : ι → Form n} (hF : ∀ J, AllNull Q fun i ↦ F i J)
    (J : Finset (Fin n)) : AllNull Q fun i ↦ CH.dbar (F i) J :=
  AllNull.sum hQ J ((hF J).zero hQ) fun j _ ↦ ((hF _).dzbar j).const_mul hQ _

theorem dbarStarBall (hQ : IsNullClass Q) {F : ι → Form n} (hF : ∀ J, AllNull Q fun i ↦ F i J)
    (α : ℝ) (J : Finset (Fin n)) : AllNull Q fun i ↦ CH.dbarStarBall α (F i) J :=
  AllNull.sum hQ Jᶜ ((hF J).zero hQ) fun j _ ↦ ((hF _).starTerm hQ j _).const_mul hQ _

theorem boxBall (hQ : IsNullClass Q) {F : ι → Form n} (hF : ∀ J, AllNull Q fun i ↦ F i J)
    (α : ℝ) (J : Finset (Fin n)) : AllNull Q fun i ↦ CH.boxBall α (F i) J :=
  (AllNull.dbar hQ (fun I ↦ AllNull.dbarStarBall hQ hF α I) J).add hQ
    (AllNull.dbarStarBall hQ (fun I ↦ AllNull.dbar hQ hF I) α J)

theorem l2Null (hg : AllNull (UnifNull l) g) : AllNull (L2Null l) g :=
  ⟨hg.smooth, fun D ↦ (hg.null D).l2Null fun i ↦
    (ContDiffOn.wd isOpen_domBall (hg.smooth i) D).continuousOn⟩

end AllNull

end CH
