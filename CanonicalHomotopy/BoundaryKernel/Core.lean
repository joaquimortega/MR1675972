/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.ApproxIdentity

/-!
# The boundary values of the canonical solution

If `u` is the canonical solution for `f`, `f` is bounded and `u` is continuous up to the boundary,
then `(ω ∧ u(ω))_J` is the integral of `f` against the contracted boundary kernel, `|ω| = 1`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {z ω ζ : Fin n → ℂ} {T : Finset (Fin n) → ℂ} {f g u : Form n}

/-! ### The pairing with `κ` -/

section Smooth

open scoped ContDiff

theorem isOpen_dom : IsOpen (dom (rhoBall n)) := by
  have : dom (rhoBall n) = {z | nsq z < 1} := by ext z; exact mem_dom_iff
  rw [this]
  exact isOpen_lt continuous_nsq continuous_const

theorem contDiffAt_bdot_left (z ζ : Fin n → ℂ) : ContDiffAt ℝ ∞ (fun x ↦ bdot x z) ζ := by
  have h : (fun x ↦ bdot x z) = bdotR z := by ext x; rw [bdotR_apply]
  rw [h]
  exact (bdotR z).contDiff.contDiffAt

theorem contDiffAt_bdot_right (z ζ : Fin n → ℂ) : ContDiffAt ℝ ∞ (fun x ↦ bdot z x) ζ := by
  have h : (fun x ↦ bdot z x) = (bdotL z).restrictScalars ℝ := by
    ext x; exact (bdotL_apply z x).symm
  rw [h]
  exact ((bdotL z).restrictScalars ℝ).contDiff.contDiffAt

theorem contDiffAt_scalarG (m : ℝ) (p : ℕ) (h : 0 < (1 - bdot ζ z).re) :
    ContDiffAt ℝ ∞ (scalarG m p z) ζ := by
  have h0 : 0 < (1 - bdot z ζ).re := by
    rw [← conj_bdot]
    simpa using h
  have h2 : (1 - bdot ζ z) ^ p ≠ 0 := pow_ne_zero _ fun h' ↦ by simp [h'] at h
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ ↦ w ^ (-m : ℂ)) (1 - bdot z ζ) :=
    (analyticAt_id.cpow analyticAt_const (Or.inl h0)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x ↦ (1 - bdot z x) ^ (-m : ℂ)) ζ :=
    ContDiffAt.comp ζ (g := fun w : ℂ ↦ w ^ (-m : ℂ)) (h1.restrict_scalars ℝ)
      (contDiffAt_const.sub (contDiffAt_bdot_right z ζ))
  exact h3.mul (((contDiffAt_const.sub (contDiffAt_bdot_left z ζ)).pow p).inv h2)

theorem contDiffAt_wedge_contract (z ζ : Fin n → ℂ) (T : Finset (Fin n) → ℂ)
    (J : Finset (Fin n)) :
    ContDiffAt ℝ ∞ (fun x : Fin n → ℂ ↦ wedge z (contract (fun j ↦ conj (x j)) T) J) ζ := by
  have h : ∀ j, ContDiffAt ℝ ∞ (fun x : Fin n → ℂ ↦ conj (x j)) ζ := fun j ↦
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j)).contDiffAt
  unfold wedge contract
  exact ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
    (ContDiffAt.sum fun k _ ↦ (contDiffAt_const.mul (h k)).mul contDiffAt_const)

theorem smoothUpTo_kappa (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (kappa α q z T) :=
  fun _ _ hζ ↦ ((contDiffAt_const.mul (contDiffAt_scalarG _ _
    (re_pos (closure_dom_subset hζ) hz))).mul contDiffAt_const).contDiffWithinAt

theorem smoothUpTo_eForm (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (eForm α q z T) :=
  fun _ _ hζ ↦ ((contDiffAt_const.mul (contDiffAt_scalarG _ _
    (re_pos (closure_dom_subset hζ) hz))).mul contDiffAt_const).contDiffWithinAt

theorem smoothUpTo_remForm (hz : nsq z < 1) : SmoothUpTo (rhoBall n) (remForm α q z T) :=
  fun _ _ hζ ↦ by
    have hre := re_pos (closure_dom_subset hζ) hz
    exact (contDiffAt_const.mul (((contDiffAt_scalarG _ _ hre).mul contDiffAt_const).add
      ((contDiffAt_scalarG _ _ hre).mul
        (contDiffAt_wedge_contract _ _ _ _)))).contDiffWithinAt

end Smooth

/-- A smooth form with `∂̄g = 0` on the ball is in `𝒦_α`. -/
theorem isClosedL2_of_smooth (hα : 0 < α) (hg : SmoothUpTo (rhoBall n) g)
    (h : ∀ J, ∀ ζ ∈ dom (rhoBall n), dbar g J ζ = 0) : IsClosedL2 (rhoBall n) α g := by
  refine ⟨MemL2.of_smoothUpTo (isDefining_rhoBall n) hα hg, fun φ hφ J ↦ ?_⟩
  rw [← IsWeakDbar.of_contDiffOn isOpen_dom
    (fun J ↦ ((hg J).mono subset_closure).of_le (by exact_mod_cast le_top)) φ hφ J]
  refine setIntegral_congr_fun measurableSet_dom fun ζ hζ ↦ ?_
  simp [h J ζ hζ]

/-- **The pairing with the contracted boundary kernel**: `(f, κ) = (u, e)`. -/
theorem ip_kappa (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) (hz : nsq z < 1)
    (hT : ∀ J, #J ≠ q → T J = 0) (hc : contract (fun j ↦ conj (z j)) T = 0) :
    ip (rhoBall n) α f (kappa α q z T) = ip (rhoBall n) α u (eForm α q z T) := by
  have hρ := isDefining_rhoBall n
  obtain ⟨_, hu, p, ⟨hf, hp, hfp⟩, hup⟩ := h
  have hre : ∀ ζ ∈ dom (rhoBall n), 0 < (1 - bdot ζ z).re := fun ζ hζ ↦
    re_pos (dom_subset hζ) hz
  have hκ : IsClosedL2 (rhoBall n) α (kappa α q z T) :=
    isClosedL2_of_smooth hα (smoothUpTo_kappa hz) fun J ζ hζ ↦ dbar_kappa α q T (hre ζ hζ) J
  have hR : IsClosedL2 (rhoBall n) α (remForm α q z T) :=
    isClosedL2_of_smooth hα (smoothUpTo_remForm hz) fun J ζ hζ ↦ dbar_remForm α hT (hre ζ hζ) J
  have h1 : ip (rhoBall n) α f (kappa α q z T) = ip (rhoBall n) α p (kappa α q z T) := by
    have := hfp.2 _ hκ
    rwa [ip_sub_left hρ hf hp.1 hκ.1, sub_eq_zero] at this
  have h2 := (prop36 hρ hα (smoothUpTo_kappa (α := α) (q := q) (T := T) hz)).2.2 u p hu.1 hp.1 hup
  rw [h1, ← h2, dbarStar_rhoBall, ip_congr_ae (g' := eForm α q z T + remForm α q z T)
    (fun J ↦ .rfl) fun J ↦ ?_, ip_add_right hρ hu.1
      (MemL2.of_smoothUpTo hρ hα (smoothUpTo_eForm hz)) hR.1, hu.2 _ hR, add_zero]
  filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
  exact dbarStarBall_kappa α hT hc (hre ζ hζ) J

/-! ### The inner product of the ball -/

/-- `(1 - |ζ|²) ⟨v, w⟩ + ⟨ζ ∧ v, ζ ∧ w⟩`. -/
noncomputable def ballInner (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) : ℂ :=
  (1 - nsq ζ : ℝ) * ∑ J, v J * conj (w J) + ∑ J, wedge ζ v J * conj (wedge ζ w J)

theorem const_mul_density (f g : Form n) {ζ : Fin n → ℂ} (hζ : ζ ∈ dom (rhoBall n)) :
    ((Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) : ℂ) *
      density (rhoBall n) α f g ζ = (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (g · ζ) := by
  simp only [density_rhoBall f g hζ, ballW, ballInner, rhoBall_eq, neg_sub]
  have h1 : (2 : ℂ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem ip_eq_integral (f g : Form n) : ip (rhoBall n) α f g =
    ∫ ζ in dom (rhoBall n), (ballW n α ζ : ℂ) * ballInner ζ (f · ζ) (g · ζ) := by
  rw [ip, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_dom fun ζ hζ ↦ const_mul_density f g hζ

theorem ballInner_smul (ζ : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) (c : ℂ) :
    ballInner ζ v (c • w) = conj c * ballInner ζ v w := by
  simp only [ballInner, wedge_smul_right, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun J _ ↦ by ring

theorem ballInner_sum {ι : Type*} (s : Finset ι) (ζ : Fin n → ℂ) (v : Finset (Fin n) → ℂ)
    (w : ι → Finset (Fin n) → ℂ) :
    ballInner ζ v (∑ i ∈ s, w i) = ∑ i ∈ s, ballInner ζ v (w i) := by
  have h : ∀ J, wedge ζ (∑ i ∈ s, w i) J = ∑ i ∈ s, wedge ζ (w i) J := fun J ↦ by
    simp only [wedge, Finset.sum_apply, mul_sum]
    exact sum_comm
  simp only [ballInner, h, Finset.sum_apply, map_sum, mul_sum, sum_add_distrib]
  congr 1 <;> exact sum_comm

/-- The value at the boundary. -/
theorem ballInner_boundary (hω : nsq ω = 1) (hc : contract (fun j ↦ conj (ω j)) T = 0)
    (v : Finset (Fin n) → ℂ) : ballInner ω v T = ∑ J, v J * conj (T J) := by
  have h7 : ∑ j, conj (ω j) * ω j = 1 := by
    have := bdot_self ω
    rwa [hω, Complex.ofReal_one] at this
  rw [ballInner, hω, sub_self, Complex.ofReal_zero, zero_mul, zero_add, sum_wedge_mul_conj,
    contract_wedge, hc, h7]
  simp [wedge]

theorem continuousOn_ballInner (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1})
    (T : Finset (Fin n) → ℂ) :
    ContinuousOn (fun ζ ↦ ballInner ζ (u · ζ) T) {ζ | nsq ζ ≤ 1} := by
  have h1 : Continuous (nsq (n := n)) := continuous_nsq
  unfold ballInner wedge
  fun_prop

/-- The limit of `(u, e_{sω})` as `s → 1`. -/
theorem tendsto_ip_eForm (hα : 0 < α) (hq : q < n) (hω : nsq ω = 1)
    (hc : contract (fun j ↦ conj (ω j)) T = 0)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) :
    Tendsto (fun s : ℝ ↦ ip (rhoBall n) α u (eForm α q ((s : ℂ) • ω) T)) (𝓝[<] 1)
      (𝓝 (∑ J, u J ω * conj (T J))) := by
  rw [← ballInner_boundary hω hc (u · ω)]
  refine (tendsto_integral_eScalar_mul hα hq hω (continuousOn_ballInner hu T)).congr fun s ↦ ?_
  rw [ip_eq_integral]
  refine setIntegral_congr_fun measurableSet_dom fun ζ _ ↦ ?_
  have : (fun J ↦ eForm α q ((s : ℂ) • ω) T J ζ) = eScalar n α q ((s : ℂ) • ω) ζ • T := by
    ext J; rfl
  simp only [this, ballInner_smul]
  ring

/-! ### Domination -/

theorem norm_wedge_le {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ δ) (hv : ∀ J, ‖v J‖ ≤ M) (J : Finset (Fin n)) :
    ‖wedge a v J‖ ≤ n * (δ * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv ∅)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (δ * M) fun j _ ↦ ?_).trans ?_)
  · rw [norm_mul, norm_mul, sgn, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (ha j) (hv _) (norm_nonneg _) hδ
  · rw [nsmul_eq_mul]
    have : (#J : ℝ) ≤ n := by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin n)
    gcongr

theorem norm_apply_le_sqrt (z : Fin n → ℂ) (j : Fin n) : ‖z j‖ ≤ √(nsq z) :=
  Real.le_sqrt_of_sq_le
    (single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j))

/-- `|(1 - |ζ|²)⟨v, z ∧ T⟩ + ⟨ζ ∧ v, ζ ∧ z ∧ T⟩| ≤ K |1 - ζ̄·z|^{1/2}`. -/
theorem norm_ballInner_wedge_le {v : Finset (Fin n) → ℂ} {M N : ℝ} (hζ : nsq ζ ≤ 1)
    (hz : nsq z ≤ 1) (hv : ∀ J, ‖v J‖ ≤ M) (hT : ∀ J, ‖T J‖ ≤ N) :
    ‖ballInner ζ v (wedge z T)‖ ≤
      (2 ^ n * (4 * n * M * N + 2 * n ^ 3 * M * N)) * √‖1 - bdot ζ z‖ := by
  set a := ‖1 - bdot ζ z‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv ∅)
  have _ : 0 ≤ N := (norm_nonneg _).trans (hT ∅)
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha2 : a ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_bdot_le_one hζ hz]
  have hs0 := Real.sqrt_nonneg a
  have hs2 : √a ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsa : √a * √a = a := Real.mul_self_sqrt ha0
  have h1 : ∀ w : Fin n → ℂ, nsq w ≤ 1 → ∀ j, ‖w j‖ ≤ 1 := fun w hw j ↦
    (norm_apply_le_sqrt w j).trans (Real.sqrt_le_one.2 hw)
  have h2 : ∀ j, ‖(ζ - z) j‖ ≤ 2 * √a := fun j ↦ by
    refine (norm_apply_le_sqrt _ j).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [nsq_sub_le hζ hz]
  have h3 : ∀ J, ‖wedge z T J‖ ≤ n * N := fun J ↦ by
    simpa using norm_wedge_le zero_le_one (h1 z hz) hT J
  have h4 : ∀ J, ‖wedge ζ v J‖ ≤ n * M := fun J ↦ by
    simpa using norm_wedge_le zero_le_one (h1 ζ hζ) hv J
  have h5 : ∀ J, ‖wedge ζ (wedge z T) J‖ ≤ n * (2 * √a * (n * N)) := fun J ↦ by
    have : wedge ζ (wedge z T) = wedge (ζ - z) (wedge z T) := by
      conv_lhs => rw [← sub_add_cancel ζ z, wedge_add_left, wedge_wedge_self, add_zero]
    rw [this]
    exact norm_wedge_le (by positivity) h2 h3 J
  have hcard : (#(Finset.univ : Finset (Finset (Fin n))) : ℝ) = 2 ^ n := by simp
  have h6 : ‖∑ J, v J * conj (wedge z T J)‖ ≤ 2 ^ n * (M * (n * N)) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M * (n * N)) fun J _ ↦ ?_).trans ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hv J) (h3 J) (norm_nonneg _) hM
    · rw [nsmul_eq_mul, hcard]
  have h7 : ‖∑ J, wedge ζ v J * conj (wedge ζ (wedge z T) J)‖ ≤
      2 ^ n * (n * M * (n * (2 * √a * (n * N)))) := by
    refine (norm_sum_le _ _).trans
      ((sum_le_card_nsmul _ _ (n * M * (n * (2 * √a * (n * N)))) fun J _ ↦ ?_).trans ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (h4 J) (h5 J) (norm_nonneg _) (by positivity)
    · rw [nsmul_eq_mul, hcard]
  have h8 : ‖((1 - nsq ζ : ℝ) : ℂ)‖ ≤ 4 * √a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [one_sub_nsq_le (ζ := ζ) hz]
  calc _ ≤ 4 * √a * (2 ^ n * (M * (n * N))) + 2 ^ n * (n * M * (n * (2 * √a * (n * N)))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ h7)
        rw [norm_mul]
        exact mul_le_mul h8 h6 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The integrand of `(f, κ_z)`. -/
noncomputable def kInt (α : ℝ) (q : ℕ) (f : Form n) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ)
    (ζ : Fin n → ℂ) : ℂ :=
  (ballW n α ζ : ℂ) * (conj (cst n α q * scalarG (expM n α q) (q + 1) z ζ) *
    ballInner ζ (f · ζ) (wedge z T))

theorem ip_kappa_eq (f : Form n) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) :
    ip (rhoBall n) α f (kappa α q z T) = ∫ ζ in dom (rhoBall n), kInt α q f z T ζ := by
  rw [ip_eq_integral]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  have : (fun J ↦ kappa α q z T J ζ) =
      (cst n α q * scalarG (expM n α q) (q + 1) z ζ) • wedge z T := by
    ext J; rfl
  simp only [this, ballInner_smul, kInt]

theorem exists_norm_kInt_le (hα : 0 < α) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (T : Finset (Fin n) → ℂ) :
    ∃ K, 0 ≤ K ∧ ∀ z, nsq z ≤ 1 → ∀ ζ ∈ dom (rhoBall n), ‖kInt α q f z T ζ‖ ≤
      K * (ballW n α ζ * ‖1 - bdot ζ z‖ ^ (-(n + α - 1 / 2))) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ J, ‖T J‖ ≤ N :=
    ⟨∑ J, ‖T J‖, fun J ↦ single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ J)⟩
  by_cases hd : (dom (rhoBall n)).Nonempty
  swap
  · exact ⟨0, le_rfl, fun z _ ζ hζ ↦ (hd ⟨ζ, hζ⟩).elim⟩
  obtain ⟨ζ₀, hζ₀⟩ := hd
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf ∅ ζ₀ hζ₀)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN ∅)
  set K := 2 ^ n * (4 * n * M * N + 2 * n ^ 3 * M * N)
  refine ⟨|cst n α q| * K, by positivity, fun z hz ζ hζ ↦ ?_⟩
  have hre := re_pos' (mem_dom_iff.1 hζ) hz
  have h0 : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hre
  have h1 : 0 < ‖1 - bdot ζ z‖ := norm_pos_iff.2 h0
  have h2 : -(expM n α q + ((q + 1 : ℕ) : ℝ)) = -(n + α) := by unfold expM; push_cast; ring
  have h3 : ‖1 - bdot ζ z‖ ^ (-(n + α)) * √‖1 - bdot ζ z‖ =
      ‖1 - bdot ζ z‖ ^ (-(n + α - 1 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h1]; congr 1; ring
  rw [kInt, norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_scalarG _ _ _ _ h0, h2,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (ballW_nonneg hα hζ), ← h3]
  have h4 := norm_ballInner_wedge_le (dom_subset hζ) hz (fun J ↦ hf J ζ hζ) hN
  have h5 := ballW_nonneg hα hζ
  calc _ ≤ ballW n α ζ * (|cst n α q| * ‖1 - bdot ζ z‖ ^ (-(n + α)) *
        (K * √‖1 - bdot ζ z‖)) := by
        rw [Real.norm_eq_abs]
        gcongr
    _ = _ := by ring

theorem aestronglyMeasurable_kInt
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hz : nsq z ≤ 1) (T : Finset (Fin n) → ℂ) :
    AEStronglyMeasurable (kInt α q f z T) (volume.restrict (dom (rhoBall n))) := by
  have h1 : AEStronglyMeasurable (scalarG (expM n α q) (q + 1) z)
      (volume.restrict (dom (rhoBall n))) :=
    ContinuousOn.aestronglyMeasurable (fun ζ hζ ↦ (hasFDerivAt_scalarG _ _ z
      (re_pos' (mem_dom_iff.1 hζ) hz)).continuousAt.continuousWithinAt) measurableSet_dom
  have h2 : Measurable (ballW n α) := by
    have := (continuous_nsq (n := n)).measurable
    unfold ballW
    fun_prop
  have h3 : AEStronglyMeasurable (fun ζ ↦ ballInner ζ (f · ζ) (wedge z T))
      (volume.restrict (dom (rhoBall n))) := by
    have h4 : ∀ v : Finset (Fin n) → ℂ, ∀ J, Continuous fun ζ : Fin n → ℂ ↦ wedge ζ v J :=
      fun v J ↦ by unfold wedge; fun_prop
    have h5 : Continuous (nsq (n := n)) := continuous_nsq
    refine AEStronglyMeasurable.add (AEStronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦ (hf J).mul_const _
    · refine Finset.aestronglyMeasurable_fun_sum _ fun J _ ↦ AEStronglyMeasurable.mul ?_
        (Complex.continuous_conj.comp (h4 _ J)).aestronglyMeasurable
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (Continuous.aestronglyMeasurable (by fun_prop)).mul (hf _)
  exact (Complex.continuous_ofReal.measurable.comp h2).aestronglyMeasurable.mul
    ((Complex.continuous_conj.comp_aestronglyMeasurable (h1.const_mul _)).mul h3)

/-- The integrals (5.2) converge absolutely. -/
theorem integrableOn_kInt (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    (T : Finset (Fin n) → ℂ) : IntegrableOn (kInt α q f ω T) (dom (rhoBall n)) := by
  obtain ⟨K, -, hK⟩ := exists_norm_kInt_le (q := q) hα hf T
  exact ((integrableOn_boundary hα hω).const_mul K).mono' (aestronglyMeasurable_kInt hm hω.le T)
    ((ae_restrict_mem measurableSet_dom).mono fun ζ hζ ↦ hK ω hω.le ζ hζ)

theorem wedge_smul_smul (s : ℂ) (T : Finset (Fin n) → ℂ) :
    wedge (s • ω) T = s • wedge ω T := wedge_smul_left _ _ _

/-- `(f, κ_{sω}) → (f, κ_ω)`. -/
theorem tendsto_ip_kappa (hα : 0 < α) (hn : 0 < n) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hω : nsq ω = 1)
    (T : Finset (Fin n) → ℂ) :
    Tendsto (fun s : ℝ ↦ ip (rhoBall n) α f (kappa α q ((s : ℂ) • ω) T)) (𝓝[<] 1)
      (𝓝 (ip (rhoBall n) α f (kappa α q ω T))) := by
  simp_rw [ip_kappa_eq]
  obtain ⟨K, hK0, hK⟩ := exists_norm_kInt_le (q := q) hα hf T
  set e : ℝ := n + α - 1 / 2 with he
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsm : ∀ s : ℝ, 0 < s ∧ s < 1 → nsq ((s : ℂ) • ω) ≤ 1 := fun s hs ↦ by
    rw [nsq_smul_unit _ hω]; nlinarith [hs.1, hs.2]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ζ ↦ K * 2 ^ e * (ballW n α ζ * ‖1 - bdot ζ ω‖ ^ (-e))) ?_ ?_
    ((integrableOn_boundary hα hω).const_mul _) ?_
  · exact eventually_unit.mono fun s hs ↦ aestronglyMeasurable_kInt hm (hsm s hs) T
  · filter_upwards [eventually_unit] with s hs
    filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
    refine (hK _ (hsm s hs) ζ hζ).trans ?_
    have h1 := norm_one_sub_le_two_mul (norm_bdot_le_one (dom_subset hζ) hω.le) hs.1.le hs.2.le
    rw [← bdot_smul] at h1
    have h2 : 0 < ‖1 - bdot ζ ω‖ := norm_pos_iff.2 fun h ↦ by
      have := re_pos' (mem_dom_iff.1 hζ) hω.le
      simp [h] at this
    have h3 : ‖1 - bdot ζ ((s : ℂ) • ω)‖ ^ (-e) ≤ 2 ^ e * ‖1 - bdot ζ ω‖ ^ (-e) := by
      have h4 : ‖1 - bdot ζ ω‖ / 2 ≤ ‖1 - bdot ζ ((s : ℂ) • ω)‖ := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)).trans_eq ?_
      rw [Real.div_rpow h2.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have h5 := ballW_nonneg hα hζ
    calc _ ≤ K * (ballW n α ζ * (2 ^ e * ‖1 - bdot ζ ω‖ ^ (-e))) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
    have hre := re_pos' (mem_dom_iff.1 hζ) hω.le
    have hre' : 0 < (1 - bdot ω ζ).re := by rw [← conj_bdot]; simpa using hre
    have h0 : (1 - bdot ζ ω) ^ (q + 1) ≠ 0 := pow_ne_zero _ fun h ↦ by simp [h] at hre
    have hs : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s : ℝ ↦ scalarG (expM n α q) (q + 1) ((s : ℂ) • ω) ζ) (𝓝[<] 1)
        (𝓝 (scalarG (expM n α q) (q + 1) ω ζ)) := by
      have h2 := (hs.mul_const (bdot ω ζ)).const_sub 1
      have h3 := (hs.mul_const (bdot ζ ω)).const_sub 1
      rw [one_mul] at h2 h3
      simp only [scalarG, bdot_smul, smul_bdot]
      exact ((continuousAt_cpow_const (b := (-(expM n α q : ℝ) : ℂ)) (Or.inl hre')).tendsto.comp
        h2).mul ((h3.pow (q + 1)).inv₀ h0)
    have h4 : Tendsto (fun s : ℝ ↦ ballInner ζ (f · ζ) (wedge ((s : ℂ) • ω) T)) (𝓝[<] 1)
        (𝓝 (ballInner ζ (f · ζ) (wedge ω T))) := by
      simp only [wedge_smul_left, ballInner_smul, Complex.conj_ofReal]
      simpa using hs.mul_const (ballInner ζ (f · ζ) (wedge ω T))
    exact (((Complex.continuous_conj.tendsto _).comp (h1.const_mul _)).mul h4).const_mul _

/-! ### The core formula -/

theorem contract_basisForm_card (a : Fin n → ℂ) {J' : Finset (Fin n)} (hJ' : #J' = q + 1)
    {I : Finset (Fin n)} (hI : #I ≠ q) : contract a (basisForm J') I = 0 :=
  contract_basisForm_eq_zero (by omega)

/-- **The core of (5.2)**, for all `α > 0`: the tangential boundary values of the canonical
solution. -/
theorem wedge_boundary_eq (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hω : nsq ω = 1)
    {J' : Finset (Fin n)} (hJ' : #J' = q + 1) :
    wedge ω (u · ω) J' = ip (rhoBall n) α f
      (kappa α q ω (contract (fun j ↦ conj (ω j)) (basisForm J'))) := by
  set T := contract (fun j ↦ conj (ω j)) (basisForm J')
  have hq : q < n := by
    have := (card_le_univ J').trans_eq (Fintype.card_fin n)
    omega
  have hm := h.2.2.choose_spec.1.1.aestronglyMeasurable
  have hc : contract (fun j ↦ conj (ω j)) T = 0 := contract_contract_self _ _
  have h1 : wedge ω (u · ω) J' = ∑ J, u J ω * conj (T J) := by
    rw [← sum_mul_conj_single (wedge ω (u · ω)) J', sum_wedge_mul_conj]
  rw [h1]
  refine tendsto_nhds_unique (tendsto_ip_eForm hα hq hω hc hu)
    ((tendsto_ip_kappa (q := q) hα (by omega) hm hf hω T).congr' ?_)
  filter_upwards [eventually_unit] with s hs
  refine ip_kappa hα h (by rw [nsq_smul_unit _ hω]; nlinarith [hs.1, hs.2])
    (fun J hJ ↦ contract_basisForm_card _ hJ' hJ) ?_
  have : (fun j ↦ conj (((s : ℂ) • ω) j)) = (s : ℂ) • fun j ↦ conj (ω j) := by
    ext j; simp
  rw [this, contract_smul_left, hc, smul_zero]

end CH.Kernel
