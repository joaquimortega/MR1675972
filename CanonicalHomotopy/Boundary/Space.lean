/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Level
public import CanonicalHomotopy.Adjoint

/-!
# The space `L²_b(∂D)` and the operators `P_b`, `S_b`, `K_b`

Algebra of `ipB` and `IsWeakDbarB`, uniqueness, and the homotopy relation; see
`blueprint/M12_Boundary.md`, section 5.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-! ## `tang` and `TangEq` -/

theorem tang_add (f g : Form n) (x : Fin n → ℂ) :
    tang ρ (f + g) x = tang ρ f x + tang ρ g x := wedge_add _ _ _

theorem tang_smul (c : ℂ) (f : Form n) (x : Fin n → ℂ) :
    tang ρ (c • f) x = c • tang ρ f x := wedge_smul _ _ _

theorem tang_sub (f g : Form n) (x : Fin n → ℂ) :
    tang ρ (f - g) x = tang ρ f x - tang ρ g x := by
  have h : ((f - g) · x) = (f · x) + -(g · x) := by
    funext J; simp [sub_eq_add_neg]
  rw [tang, h, wedge_add, wedge_neg, ← sub_eq_add_neg, tang, tang]

@[simp]
theorem tang_zero (x : Fin n → ℂ) : tang ρ (0 : Form n) x = 0 := wedge_zero _

/-- The components of `∂̄ρ ∧ f`. -/
theorem tang_degPart (q : ℕ) (f : Form n) (x : Fin n → ℂ) (K : Finset (Fin n)) :
    tang ρ (degPart q f) x K = if #K = q + 1 then tang ρ f x K else 0 := by
  have h : ∀ J, degPart q f J x = if #J = q then f J x else 0 := fun J ↦ by
    unfold degPart; split_ifs <;> rfl
  have he : ∀ j ∈ K, (#(K.erase j) = q ↔ #K = q + 1) := fun j hj ↦ by
    have := card_pos.2 ⟨j, hj⟩
    rw [card_erase_of_mem hj]; omega
  simp only [tang, wedge, h]
  split_ifs with hK
  · exact sum_congr rfl fun j hj ↦ by rw [ite_eq_left ((he j hj).2 hK)]
  · exact sum_eq_zero fun j hj ↦ by rw [ite_eq_right (mt (he j hj).1 hK), mul_zero]

theorem TangEq.densityB {f' g' : Form n} (hf : TangEq ρ f f') (hg : TangEq ρ g g') :
    CH.densityB ρ f g =ᵐ[bdryMeasure ρ] CH.densityB ρ f' g' := by
  filter_upwards [hf, hg] with x h1 h2
  simp only [CH.densityB, h1, h2]

theorem TangEq.ipB {f' g' : Form n} (hf : TangEq ρ f f') (hg : TangEq ρ g g') :
    CH.ipB ρ f g = CH.ipB ρ f' g' := by
  rw [CH.ipB, CH.ipB, integral_congr_ae (hf.densityB hg)]

theorem TangEq.memL2B (h : TangEq ρ f g) (hf : MemL2B ρ f) : MemL2B ρ g := by
  refine ⟨fun K ↦ (hf.aestronglyMeasurable K).congr (h.mono fun x hx ↦ congrFun hx K), ?_⟩
  exact hf.integrable.congr (h.densityB h)

theorem TangEq.isWeakDbarB {u' f' : Form n} (hu : TangEq ρ u u') (hf : TangEq ρ f f')
    (h : IsWeakDbarB ρ u f) : IsWeakDbarB ρ u' f' := by
  intro φ hφ K
  have h1 : (fun x ↦ tang ρ f' x K * φ x) =ᵐ[bdryMeasure ρ] fun x ↦ tang ρ f x K * φ x :=
    hf.mono fun x hx ↦ by simp only [hx]
  have h2 : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u' x) K) =ᵐ[bdryMeasure ρ]
      fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K :=
    hu.mono fun x hx ↦ by simp only [hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact h φ hφ K

/-! ## Functions on `∂D` and the coefficients of the integrand -/

/-- A function continuous on the closure of `D` is measurable for `σ₀`. -/
theorem aestronglyMeasurable_bdryMeasure_of_continuousOn {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {G : (Fin n → ℂ) → E}
    (hG : ContinuousOn G (closure (dom ρ))) : AEStronglyMeasurable G (bdryMeasure ρ) := by
  have h : (bdryMeasure ρ).restrict (closure (dom ρ)) = bdryMeasure ρ :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_mem_frontier ρ).mono fun _ hx ↦ frontier_subset_closure hx)
  rw [← h]
  exact hG.aestronglyMeasurable isClosed_closure.measurableSet

/-- A function continuous on the closure of `D` is in `L^∞(σ₀)`. -/
theorem memLp_top_bdryMeasure (hρ : IsDefining ρ) {G : (Fin n → ℂ) → ℂ}
    (hG : ContinuousOn G (closure (dom ρ))) : MemLp G ⊤ (bdryMeasure ρ) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hG
  exact memLp_top_of_bound (aestronglyMeasurable_bdryMeasure_of_continuousOn hG) C
    ((ae_mem_frontier ρ).mono fun x hx ↦ hC x (frontier_subset_closure hx))

/-- The coefficients of the integrand of `(f, g)_b`. -/
def densityBCoeff (ρ : (Fin n → ℂ) → ℝ) (I J : Finset (Fin n)) (x : Fin n → ℂ) : ℂ :=
  gramMatrix (betaMatrix ρ x)⁻¹ I J * (2 ^ n * (betaMatrix ρ x).det)

/-- The integrand of `(f, g)_b` as a sum over the coefficients of `∂̄ρ ∧ f` and `∂̄ρ ∧ g`. -/
theorem densityB_eq_sum (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) (x : Fin n → ℂ) :
    densityB ρ f g x =
      ∑ I, ∑ J, densityBCoeff ρ I J x * (tang ρ f x I * conj (tang ρ g x J)) := by
  rw [densityB, formInner_eq_sum, sum_mul]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun J _ ↦ by rw [densityBCoeff]; ring

/-- The coefficients of the integrand are continuous up to the boundary. -/
theorem continuousOn_densityBCoeff (hρ : IsDefining ρ) (I J : Finset (Fin n)) :
    ContinuousOn (densityBCoeff ρ I J) (closure (dom ρ)) := by
  intro x hx
  have h1 : ∀ j k, ContDiffAt ℝ ∞ (fun w ↦ betaMatrix ρ w j k) x := fun j k ↦
    contDiffAt_betaMatrix (m := ∞) hρ.contDiff.contDiffAt le_rfl j k
  have h2 := contDiffAt_gramMatrix (G := fun w ↦ (betaMatrix ρ w)⁻¹)
    (fun j k ↦ contDiffAt_inv_apply h1 (hρ.posDef x hx).det_pos.ne' j k) I J
  exact (h2.continuousAt.mul (continuousAt_const.mul
    (contDiffAt_det h1).continuousAt)).continuousWithinAt

/-- The integrand of `(f, g)_b` is bounded by the Euclidean norms of `∂̄ρ ∧ f` and `∂̄ρ ∧ g`. -/
theorem exists_norm_densityB_le_norm_tang (hρ : IsDefining ρ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ closure (dom ρ), ∀ f g : Form n,
      ‖densityB ρ f g x‖ ≤ C * (‖tang ρ f x‖ * ‖tang ρ g x‖) := by
  have h : ∀ I J : Finset (Fin n), ∃ C, ∀ x ∈ closure (dom ρ), ‖densityBCoeff ρ I J x‖ ≤ C :=
    fun I J ↦ (isCompact_closure_dom hρ).exists_bound_of_continuousOn
      (continuousOn_densityBCoeff hρ I J)
  choose C hC using h
  refine ⟨∑ I, ∑ J, |C I J|, by positivity, fun x hx f g ↦ ?_⟩
  rw [densityB_eq_sum, sum_mul]
  refine norm_sum_le_of_le _ fun I _ ↦ ?_
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun J _ ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  exact mul_le_mul ((hC I J x hx).trans (le_abs_self _))
    (mul_le_mul (norm_le_pi_norm _ I) (norm_le_pi_norm _ J) (norm_nonneg _) (norm_nonneg _))
    (by positivity) (abs_nonneg _)

/-! ## The space `L²_b` -/

/-- The integrand of `(f, g)_b` is controlled by those of the norms. -/
theorem norm_densityB_le (hρ : IsDefining ρ) (f g : Form n) {x : Fin n → ℂ}
    (hx : x ∈ closure (dom ρ)) :
    ‖densityB ρ f g x‖ ≤ ‖densityB ρ f f x‖ + ‖densityB ρ g g x‖ := by
  have hG := (hρ.posDef x hx).inv
  set G := (betaMatrix ρ x)⁻¹
  set a := tang ρ f x
  set b := tang ρ g x
  set z := formInner G a b with hz
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℂ, c * conj c = 1 ∧ c * z = ‖z‖ := by
    rcases eq_or_ne z 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using h
      have h1 : conj z * z = (‖z‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp
      refine ⟨conj z / ‖z‖, ?_, ?_⟩
      · simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        field_simp
        exact h1
      · field_simp
        exact h1
  have h0 := (Complex.le_def.1 (formInner_self_nonneg hG.posSemidef (c • a - b))).1
  rw [formInner_sub_left, formInner_sub_right, formInner_sub_right,
    ← formInner_conj_symm hG.isHermitian (c • a) b, formInner_smul_left (v := a) (w := b),
    formInner_smul_left, formInner_smul_right, ← mul_assoc, hc, one_mul, ← hz, hc'] at h0
  simp only [Complex.zero_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re] at h0
  have h1 : ‖z‖ ≤ ‖formInner G a a‖ + ‖formInner G b b‖ := by
    linarith [Complex.re_le_norm (formInner G a a), Complex.re_le_norm (formInner G b b),
      norm_nonneg z]
  simp only [densityB, norm_mul (formInner _ _ _)]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The form `⟨v, v⟩_β 2ⁿ det β` dominates the Euclidean norm of `v` on the closure of `D`. -/
theorem exists_sq_norm_le_formInner (hρ : IsDefining ρ) : ∃ C : ℝ, ∀ x ∈ closure (dom ρ),
    ∀ (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)), ‖v K‖ ^ 2 ≤
      C * ‖formInner (betaMatrix ρ x)⁻¹ v v * (2 ^ n * (betaMatrix ρ x).det)‖ := by
  set F : (Fin n → ℂ) × (Finset (Fin n) → ℂ) → ℝ := fun p ↦
    ‖formInner (betaMatrix ρ p.1)⁻¹ p.2 p.2 * (2 ^ n * (betaMatrix ρ p.1).det)‖ with hF
  set S := closure (dom ρ) ×ˢ Metric.sphere (0 : Finset (Fin n) → ℂ) 1
  have hSc : IsCompact S := (isCompact_closure_dom hρ).prod (isCompact_sphere _ _)
  have hSne : S.Nonempty :=
    (Set.Nonempty.closure hρ.nonempty).prod (NormedSpace.sphere_nonempty.2 zero_le_one)
  have hc : ContinuousOn F S := by
    have h : F = fun p ↦ ‖∑ I, ∑ J, densityBCoeff ρ I J p.1 * (p.2 I * conj (p.2 J))‖ := by
      funext p
      simp only [hF]
      rw [formInner_eq_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun I _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun J _ ↦ by rw [densityBCoeff]; ring
    rw [h]
    refine (continuousOn_finsetSum _ fun I _ ↦ continuousOn_finsetSum _ fun J _ ↦ ?_).norm
    refine ((continuousOn_densityBCoeff hρ I J).comp continuousOn_fst
      (fun _ hp ↦ (Set.mem_prod.1 hp).1)).mul ?_
    exact Continuous.continuousOn (by fun_prop)
  obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hSne hc
  have hm : 0 < F p := by
    have hv : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere (⟨p.2, hp.2⟩ : Metric.sphere _ (1 : ℝ))
    have hG := (hρ.posDef p.1 hp.1).inv
    refine norm_pos_iff.2 (mul_ne_zero (formInner_self_pos hG hv).ne'
      (mul_ne_zero (by positivity) (hρ.posDef p.1 hp.1).det_pos.ne'))
  refine ⟨(F p)⁻¹, fun x hx v K ↦ ?_⟩
  change ‖v K‖ ^ 2 ≤ (F p)⁻¹ * F (x, v)
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hF]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with hcdef
  have hcn : ‖c‖ = ‖v‖⁻¹ := by
    rw [hcdef, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
  have hmem : (x, c • v) ∈ S := by
    refine ⟨hx, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, hcn, inv_mul_cancel₀ hn.ne']
  have h1 : F (x, c • v) = ‖v‖⁻¹ ^ 2 * F (x, v) := by
    simp only [hF]
    rw [formInner_smul_left, formInner_smul_right, ← mul_assoc c, mul_assoc (c * conj c),
      norm_mul, norm_mul c, RCLike.norm_conj, hcn, sq]
  have h2 : F p ≤ ‖v‖⁻¹ ^ 2 * F (x, v) := h1 ▸ hmin hmem
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at h2
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v K) 2)
    hm.le

/-- On `∂D` the integrand of the norm is comparable with `|∂̄ρ ∧ f|²`. -/
theorem exists_sq_norm_tang_le (hρ : IsDefining ρ) :
    ∃ C, ∀ x ∈ closure (dom ρ), ∀ f : Form n, ∀ K,
      ‖tang ρ f x K‖ ^ 2 ≤ C * ‖densityB ρ f f x‖ := by
  obtain ⟨C, hC⟩ := exists_sq_norm_le_formInner hρ
  exact ⟨C, fun x hx f K ↦ hC x hx (tang ρ f x) K⟩

/-- Integrability of the integrand, from the square integrability of `∂̄ρ ∧ f` and `∂̄ρ ∧ g`. -/
theorem integrable_densityB_of_memLp (hρ : IsDefining ρ)
    (hf : ∀ K, MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ))
    (hg : ∀ K, MemLp (fun x ↦ tang ρ g x K) 2 (bdryMeasure ρ)) :
    Integrable (densityB ρ f g) (bdryMeasure ρ) := by
  rw [show densityB ρ f g = fun x ↦
      ∑ I, ∑ J, densityBCoeff ρ I J x * (tang ρ f x I * conj (tang ρ g x J)) from
    funext (densityB_eq_sum ρ f g)]
  refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ ?_
  have h : Integrable (fun x ↦ tang ρ f x I * conj (tang ρ g x J)) (bdryMeasure ρ) :=
    (hf I).integrable_mul (hg J).star
  exact h.mul_of_top_right (memLp_top_bdryMeasure hρ (continuousOn_densityBCoeff hρ I J))

/-- `f ∈ L²_b` iff the coefficients of `∂̄ρ ∧ f` are square integrable. -/
theorem memL2B_iff_memLp_tang (hρ : IsDefining ρ) :
    MemL2B ρ f ↔ ∀ K, MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ) := by
  refine ⟨fun h K ↦ ?_, fun h ↦
    ⟨fun K ↦ (h K).aestronglyMeasurable, integrable_densityB_of_memLp hρ h h⟩⟩
  obtain ⟨C, hC⟩ := exists_sq_norm_tang_le hρ
  rw [memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable K)]
  refine (h.integrable.norm.const_mul C).mono' ((h.aestronglyMeasurable K).norm.pow 2) ?_
  filter_upwards [ae_mem_frontier ρ] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC x (frontier_subset_closure hx) f K

theorem MemL2B.integrable_densityB (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    Integrable (densityB ρ f g) (bdryMeasure ρ) := by
  exact integrable_densityB_of_memLp hρ ((memL2B_iff_memLp_tang hρ).1 hf)
    ((memL2B_iff_memLp_tang hρ).1 hg)

theorem MemL2B.memLp_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ) := by
  exact (memL2B_iff_memLp_tang hρ).1 hf K

theorem MemL2B.integrable_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    Integrable (fun x ↦ tang ρ f x K) (bdryMeasure ρ) := by
  exact (hf.memLp_tang hρ K).integrable one_le_two

theorem MemL2B.zero : MemL2B ρ (0 : Form n) := by
  refine ⟨fun K ↦ ?_, ?_⟩
  · simp only [tang_zero, Pi.zero_apply]
    exact aestronglyMeasurable_const
  · have h' : densityB ρ (0 : Form n) 0 = 0 := by
      funext x
      simp [densityB]
    rw [h']
    exact integrable_zero _ _ _

theorem MemL2B.const_smul (hf : MemL2B ρ f) (c : ℂ) : MemL2B ρ (c • f) := by
  refine ⟨fun K ↦ ?_, ?_⟩
  · simp only [tang_smul, Pi.smul_apply]
    exact (hf.aestronglyMeasurable K).const_smul c
  · have h : densityB ρ (c • f) (c • f) = fun x ↦ (c * conj c) * densityB ρ f f x := by
      funext x
      simp only [densityB, tang_smul, formInner_smul_left, formInner_smul_right]
      ring
    rw [h]
    exact hf.integrable.const_mul _

theorem MemL2B.add (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    MemL2B ρ (f + g) := by
  refine (memL2B_iff_memLp_tang hρ).2 fun K ↦ ?_
  simp only [tang_add, Pi.add_apply]
  exact (hf.memLp_tang hρ K).add (hg.memLp_tang hρ K)

theorem MemL2B.sub (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    MemL2B ρ (f - g) := by
  refine (memL2B_iff_memLp_tang hρ).2 fun K ↦ ?_
  simp only [tang_sub, Pi.sub_apply]
  exact (hf.memLp_tang hρ K).sub (hg.memLp_tang hρ K)

theorem MemL2B.degPart (hρ : IsDefining ρ) (hf : MemL2B ρ f) (q : ℕ) :
    MemL2B ρ (degPart q f) := by
  refine (memL2B_iff_memLp_tang hρ).2 fun K ↦ ?_
  simp only [tang_degPart]
  split_ifs
  · exact hf.memLp_tang hρ K
  · exact MemLp.zero

theorem ipB_conj_symm (hρ : IsDefining ρ) (f g : Form n) : conj (ipB ρ f g) = ipB ρ g f := by
  rw [ipB, ipB, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_frontier ρ] with x hx
  have hβ := hρ.posDef x (frontier_subset_closure hx)
  have hd : conj (betaMatrix ρ x).det = (betaMatrix ρ x).det :=
    Complex.conj_eq_iff_im.2 (Complex.lt_def.1 hβ.det_pos).2.symm
  rw [densityB, densityB, map_mul, map_mul, map_pow, map_ofNat, hd,
    formInner_conj_symm hβ.inv.isHermitian]

theorem ipB_smul_left (c : ℂ) (f g : Form n) : ipB ρ (c • f) g = c * ipB ρ f g := by
  have h : densityB ρ (c • f) g = fun x ↦ c * densityB ρ f g x := by
    funext x
    simp only [densityB, tang_smul, formInner_smul_left]
    ring
  rw [ipB, ipB, h, integral_const_mul]
  ring

theorem ipB_add_left (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ (f + g) h = ipB ρ f h + ipB ρ g h := by
  have e : densityB ρ (f + g) h = fun x ↦ densityB ρ f h x + densityB ρ g h x := by
    funext x
    simp only [densityB, tang_add, formInner_add_left]
    ring
  rw [ipB, ipB, ipB, e, integral_add (hf.integrable_densityB hρ hh)
    (hg.integrable_densityB hρ hh), mul_add]

theorem ipB_sub_left (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ (f - g) h = ipB ρ f h - ipB ρ g h := by
  have e : densityB ρ (f - g) h = fun x ↦ densityB ρ f h x - densityB ρ g h x := by
    funext x
    simp only [densityB, tang_sub, formInner_sub_left]
    ring
  rw [ipB, ipB, ipB, e, integral_sub (hf.integrable_densityB hρ hh)
    (hg.integrable_densityB hρ hh), mul_sub]

theorem ipB_sub_right (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ f (g - h) = ipB ρ f g - ipB ρ f h := by
  rw [← ipB_conj_symm hρ (g - h) f, ipB_sub_left hρ hg hh hf, map_sub, ipB_conj_symm hρ,
    ipB_conj_symm hρ]

theorem ipB_add_right (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ f (g + h) = ipB ρ f g + ipB ρ f h := by
  rw [← ipB_conj_symm hρ (g + h) f, ipB_add_left hρ hg hh hf, map_add, ipB_conj_symm hρ,
    ipB_conj_symm hρ]

theorem ipB_smul_right (hρ : IsDefining ρ) (c : ℂ) (f g : Form n) :
    ipB ρ f (c • g) = conj c * ipB ρ f g := by
  rw [← ipB_conj_symm hρ (c • g) f, ipB_smul_left, map_mul, ipB_conj_symm hρ]

theorem ipB_zero_left (g : Form n) : ipB ρ 0 g = 0 := by
  have h := ipB_smul_left (ρ := ρ) 0 (0 : Form n) g
  rwa [zero_smul, zero_mul] at h

theorem ipB_zero_right (hρ : IsDefining ρ) (f : Form n) : ipB ρ f 0 = 0 := by
  rw [← ipB_conj_symm hρ, ipB_zero_left, map_zero]

/-- The constant in front of the integral in `(f, g)_b` is positive. -/
theorem ipB_const_pos (n : ℕ) :
    (0 : ℝ) < ((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) := by
  have := Nat.factorial_pos (n - 1)
  have := Real.pi_pos
  positivity

/-- The integrand of `(f, f)_b` is nonnegative on `∂D`. -/
theorem densityB_self_ae_eq_norm (hρ : IsDefining ρ) (f : Form n) :
    densityB ρ f f =ᵐ[bdryMeasure ρ] fun x ↦ ((‖densityB ρ f f x‖ : ℝ) : ℂ) := by
  filter_upwards [ae_mem_frontier ρ] with x hx
  have hβ := hρ.posDef x (frontier_subset_closure hx)
  have : 0 ≤ densityB ρ f f x :=
    mul_nonneg (formInner_self_nonneg hβ.inv.posSemidef _)
      (mul_nonneg (by positivity) hβ.det_pos.le)
  exact (Complex.norm_of_nonneg' this).symm

theorem ipB_degPart_left (q : ℕ) (f g : Form n) :
    ipB ρ (degPart q f) g = ipB ρ f (degPart q g) := by
  have e : densityB ρ (degPart q f) g = densityB ρ f (degPart q g) := by
    funext x
    rw [densityB_eq_sum, densityB_eq_sum]
    refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
    by_cases h : #J = #I
    · rw [tang_degPart, tang_degPart, h]
      split_ifs <;> simp
    · have h0 : densityBCoeff ρ I J x = 0 := by
        rw [densityBCoeff, gramMatrix_eq_zero _ h, zero_mul]
      rw [h0, zero_mul, zero_mul]
  rw [ipB, ipB, e]

theorem tangEq_zero_of_ipB_self (hρ : IsDefining ρ) (hf : MemL2B ρ f) (h : ipB ρ f f = 0) :
    TangEq ρ f 0 := by
  have hc : ((((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ipB_const_pos n).ne'
  have h0 : ∫ x, densityB ρ f f x ∂bdryMeasure ρ = 0 := (mul_eq_zero.1 h).resolve_left hc
  have h1 := densityB_self_ae_eq_norm hρ f
  rw [integral_congr_ae h1, integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hf.integrable.norm] at h0
  obtain ⟨C, hC⟩ := exists_sq_norm_tang_le hρ
  filter_upwards [h0, ae_mem_frontier ρ] with x hx hx'
  rw [tang_zero]
  funext K
  have h3 := hC x (frontier_subset_closure hx') f K
  rw [hx, Pi.zero_apply, mul_zero] at h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (by positivity)))

/-! ## The operator `∂̄_b` -/

/-- A bounded continuous factor keeps `(∂̄ρ ∧ u)_K` integrable. -/
private theorem space_integrable_mul (hρ : IsDefining ρ) (hu : MemL2B ρ u)
    {φ : (Fin n → ℂ) → ℂ} (hφ : Continuous φ) (K : Finset (Fin n)) :
    Integrable (fun x ↦ tang ρ u x K * φ x) (bdryMeasure ρ) :=
  (hu.integrable_tang hρ K).mul_of_top_left (memLp_top_bdryMeasure hρ hφ.continuousOn)

/-- The right hand side of the weak equation is integrable. -/
theorem integrable_wedge_dzbar_tang (hρ : IsDefining ρ) (hu : MemL2B ρ u)
    {φ : (Fin n → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ) (K : Finset (Fin n)) :
    Integrable (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K) (bdryMeasure ρ) := by
  unfold wedge
  refine integrable_finsetSum _ fun j _ ↦ ?_
  refine ((space_integrable_mul hρ hu (contDiff_dzbar (m := ∞) (j := j) hφ (by simp)).continuous
    (K.erase j)).const_mul (sgn j K)).congr (Eventually.of_forall fun x ↦ ?_)
  ring

/-- The right hand side of the weak equation, with the constant covectors `dz̄_j` outside. -/
private theorem space_integral_wedge (hρ : IsDefining ρ) (hu : MemL2B ρ u)
    {φ : (Fin n → ℂ) → ℂ} (hφ : ContDiff ℝ ∞ φ) (K : Finset (Fin n)) :
    ∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K ∂bdryMeasure ρ =
      (∑ j, wedge (Pi.single j 1)
        (fun L ↦ ∫ x, tang ρ u x L * dzbar j φ x ∂bdryMeasure ρ)) K := by
  have h : ∀ j : Fin n, Integrable (fun x ↦ sgn j K * dzbar j φ x * tang ρ u x (K.erase j))
      (bdryMeasure ρ) := fun j ↦ by
    refine ((space_integrable_mul hρ hu (contDiff_dzbar (m := ∞) (j := j) hφ (by simp)).continuous
      (K.erase j)).const_mul (sgn j K)).congr (Eventually.of_forall fun x ↦ ?_)
    ring
  simp only [Finset.sum_apply, wedge_single]
  rw [sum_ite_mem, Finset.univ_inter]
  simp only [wedge]
  rw [integral_finsetSum _ fun j _ ↦ h j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

private theorem space_wedge_sum (a : Fin n → ℂ) (V : Fin n → Finset (Fin n) → ℂ) :
    wedge a (∑ i, V i) = ∑ i, wedge a (V i) := by
  ext J; simp only [wedge, Finset.sum_apply, mul_sum]; exact sum_comm

theorem isWeakDbarB_zero_zero : IsWeakDbarB ρ (0 : Form n) 0 := by
  intro φ _ K
  have : ∀ x, wedge (fun j ↦ dzbar j φ x) (0 : Finset (Fin n) → ℂ) K = 0 := fun x ↦ by
    rw [wedge_zero, Pi.zero_apply]
  simp [this]

theorem IsWeakDbarB.smul (h : IsWeakDbarB ρ u f) (c : ℂ) :
    IsWeakDbarB ρ (c • u) (c • f) := by
  intro φ hφ K
  have e1 : (fun x ↦ tang ρ (c • f) x K * φ x) = fun x ↦ c * (tang ρ f x K * φ x) := by
    funext x
    rw [tang_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have e2 : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (c • u) x) K) =
      fun x ↦ c * wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K := by
    funext x
    rw [tang_smul, wedge_smul, Pi.smul_apply, smul_eq_mul]
  rw [e1, e2, integral_const_mul, integral_const_mul, h φ hφ K]

theorem IsWeakDbarB.sub (hρ : IsDefining ρ) {f' u' : Form n} (h : IsWeakDbarB ρ u f)
    (h' : IsWeakDbarB ρ u' f') (hu : MemL2B ρ u) (hf : MemL2B ρ f) (hu' : MemL2B ρ u')
    (hf' : MemL2B ρ f') : IsWeakDbarB ρ (u - u') (f - f') := by
  intro φ hφ K
  have e1 : (fun x ↦ tang ρ (f - f') x K * φ x) =
      fun x ↦ tang ρ f x K * φ x - tang ρ f' x K * φ x := by
    funext x
    rw [tang_sub, Pi.sub_apply, sub_mul]
  have e2 : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (u - u') x) K) =
      fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K -
        wedge (fun j ↦ dzbar j φ x) (tang ρ u' x) K := by
    funext x
    rw [tang_sub, sub_eq_add_neg, wedge_add, wedge_neg, ← sub_eq_add_neg, Pi.sub_apply]
  rw [e1, e2, integral_sub (space_integrable_mul hρ hf hφ.continuous K)
    (space_integrable_mul hρ hf' hφ.continuous K),
    integral_sub (integrable_wedge_dzbar_tang hρ hu hφ K) (integrable_wedge_dzbar_tang hρ hu' hφ K),
    h φ hφ K, h' φ hφ K]

/-- `∂̄_b² = 0`. -/
theorem IsWeakDbarB.isWeakDbarB_zero (hρ : IsDefining ρ) (hu : MemL2B ρ u) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : IsWeakDbarB ρ f 0 := by
  intro φ hφ K
  simp only [tang_zero, Pi.zero_apply, zero_mul, integral_zero]
  set V : Fin n → Fin n → Finset (Fin n) → ℂ := fun j k L ↦
    ∫ x, tang ρ u x L * dzbar k (dzbar j φ) x ∂bdryMeasure ρ with hV
  have hsym : ∀ j k, V j k = V k j := fun j k ↦ by
    have e : dzbar k (dzbar j φ) = dzbar j (dzbar k φ) :=
      funext fun z ↦ dzbar_dzbar_comm (hφ.contDiffAt.of_le (by norm_cast))
    simp only [hV, e]
  have h1 : ∀ j, (fun L ↦ ∫ x, tang ρ f x L * dzbar j φ x ∂bdryMeasure ρ) =
      ∑ k, wedge (Pi.single k 1) (V j k) := fun j ↦ by
    funext L
    rw [h _ (contDiff_dzbar (m := ∞) (j := j) hφ (by simp)) L,
      space_integral_wedge hρ hu (contDiff_dzbar (m := ∞) (j := j) hφ (by simp)) L]
  rw [space_integral_wedge hρ hf hφ K]
  simp only [h1, space_wedge_sum]
  rw [sum_wedge_wedge_eq_zero hsym, Pi.zero_apply]

theorem IsWeakDbarB.degPart (h : IsWeakDbarB ρ u f) (q : ℕ) :
    IsWeakDbarB ρ (degPart q u) (degPart (q + 1) f) := by
  intro φ hφ K
  simp only [tang_degPart]
  by_cases hK : #K = q + 1 + 1
  · have e : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (CH.degPart q u) x) K) =
        fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K := by
      funext x
      refine sum_congr rfl fun j hj ↦ ?_
      have : #(K.erase j) = q + 1 := by rw [card_erase_of_mem hj]; omega
      rw [tang_degPart, ite_eq_left this]
    simp only [ite_eq_left hK, e]
    exact h φ hφ K
  · have e : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (CH.degPart q u) x) K) =
        fun _ ↦ 0 := by
      funext x
      refine sum_eq_zero fun j hj ↦ ?_
      have : #(K.erase j) ≠ q + 1 := by
        have := card_pos.2 ⟨j, hj⟩
        rw [card_erase_of_mem hj]; omega
      rw [tang_degPart, ite_eq_right this, mul_zero]
    simp only [ite_eq_right hK, e, zero_mul]

/-- `∂̄_b u` has no component of degree `0`. -/
theorem IsWeakDbarB.tangEq_degPart_zero (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : TangEq ρ (CH.degPart 0 f) 0 := by
  have hk : ∀ k : Fin n, ∀ᵐ x ∂bdryMeasure ρ, tang ρ f x {k} = 0 := fun k ↦ by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.integrable_tang hρ {k}).locallyIntegrable fun g hg _ ↦ ?_
    have hφ : ContDiff ℝ ∞ fun x ↦ (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have h1 := h _ hφ {k}
    have e : (fun x ↦ wedge (fun j ↦ dzbar j (fun y ↦ (g y : ℂ)) x) (tang ρ u x) {k}) =
        fun _ ↦ 0 := by
      funext x
      have : tang ρ u x ∅ = 0 := by simp [tang, wedge]
      simp [wedge, this]
    rw [e, integral_zero] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Complex.real_smul, mul_comm])
  filter_upwards [ae_all_iff.2 hk] with x hx
  have h0 : tang ρ (0 : Form n) x = 0 := wedge_zero _
  rw [h0]
  funext K
  rw [tang_degPart, Pi.zero_apply]
  split_ifs with hK
  · obtain ⟨k, rfl⟩ := card_eq_one.1 hK
    exact hx k
  · rfl

/-- Every form of degree `≥ n - 1` is `∂̄_b`-closed. -/
theorem isWeakDbarB_zero_of_isDegree {q : ℕ} (hq : n ≤ q + 1) (hf : IsDegree q f) :
    IsWeakDbarB ρ f 0 := by
  intro φ _ K
  have e : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ f x) K) = fun _ ↦ 0 := by
    funext x
    refine sum_eq_zero fun j hj ↦ ?_
    have h1 : tang ρ f x (K.erase j) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have h2 : #((K.erase j).erase i) ≠ q := by
        have h3 := card_le_univ K
        rw [Fintype.card_fin] at h3
        have h4 := card_pos.2 ⟨i, hi⟩
        rw [card_erase_of_mem hi]
        rw [card_erase_of_mem hj] at h4 ⊢
        omega
      simp only [hf _ h2, Pi.zero_apply, mul_zero]
    rw [h1, mul_zero]
  simp only [tang_zero, Pi.zero_apply, zero_mul, e]

/-! ## Uniqueness -/

private theorem space_tangEq_of_sub (h : TangEq ρ (f - g) 0) : TangEq ρ f g := by
  filter_upwards [h] with x hx
  rwa [tang_sub, tang_zero, sub_eq_zero] at hx

/-- Membership in `Ker ∂̄*_b`. -/
theorem isAdjointDbarB_zero_iff (hρ : IsDefining ρ) {s : Form n} :
    IsAdjointDbarB ρ s 0 ↔ MemL2B ρ s ∧ ∀ u v, MemL2B ρ u → MemL2B ρ v →
      IsWeakDbarB ρ u v → ipB ρ v s = 0 := by
  refine ⟨fun h ↦ ⟨h.1, fun u v hu hv huv ↦ ?_⟩, fun h ↦ ⟨h.1, MemL2B.zero,
    fun u v hu hv huv ↦ ?_⟩⟩
  · rw [← h.2.2 u v hu hv huv, ipB_zero_right hρ]
  · rw [h.2 u v hu hv huv, ipB_zero_right hρ]

private theorem space_adj_sub (hρ : IsDefining ρ) {s t : Form n} (hs : IsAdjointDbarB ρ s 0)
    (ht : IsAdjointDbarB ρ t 0) : IsAdjointDbarB ρ (s - t) 0 := by
  rw [isAdjointDbarB_zero_iff hρ] at hs ht ⊢
  refine ⟨hs.1.sub hρ ht.1, fun u v hu hv huv ↦ ?_⟩
  rw [ipB_sub_right hρ hv hs.1 ht.1, hs.2 u v hu hv huv, ht.2 u v hu hv huv, sub_zero]

/-- `∂̄_b u = r` and `r ∈ Ker ∂̄*_b` imply `r = 0`. -/
private theorem space_tangEq_zero_of_range (hρ : IsDefining ρ) {r : Form n} (hu : MemL2B ρ u)
    (hr : IsAdjointDbarB ρ r 0) (h : IsWeakDbarB ρ u r) : TangEq ρ r 0 :=
  tangEq_zero_of_ipB_self hρ hr.1
    (((isAdjointDbarB_zero_iff hρ).1 hr).2 u r hu hr.1 h)

theorem tangEq_zero_of_isClosedB_of_isCoclosedB (hρ : IsDefining ρ) (h : IsClosedB ρ f)
    (h' : IsCoclosedB ρ f) : TangEq ρ f 0 := by
  exact tangEq_zero_of_ipB_self hρ h.1 (h'.2 f h)

theorem IsProjB.tangEq (hρ : IsDefining ρ) {p' : Form n} (h : IsProjB ρ f p)
    (h' : IsProjB ρ f p') : TangEq ρ p p' := by
  refine space_tangEq_of_sub (tangEq_zero_of_isClosedB_of_isCoclosedB hρ ?_ ?_)
  · refine ⟨h.2.1.1.sub hρ h'.2.1.1, ?_⟩
    have := h.2.1.2.sub hρ h'.2.1.2 h.2.1.1 MemL2B.zero h'.2.1.1 MemL2B.zero
    rwa [sub_zero] at this
  · refine ⟨h.2.1.1.sub hρ h'.2.1.1, fun g hg ↦ ?_⟩
    have e : p - p' = (f - p') - (f - p) := by abel
    rw [e, ipB_sub_left hρ h'.2.2.1 h.2.2.1 hg.1, h'.2.2.2 g hg, h.2.2.2 g hg, sub_zero]

theorem IsSzegoB.tangEq (hρ : IsDefining ρ) {s s' : Form n} (h : IsSzegoB ρ f s)
    (h' : IsSzegoB ρ f s') : TangEq ρ s s' := by
  have hk := space_adj_sub hρ h.2.1 h'.2.1
  refine space_tangEq_of_sub (tangEq_zero_of_ipB_self hρ hk.1 ?_)
  have hf := h.1
  have e : s - s' = (f - s') - (f - s) := by abel
  conv_lhs => arg 2; rw [e]
  rw [ipB_sub_left hρ (hf.sub hρ h'.2.1.1) (hf.sub hρ h.2.1.1) hk.1, h'.2.2 _ hk, h.2.2 _ hk,
    sub_zero]

theorem IsCanonicalB.tangEq (hρ : IsDefining ρ) {u' : Form n} (h : IsCanonicalB ρ f u)
    (h' : IsCanonicalB ρ f u') : TangEq ρ u u' := by
  obtain ⟨hf, hu, s, hs, hus⟩ := h
  obtain ⟨-, hu', s', hs', hus'⟩ := h'
  have hd := hus.sub hρ hus' hu.1 (hf.sub hρ hs.1) hu'.1 (hf.sub hρ hs'.1)
  rw [show (f - s) - (f - s') = s' - s by abel] at hd
  have hr := space_adj_sub hρ hs' hs
  have h0 := space_tangEq_zero_of_range hρ (hu.1.sub hρ hu'.1) hr hd
  refine space_tangEq_of_sub (tangEq_zero_of_isClosedB_of_isCoclosedB hρ ?_ ?_)
  · exact ⟨hu.1.sub hρ hu'.1,
      TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) h0 hd⟩
  · refine ⟨hu.1.sub hρ hu'.1, fun g hg ↦ ?_⟩
    rw [ipB_sub_left hρ hu.1 hu'.1 hg.1, hu.2 g hg, hu'.2 g hg, sub_zero]

/-- `K_b f = 0` if `∂̄*_b f = 0`. -/
theorem isCanonicalB_zero (hf : IsAdjointDbarB ρ f 0) : IsCanonicalB ρ f 0 := by
  refine ⟨hf.1, ⟨MemL2B.zero, fun g _ ↦ ipB_zero_left g⟩, f, hf, ?_⟩
  rw [sub_self]
  exact isWeakDbarB_zero_zero

/-- `∂̄_b K_b ∂̄_b f = ∂̄_b f`. -/
theorem IsCanonicalB.isWeakDbarB (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (hfg : IsWeakDbarB ρ f g) (hv : IsCanonicalB ρ g v) : IsWeakDbarB ρ v g := by
  obtain ⟨hg, hv', s, hs, hvs⟩ := hv
  have hd := hfg.sub hρ hvs hf hg hv'.1 (hg.sub hρ hs.1)
  rw [sub_sub_cancel] at hd
  have h0 := space_tangEq_zero_of_range hρ (hf.sub hρ hv'.1) hs hd
  refine TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) ?_ hvs
  filter_upwards [h0] with x hx
  rw [tang_sub, hx, tang_zero, sub_zero]

/-! ## The homotopy relation -/

private theorem space_degPart_zero_form (q : ℕ) : degPart q (0 : Form n) = 0 := by
  ext J x; simp [degPart]

private theorem space_degPart_sub (q : ℕ) (f g : Form n) :
    degPart q (f - g) = degPart q f - degPart q g := by
  ext J x; by_cases h : #J = q <;> simp [degPart, h]

private theorem space_degPart_degPart (q r : ℕ) (f : Form n) :
    degPart q (degPart r f) = if q = r then degPart q f else 0 := by
  ext J x
  by_cases h : q = r
  · subst h
    by_cases hJ : #J = q <;> simp [degPart, hJ]
  · by_cases hJ : #J = q <;> simp [degPart, hJ, h]

private theorem space_closed_degPart (hρ : IsDefining ρ) (h : IsClosedB ρ f) (q : ℕ) :
    IsClosedB ρ (degPart q f) := by
  refine ⟨h.1.degPart hρ q, ?_⟩
  have := h.2.degPart q
  rwa [space_degPart_zero_form] at this

private theorem space_coclosed_degPart (hρ : IsDefining ρ) (h : IsCoclosedB ρ f) (q : ℕ) :
    IsCoclosedB ρ (degPart q f) := by
  refine ⟨h.1.degPart hρ q, fun g hg ↦ ?_⟩
  rw [ipB_degPart_left]
  exact h.2 _ (space_closed_degPart hρ hg q)

/-- A range element has no component of degree `0`. -/
private theorem space_ipB_degPart_zero (hρ : IsDefining ρ) {r : Form n} (hr : MemL2B ρ r)
    (h : IsWeakDbarB ρ u r) (k : Form n) : ipB ρ r (degPart 0 k) = 0 := by
  rw [← ipB_degPart_left, TangEq.ipB (h.tangEq_degPart_zero hρ hr)
    (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]

private theorem space_adj_degPart (hρ : IsDefining ρ) {k : Form n} (hk : IsAdjointDbarB ρ k 0)
    (q : ℕ) : IsAdjointDbarB ρ (degPart q k) 0 := by
  rw [isAdjointDbarB_zero_iff hρ] at hk ⊢
  refine ⟨hk.1.degPart hρ q, fun u v hu hv huv ↦ ?_⟩
  cases q with
  | zero => exact space_ipB_degPart_zero hρ hv huv k
  | succ q =>
    rw [← ipB_degPart_left]
    exact hk.2 _ _ (hu.degPart hρ q) (hv.degPart hρ (q + 1)) (huv.degPart q)

private theorem space_ipB_sum_left (hρ : IsDefining ρ) (hh : MemL2B ρ h) (F : ℕ → Form n)
    (s : Finset ℕ) (hF : ∀ q ∈ s, MemL2B ρ (F q)) :
    MemL2B ρ (∑ q ∈ s, F q) ∧ ipB ρ (∑ q ∈ s, F q) h = ∑ q ∈ s, ipB ρ (F q) h := by
  induction s using Finset.induction_on with
  | empty => exact ⟨MemL2B.zero, ipB_zero_left _⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq ↦ hF q (mem_insert_of_mem hq)
    have h3 := hF a (mem_insert_self a s)
    rw [sum_insert ha, sum_insert ha, ipB_add_left hρ h3 h1 hh, h2]
    exact ⟨h3.add hρ h1, rfl⟩

/-- The closed form `f - p - s - v` is orthogonal to `Ker ∂̄*_b`. -/
private theorem space_ipB_remainder (hρ : IsDefining ρ) (hn : 2 ≤ n) (hsol : SolvableB ρ)
    {s k : Form n} (hf : MemL2B ρ f) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s) (hv : IsCoclosedB ρ v)
    (hp0 : degPart 0 p = p) (hsn : degPart (n - 1) s = s)
    (hX : IsClosedB ρ (f - p - s - v)) (hk : IsAdjointDbarB ρ k 0) :
    ipB ρ (f - p - s - v) k = 0 := by
  set X := f - p - s - v with hXdef
  have hkm := hk.1
  have hp' : ∀ q, q ≠ 0 → degPart q p = 0 := fun q hq ↦ by
    rw [← hp0, space_degPart_degPart, ite_eq_right hq]
  have hs' : ∀ q, q ≠ n - 1 → degPart q s = 0 := fun q hq ↦ by
    rw [← hsn, space_degPart_degPart, ite_eq_right hq]
  have key : ∀ q ∈ range (n + 1), ipB ρ (degPart q X) k = 0 := by
    intro q hq
    have hqn : q ≤ n := Nat.le_of_lt_succ (mem_range.1 hq)
    have hXq := space_closed_degPart hρ hX q
    have hvq := space_coclosed_degPart hρ hv q
    by_cases h0 : q = 0
    · have e : degPart q X = (degPart 0 f - p) - degPart 0 v := by
        rw [h0, hXdef]
        simp only [space_degPart_sub, hp0, hs' 0 (by omega), sub_zero]
      have hc : IsCoclosedB ρ (degPart q X) := by
        refine ⟨hXq.1, fun g hg ↦ ?_⟩
        have hv0 := space_coclosed_degPart hρ hv 0
        rw [e, ipB_sub_left hρ hp.2.2.1 hv0.1 hg.1, hp.2.2.2 g hg, hv0.2 g hg, sub_zero]
      rw [TangEq.ipB (tangEq_zero_of_isClosedB_of_isCoclosedB hρ hXq hc)
        (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
    by_cases h1 : q + 2 ≤ n
    · obtain ⟨u, hu, huX⟩ := hsol.2 q (by omega) h1 _ (isDegree_degPart q X) hXq
      exact ((isAdjointDbarB_zero_iff hρ).1 hk).2 u _ hu hXq.1 huX
    by_cases h2 : q = n - 1
    · have hvc : IsClosedB ρ (degPart q v) :=
        ⟨hvq.1, isWeakDbarB_zero_of_isDegree (q := q) (by omega) (isDegree_degPart q v)⟩
      have hv0 : ipB ρ (degPart q v) k = 0 := by
        rw [TangEq.ipB (tangEq_zero_of_isClosedB_of_isCoclosedB hρ hvc hvq)
          (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
      have e : degPart q X = (degPart (n - 1) f - s) - degPart q v := by
        rw [h2, hXdef]
        simp only [space_degPart_sub, hsn, hp' (n - 1) (by omega), sub_zero]
      have hfs := (hf.degPart hρ (n - 1)).sub hρ hS.2.1.1
      rw [e, ipB_sub_left hρ hfs hvq.1 hkm, hS.2.2 k hk, hv0, sub_zero]
    · have hz : TangEq ρ (degPart q X) 0 := Filter.Eventually.of_forall fun x ↦ by
        rw [tang_zero]
        funext K
        have hK := card_le_univ K
        rw [Fintype.card_fin] at hK
        rw [tang_degPart, ite_eq_right (by omega), Pi.zero_apply]
      rw [TangEq.ipB hz (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
  have h := (space_ipB_sum_left hρ hkm (fun q ↦ degPart q X) (range (n + 1))
    fun q _ ↦ hX.1.degPart hρ q).2
  rw [sum_degPart] at h
  rw [h]
  exact sum_eq_zero key

/-- The homotopy relation, for `p` of degree `0` and `s` of degree `n - 1`. -/
private theorem space_homotopy (hρ : IsDefining ρ) (hn : 2 ≤ n) (hsol : SolvableB ρ)
    {s w : Form n} (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s) (hv : IsCanonicalB ρ g v)
    (hw : IsCanonicalB ρ f w) (hp0 : degPart 0 p = p) (hsn : degPart (n - 1) s = s) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  have hf := hw.1
  have hg := hv.1
  have hdv := hv.isWeakDbarB hρ hf hfg
  obtain ⟨-, hwm, s', hs', hws⟩ := hw
  have hvc := hv.2.1
  have hpm := hp.2.1.1
  have hsm := hS.2.1.1
  have hsc : IsWeakDbarB ρ s 0 := by
    refine isWeakDbarB_zero_of_isDegree (q := n - 1) (by omega) ?_
    rw [← hsn]
    exact isDegree_degPart _ _
  have hX : IsClosedB ρ (f - p - s - v) := by
    refine ⟨((hf.sub hρ hpm).sub hρ hsm).sub hρ hvc.1, ?_⟩
    have h := ((hfg.sub hρ hp.2.1.2 hf hg hpm MemL2B.zero).sub hρ hsc (hf.sub hρ hpm)
      (hg.sub hρ MemL2B.zero) hsm MemL2B.zero).sub hρ hdv ((hf.sub hρ hpm).sub hρ hsm)
      ((hg.sub hρ MemL2B.zero).sub hρ MemL2B.zero) hvc.1 hg
    simpa using h
  have hY : IsAdjointDbarB ρ (p + s + v) 0 := by
    refine (isAdjointDbarB_zero_iff hρ).2 ⟨(hpm.add hρ hsm).add hρ hvc.1,
      fun u r hu hr hur ↦ ?_⟩
    have h1 : ipB ρ r p = 0 := by
      rw [← hp0]
      exact space_ipB_degPart_zero hρ hr hur p
    have h2 : ipB ρ r s = 0 := ((isAdjointDbarB_zero_iff hρ).1 hS.2.1).2 u r hu hr hur
    have h3 : ipB ρ r v = 0 := by
      rw [← ipB_conj_symm hρ, hvc.2 r ⟨hr, hur.isWeakDbarB_zero hρ hu hr⟩, map_zero]
    rw [ipB_add_right hρ hr (hpm.add hρ hsm) hvc.1, ipB_add_right hρ hr hpm hsm,
      h1, h2, h3, add_zero, add_zero]
  have hk := space_adj_sub hρ hs' hY
  have e : s' - (p + s + v) = (f - p - s - v) - (f - s') := by abel
  have hfs := hf.sub hρ hs'.1
  have h0 : ipB ρ (s' - (p + s + v)) (s' - (p + s + v)) = 0 := by
    have h1 := space_ipB_remainder hρ hn hsol hf hp hS hvc hp0 hsn hX hk
    have h2 : ipB ρ (f - s') (s' - (p + s + v)) = 0 :=
      ((isAdjointDbarB_zero_iff hρ).1 hk).2 w _ hwm.1 hfs hws
    conv_lhs => arg 2; rw [e]
    rw [ipB_sub_left hρ hX.1 hfs hk.1, h1, h2, sub_zero]
  have hz := tangEq_zero_of_ipB_self hρ hk.1 h0
  refine TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) ?_ hws
  filter_upwards [hz] with x hx
  rw [tang_zero, e, tang_sub, sub_eq_zero] at hx
  exact hx.symm

/-- The homotopy relation of p. 251, `∂̄_b K_b f + K_b ∂̄_b f = f - P_b f - S_b f`, for `n ≥ 2`.
Here `P_b` acts on the component of degree `0` and `S_b` on that of degree `n - 1`. -/
theorem homotopyB (hρ : IsDefining ρ) (hn : 2 ≤ n) (hs : SolvableB ρ) {s w : Form n}
    (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s)
    (hv : IsCanonicalB ρ g v) (hw : IsCanonicalB ρ f w) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  have hf := hw.1
  have hf0 := hf.degPart hρ 0
  have hfn := hf.degPart hρ (n - 1)
  -- `p` has only degree `0`
  have hp' : IsProjB ρ (CH.degPart 0 f) (CH.degPart 0 p) := by
    refine ⟨hf0, space_closed_degPart hρ hp.2.1 0, ?_⟩
    have h := space_coclosed_degPart hρ hp.2.2 0
    rwa [space_degPart_sub, space_degPart_degPart, ite_eq_left rfl] at h
  -- and `s` only degree `n - 1`
  have hS' : IsSzegoB ρ (CH.degPart (n - 1) f) (CH.degPart (n - 1) s) := by
    refine ⟨hfn, space_adj_degPart hρ hS.2.1 _, fun k hk ↦ ?_⟩
    have e : CH.degPart (n - 1) f - CH.degPart (n - 1) s =
        CH.degPart (n - 1) (CH.degPart (n - 1) f - s) := by
      rw [space_degPart_sub, space_degPart_degPart, ite_eq_left rfl]
    rw [e, ipB_degPart_left]
    exact hS.2.2 _ (space_adj_degPart hρ hk _)
  have h := space_homotopy hρ hn hs hfg hp' hS' hv hw
    (by rw [space_degPart_degPart, ite_eq_left rfl])
    (by rw [space_degPart_degPart, ite_eq_left rfl])
  refine TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) ?_ h
  filter_upwards [hp.tangEq hρ hp', hS.tangEq hρ hS'] with x h1 h2
  simp only [tang_sub, h1, h2]

end CH
