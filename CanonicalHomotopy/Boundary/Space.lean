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
theorem space_aestronglyMeasurable {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {G : (Fin n → ℂ) → E}
    (hG : ContinuousOn G (closure (dom ρ))) : AEStronglyMeasurable G (bdryMeasure ρ) := by
  have h : (bdryMeasure ρ).restrict (closure (dom ρ)) = bdryMeasure ρ :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_mem_frontier ρ).mono fun _ hx ↦ frontier_subset_closure hx)
  rw [← h]
  exact hG.aestronglyMeasurable isClosed_closure.measurableSet

/-- A function continuous on the closure of `D` is in `L^∞(σ₀)`. -/
theorem space_memLp_top (hρ : IsDefining ρ) {G : (Fin n → ℂ) → ℂ}
    (hG : ContinuousOn G (closure (dom ρ))) : MemLp G ⊤ (bdryMeasure ρ) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hG
  exact memLp_top_of_bound (space_aestronglyMeasurable hG) C
    ((ae_mem_frontier ρ).mono fun x hx ↦ hC x (frontier_subset_closure hx))

/-- The coefficients of the integrand of `(f, g)_b`. -/
def space_coeff (ρ : (Fin n → ℂ) → ℝ) (I J : Finset (Fin n)) (x : Fin n → ℂ) : ℂ :=
  gramMatrix (betaMatrix ρ x)⁻¹ I J * (2 ^ n * (betaMatrix ρ x).det)

theorem space_densityB_eq_sum (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) (x : Fin n → ℂ) :
    densityB ρ f g x =
      ∑ I, ∑ J, space_coeff ρ I J x * (tang ρ f x I * conj (tang ρ g x J)) := by
  rw [densityB, formInner_eq_sum, sum_mul]
  refine sum_congr rfl fun I _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun J _ ↦ by rw [space_coeff]; ring

theorem space_continuousOn_coeff (hρ : IsDefining ρ) (I J : Finset (Fin n)) :
    ContinuousOn (space_coeff ρ I J) (closure (dom ρ)) := by
  intro x hx
  have h1 : ∀ j k, ContDiffAt ℝ ∞ (fun w ↦ betaMatrix ρ w j k) x := fun j k ↦
    contDiffAt_betaMatrix (m := ∞) hρ.contDiff.contDiffAt le_rfl j k
  have h2 := contDiffAt_gramMatrix (G := fun w ↦ (betaMatrix ρ w)⁻¹)
    (fun j k ↦ contDiffAt_inv_apply h1 (hρ.posDef x hx).det_pos.ne' j k) I J
  exact (h2.continuousAt.mul (continuousAt_const.mul
    (contDiffAt_det h1).continuousAt)).continuousWithinAt

/-- The integrand of `(f, g)_b` is bounded by the Euclidean norms of `∂̄ρ ∧ f` and `∂̄ρ ∧ g`. -/
theorem space_exists_norm_densityB_le (hρ : IsDefining ρ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ closure (dom ρ), ∀ f g : Form n,
      ‖densityB ρ f g x‖ ≤ C * (‖tang ρ f x‖ * ‖tang ρ g x‖) := by
  have h : ∀ I J : Finset (Fin n), ∃ C, ∀ x ∈ closure (dom ρ), ‖space_coeff ρ I J x‖ ≤ C :=
    fun I J ↦ (isCompact_closure_dom hρ).exists_bound_of_continuousOn
      (space_continuousOn_coeff hρ I J)
  choose C hC using h
  refine ⟨∑ I, ∑ J, |C I J|, by positivity, fun x hx f g ↦ ?_⟩
  rw [space_densityB_eq_sum, sum_mul]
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
    have h : F = fun p ↦ ‖∑ I, ∑ J, space_coeff ρ I J p.1 * (p.2 I * conj (p.2 J))‖ := by
      funext p
      simp only [hF]
      rw [formInner_eq_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun I _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun J _ ↦ by rw [space_coeff]; ring
    rw [h]
    refine (continuousOn_finsetSum _ fun I _ ↦ continuousOn_finsetSum _ fun J _ ↦ ?_).norm
    refine ((space_continuousOn_coeff hρ I J).comp continuousOn_fst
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
theorem space_integrable_densityB (hρ : IsDefining ρ)
    (hf : ∀ K, MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ))
    (hg : ∀ K, MemLp (fun x ↦ tang ρ g x K) 2 (bdryMeasure ρ)) :
    Integrable (densityB ρ f g) (bdryMeasure ρ) := by
  rw [show densityB ρ f g = fun x ↦
      ∑ I, ∑ J, space_coeff ρ I J x * (tang ρ f x I * conj (tang ρ g x J)) from
    funext (space_densityB_eq_sum ρ f g)]
  refine integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ ?_
  have h : Integrable (fun x ↦ tang ρ f x I * conj (tang ρ g x J)) (bdryMeasure ρ) :=
    (hf I).integrable_mul (hg J).star
  exact h.mul_of_top_right (space_memLp_top hρ (space_continuousOn_coeff hρ I J))

/-- `f ∈ L²_b` iff the coefficients of `∂̄ρ ∧ f` are square integrable. -/
theorem space_memL2B_iff (hρ : IsDefining ρ) :
    MemL2B ρ f ↔ ∀ K, MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ) := by
  refine ⟨fun h K ↦ ?_, fun h ↦
    ⟨fun K ↦ (h K).aestronglyMeasurable, space_integrable_densityB hρ h h⟩⟩
  obtain ⟨C, hC⟩ := exists_sq_norm_tang_le hρ
  rw [memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable K)]
  refine (h.integrable.norm.const_mul C).mono' ((h.aestronglyMeasurable K).norm.pow 2) ?_
  filter_upwards [ae_mem_frontier ρ] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC x (frontier_subset_closure hx) f K

theorem MemL2B.integrable_densityB (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    Integrable (densityB ρ f g) (bdryMeasure ρ) := by
  exact space_integrable_densityB hρ ((space_memL2B_iff hρ).1 hf) ((space_memL2B_iff hρ).1 hg)

theorem MemL2B.memLp_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ) := by
  exact (space_memL2B_iff hρ).1 hf K

theorem MemL2B.integrable_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    Integrable (fun x ↦ tang ρ f x K) (bdryMeasure ρ) := by
  exact (hf.memLp_tang hρ K).integrable one_le_two

theorem MemL2B.zero : MemL2B ρ (0 : Form n) := by
  have h : ∀ x, tang ρ (0 : Form n) x = 0 := fun x ↦ wedge_zero _
  refine ⟨fun K ↦ ?_, ?_⟩
  · simp only [h, Pi.zero_apply]
    exact aestronglyMeasurable_const
  · have h' : densityB ρ (0 : Form n) 0 = 0 := by
      funext x
      simp [densityB, h]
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
  refine (space_memL2B_iff hρ).2 fun K ↦ ?_
  simp only [tang_add, Pi.add_apply]
  exact (hf.memLp_tang hρ K).add (hg.memLp_tang hρ K)

theorem MemL2B.sub (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    MemL2B ρ (f - g) := by
  refine (space_memL2B_iff hρ).2 fun K ↦ ?_
  simp only [tang_sub, Pi.sub_apply]
  exact (hf.memLp_tang hρ K).sub (hg.memLp_tang hρ K)

theorem MemL2B.degPart (hρ : IsDefining ρ) (hf : MemL2B ρ f) (q : ℕ) :
    MemL2B ρ (degPart q f) := by
  refine (space_memL2B_iff hρ).2 fun K ↦ ?_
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

theorem ipB_degPart_left (q : ℕ) (f g : Form n) :
    ipB ρ (degPart q f) g = ipB ρ f (degPart q g) := by
  have e : densityB ρ (degPart q f) g = densityB ρ f (degPart q g) := by
    funext x
    rw [space_densityB_eq_sum, space_densityB_eq_sum]
    refine sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ ?_
    by_cases h : #J = #I
    · rw [tang_degPart, tang_degPart, h]
      split_ifs <;> simp
    · have h0 : space_coeff ρ I J x = 0 := by
        rw [space_coeff, gramMatrix_eq_zero _ h, zero_mul]
      rw [h0, zero_mul, zero_mul]
  rw [ipB, ipB, e]

theorem tangEq_zero_of_ipB_self (hρ : IsDefining ρ) (hf : MemL2B ρ f) (h : ipB ρ f f = 0) :
    TangEq ρ f 0 := by
  have hc : ((((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < ((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) := by
      have := Nat.factorial_pos (n - 1)
      have := Real.pi_pos
      positivity
    exact_mod_cast this.ne'
  have h0 : ∫ x, densityB ρ f f x ∂bdryMeasure ρ = 0 := (mul_eq_zero.1 h).resolve_left hc
  have h1 : densityB ρ f f =ᵐ[bdryMeasure ρ] fun x ↦ ((‖densityB ρ f f x‖ : ℝ) : ℂ) := by
    filter_upwards [ae_mem_frontier ρ] with x hx
    have hβ := hρ.posDef x (frontier_subset_closure hx)
    have : 0 ≤ densityB ρ f f x :=
      mul_nonneg (formInner_self_nonneg hβ.inv.posSemidef _)
        (mul_nonneg (by positivity) hβ.det_pos.le)
    exact (Complex.norm_of_nonneg' this).symm
  rw [integral_congr_ae h1, integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hf.integrable.norm] at h0
  obtain ⟨C, hC⟩ := exists_sq_norm_tang_le hρ
  filter_upwards [h0, ae_mem_frontier ρ] with x hx hx'
  have h2 : tang ρ (0 : Form n) x = 0 := wedge_zero _
  rw [h2]
  funext K
  have h3 := hC x (frontier_subset_closure hx') f K
  rw [hx, Pi.zero_apply, mul_zero] at h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (by positivity)))

/-! ## The operator `∂̄_b` -/

theorem IsWeakDbarB.sub (hρ : IsDefining ρ) {f' u' : Form n} (h : IsWeakDbarB ρ u f)
    (h' : IsWeakDbarB ρ u' f') (hu : MemL2B ρ u) (hf : MemL2B ρ f) (hu' : MemL2B ρ u')
    (hf' : MemL2B ρ f') : IsWeakDbarB ρ (u - u') (f - f') := by
  sorry

/-- `∂̄_b² = 0`. -/
theorem IsWeakDbarB.isWeakDbarB_zero (hρ : IsDefining ρ) (hu : MemL2B ρ u) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : IsWeakDbarB ρ f 0 := by
  sorry

theorem IsWeakDbarB.degPart (h : IsWeakDbarB ρ u f) (q : ℕ) :
    IsWeakDbarB ρ (degPart q u) (degPart (q + 1) f) := by
  sorry

/-- `∂̄_b u` has no component of degree `0`. -/
theorem IsWeakDbarB.tangEq_degPart_zero (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : TangEq ρ (CH.degPart 0 f) 0 := by
  sorry

/-- Every form of degree `≥ n - 1` is `∂̄_b`-closed. -/
theorem isWeakDbarB_zero_of_isDegree {q : ℕ} (hq : n ≤ q + 1) (hf : IsDegree q f) :
    IsWeakDbarB ρ f 0 := by
  sorry

/-! ## Uniqueness -/

theorem tangEq_zero_of_isClosedB_of_isCoclosedB (hρ : IsDefining ρ) (h : IsClosedB ρ f)
    (h' : IsCoclosedB ρ f) : TangEq ρ f 0 := by
  sorry

theorem IsProjB.tangEq (hρ : IsDefining ρ) {p' : Form n} (h : IsProjB ρ f p)
    (h' : IsProjB ρ f p') : TangEq ρ p p' := by
  sorry

theorem IsSzegoB.tangEq (hρ : IsDefining ρ) {s s' : Form n} (h : IsSzegoB ρ f s)
    (h' : IsSzegoB ρ f s') : TangEq ρ s s' := by
  sorry

theorem IsCanonicalB.tangEq (hρ : IsDefining ρ) {u' : Form n} (h : IsCanonicalB ρ f u)
    (h' : IsCanonicalB ρ f u') : TangEq ρ u u' := by
  sorry

/-- `K_b f = 0` if `∂̄*_b f = 0`. -/
theorem isCanonicalB_zero (hf : IsAdjointDbarB ρ f 0) : IsCanonicalB ρ f 0 := by
  sorry

/-- `∂̄_b K_b ∂̄_b f = ∂̄_b f`. -/
theorem IsCanonicalB.isWeakDbarB (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (hfg : IsWeakDbarB ρ f g) (hv : IsCanonicalB ρ g v) : IsWeakDbarB ρ v g := by
  sorry

/-- The homotopy relation of p. 251, `∂̄_b K_b f + K_b ∂̄_b f = f - P_b f - S_b f`, for `n ≥ 2`.
Here `P_b` acts on the component of degree `0` and `S_b` on that of degree `n - 1`. -/
theorem homotopyB (hρ : IsDefining ρ) (hn : 2 ≤ n) (hs : SolvableB ρ) {s w : Form n}
    (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s)
    (hv : IsCanonicalB ρ g v) (hw : IsCanonicalB ρ f w) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  sorry

end CH
