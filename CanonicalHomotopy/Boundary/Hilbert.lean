/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Space

/-!
# Existence of `P_b`, `S_b` and `K_b`

The space `L²_b(∂D)` is complete; see `blueprint/M12_Boundary.md`, section 6.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-! ## The norm of `L²_b` -/

/-- `(h, h)_b` is the integral of the norm of the integrand. -/
private theorem hilbert_re_ipB (hρ : IsDefining ρ) (h : Form n) :
    (ipB ρ h h).re = ((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) *
      ∫ x, ‖densityB ρ h h x‖ ∂bdryMeasure ρ := by
  have h1 := densityB_self_ae_eq_norm hρ h
  rw [ipB, integral_congr_ae h1, integral_complex_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem hilbert_nonneg (hρ : IsDefining ρ) (h : Form n) : 0 ≤ (ipB ρ h h).re := by
  rw [hilbert_re_ipB hρ]
  exact mul_nonneg (ipB_const_pos n).le (integral_nonneg fun _ ↦ norm_nonneg _)

private theorem hilbert_memLp (hρ : IsDefining ρ) (hf : MemL2B ρ f) :
    MemLp (fun x ↦ tang ρ f x) 2 (bdryMeasure ρ) :=
  MemLp.of_eval fun K ↦ hf.memLp_tang hρ K

/-- The norm of `L²_b` and the `L²` norm of `∂̄ρ ∧ h` are equivalent. -/
private theorem hilbert_equiv (hρ : IsDefining ρ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h : Form n, MemL2B ρ h →
      ∫ x, ‖tang ρ h x‖ ^ 2 ∂bdryMeasure ρ ≤ A * (ipB ρ h h).re ∧
        (ipB ρ h h).re ≤ B * ∫ x, ‖tang ρ h x‖ ^ 2 ∂bdryMeasure ρ := by
  obtain ⟨C, hC⟩ := exists_sq_norm_le_formInner hρ
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_densityB_le_norm_tang hρ
  set c := ((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) with hc
  have hc0 : 0 < c := ipB_const_pos n
  refine ⟨|C| / c, c * C', div_nonneg (abs_nonneg _) hc0.le, mul_nonneg hc0.le hC'0,
    fun h hh ↦ ?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm (hilbert_memLp hρ hh).aestronglyMeasurable).1
    (hilbert_memLp hρ hh)
  rw [hilbert_re_ipB hρ, ← hc]
  constructor
  · rw [← mul_assoc, div_mul_cancel₀ _ hc0.ne', ← integral_const_mul]
    refine integral_mono_ae hi (hh.integrable.norm.const_mul _) ?_
    filter_upwards [ae_mem_frontier ρ] with x hx
    have h1 : ∀ K, ‖tang ρ h x K‖ ≤ √(|C| * ‖densityB ρ h h x‖) := fun K ↦
      Real.le_sqrt_of_sq_le ((hC x (frontier_subset_closure hx) (tang ρ h x) K).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
    have h2 := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 h1
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).1 h2
  · rw [mul_assoc, ← integral_const_mul C']
    refine mul_le_mul_of_nonneg_left
      (integral_mono_ae hh.integrable.norm (hi.const_mul _) ?_) hc0.le
    filter_upwards [ae_mem_frontier ρ] with x hx
    rw [sq]
    exact hC' x (frontier_subset_closure hx) h h

/-- The squared norm of a class in `L²`. -/
private theorem hilbert_norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {G : α → E} (hG : MemLp G 2 μ) :
    ‖hG.toLp G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
  have h0 : 0 ≤ ∫ x, ‖G x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [Lp.norm_toLp, hG.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- A function on `∂D` which is annihilated by `∂̄ρ ∧` is of the form `∂̄ρ ∧ f`. -/
private theorem exists_tang_ae_eq (hρ : IsDefining ρ)
    {V : (Fin n → ℂ) → Finset (Fin n) → ℂ}
    (hV : ∀ᵐ x ∂bdryMeasure ρ, wedge (dbarRho ρ x) (V x) = 0) :
    ∃ f : Form n, ∀ᵐ x ∂bdryMeasure ρ, tang ρ f x = V x := by
  set f : Form n := fun J x ↦ (∑ j, star (dbarRho ρ x) j * dbarRho ρ x j)⁻¹ *
    contract (star (dbarRho ρ x)) (V x) J
  refine ⟨f, ?_⟩
  filter_upwards [hV, ae_mem_frontier ρ] with x hw hxf
  set a := dbarRho ρ x with ha
  have hs : ∑ j, star a j * a j ≠ 0 := by
    have h0 : a ≠ 0 := dbarRho_ne_zero hρ hxf
    have h1 := dotProduct_star_self_eq_zero (v := a)
    exact fun h ↦ h0 (h1.1 h)
  have h2 := contract_wedge (star a) a (V x)
  rw [hw, contract_zero, eq_comm, sub_eq_zero] at h2
  have h3 : (f · x) = (∑ j, star a j * a j)⁻¹ • contract (star a) (V x) := rfl
  rw [tang, ← ha, h3, wedge_smul, ← h2, inv_smul_smul₀ hs]

/-- `L²_b` is complete: a Cauchy sequence for `(,)_b` converges. -/
theorem exists_tendsto_ipB (hρ : IsDefining ρ) {F : ℕ → Form n} (hF : ∀ k, MemL2B ρ (F k))
    (hc : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, (ipB ρ (F k - F l) (F k - F l)).re < ε) :
    ∃ f, MemL2B ρ f ∧ Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0) := by
  obtain ⟨A, B, hA, -, hAB⟩ := hilbert_equiv hρ
  have hm (k) := hilbert_memLp hρ (hF k)
  set G : ℕ → Lp (Finset (Fin n) → ℂ) 2 (bdryMeasure ρ) := fun k ↦ (hm k).toLp _ with hG
  have hdist (k l) : dist (G k) (G l) ^ 2 =
      ∫ x, ‖tang ρ (F k - F l) x‖ ^ 2 ∂bdryMeasure ρ := by
    rw [dist_eq_norm, hG, ← MemLp.toLp_sub, hilbert_norm_toLp_sq]
    simp only [Pi.sub_apply, tang_sub]
  have hcau : CauchySeq G := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    have hA1 : 0 < A + 1 := by linarith
    obtain ⟨N, hN⟩ := hc (ε ^ 2 / (A + 1)) (div_pos (pow_pos hε 2) hA1)
    refine ⟨N, fun k hk l hl ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [hdist]
    refine ((hAB _ ((hF k).sub hρ (hF l))).1.trans
      (mul_le_mul_of_nonneg_left (hN k hk l hl).le hA)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hA1]
    nlinarith [pow_pos hε 2]
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hGae : ∀ᵐ x ∂bdryMeasure ρ, ∀ k, G k x = tang ρ (F k) x :=
    ae_all_iff.2 fun k ↦ (hm k).coeFn_toLp
  have hw : ∀ᵐ x ∂bdryMeasure ρ, wedge (dbarRho ρ x) (V x) = 0 := by
    filter_upwards [hae, hGae] with x hx hx'
    have hc : Continuous fun v : Finset (Fin n) → ℂ ↦ wedge (dbarRho ρ x) v := by
      unfold wedge
      fun_prop
    have h1 := (hc.tendsto (V x)).comp hx
    have h2 : ((fun v ↦ wedge (dbarRho ρ x) v) ∘ fun i ↦ G (ns i) x) = fun _ ↦ 0 := by
      funext i
      simp only [Function.comp_apply, hx', tang, wedge_self]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨f, htf⟩ := exists_tang_ae_eq hρ hw
  have hfm : MemL2B ρ f := by
    refine (memL2B_iff_memLp_tang hρ).2 fun K ↦ ?_
    exact ((Lp.memLp V).eval K).ae_eq (htf.mono fun x hx ↦ congrFun hx.symm K)
  refine ⟨f, hfm, ?_⟩
  have h0 : Tendsto (fun k ↦ B * dist (G k) V ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hV).pow 2).const_mul B
  refine squeeze_zero (fun k ↦ hilbert_nonneg hρ _) (fun k ↦ ?_) h0
  refine (hAB _ ((hF k).sub hρ hfm)).2.trans_eq ?_
  congr 1
  have e : G k - V = (hilbert_memLp hρ ((hF k).sub hρ hfm)).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (G k) V, (hm k).coeFn_toLp,
      (hilbert_memLp hρ ((hF k).sub hρ hfm)).coeFn_toLp, htf] with x h1 h2 h3 h4
    rw [h1, h3, Pi.sub_apply, hG, h2, tang_sub, h4]
  rw [dist_eq_norm, e, hilbert_norm_toLp_sq]

/-! ## Orthogonal projections -/

/-- Cauchy–Schwarz and the triangle inequality in `L²_b`. -/
private theorem hilbert_seminorm (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    ‖ipB ρ f g‖ ≤ √(ipB ρ f f).re * √(ipB ρ g g).re ∧
      √(ipB ρ (f + g) (f + g)).re ≤ √(ipB ρ f f).re + √(ipB ρ g g).re := by
  let E : Submodule ℂ (Form n) :=
    { carrier := {h | MemL2B ρ h}
      zero_mem' := MemL2B.zero
      add_mem' := fun ha hb ↦ MemL2B.add hρ ha hb
      smul_mem' := fun c _ ha ↦ ha.const_smul c }
  let core : PreInnerProductSpace.Core ℂ E :=
    { inner := fun a b ↦ ipB ρ b.val a.val
      conj_inner_symm := fun a b ↦ ipB_conj_symm hρ _ _
      re_inner_nonneg := fun a ↦ hilbert_nonneg hρ _
      add_left := fun a b c ↦ ipB_add_right hρ c.property a.property b.property
      smul_left := fun a b r ↦ ipB_smul_right hρ r _ _ }
  let : SeminormedAddCommGroup E := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ E := InnerProductSpace.ofCore core
  have hn : ∀ a : E, ‖a‖ = √(ipB ρ a.val a.val).re := fun _ ↦ rfl
  constructor
  · have h := norm_inner_le_norm (𝕜 := ℂ) (⟨g, hg⟩ : E) ⟨f, hf⟩
    rw [hn, hn, mul_comm] at h
    exact h
  · have h := norm_add_le (⟨f, hf⟩ : E) ⟨g, hg⟩
    rwa [hn, hn, hn] at h

private theorem hilbert_ipB_self_sub_comm (hρ : IsDefining ρ) (f g : Form n) :
    (ipB ρ (f - g) (f - g)).re = (ipB ρ (g - f) (g - f)).re := by
  have e : g - f = (-1 : ℂ) • (f - g) := by rw [neg_one_smul, neg_sub]
  rw [e, ipB_smul_left, ipB_smul_right hρ]
  simp

/-- The parallelogram law in `L²_b`. -/
private theorem hilbert_parallelogram (hρ : IsDefining ρ) {a b : Form n} (ha : MemL2B ρ a)
    (hb : MemL2B ρ b) :
    (ipB ρ (a + b) (a + b)).re + (ipB ρ (a - b) (a - b)).re =
      2 * (ipB ρ a a).re + 2 * (ipB ρ b b).re := by
  have h1 (x : Form n) (hx : MemL2B ρ x) : ipB ρ x (a + b) = ipB ρ x a + ipB ρ x b :=
    ipB_add_right hρ hx ha hb
  have h2 (x : Form n) (hx : MemL2B ρ x) : ipB ρ x (a - b) = ipB ρ x a - ipB ρ x b :=
    ipB_sub_right hρ hx ha hb
  rw [h1 _ (ha.add hρ hb), h2 _ (ha.sub hρ hb), ipB_add_left hρ ha hb ha,
    ipB_add_left hρ ha hb hb, ipB_sub_left hρ ha hb ha, ipB_sub_left hρ ha hb hb]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- A minimizing sequence for the distance from `f` to a subspace is a Cauchy sequence. -/
private theorem hilbert_cauchy_of_minimizing (hρ : IsDefining ρ) {P : Form n → Prop}
    (hP : ∀ f, P f → MemL2B ρ f) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : ℂ) f, P f → P (c • f)) (hf : MemL2B ρ f) {d : ℝ}
    (hd : ∀ g, P g → d ≤ (ipB ρ (f - g) (f - g)).re) {G : ℕ → Form n} (hGP : ∀ k, P (G k))
    (hG : ∀ k : ℕ, (ipB ρ (f - G k) (f - G k)).re < d + 1 / (k + 1)) :
    ∀ ε > 0, ∃ M, ∀ k ≥ M, ∀ l ≥ M, (ipB ρ (G k - G l) (G k - G l)).re < ε := by
  set N : Form n → ℝ := fun h ↦ (ipB ρ h h).re with hN
  have hGm (k) := hP _ (hGP k)
  have hpar : ∀ k l, N (G k - G l) ≤ 2 / (k + 1) + 2 / (l + 1) := fun k l ↦ by
    set a := f - G k with ha
    set b := f - G l with hb
    set c : ℂ := (2 : ℂ)⁻¹ with hc
    set q := c • (G k + G l) with hq
    have hqP : P q := hsmul _ _ (hadd _ _ (hGP k) (hGP l))
    have hsum : a + b = (2 : ℂ) • (f - q) := by
      rw [ha, hb, hq, hc, smul_sub, smul_inv_smul₀ two_ne_zero, two_smul]
      abel
    have h4 : N (a + b) = 4 * N (f - q) := by
      simp only [hN]
      rw [hsum, ipB_smul_left, ipB_smul_right hρ, map_ofNat, ← mul_assoc, Complex.mul_re]
      norm_num
    have hlaw : N (a + b) + N (a - b) = 2 * N a + 2 * N b :=
      hilbert_parallelogram hρ (hf.sub hρ (hGm k)) (hf.sub hρ (hGm l))
    have hab : N (a - b) = N (G k - G l) := by
      have e : a - b = G l - G k := by rw [ha, hb]; abel
      rw [e]
      exact hilbert_ipB_self_sub_comm hρ _ _
    have h5 := hd q hqP
    have h6 : N a < d + 1 / (k + 1) := hG k
    have h7 : N b < d + 1 / (l + 1) := hG l
    have e1 : (2 : ℝ) / (k + 1) = 2 * (1 / (k + 1)) := by ring
    have e2 : (2 : ℝ) / (l + 1) = 2 * (1 / (l + 1)) := by ring
    linarith
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε (by norm_num : (0 : ℝ) < 4))
  refine ⟨M, fun k hk l hl ↦ (hpar k l).trans_lt ?_⟩
  have h1 : ∀ i ≥ M, (2 : ℝ) / (i + 1) < ε / 2 := fun i hi ↦ by
    have h2 : (1 : ℝ) / (i + 1) ≤ 1 / (M + 1) := Nat.one_div_le_one_div hi
    have e : (2 : ℝ) / (i + 1) = 2 * (1 / (i + 1)) := by ring
    linarith
  linarith [h1 k hk, h1 l hl]

/-- The limit of a minimizing sequence attains the minimum. -/
private theorem hilbert_le_of_minimizing (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (hp : MemL2B ρ p) {d : ℝ} (hd : 0 ≤ d) {G : ℕ → Form n} (hGm : ∀ k, MemL2B ρ (G k))
    (hG : ∀ k : ℕ, (ipB ρ (f - G k) (f - G k)).re < d + 1 / (k + 1))
    (ht : Tendsto (fun k ↦ (ipB ρ (G k - p) (G k - p)).re) atTop (𝓝 0)) :
    (ipB ρ (f - p) (f - p)).re ≤ d := by
  set N : Form n → ℝ := fun h ↦ (ipB ρ h h).re
  have h1 : ∀ k : ℕ, √(N (f - p)) ≤ √(d + 1 / (k + 1)) + √(N (G k - p)) := fun k ↦ by
    have h := (hilbert_seminorm hρ (hf.sub hρ (hGm k)) ((hGm k).sub hρ hp)).2
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add (Real.sqrt_le_sqrt (hG k).le) le_rfl)
  have h2 : Tendsto (fun k : ℕ ↦ √(d + 1 / (k + 1)) + √(N (G k - p))) atTop
      (𝓝 (√(d + 0) + √0)) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add d).sqrt).add ht.sqrt
  rw [add_zero, Real.sqrt_zero, add_zero] at h2
  exact (Real.sqrt_le_sqrt_iff hd).1 (ge_of_tendsto' h2 h1)

/-- If `a` has minimal norm on the line `a - ℂ g`, then `a` is orthogonal to `g`. -/
private theorem hilbert_ipB_eq_zero_of_minimal (hρ : IsDefining ρ) {a : Form n}
    (ha : MemL2B ρ a) (hg : MemL2B ρ g)
    (h : ∀ c : ℂ, (ipB ρ a a).re ≤ (ipB ρ (a - c • g) (a - c • g)).re) : ipB ρ a g = 0 := by
  set N : Form n → ℝ := fun h ↦ (ipB ρ h h).re with hN
  set z := ipB ρ a g with hz
  by_contra hz0
  set r : ℝ := (N g + 1)⁻¹ with hr
  have hNg : 0 ≤ N g := hilbert_nonneg hρ g
  have hr0 : 0 < r := inv_pos.2 (by linarith)
  set c : ℂ := r * z with hc
  have hcg := hg.const_smul c
  have h1 : N a ≤ N (a - c • g) := h c
  have h2 : N (a - c • g) = N a - 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * N g := by
    have hza : ipB ρ g a = conj z := (ipB_conj_symm hρ a g).symm
    simp only [hN]
    rw [ipB_sub_right hρ (ha.sub hρ hcg) ha hcg, ipB_sub_left hρ ha hcg ha,
      ipB_sub_left hρ ha hcg hcg, ipB_smul_right hρ, ipB_smul_right hρ, ipB_smul_left,
      ipB_smul_left, ← hz, hza, hc]
    simp only [map_mul, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply]
    ring
  have h3 : 0 < r * Complex.normSq z := mul_pos hr0 (Complex.normSq_pos.2 hz0)
  have h4 : r * N g < 1 := by
    rw [hr, inv_mul_eq_div, div_lt_one (by linarith)]
    linarith
  nlinarith [mul_lt_mul_of_pos_left h4 h3]

/-- Orthogonal projection on a closed subspace of `L²_b`, given by a predicate. -/
theorem exists_projB (hρ : IsDefining ρ) {P : Form n → Prop} (hP : ∀ f, P f → MemL2B ρ f)
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g)) (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
    (hcl : ∀ (F : ℕ → Form n) f, (∀ k, P (F k)) → MemL2B ρ f →
      Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0) → P f)
    (hf : MemL2B ρ f) : ∃ p, P p ∧ ∀ g, P g → ipB ρ (f - p) g = 0 := by
  set N : Form n → ℝ := fun h ↦ (ipB ρ h h).re
  set S : Set ℝ := (fun g ↦ N (f - g)) '' {g | P g}
  have hSne : S.Nonempty := ⟨_, 0, h0, rfl⟩
  have hSb : BddBelow S := ⟨0, by
    rintro _ ⟨g, _, rfl⟩
    exact hilbert_nonneg hρ _⟩
  set d := sInf S
  have hd0 : 0 ≤ d := le_csInf hSne fun _ ⟨g, _, h⟩ ↦ h ▸ hilbert_nonneg hρ _
  have hdle : ∀ g, P g → d ≤ N (f - g) := fun g hg ↦ csInf_le hSb ⟨g, hg, rfl⟩
  have hex : ∀ k : ℕ, ∃ g, P g ∧ N (f - g) < d + 1 / (k + 1) := fun k ↦ by
    obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ :=
      exists_lt_of_csInf_lt hSne (lt_add_of_pos_right d (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨g, hg, h⟩
  choose G hGP hG using hex
  have hGm (k) := hP _ (hGP k)
  obtain ⟨p, hpm, hp⟩ := exists_tendsto_ipB hρ hGm
    (hilbert_cauchy_of_minimizing hρ hP hadd hsmul hf hdle hGP hG)
  have hPp : P p := hcl G p hGP hpm hp
  have hmin : N (f - p) ≤ d := hilbert_le_of_minimizing hρ hf hpm hd0 hGm hG hp
  refine ⟨p, hPp, fun g hg ↦ ?_⟩
  refine hilbert_ipB_eq_zero_of_minimal hρ (hf.sub hρ hpm) (hP g hg) fun c ↦ ?_
  have h := hdle (p + c • g) (hadd _ _ hPp (hsmul _ _ hg))
  rw [show f - (p + c • g) = f - p - c • g by abel] at h
  exact hmin.trans h

/-! ## The operators `P_b`, `S_b` and `K_b` -/

/-- Convergence in `L²_b` implies convergence of `∂̄ρ ∧ F` in `L¹`. -/
private theorem hilbert_tendsto_L1 (hρ : IsDefining ρ) {H : ℕ → Form n}
    (hH : ∀ k, MemL2B ρ (H k)) (h : Tendsto (fun k ↦ (ipB ρ (H k) (H k)).re) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, ‖tang ρ (H k) x‖ ∂bdryMeasure ρ) atTop (𝓝 0) := by
  obtain ⟨A, B, -, -, hAB⟩ := hilbert_equiv hρ
  have h2 : Tendsto (fun k ↦ ∫ x, ‖tang ρ (H k) x‖ ^ 2 ∂bdryMeasure ρ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ by positivity)
      (fun k ↦ (hAB _ (hH k)).1) ?_
    simpa using h.const_mul A
  set M := (bdryMeasure ρ).real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  set δ := ε / (2 * (M + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h2 (ε * δ / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hm := hilbert_memLp hρ (hH k)
  have hi2 := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h1 : ∫ x, ‖tang ρ (H k) x‖ ∂bdryMeasure ρ ≤
      ∫ x, (δ + δ⁻¹ * ‖tang ρ (H k) x‖ ^ 2) ∂bdryMeasure ρ := by
    refine integral_mono (hm.integrable one_le_two).norm
      ((integrable_const δ).add (hi2.const_mul _)) fun x ↦ ?_
    change ‖tang ρ (H k) x‖ ≤ δ + δ⁻¹ * ‖tang ρ (H k) x‖ ^ 2
    rw [inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hδ0]
    nlinarith [sq_nonneg (‖tang ρ (H k) x‖ - δ), norm_nonneg (tang ρ (H k) x)]
  rw [integral_add (integrable_const δ) (hi2.const_mul _), integral_const, integral_const_mul,
    smul_eq_mul, ← hM] at h1
  have h3 := hK k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at h3
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h4 : M * δ < ε / 2 := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  have h5 : δ⁻¹ * ∫ x, ‖tang ρ (H k) x‖ ^ 2 ∂bdryMeasure ρ < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hδ0]
    linarith
  linarith

/-- `𝒦_b` is closed in `L²_b`. -/
private theorem hilbert_closed_of_tendsto (hρ : IsDefining ρ) {F : ℕ → Form n}
    (hF : ∀ k, IsClosedB ρ (F k)) (hf : MemL2B ρ f)
    (h : Tendsto (fun k ↦ (ipB ρ (F k - f) (F k - f)).re) atTop (𝓝 0)) : IsClosedB ρ f := by
  refine ⟨hf, fun φ hφ K ↦ ?_⟩
  simp only [tang_zero, Pi.zero_apply, zero_mul, integral_zero]
  have hdφ (j : Fin n) : Continuous (dzbar j φ) :=
    (contDiff_dzbar (m := ∞) hφ (by simp)).continuous
  have hbd (j) : ∃ C, ∀ x ∈ closure (dom ρ), ‖dzbar j φ x‖ ≤ C :=
    (isCompact_closure_dom hρ).exists_bound_of_continuousOn (hdφ j).continuousOn
  choose C hC using hbd
  have hH (k) := (hF k).1.sub hρ hf
  have hint (u : Form n) (hu : MemL2B ρ u) := integrable_wedge_dzbar_tang hρ hu hφ K
  set W : ℝ := ∑ j ∈ K, ‖sgn j K‖ * |C j| with hW
  have hle : ∀ k, ‖∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ f x) K ∂bdryMeasure ρ‖ ≤
      W * ∫ x, ‖tang ρ (F k - f) x‖ ∂bdryMeasure ρ := fun k ↦ by
    have h1 := (hF k).2 φ hφ K
    simp only [tang_zero, Pi.zero_apply, zero_mul, integral_zero] at h1
    have h2 : ∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ (F k - f) x) K ∂bdryMeasure ρ =
        -∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ f x) K ∂bdryMeasure ρ := by
      have e : (fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (F k - f) x) K) =
          fun x ↦ wedge (fun j ↦ dzbar j φ x) (tang ρ (F k) x) K -
            wedge (fun j ↦ dzbar j φ x) (tang ρ f x) K := by
        funext x
        rw [tang_sub, sub_eq_add_neg, wedge_add, wedge_neg, ← sub_eq_add_neg, Pi.sub_apply]
      rw [e, integral_sub (hint _ (hF k).1) (hint _ hf), ← h1, zero_sub]
    rw [← norm_neg, ← h2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hilbert_memLp hρ (hH k)).integrable one_le_two).norm.const_mul W) ?_
    filter_upwards [ae_mem_frontier ρ] with x hx
    rw [hW, sum_mul]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((hC j x (frontier_subset_closure hx)).trans (le_abs_self _)) (norm_nonneg _))
      (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
  have hlim := (hilbert_tendsto_L1 hρ hH h).const_mul W
  rw [mul_zero] at hlim
  exact (norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)).symm

/-- The boundary Bergman projection `P_b f` exists for every `f ∈ L²_b`: it is the orthogonal
projection onto the `∂̄_b`-closed forms (p. 251). -/
theorem exists_isProjB (hρ : IsDefining ρ) (hf : MemL2B ρ f) : ∃ p, IsProjB ρ f p := by
  have hadd : ∀ a b : Form n, IsClosedB ρ a → IsClosedB ρ b → IsClosedB ρ (a + b) := by
    intro a b ha hb
    refine ⟨ha.1.add hρ hb.1, ?_⟩
    have h := ha.2.sub hρ (hb.2.smul (-1)) ha.1 MemL2B.zero
      (hb.1.const_smul _) (MemL2B.zero.const_smul _)
    simpa only [neg_one_smul, sub_neg_eq_add, neg_zero, add_zero, sub_zero] using h
  have hsmul : ∀ (c : ℂ) (a : Form n), IsClosedB ρ a → IsClosedB ρ (c • a) := fun c a ha ↦ by
    refine ⟨ha.1.const_smul c, ?_⟩
    have h := ha.2.smul c
    rwa [smul_zero] at h
  obtain ⟨p, hp, h⟩ := exists_projB hρ (P := IsClosedB ρ) (fun _ h ↦ h.1)
    ⟨MemL2B.zero, isWeakDbarB_zero_zero⟩ hadd hsmul
    (fun _ _ hF hf' ht ↦ hilbert_closed_of_tendsto hρ hF hf' ht) hf
  exact ⟨p, hf, hp, hf.sub hρ hp.1, h⟩

/-- The projection `S_b f` onto `Ker ∂̄*_b` exists for every `f ∈ L²_b` (p. 251). -/
theorem exists_isSzegoB (hρ : IsDefining ρ) (hf : MemL2B ρ f) : ∃ s, IsSzegoB ρ f s := by
  have hP : ∀ s : Form n, IsAdjointDbarB ρ s 0 ↔ MemL2B ρ s ∧ ∀ u v, MemL2B ρ u → MemL2B ρ v →
      IsWeakDbarB ρ u v → ipB ρ v s = 0 := fun s ↦ isAdjointDbarB_zero_iff hρ
  have h0 : IsAdjointDbarB ρ (0 : Form n) 0 := (hP _).2 ⟨MemL2B.zero, fun u v _ _ _ ↦ by
    have h := ipB_smul_right hρ 0 v (0 : Form n)
    rwa [zero_smul, map_zero, zero_mul] at h⟩
  have hadd : ∀ a b : Form n, IsAdjointDbarB ρ a 0 → IsAdjointDbarB ρ b 0 →
      IsAdjointDbarB ρ (a + b) 0 := fun a b ha hb ↦ by
    rw [hP] at ha hb ⊢
    refine ⟨ha.1.add hρ hb.1, fun u v hu hv huv ↦ ?_⟩
    rw [ipB_add_right hρ hv ha.1 hb.1, ha.2 u v hu hv huv, hb.2 u v hu hv huv, add_zero]
  have hsmul : ∀ (c : ℂ) (a : Form n), IsAdjointDbarB ρ a 0 → IsAdjointDbarB ρ (c • a) 0 :=
      fun c a ha ↦ by
    rw [hP] at ha ⊢
    refine ⟨ha.1.const_smul c, fun u v hu hv huv ↦ ?_⟩
    rw [ipB_smul_right hρ, ha.2 u v hu hv huv, mul_zero]
  have hcl : ∀ (F : ℕ → Form n) (s : Form n), (∀ k, IsAdjointDbarB ρ (F k) 0) → MemL2B ρ s →
      Tendsto (fun k ↦ (ipB ρ (F k - s) (F k - s)).re) atTop (𝓝 0) →
      IsAdjointDbarB ρ s 0 := fun F s hF hs ht ↦ by
    refine (hP _).2 ⟨hs, fun u v hu hv huv ↦ ?_⟩
    have hle : ∀ k, ‖ipB ρ v s‖ ≤ √(ipB ρ v v).re * √(ipB ρ (F k - s) (F k - s)).re := by
      intro k
      have hFk := (hP _).1 (hF k)
      have h := (hilbert_seminorm hρ hv (hFk.1.sub hρ hs)).1
      rwa [ipB_sub_right hρ hv hFk.1 hs, hFk.2 u v hu hv huv, zero_sub, norm_neg] at h
    have hlim := ht.sqrt.const_mul √(ipB ρ v v).re
    rw [Real.sqrt_zero, mul_zero] at hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hle)
  obtain ⟨s, hs, h⟩ := exists_projB hρ (P := fun s ↦ IsAdjointDbarB ρ s 0) (fun _ h ↦ h.1)
    h0 hadd hsmul hcl hf
  exact ⟨s, hf, hs, h⟩

/-- The operator `K_b` is defined on `L²_b`, if the range of `∂̄_b` is `(Ker ∂̄*_b)^⊥`. -/
theorem exists_isCanonicalB (hρ : IsDefining ρ) (hs : SolvableB ρ) (hf : MemL2B ρ f) :
    ∃ u, IsCanonicalB ρ f u := by
  obtain ⟨s, -, hsa, hso⟩ := exists_isSzegoB hρ hf
  have hfs := hf.sub hρ hsa.1
  obtain ⟨u, hu, huf⟩ := hs.1 (f - s) hfs hso
  obtain ⟨p, -, hp, hup⟩ := exists_isProjB hρ hu
  refine ⟨u - p, hf, hup, s, hsa, ?_⟩
  have h := huf.sub hρ hp.2 hu hfs hp.1 MemL2B.zero
  rwa [sub_zero] at h

end CH
