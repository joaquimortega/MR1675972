/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Remarks.TopDegree
public import CanonicalHomotopy.BoundaryKernel.Tangential
public import CanonicalHomotopy.InteriorKernel.Singularity
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Remark 4: the kernel of `K_α` near the boundary and near the diagonal

* `remark4_jacobi_one`, `remark4_jacobi_neg_one`: the two values of the Jacobi polynomials;
* `remark4_boundary`: the kernels (5.2) and (5.3) agree as complex tangential forms at the
  boundary;
* `remark4_comparable`, `remark4_singularity`: `1 - |a|²` is comparable to `|ζ - z|²` and the
  kernel is `O(|ζ - z|^{1-2n})` on compact subsets of `𝔹 × 𝔹`;
* `remark4_disc`, `remark4_disc_operator`: for `n = 1` the kernel is
  `dζ / (α (1 - ζ̄z)^α (z - ζ))`. The printed formula has the opposite sign and a spurious `z̄`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {α : ℝ}

/-! ### Values of the Jacobi polynomials -/

/-- `P_m^{α,β}(1) = (α+1)_m / m!`. -/
theorem jacobiAt_at_zero (m : ℕ) (α β : ℝ) :
    jacobiAt m α β 0 = (ascPochhammer ℝ m).eval (α + 1) / m.factorial := by
  rw [jacobiAt, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- `P_m^{α,β}(-1) = (-1)^m (β+1)_m / m!`; it does not depend on `α`. -/
theorem jacobiAt_at_one (m : ℕ) (α β : ℝ) :
    jacobiAt m α β 1 = (-1) ^ m * (ascPochhammer ℝ m).eval (β + 1) / m.factorial := by
  have h := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer m (α + β + m + 1) (α + 1)
  rw [show α + 1 - (α + β + m + 1) = -(β + 1) - m + 1 by ring,
    TauCeti.ascPochhammer_eval_neg_sub_add_one] at h
  rw [jacobiAt, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, add_right_comm α k 1]

/-- **Remark 4**: `P^{α-1,-n}_{n-q-1}(1) = Γ(n+α-q-1) / (Γ(α)Γ(n-q))`. -/
theorem remark4_jacobi_one (hα : 0 < α) {q : ℕ} (hq : q < n) :
    jacobiAt (n - q - 1) (α - 1) (-n) 0 =
      Real.Gamma (n + α - q - 1) / (Real.Gamma α * Real.Gamma (n - q)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = q + 1 + m := ⟨n - q - 1, by lia⟩
  have e1 : q + 1 + m - q - 1 = m := by lia
  have e2 : ((q + 1 + m : ℕ) : ℝ) + α - q - 1 = α + m := by push_cast; ring
  have e3 : ((q + 1 + m : ℕ) : ℝ) - q = m + 1 := by push_cast; ring
  have := (Real.Gamma_pos_of_pos hα).ne'
  rw [jacobiAt_at_zero, e1, e2, e3, Kernel.Gamma_add_nat hα, Real.Gamma_nat_eq_factorial,
    sub_add_cancel]
  field_simp

/-- **Remark 4**: `P^{α-1,-n}_{n-q-1}(-1) = P^{α,-n}_{n-q-1}(-1)`. -/
theorem remark4_jacobi_neg_one (n q : ℕ) (α : ℝ) :
    jacobiAt (n - q - 1) (α - 1) (-n) 1 = jacobiAt (n - q - 1) α (-n) 1 := by
  rw [jacobiAt_at_one, jacobiAt_at_one]

/-! ### Elementary estimates in the ball -/

theorem rhoBall_eq_bdot (z : Fin n → ℂ) : (rhoBall n z : ℂ) = bdot z z - 1 := by
  simp only [rhoBall, bdot, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_one, ← Complex.conj_mul']

theorem norm_bdot_le (ζ z : Fin n → ℂ) :
    ‖bdot ζ z‖ ≤ 1 + (rhoBall n ζ + rhoBall n z) / 2 := by
  calc ‖bdot ζ z‖ ≤ ∑ j, ‖conj (ζ j) * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, (‖ζ j‖ ^ 2 + ‖z j‖ ^ 2) / 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_conj]; nlinarith [sq_nonneg (‖ζ j‖ - ‖z j‖)]
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; simp only [rhoBall]; ring

theorem re_one_sub_bdot_ge (ζ z : Fin n → ℂ) :
    -(rhoBall n ζ + rhoBall n z) / 2 ≤ (1 - bdot ζ z).re := by
  have h1 := norm_bdot_le ζ z
  have h2 := Complex.re_le_norm (bdot ζ z)
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem norm_apply_le_one {z : Fin n → ℂ} (hz : rhoBall n z ≤ 0) (j : Fin n) : ‖z j‖ ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)
  have h2 : ‖z j‖ ^ 2 ≤ 1 := by simp only [rhoBall] at hz h1; linarith
  nlinarith [norm_nonneg (z j)]

theorem norm_basisForm_le (J K : Finset (Fin n)) : ‖basisForm J K‖ ≤ 1 := by
  rw [basisForm, Pi.single_apply]; split_ifs <;> simp

/-! ### The boundary values -/

/-- The coefficients of `z ⌟ (z ⌟ dζ_K) = 0`. -/
theorem sum_contract_basisForm_erase (z : Fin n → ℂ) (K : Finset (Fin n)) :
    ∑ j ∈ K, (sgn j K * z j) • contract z (basisForm (K.erase j)) = 0 := by
  have h := contract_self z (basisForm K)
  rw [Kernel.contract_basisForm] at h
  rw [← h]
  ext L
  simp only [contract, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem wedge_sum_right {ι : Type*} (s : Finset ι) (a : Fin n → ℂ)
    (V : ι → Finset (Fin n) → ℂ) : wedge a (∑ i ∈ s, V i) = ∑ i ∈ s, wedge a (V i) := by
  ext J
  simp only [wedge, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The difference of the kernels (5.3) and (5.2) for `|z| = 1`. -/
theorem kernelInt_sub_kernelBdry (hα : 0 < α) {ζ z : Fin n → ℂ} (hA : 1 - bdot ζ z ≠ 0)
    (hz : rhoBall n z = 0) {q : ℕ} (hq : q < n) : ∃ c : ℂ, ∀ J, #J = q → ∀ I,
      kernelInt α J ζ z I = kernelBdry α J ζ z I + c * wedge (fun j ↦ conj (z j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) I := by
  have ha : absASq ζ z = 0 := by simp [absASq, hz]
  refine ⟨((q.factorial * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ ((n + α - q : ℝ) : ℂ) * (1 - bdot z ζ) ^ (q + 1))) *
      jacobiAt (n - q - 1) α (-n) 0, fun J hJ I ↦ ?_⟩
  subst hJ
  have h1 : (n + α - #J : ℝ) = (α + n - #J - 1) + 1 := by ring
  have h2 : (n + α - #J - 1 : ℝ) = α + n - #J - 1 := by ring
  have g1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have g2 : Real.Gamma (n - #J) ≠ 0 := by
    have : (#J : ℝ) < n := by exact_mod_cast hq
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp : (1 - bdot ζ z) ^ ((n + α - #J : ℝ) : ℂ) =
      (1 - bdot ζ z) ^ ((α + n - #J - 1 : ℝ) : ℂ) * (1 - bdot ζ z) := by
    rw [h1, Complex.ofReal_add, Complex.cpow_add _ _ hA, Complex.ofReal_one, Complex.cpow_one]
  have hc : (1 - bdot ζ z) ^ ((α + n - #J - 1 : ℝ) : ℂ) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hA]
  have hj := remark4_jacobi_one hα hq
  rw [h2] at hj
  simp only [kernelInt, kernelBdry, ha, hz, hj, hp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  generalize (1 - bdot ζ z) ^ ((α + n - #J - 1 : ℝ) : ℂ) = X at hc
  generalize 1 - bdot ζ z = A at hA
  generalize wedge _ (basisForm J) I = w1
  generalize wedge _ (basisForm J) I = w2
  generalize wedge _ (wedge _ (contract z (basisForm J))) I = w3
  have g1' : ((Real.Gamma α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast g1
  have g2' : ((Real.Gamma (n - #J) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast g2
  push_cast
  simp only [sub_zero, one_pow, mul_one, zero_mul, add_zero]
  field_simp

/-- **Remark 4**: the kernels (5.3) and (5.2) coincide as complex tangential forms when `z` is on
the boundary. Here `I` is the component in `dζ` and `∂̄|z|² ∧` acts on the forms in `dz̄`. -/
theorem remark4_boundary (hα : 0 < α) {ζ z : Fin n → ℂ} (hζ : rhoBall n ζ < 0)
    (hz : rhoBall n z = 0) (I : Finset (Fin n)) :
    wedge z (fun J ↦ kernelInt α J ζ z I) = wedge z (fun J ↦ kernelBdry α J ζ z I) := by
  have hA : 1 - bdot ζ z ≠ 0 := fun h ↦ by
    have := re_one_sub_bdot_ge ζ z
    rw [h, hz] at this
    simp only [Complex.zero_re] at this
    linarith
  ext K
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp [wedge]
  have hq : #K - 1 < n := by
    have h1 := Finset.card_le_univ K
    have h2 := hK.card_pos
    simp at h1; lia
  obtain ⟨c, hc⟩ := kernelInt_sub_kernelBdry hα hA hz hq
  have h0 := congrFun (congrArg (fun v ↦ wedge (fun j ↦ conj (z j))
    (wedge (fun j ↦ conj (ζ j)) v)) (sum_contract_basisForm_erase z K)) I
  simp only [wedge_sum_right, wedge_smul, wedge_zero, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at h0
  rw [wedge, wedge, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero c, ← h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hc _ (Finset.card_erase_of_mem hj)]
  ring

/-! ### The singularity on the diagonal -/

/-- `P(1 - 2t)` is Lipschitz at `t = 1`. -/
theorem exists_jacobiAt_sub_le (m : ℕ) (α β : ℝ) : ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    |jacobiAt m α β t - jacobiAt m α β 1| ≤ L * (1 - t) := by
  refine ⟨∑ k ∈ range (m + 1), |(-1) ^ k * (m.choose k : ℝ) *
    (ascPochhammer ℝ k).eval (α + β + m + 1) * (ascPochhammer ℝ (m - k)).eval (α + k + 1) /
      m.factorial| * k, by positivity, fun t ht ↦ ?_⟩
  rw [jacobiAt, jacobiAt, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h2 : 1 + (k : ℝ) * (t - 1) ≤ t ^ k := by
    have := one_add_mul_le_pow (a := t - 1) (by linarith [ht.1]) k
    simpa using this
  have h3 : |t ^ k - 1| ≤ k * (1 - t) := by rw [abs_le]; constructor <;> nlinarith
  calc _ = |(-1) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ k).eval (α + β + m + 1) *
      (ascPochhammer ℝ (m - k)).eval (α + k + 1) / m.factorial| * |t ^ k - 1| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans_eq (by ring)

/-- **Remark 4**: `1 - |a|²` is comparable to `|ζ - z|²` on the compact subsets of `𝔹 × 𝔹`. The
paper only states the upper bound, but it is the lower bound that the next theorem needs. -/
theorem remark4_comparable {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ p ∈ S,
      c * ‖p.1 - p.2‖ ^ 2 ≤ 1 - absASq p.1 p.2 ∧
        1 - absASq p.1 p.2 ≤ C * ‖p.1 - p.2‖ ^ 2 := by
  have hc : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ -rhoBall n p.2 := by
    unfold rhoBall; fun_prop
  obtain ⟨δ, hδ, h⟩ := hS.exists_forall_le' hc.continuousOn (a := 0) fun p hp ↦ by
    have := (hS' hp).2; simp only [dom, Set.mem_ofPred_eq] at this; linarith
  refine ⟨δ / 4, (2 * n + 1) / (δ / 2) ^ 2, by positivity, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨ζ, z⟩ := p
  have hζ : Kernel.nsq ζ < 1 := Kernel.mem_dom_iff.1 (hS' hp).1
  have hz : Kernel.nsq z < 1 := Kernel.mem_dom_iff.1 (hS' hp).2
  have hδz : δ ≤ 1 - Kernel.nsq z := by
    have h' : δ ≤ -rhoBall n z := h _ hp
    linarith [Kernel.rhoBall_eq z]
  have hA1 : δ / 2 ≤ ‖1 - bdot ζ z‖ :=
    (by linarith [re_one_sub_bdot_ge ζ z, Kernel.rhoBall_eq z, Kernel.rhoBall_eq ζ] :
      δ / 2 ≤ (1 - bdot ζ z).re).trans (Complex.re_le_norm _)
  have hA0 : 1 - bdot ζ z ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨le_trans (by gcongr) (Kernel.one_sub_absASq_ge hz hζ.le), ?_⟩
  have h1 : Kernel.nsq (ζ - z) ≤ n * ‖ζ - z‖ ^ 2 := Kernel.nsq_le_norm_sq _
  have h2 : ‖bdot (ζ - z) z‖ ^ 2 ≤ Kernel.nsq (ζ - z) :=
    (Kernel.norm_bdot_sq_le _ _).trans (mul_le_of_le_one_right (Kernel.nsq_nonneg _) hz.le)
  have h3 : (1 - Kernel.nsq z) * Kernel.nsq (ζ - z) ≤ Kernel.nsq (ζ - z) :=
    mul_le_of_le_one_left (Kernel.nsq_nonneg _) (by linarith [Kernel.nsq_nonneg z])
  simp only [Kernel.one_sub_absASq hA0]
  rw [div_mul_eq_mul_div]
  gcongr
  linarith [sq_nonneg ‖ζ - z‖]

/-- The bracket of (5.3) vanishes to first order on the diagonal. -/
theorem kernelInt_bracket_eq (P₁ P₂ p : ℂ) (ζ z : Fin n → ℂ) (J : Finset (Fin n)) :
    ((1 - bdot ζ z) * P₁) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (rhoBall n z * P₂) • wedge (fun j ↦ conj (ζ j)) (basisForm J) +
      P₂ • wedge (fun j ↦ conj (z j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) =
    ((1 - bdot ζ z) * (P₁ - p)) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (rhoBall n z * (P₂ - p)) • wedge (fun j ↦ conj (ζ j)) (basisForm J) +
      (p * ∑ j, conj (z j - ζ j) * z j) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (-(p * rhoBall n z)) • wedge (fun j ↦ conj (z j - ζ j)) (basisForm J) +
      P₂ • wedge (fun j ↦ conj (z j - ζ j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) := by
  have e : (fun j ↦ conj (z j)) =
      (fun j ↦ conj (z j - ζ j)) + fun j ↦ conj (ζ j) := by ext j; simp
  have e1 : ∑ j, conj (z j - ζ j) * z j = 1 - bdot ζ z + rhoBall n z := by
    rw [rhoBall_eq_bdot]; simp [bdot, sub_mul]
  have e2 : wedge (fun j ↦ conj (z j)) (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) =
      wedge (fun j ↦ conj (z j - ζ j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) := by
    rw [e, add_wedge, wedge_self, add_zero]
  have e3 : wedge (fun j ↦ conj (ζ j)) (basisForm J) =
      wedge (fun j ↦ conj (z j)) (basisForm J) -
        wedge (fun j ↦ conj (z j - ζ j)) (basisForm J) := by
    rw [e, add_wedge]; simp
  rw [e2, e3, e1]
  module

/-- The bracket of (5.3). -/
def kernelBracket (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  ((1 - bdot ζ z) * (jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ)) •
      wedge (fun j ↦ conj (z j)) (basisForm J) +
    ((rhoBall n z : ℂ) * (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ)) •
      wedge (fun j ↦ conj (ζ j)) (basisForm J) +
    ((jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) : ℂ) • wedge (fun j ↦ conj (z j))
      (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)))

/-- The bracket of (5.3) is small when the two values `P₁`, `P₂` of the Jacobi polynomials are
close to a common value `p`. -/
private theorem norm_bracket_le {ζ z : Fin n → ℂ} (hζ : rhoBall n ζ < 0) (hz : rhoBall n z < 0)
    (J I : Finset (Fin n)) {P₁ P₂ p B₁ B₂ B₃ : ℝ} (h1 : |P₁ - p| ≤ B₁ * ‖ζ - z‖)
    (h2 : |P₂ - p| ≤ B₂ * ‖ζ - z‖) (h3 : |P₂| ≤ B₃) :
    ‖(((1 - bdot ζ z) * P₁) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      ((rhoBall n z : ℂ) * P₂) • wedge (fun j ↦ conj (ζ j)) (basisForm J) +
      (P₂ : ℂ) • wedge (fun j ↦ conj (z j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)))) I‖ ≤
      (2 * B₁ * (n * (1 * 1)) + 1 * B₂ * (n * (1 * 1)) + |p| * n * (n * (1 * 1)) +
        |p| * 1 * (n * (1 * 1)) + B₃ * (n * (1 * (n * (1 * (n * (1 * 1))))))) * ‖ζ - z‖ := by
  set d := ‖ζ - z‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hz1 := norm_apply_le_one hz.le
  have hζ1 := norm_apply_le_one hζ.le
  have hA2 : ‖1 - bdot ζ z‖ ≤ 2 := by
    have h1 := norm_sub_le 1 (bdot ζ z)
    have h2 := Kernel.norm_bdot_le_one (Kernel.mem_dom_iff.1 hζ).le (Kernel.mem_dom_iff.1 hz).le
    rw [norm_one] at h1
    linarith
  have hr1 : ‖(rhoBall n z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz]
    linarith [Kernel.nsq_nonneg z, Kernel.rhoBall_eq z]
  have hzc : ∀ j, ‖conj (z j)‖ ≤ 1 := fun j ↦ by rw [Complex.norm_conj]; exact hz1 j
  have hζc : ∀ j, ‖conj (ζ j)‖ ≤ 1 := fun j ↦ by rw [Complex.norm_conj]; exact hζ1 j
  have hdc : ∀ j, ‖conj (z j - ζ j)‖ ≤ d := fun j ↦ by
    rw [Complex.norm_conj, norm_sub_rev]; exact norm_le_pi_norm (ζ - z) j
  have he := norm_basisForm_le J
  have hsum : ‖∑ j, conj (z j - ζ j) * z j‖ ≤ n * d := by
    calc _ ≤ ∑ j, ‖conj (z j - ζ j) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, d := by
          gcongr with j
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hz1 j)).trans (hdc j)
      _ = _ := by simp
  have w1 := Kernel.norm_wedge_le zero_le_one hzc he I
  have w2 := Kernel.norm_wedge_le zero_le_one hζc he I
  have w3 := Kernel.norm_wedge_le hd0 hdc he I
  have w4 := Kernel.norm_wedge_le hd0 hdc
    (Kernel.norm_wedge_le zero_le_one hζc (Kernel.norm_contract_le zero_le_one hz1 he)) I
  have n1 : ‖(P₁ : ℂ) - p‖ ≤ B₁ * d := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact h1
  have n2 : ‖(P₂ : ℂ) - p‖ ≤ B₂ * d := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact h2
  have n3 : ‖(P₂ : ℂ)‖ ≤ B₃ := by rw [Complex.norm_real]; exact h3
  have n4 : ‖(p : ℂ)‖ = |p| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have b1 : 0 ≤ B₁ * d := (abs_nonneg _).trans h1
  have b2 : 0 ≤ B₂ * d := (abs_nonneg _).trans h2
  have b3 : 0 ≤ B₃ := (abs_nonneg _).trans h3
  rw [kernelInt_bracket_eq _ _ (p : ℂ)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _).trans ?_)
  simp only [norm_mul, norm_neg, n4]
  calc _ ≤ 2 * (B₁ * d) * (n * (1 * 1)) + 1 * (B₂ * d) * (n * (1 * 1)) +
        |p| * (n * d) * (n * (1 * 1)) + |p| * 1 * (n * (d * 1)) +
          B₃ * (n * (d * (n * (1 * (n * (1 * 1)))))) := by
        gcongr
    _ = _ := by ring

/-- The bracket of (5.3) is `O(|ζ - z|)` on the compact subsets of `𝔹 × 𝔹`. -/
theorem exists_kernelBracket_le (α : ℝ) (J : Finset (Fin n))
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) :
    ∃ B, ∀ p ∈ S, ∀ I, ‖kernelBracket α J p.1 p.2 I‖ ≤ B * ‖p.1 - p.2‖ := by
  obtain ⟨c, C, hc, hC, h⟩ := remark4_comparable hS hS'
  obtain ⟨L₁, hL₁, hP₁⟩ := exists_jacobiAt_sub_le (n - #J - 1) (α - 1) (-n)
  obtain ⟨L₂, hL₂, hP₂⟩ := exists_jacobiAt_sub_le (n - #J - 1) α (-n)
  set p₀ := jacobiAt (n - #J - 1) α (-n) 1
  rw [remark4_jacobi_neg_one] at hP₁
  refine ⟨2 * (L₁ * (C * 2)) * (n * (1 * 1)) + 1 * (L₂ * (C * 2)) * (n * (1 * 1)) +
    |p₀| * n * (n * (1 * 1)) + |p₀| * 1 * (n * (1 * 1)) +
      (|p₀| + L₂) * (n * (1 * (n * (1 * (n * (1 * 1)))))), ?_⟩
  rintro ⟨ζ, z⟩ hp I
  have hζ : rhoBall n ζ < 0 := (hS' hp).1
  have hz : rhoBall n z < 0 := (hS' hp).2
  obtain ⟨hx1, hx2⟩ := h _ hp
  simp only [kernelBracket] at hx1 hx2 ⊢
  have hd2 : ‖ζ - z‖ ≤ 2 := by
    calc _ ≤ ‖ζ‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 (norm_apply_le_one hζ.le))
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 (norm_apply_le_one hz.le))
      _ = 2 := by norm_num
  have ht : absASq ζ z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hζ.le hz.le) (by positivity)
    · have : 0 ≤ c * ‖ζ - z‖ ^ 2 := by positivity
      linarith
  have hx3 : 1 - absASq ζ z ≤ C * 2 * ‖ζ - z‖ := by
    calc _ ≤ C * ‖ζ - z‖ ^ 2 := hx2
      _ = C * (‖ζ - z‖ * ‖ζ - z‖) := by ring
      _ ≤ C * (2 * ‖ζ - z‖) := by gcongr
      _ = _ := by ring
  refine norm_bracket_le hζ hz J I (p := p₀)
    (((hP₁ _ ht).trans (mul_le_mul_of_nonneg_left hx3 hL₁)).trans_eq (by ring))
    (((hP₂ _ ht).trans (mul_le_mul_of_nonneg_left hx3 hL₂)).trans_eq (by ring)) ?_
  have h1 := hP₂ _ ht
  have h2 : L₂ * (1 - absASq ζ z) ≤ L₂ * 1 := by gcongr; linarith [ht.1]
  have h3 := abs_sub_abs_le_abs_sub (jacobiAt (n - #J - 1) α (-n) (absASq ζ z)) p₀
  linarith

/-- The factor of (5.3) that is regular on the diagonal is bounded on the compact subsets of
`𝔹 × 𝔹`. -/
theorem exists_kernelInt_prefactor_le (α : ℝ) (J : Finset (Fin n))
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) : ∃ M, ∀ p ∈ S,
    ‖(((#J).factorial * Real.Gamma α * Real.Gamma (n - #J) / Real.Gamma (n + α) : ℝ) : ℂ) /
      ((1 - bdot p.1 p.2) ^ ((n + α - #J : ℝ) : ℂ) * (1 - bdot p.2 p.1) ^ (#J + 1))‖ ≤ M := by
  let G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ := fun p ↦
    ((#J).factorial * Real.Gamma α * Real.Gamma (n - #J) / Real.Gamma (n + α) : ℝ) /
      ((1 - bdot p.1 p.2) ^ ((n + α - #J : ℝ) : ℂ) * (1 - bdot p.2 p.1) ^ (#J + 1))
  have hre : ∀ p ∈ S, 0 < (1 - bdot p.1 p.2).re := fun p hp ↦ by
    have h1 : rhoBall n p.1 < 0 := (hS' hp).1
    have h2 : rhoBall n p.2 < 0 := (hS' hp).2
    linarith [re_one_sub_bdot_ge p.1 p.2]
  have hG : ContinuousOn G S := by
    have c1 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ 1 - bdot p.1 p.2 := by
      unfold bdot; fun_prop
    have c2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ 1 - bdot p.2 p.1 := by
      unfold bdot; fun_prop
    refine continuousOn_const.div ((c1.continuousOn.cpow_const fun p hp ↦ .inl (hre p hp)).mul
      (c2.pow _).continuousOn) fun p hp ↦ ?_
    have hA : 1 - bdot p.1 p.2 ≠ 0 := fun h0 ↦ by have := hre p hp; simp [h0] at this
    have hB : 1 - bdot p.2 p.1 ≠ 0 := by
      rw [← norm_ne_zero_iff, Kernel.norm_one_sub_comm]
      exact norm_ne_zero_iff.2 hA
    exact mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, hA]) (pow_ne_zero _ hB)
  exact hS.exists_bound_of_continuousOn hG

/-- **Remark 4**: the kernel is `O(|ζ - z|^{1-2n})` on the compact subsets of `𝔹 × 𝔹`. -/
theorem remark4_singularity (α : ℝ) {J : Finset (Fin n)} (hJ : J ≠ Finset.univ)
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) :
    ∃ C, ∀ p ∈ S, ∀ I, ‖kernelInt α J p.1 p.2 I‖ ≤ C / ‖p.1 - p.2‖ ^ (2 * n - 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    subst h; exact hJ (Subsingleton.elim _ _)
  obtain ⟨c, _, hc, -, h⟩ := remark4_comparable hS hS'
  obtain ⟨M, hM⟩ := exists_kernelInt_prefactor_le α J hS hS'
  obtain ⟨B, hB⟩ := exists_kernelBracket_le α J hS hS'
  refine ⟨M * B / c ^ n, fun p hp I ↦ ?_⟩
  obtain ⟨hx1, -⟩ := h p hp
  have hk : kernelInt α J p.1 p.2 I =
      ((#J).factorial * Real.Gamma α * Real.Gamma (n - #J) / Real.Gamma (n + α) : ℝ) /
        ((1 - bdot p.1 p.2) ^ ((n + α - #J : ℝ) : ℂ) * (1 - bdot p.2 p.1) ^ (#J + 1)) /
          ((1 - absASq p.1 p.2) ^ n : ℝ) * kernelBracket α J p.1 p.2 I := by
    simp only [kernelInt, kernelBracket, Pi.smul_apply, smul_eq_mul, div_div]
  have hd : 0 ≤ ‖p.1 - p.2‖ := norm_nonneg _
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
  rcases hd.eq_or_lt with hd | hd
  · have h0 := hB p hp I
    rw [← hd, mul_zero] at h0
    rw [hk, norm_mul, le_antisymm h0 (norm_nonneg _), mul_zero, ← hd,
      zero_pow (by lia), div_zero]
  have hx : 0 < 1 - absASq p.1 p.2 := lt_of_lt_of_le (by positivity) hx1
  rw [hk, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ M / (c * ‖p.1 - p.2‖ ^ 2) ^ n * (B * ‖p.1 - p.2‖) := by
        gcongr
        · exact hM p hp
        · exact hB p hp I
    _ = _ := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by lia
        rw [this, mul_pow, ← pow_mul]
        field_simp
        ring

/-! ### Dimension one -/

private theorem one_sub_absASq_disc {ζ z : Fin 1 → ℂ} (hA : 1 - bdot ζ z ≠ 0) :
    ((1 - absASq ζ z : ℝ) : ℂ) * ((1 - bdot ζ z) * (1 - bdot z ζ)) =
      conj (z 0 - ζ 0) * (z 0 - ζ 0) := by
  have hn : (1 - bdot ζ z) * (1 - bdot z ζ) = ((‖1 - bdot ζ z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', map_sub, map_one, Kernel.conj_bdot]
  have h : (1 - Kernel.nsq z) * Kernel.nsq (ζ - z) + ‖bdot (ζ - z) z‖ ^ 2 = ‖z 0 - ζ 0‖ ^ 2 := by
    simp only [Kernel.nsq, bdot, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply, norm_mul, Complex.norm_conj, norm_sub_rev (ζ 0)]
    ring
  have hn0 : ‖1 - bdot ζ z‖ ^ 2 ≠ 0 := by simpa using hA
  rw [hn, ← Complex.ofReal_mul, Kernel.one_sub_absASq hA, div_mul_cancel₀ _ hn0, h,
    Complex.conj_mul', Complex.ofReal_pow]

private theorem wedge_basisForm_empty_disc (a : Fin 1 → ℂ) :
    wedge a (basisForm ∅) = Pi.single {0} (a 0) := by
  ext J
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [wedge]
  · obtain rfl : J = {0} := by
      ext j; fin_cases j
      obtain ⟨k, hk⟩ := hJ
      fin_cases k
      simpa using hk
    simp [wedge, sgn, basisForm]

/-- **Remark 4** for `n = 1`, corrected: the kernel is `dζ / (α (1 - ζ̄z)^α (z - ζ))`. -/
theorem remark4_disc (hα : 0 < α) {ζ z : Fin 1 → ℂ} (hζ : rhoBall 1 ζ < 0)
    (hz : rhoBall 1 z < 0) : kernelInt α ∅ ζ z =
      Pi.single {0} (1 / (α * (1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0))) := by
  have hr : 0 < (1 - bdot ζ z).re := lt_of_lt_of_le (by linarith) (re_one_sub_bdot_ge ζ z)
  have hA : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hr
  have hB : 1 - bdot z ζ ≠ 0 := by
    rw [← norm_ne_zero_iff, Kernel.norm_one_sub_comm]
    exact norm_ne_zero_iff.2 hA
  have hb : bdot ζ z = conj (ζ 0) * z 0 := by simp [bdot]
  have hG : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα.ne']
  have g1 : ((Real.Gamma α : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos hα).ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hx := one_sub_absASq_disc hA
  have hc : contract z (basisForm (∅ : Finset (Fin 1))) = 0 := by
    rw [Kernel.contract_basisForm, Finset.sum_empty]
  have hj : ∀ a : ℝ, jacobiAt 0 a (-1) (absASq ζ z) = 1 := fun a ↦ by simp [jacobiAt]
  have hj' : ∀ a : ℝ, jacobiAt (1 - 0 - 1) a (-(1 : ℕ)) (absASq ζ z) = 1 := fun a ↦ by
    simpa using hj a
  have hp : (1 - bdot ζ z) ^ ((((1 : ℕ) : ℝ) + α - ((0 : ℕ) : ℝ) : ℝ) : ℂ) =
      (1 - bdot ζ z) ^ (α : ℂ) * (1 - bdot ζ z) := by
    rw [show (((1 : ℕ) : ℝ) + α - ((0 : ℕ) : ℝ) : ℝ) = α + 1 by push_cast; ring,
      Complex.ofReal_add, Complex.cpow_add _ _ hA, Complex.ofReal_one, Complex.cpow_one]
  have hcp : (1 - bdot ζ z) ^ (α : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hA]
  have hv : (1 - bdot ζ z) * conj (z 0) + (rhoBall 1 z : ℂ) * conj (ζ 0) = conj (z 0 - ζ 0) := by
    rw [rhoBall_eq_bdot]
    simp only [bdot, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      map_sub]
    ring
  ext I
  simp only [kernelInt, Finset.card_empty, hj', hp, wedge_basisForm_empty_disc, hc,
    wedge_zero, smul_zero, add_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hb]
  by_cases hI : I = {0}
  · subst hI
    simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one, zero_add, pow_one, hv]
    rcases eq_or_ne (z 0) (ζ 0) with h | h
    · simp [h]
    have h' : z 0 - ζ 0 ≠ 0 := sub_ne_zero.2 h
    have h'' : conj (z 0 - ζ 0) ≠ 0 := (map_ne_zero _).2 h'
    have hx0 : ((1 - absASq ζ z : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hx
      exact mul_ne_zero h'' h' hx.symm
    have hG' : ((Real.Gamma (((1 : ℕ) : ℝ) + α) : ℝ) : ℂ) = α * Real.Gamma α := by
      rw [Nat.cast_one, hG, Complex.ofReal_mul]
    have hG1 : Real.Gamma (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = 1 := by simp
    rw [Complex.ofReal_div, hG', hG1]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
    generalize (1 - bdot ζ z) ^ (α : ℂ) = X at *
    generalize conj (z 0 - ζ 0) = D' at *
    field_simp
    linear_combination -hx
  · simp [hI]

/-- **Remark 4** for `n = 1`: `K_α` is a weighted Cauchy integral,
`K_α(f dζ̄)(z) = (1/π) ∫ ((1 - |ζ|²)/(1 - ζ̄z))^α f(ζ) / (z - ζ) dλ(ζ)`. -/
theorem remark4_disc_operator (hα : 0 < α) (f : Form 1) {z : Fin 1 → ℂ} (hz : rhoBall 1 z < 0) :
    opKInt α f ∅ z = 1 / Real.pi * ∫ ζ in dom (rhoBall 1), ((-rhoBall 1 ζ) ^ α : ℝ) *
      f {0} ζ / ((1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0)) := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by simp
  have g1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Real.Gamma ((1 : ℕ) + α) = α * Real.Gamma α := by
    rw [Nat.cast_one, add_comm, Real.Gamma_add_one hα.ne']
  have hd : ∀ ζ ∈ dom (rhoBall 1), density (rhoBall 1) α f
      (fun J ζ ↦ conj (kernelInt α ∅ ζ z J)) ζ = 2 / α * (((-rhoBall 1 ζ) ^ α : ℝ) *
        f {0} ζ / ((1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0))) := fun ζ hζ ↦ by
    rw [density_top (isDefining_rhoBall 1) α hζ (.inr fun J hJ ↦ by
      rw [remark4_disc hα hζ hz, Pi.single_eq_of_ne (by simpa [hu] using hJ), map_zero]),
      Complex.conj_conj, remark4_disc hα hζ hz, hu, Pi.single_eq_same]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [opKInt, ite_eq_right hne, pairing, ip, setIntegral_congr_fun
    (isOpen_dom (isDefining_rhoBall 1)).measurableSet hd, integral_const_mul, hG]
  have hG' : (Real.Gamma α : ℂ) ≠ 0 := by exact_mod_cast g1
  generalize (∫ ζ in dom (rhoBall 1), _ : ℂ) = X
  push_cast
  field_simp

end CH
