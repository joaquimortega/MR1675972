/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Remarks.TopDegree

/-!
# Remark 4: the kernel of `K_α` near the boundary and near the diagonal

* `remark4_jacobi_one`, `remark4_jacobi_neg_one`: the two values of the Jacobi polynomials;
* `remark4_boundary`: the kernels (5.2) and (5.3) agree as complex tangential forms at the
  boundary;
* `remark4_absASq`, `remark4_singularity`: `1 - |a|²` is comparable to `|ζ - z|²` and the kernel is
  `O(|ζ - z|^{1-2n})` on compact subsets of `𝔹 × 𝔹`;
* `remark4_disc`, `remark4_disc_operator`: for `n = 1` the kernel is
  `dζ / (α (1 - ζ̄z)^α (z - ζ))`. The printed formula has the opposite sign and a spurious `z̄`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {α : ℝ}

/-! ### Values of the Jacobi polynomials -/

/-- The Chu–Vandermonde identity for rising factorials. -/
theorem sum_choose_mul_ascPochhammer (a b : ℝ) (m : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose ij.1 : ℝ) *
      ((ascPochhammer ℝ ij.1).eval a * (ascPochhammer ℝ ij.2).eval b) =
        (ascPochhammer ℝ m).eval (a + b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun i j ↦ (ascPochhammer ℝ i).eval a * (ascPochhammer ℝ j).eval b),
      ← Finset.sum_add_distrib, ascPochhammer_succ_eval, ← ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij h ↦ ?_
    have h' := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← Nat.choose_symm_of_eq_add h'.symm]
    have : (m : ℝ) = ij.1 + ij.2 := by rw [← h']; push_cast; rfl
    rw [this]
    ring

/-- Reversal of a rising factorial. -/
theorem ascPochhammer_eval_reflect (j : ℕ) (x : ℝ) :
    (ascPochhammer ℝ j).eval x = (-1) ^ j * (ascPochhammer ℝ j).eval (1 - x - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one]
    have e : 1 - x - ((j + 1 : ℕ) : ℝ) + 1 = 1 - x - j := by push_cast; ring
    rw [e]
    push_cast
    ring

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
  have h := sum_choose_mul_ascPochhammer (α + β + m + 1) (-α - m) m
  rw [show α + β + m + 1 + (-α - m) = β + 1 by ring,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [jacobiAt, ← h, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
  rw [ascPochhammer_eval_reflect (m - k) (α + k + 1)]
  have e1 : 1 - (α + k + 1) - ((m - k : ℕ) : ℝ) = -α - m := by
    rw [Nat.cast_sub hk']; ring
  have e2 : (-1 : ℝ) ^ m = (-1) ^ k * (-1) ^ (m - k) := by rw [← pow_add]; congr 1; lia
  rw [e1, e2]
  ring

/-- **Remark 4**: `P^{α-1,-n}_{n-q-1}(1) = Γ(n+α-q-1) / (Γ(α)Γ(n-q))`. -/
theorem remark4_jacobi_one (hα : 0 < α) {q : ℕ} (hq : q < n) :
    jacobiAt (n - q - 1) (α - 1) (-n) 0 =
      Real.Gamma (n + α - q - 1) / (Real.Gamma α * Real.Gamma (n - q)) := by
  have hG : ∀ k : ℕ, Real.Gamma (α + k) = (ascPochhammer ℝ k).eval α * Real.Gamma α := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
        ascPochhammer_succ_eval]
      ring
  obtain ⟨m, rfl⟩ : ∃ m, n = q + 1 + m := ⟨n - q - 1, by lia⟩
  have e1 : q + 1 + m - q - 1 = m := by lia
  have e2 : ((q + 1 + m : ℕ) : ℝ) + α - q - 1 = α + m := by push_cast; ring
  have e3 : ((q + 1 + m : ℕ) : ℝ) - q = m + 1 := by push_cast; ring
  have := (Real.Gamma_pos_of_pos hα).ne'
  rw [jacobiAt_at_zero, e1, e2, e3, hG, Real.Gamma_nat_eq_factorial, sub_add_cancel]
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

theorem conj_bdot' (ζ z : Fin n → ℂ) : conj (bdot ζ z) = bdot z ζ := by
  simp [bdot, mul_comm]

/-- The identity behind `1 - |a|² ≈ |ζ - z|²`. -/
theorem remark4_absASq {ζ z : Fin n → ℂ} (h : 1 - bdot ζ z ≠ 0) :
    1 - absASq ζ z = (-rhoBall n z * ∑ j, ‖ζ j - z j‖ ^ 2 +
      ‖∑ j, conj (z j - ζ j) * z j‖ ^ 2) / ‖1 - bdot ζ z‖ ^ 2 := by
  have h0 : (‖1 - bdot ζ z‖ : ℂ) ^ 2 ≠ 0 := by simpa using h
  have e1 : ∑ j, conj (z j - ζ j) * z j = bdot z z - bdot ζ z := by
    simp [bdot, sub_mul]
  have e2 : ((∑ j, ‖ζ j - z j‖ ^ 2 : ℝ) : ℂ) =
      bdot ζ ζ + bdot z z - bdot ζ z - bdot z ζ := by
    simp only [bdot, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul',
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, map_sub]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  apply Complex.ofReal_injective
  rw [absASq]
  push_cast at e2 ⊢
  rw [e2, e1, eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0, rhoBall_eq_bdot, rhoBall_eq_bdot,
    ← Complex.conj_mul', ← Complex.conj_mul']
  simp only [map_sub, map_one, conj_bdot']
  ring

theorem sq_norm_le_sum (w : Fin n → ℂ) : ‖w‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 := by
  have h : ‖w‖ ≤ √(∑ j, ‖w j‖ ^ 2) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j ↦ ‖w j‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  calc ‖w‖ ^ 2 ≤ √(∑ j, ‖w j‖ ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

theorem norm_apply_le_one {z : Fin n → ℂ} (hz : rhoBall n z ≤ 0) (j : Fin n) : ‖z j‖ ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ j)
  have h2 : ‖z j‖ ^ 2 ≤ 1 := by simp only [rhoBall] at hz h1; linarith
  nlinarith [norm_nonneg (z j)]

theorem norm_wedge_le_mul {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {R T : ℝ} (ha : ∀ j, ‖a j‖ ≤ R)
    (hv : ∀ J, ‖v J‖ ≤ T) (hR : 0 ≤ R) (J : Finset (Fin n)) : ‖wedge a v J‖ ≤ n * (R * T) := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (hv ∅)
  calc ‖wedge a v J‖ ≤ ∑ j ∈ J, ‖sgn j J * a j * v (J.erase j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, R * T := Finset.sum_le_sum fun j _ ↦ by
        have : ‖sgn j J‖ = 1 := by simp [sgn]
        rw [norm_mul, norm_mul, this, one_mul]
        exact mul_le_mul (ha j) (hv _) (norm_nonneg _) hR
    _ ≤ n * (R * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        simpa using Finset.card_le_univ J

theorem norm_contract_le_mul {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {R T : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ R) (hv : ∀ J, ‖v J‖ ≤ T) (hR : 0 ≤ R) (J : Finset (Fin n)) :
    ‖contract a v J‖ ≤ n * (R * T) := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (hv ∅)
  calc ‖contract a v J‖ ≤ ∑ j ∈ Jᶜ, ‖sgn j J * a j * v (insert j J)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Jᶜ, R * T := Finset.sum_le_sum fun j _ ↦ by
        have : ‖sgn j J‖ = 1 := by simp [sgn]
        rw [norm_mul, norm_mul, this, one_mul]
        exact mul_le_mul (ha j) (hv _) (norm_nonneg _) hR
    _ ≤ n * (R * T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        simpa using Finset.card_le_univ Jᶜ

/-! ### The boundary values -/

/-- Contraction of a basis form. -/
theorem contract_basisForm_sum (a : Fin n → ℂ) (K : Finset (Fin n)) :
    contract a (basisForm K) = ∑ j ∈ K, (sgn j K * a j) • basisForm (K.erase j) := by
  ext L
  simp only [contract, basisForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨by simp, by simp [h1]⟩
    · rintro ⟨h1, rfl⟩; exact ⟨by simp, by simp [h1]⟩
  · obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hj
    rw [sgn, sgn, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

/-- The coefficients of `z ⌟ (z ⌟ dζ_K) = 0`. -/
theorem sum_contract_basisForm_erase (z : Fin n → ℂ) (K : Finset (Fin n)) :
    ∑ j ∈ K, (sgn j K * z j) • contract z (basisForm (K.erase j)) = 0 := by
  have h := contract_self z (basisForm K)
  rw [contract_basisForm_sum] at h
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
  refine ⟨δ / 4, (n + n ^ 2 + 1) / (δ / 2) ^ 2, by positivity, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨ζ, z⟩ := p
  have hζ : rhoBall n ζ < 0 := (hS' hp).1
  have hz : rhoBall n z < 0 := (hS' hp).2
  have hδz : δ ≤ -rhoBall n z := h _ hp
  have hA1 : δ / 2 ≤ ‖1 - bdot ζ z‖ :=
    (by linarith [re_one_sub_bdot_ge ζ z] : δ / 2 ≤ (1 - bdot ζ z).re).trans (Complex.re_le_norm _)
  have hA2 : ‖1 - bdot ζ z‖ ≤ 2 := by
    have h1 := norm_sub_le 1 (bdot ζ z)
    have h2 := norm_bdot_le ζ z
    rw [norm_one] at h1
    linarith
  have hA0 : 1 - bdot ζ z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hlow := sq_norm_le_sum (ζ - z)
  have hcomp : ∀ j, ‖ζ j - z j‖ ≤ ‖ζ - z‖ := fun j ↦ norm_le_pi_norm (ζ - z) j
  have hup : ∑ j, ‖ζ j - z j‖ ^ 2 ≤ n * ‖ζ - z‖ ^ 2 := by
    calc _ ≤ ∑ _j : Fin n, ‖ζ - z‖ ^ 2 := by gcongr with j; exact hcomp j
      _ = _ := by simp
  have hup2 : ‖∑ j, conj (z j - ζ j) * z j‖ ≤ n * ‖ζ - z‖ := by
    calc _ ≤ ∑ j, ‖conj (z j - ζ j) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, ‖ζ - z‖ := by
          gcongr with j
          rw [norm_mul, Complex.norm_conj, norm_sub_rev]
          exact mul_le_of_le_one_right (norm_nonneg _) (norm_apply_le_one hz.le j) |>.trans
            (hcomp j)
      _ = _ := by simp
  have h1z : -rhoBall n z ≤ 1 := by
    have : 0 ≤ ∑ j, ‖z j‖ ^ 2 := by positivity
    simp only [rhoBall]; linarith
  simp only [remark4_absASq hA0]
  set d := ‖ζ - z‖
  have hlow' : d ^ 2 ≤ ∑ j, ‖ζ j - z j‖ ^ 2 := hlow
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc δ / 4 * d ^ 2 * ‖1 - bdot ζ z‖ ^ 2 ≤ δ / 4 * d ^ 2 * 2 ^ 2 := by gcongr
      _ = δ * d ^ 2 := by ring
      _ ≤ -rhoBall n z * ∑ j, ‖ζ j - z j‖ ^ 2 := by gcongr; linarith
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [div_mul_eq_mul_div]
    gcongr
    calc _ ≤ 1 * (n * d ^ 2) + (n * d) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg d]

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
  set d := ‖ζ - z‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hz1 := norm_apply_le_one hz.le
  have hζ1 := norm_apply_le_one hζ.le
  have hd2 : d ≤ 2 := by
    calc d ≤ ‖ζ‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ((pi_norm_le_iff_of_nonneg zero_le_one).2 hζ1)
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 hz1)
      _ = 2 := by norm_num
  have ht : absASq ζ z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hζ.le hz.le) (by positivity)
    · have : 0 ≤ c * d ^ 2 := by positivity
      linarith
  have hx3 : 1 - absASq ζ z ≤ C * 2 * d := by
    calc _ ≤ C * d ^ 2 := hx2
      _ = C * (d * d) := by ring
      _ ≤ C * (2 * d) := by gcongr
      _ = _ := by ring
  have hJ1 := (hP₁ _ ht).trans (mul_le_mul_of_nonneg_left hx3 hL₁)
  have hJ2 := (hP₂ _ ht).trans (mul_le_mul_of_nonneg_left hx3 hL₂)
  have hJ3 : |jacobiAt (n - #J - 1) α (-n) (absASq ζ z)| ≤ |p₀| + L₂ := by
    have h1 := hP₂ _ ht
    have h2 : L₂ * (1 - absASq ζ z) ≤ L₂ * 1 := by gcongr; linarith [ht.1]
    have h3 := abs_sub_abs_le_abs_sub (jacobiAt (n - #J - 1) α (-n) (absASq ζ z)) p₀
    linarith
  generalize jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) = P₁ at *
  generalize jacobiAt (n - #J - 1) α (-n) (absASq ζ z) = P₂ at *
  have hA2 : ‖1 - bdot ζ z‖ ≤ 2 := by
    have h1 := norm_sub_le 1 (bdot ζ z)
    have h2 := norm_bdot_le ζ z
    rw [norm_one] at h1
    linarith
  have hr1 : ‖(rhoBall n z : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz]
    have : 0 ≤ ∑ j, ‖z j‖ ^ 2 := by positivity
    simp only [rhoBall]; linarith
  have hzc : ∀ j, ‖conj (z j)‖ ≤ 1 := fun j ↦ by rw [Complex.norm_conj]; exact hz1 j
  have hζc : ∀ j, ‖conj (ζ j)‖ ≤ 1 := fun j ↦ by rw [Complex.norm_conj]; exact hζ1 j
  have hdc : ∀ j, ‖conj (z j - ζ j)‖ ≤ d := fun j ↦ by
    rw [Complex.norm_conj, norm_sub_rev]; exact norm_le_pi_norm (ζ - z) j
  have he : ∀ K, ‖basisForm J K‖ ≤ 1 := fun K ↦ by
    rw [basisForm, Pi.single_apply]; split_ifs <;> simp
  have hsum : ‖∑ j, conj (z j - ζ j) * z j‖ ≤ n * d := by
    calc _ ≤ ∑ j, ‖conj (z j - ζ j) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, d := by
          gcongr with j
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hz1 j)).trans (hdc j)
      _ = _ := by simp
  have w1 := norm_wedge_le_mul hzc he zero_le_one I
  have w2 := norm_wedge_le_mul hζc he zero_le_one I
  have w3 := norm_wedge_le_mul hdc he hd0 I
  have w4 := norm_wedge_le_mul hdc
    (norm_wedge_le_mul hζc (norm_contract_le_mul hz1 he zero_le_one) zero_le_one) hd0 I
  have n1 : ‖(P₁ : ℂ) - p₀‖ ≤ L₁ * (C * 2 * d) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hJ1
  have n2 : ‖(P₂ : ℂ) - p₀‖ ≤ L₂ * (C * 2 * d) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hJ2
  have n3 : ‖(P₂ : ℂ)‖ ≤ |p₀| + L₂ := by rw [Complex.norm_real]; exact hJ3
  have n4 : ‖(p₀ : ℂ)‖ = |p₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [kernelInt_bracket_eq _ _ (p₀ : ℂ)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _).trans ?_)
  simp only [norm_mul, norm_neg, n4]
  calc _ ≤ 2 * (L₁ * (C * 2 * d)) * (n * (1 * 1)) + 1 * (L₂ * (C * 2 * d)) * (n * (1 * 1)) +
        |p₀| * (n * d) * (n * (1 * 1)) + |p₀| * 1 * (n * (d * 1)) +
          (|p₀| + L₂) * (n * (d * (n * (1 * (n * (1 * 1)))))) := by
        gcongr
    _ = _ := by ring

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
      rw [← conj_bdot', ← map_one (starRingEnd ℂ), ← map_sub]
      exact (map_ne_zero _).2 hA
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

/-- **Remark 4** for `n = 1`, corrected: the kernel is `dζ / (α (1 - ζ̄z)^α (z - ζ))`. -/
theorem remark4_disc (hα : 0 < α) {ζ z : Fin 1 → ℂ} (hζ : rhoBall 1 ζ < 0)
    (hz : rhoBall 1 z < 0) : kernelInt α ∅ ζ z =
      Pi.single {0} (1 / (α * (1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0))) := by
  have hr : 0 < (1 - bdot ζ z).re := lt_of_lt_of_le (by linarith) (re_one_sub_bdot_ge ζ z)
  have hA : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hr
  have hB : 1 - bdot z ζ ≠ 0 := by
    rw [← conj_bdot', ← map_one (starRingEnd ℂ), ← map_sub]
    exact (map_ne_zero _).2 hA
  have hb : bdot ζ z = conj (ζ 0) * z 0 := by simp [bdot]
  have hG : Real.Gamma (1 + α) = α * Real.Gamma α := by
    rw [add_comm, Real.Gamma_add_one hα.ne']
  have g1 : ((Real.Gamma α : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos hα).ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hx : ((1 - absASq ζ z : ℝ) : ℂ) * ((1 - bdot ζ z) * (1 - bdot z ζ)) =
      conj (z 0 - ζ 0) * (z 0 - ζ 0) := by
    have hn : ((‖1 - bdot ζ z‖ ^ 2 : ℝ) : ℂ) = (1 - bdot ζ z) * (1 - bdot z ζ) := by
      push_cast
      rw [← Complex.mul_conj', map_sub, map_one, conj_bdot']
    have hn0 : ‖1 - bdot ζ z‖ ^ 2 ≠ 0 := by simpa using hA
    rw [← hn, ← Complex.ofReal_mul, absASq, sub_mul, div_mul_cancel₀ _ hn0]
    push_cast
    push_cast at hn
    rw [hn, rhoBall_eq_bdot, rhoBall_eq_bdot]
    simp only [bdot, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      map_sub]
    ring
  have hw : ∀ a : Fin 1 → ℂ, wedge a (basisForm ∅) = Pi.single {0} (a 0) := fun a ↦ by
    ext J
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp [wedge]
    · obtain rfl : J = {0} := by
        ext j; fin_cases j
        obtain ⟨k, hk⟩ := hJ
        fin_cases k
        simpa using hk
      simp [wedge, sgn, basisForm]
  have hc : contract z (basisForm (∅ : Finset (Fin 1))) = 0 := by
    rw [contract_basisForm_sum, Finset.sum_empty]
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
  simp only [kernelInt, Finset.card_empty, hj', hp, hw, hc, wedge_zero, smul_zero, add_zero,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hb]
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
