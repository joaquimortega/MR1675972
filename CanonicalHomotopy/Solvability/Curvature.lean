/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Adjoint

/-!
# The curvature of the weights `-a log(-ρ)`

The quadratic form `levi φ z` of a weight `φ` on `(0,q)`-forms in Hörmander's estimate, and its
lower bounds for `φ = -a log(-ρ)` (module M14, part 1; see `blueprint/M14_Solvability.md`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ φ ψ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}

/-- The vector `(v_{jK})_j`, with the sign of `dz̄_j ∧ dz̄_K`, and `0` for `j ∈ K`. -/
def slice (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)) (j : Fin n) : ℂ :=
  if j ∈ K then 0 else sgn j K * v (insert j K)

/-- The curvature term of Hörmander's estimate:
`∑_K ∑_{jk} ∂²φ/∂z_j∂z̄_k v_{jK} conj(v_{kK})`. -/
def levi (φ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ :=
  (∑ K, ∑ j, ∑ k, betaMatrix φ z j k * slice v K j * conj (slice v K k)).re

/-- The weight `-a log(-ρ)`. -/
def logWeight (ρ : (Fin n → ℂ) → ℝ) (a : ℝ) (z : Fin n → ℂ) : ℝ := -(a * Real.log (-ρ z))

/-- `a⌟v = ∑_j a_j v_{jK}`. -/
theorem contract_eq_sum_slice (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)) :
    contract a v K = ∑ j, a j * slice v K j := by
  rw [contract_eq_sum a v, Finset.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, contract_single, slice]

theorem sum_normSq_slice (v : Finset (Fin n) → ℂ) :
    ∑ K, ∑ j, ‖slice v K j‖ ^ 2 = ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 := by
  have h1 (K : Finset (Fin n)) :
      ∑ j, ‖slice v K j‖ ^ 2 = ∑ j ∈ Kᶜ, ‖v (insert j K)‖ ^ 2 := by
    rw [show Kᶜ = univ.filter (· ∉ K) by ext; simp, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : j ∈ K <;> simp [slice, h, sgn]
  have h2 := sum_sum_compl_insert (n := n) fun _ _ I ↦ ((‖v I‖ ^ 2 : ℝ) : ℂ)
  simp only [sum_const, nsmul_eq_mul] at h2
  simp only [h1]
  exact_mod_cast h2

/-- `∂∂̄(-a log(-ρ)) = (a / (-ρ)) Ω`. -/
private theorem betaMatrix_logWeight (hρ : ContDiffAt ℝ 2 ρ z) (hz : ρ z < 0) (a : ℝ)
    (j k : Fin n) : betaMatrix (logWeight ρ a) z j k =
      ((a * (-ρ z)⁻¹ : ℝ) : ℂ) * omegaMatrix ρ z j k := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 ρ w ∧ ρ w < 0 :=
    (hρ.eventually (by simp)).and (hρ.continuousAt.eventually_lt_const hz)
  set L : (Fin n → ℂ) → ℂ := fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ) with hL
  have hcd (w : Fin n → ℂ) (h1 : ContDiffAt ℝ 2 ρ w) (h2 : ρ w < 0) : ContDiffAt ℝ 2 L w := by
    have h0 : -ρ w ≠ 0 := (neg_pos.2 h2).ne'
    exact contDiffAt_ofReal (ρ := fun w ↦ Real.log (1 / -ρ w))
      ((contDiffAt_const.div h1.neg h0).log (one_div_ne_zero h0))
  have he : (fun w ↦ (logWeight ρ a w : ℂ)) = fun w ↦ (a : ℂ) * L w := by
    funext w
    simp [hL, logWeight, one_div, Real.log_inv]
  have h1 : dzbar k (fun w ↦ (a : ℂ) * L w) =ᶠ[𝓝 z] fun w ↦ (a : ℂ) * dzbar k L w := by
    filter_upwards [hev] with w hw
    exact dzbar_const_mul _ ((hcd w hw.1 hw.2).differentiableAt (by norm_num))
  have h2 : DifferentiableAt ℝ (dzbar k L) z :=
    (contDiffAt_dzbar (m := 1) (hcd z hρ hz) (by norm_num)).differentiableAt (by norm_num)
  have h0 : (ρ z : ℂ) ≠ 0 := by exact_mod_cast hz.ne
  rw [betaMatrix, of_apply, he, dz_congr h1, dz_const_mul _ h2, omegaMatrix, of_apply, ← hL]
  push_cast
  field_simp

/-- The rank-one part of `Ω` gives the contraction with `∂ρ`. -/
private theorem sum_rankOne_slice (θ : Fin n → ℂ) (v : Finset (Fin n) → ℂ)
    (K : Finset (Fin n)) :
    ∑ j, ∑ k, conj (θ j) * θ k * slice v K j * conj (slice v K k) =
      ((‖contract (star θ) v K‖ ^ 2 : ℝ) : ℂ) := by
  rw [contract_eq_sum_slice, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj]
  ring

/-- `levi` of `-a log(-ρ)`: `a (levi ρ / (-ρ) + |(∂̄ρ)*⌟v|² / ρ²)`. -/
theorem levi_logWeight (hρ : ContDiffAt ℝ 2 ρ z) (hz : ρ z < 0) (a : ℝ)
    (v : Finset (Fin n) → ℂ) :
    levi (logWeight ρ a) z v = a * ((-ρ z)⁻¹ * levi ρ z v +
      (ρ z ^ 2)⁻¹ * normSum (contract (star (dbarRho ρ z)) v)) := by
  set θ := dbarRho ρ z with hθ
  have key (j k : Fin n) : betaMatrix (logWeight ρ a) z j k = ((a * (-ρ z)⁻¹ : ℝ) : ℂ) *
      (betaMatrix ρ z j k + ((-ρ z : ℝ) : ℂ)⁻¹ * (conj (θ j) * θ k)) := by
    rw [betaMatrix_logWeight hρ hz, omegaMatrix_eq hρ hz]
    simp [hθ, vecMulVec_apply]
  have hsum : ∑ K, ∑ j, ∑ k, betaMatrix (logWeight ρ a) z j k * slice v K j *
        conj (slice v K k) = ((a * (-ρ z)⁻¹ : ℝ) : ℂ) *
      ((∑ K, ∑ j, ∑ k, betaMatrix ρ z j k * slice v K j * conj (slice v K k)) +
        (((-ρ z)⁻¹ : ℝ) : ℂ) * (normSum (contract (star θ) v) : ℂ)) := by
    rw [normSum, Complex.ofReal_sum]
    simp only [← sum_rankOne_slice, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun K _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [key, Complex.ofReal_inv (-ρ z)]
    ring
  rw [levi, hsum, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, ← levi, ← neg_sq (ρ z)]
  ring

/-- `∂∂̄ρ` is uniformly positive on the closure of the domain. -/
theorem exists_le_re_betaMatrix (hρ : IsDefining ρ) : ∃ c, 0 < c ∧
    ∀ z ∈ closure (dom ρ), ∀ w : Fin n → ℂ,
      c * ∑ j, ‖w j‖ ^ 2 ≤ (∑ j, ∑ k, betaMatrix ρ z j k * w j * conj (w k)).re := by
  set Q : (Fin n → ℂ) × (Fin n → ℂ) → ℝ :=
    fun p ↦ (∑ j, ∑ k, betaMatrix ρ p.1 j k * p.2 j * conj (p.2 k)).re with hQ
  have hQc : Continuous Q := by
    have h (j k : Fin n) : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦
        betaMatrix ρ p.1 j k :=
      (contDiff_betaMatrix hρ.contDiff j k).continuous.comp continuous_fst
    fun_prop
  have hscale (z w : Fin n → ℂ) (r : ℝ) : Q (z, (r : ℂ) • w) = r ^ 2 * Q (z, w) := by
    simp only [hQ, ← Complex.re_ofReal_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  have hsph (w : Fin n → ℂ) (hw : w ≠ 0) :
      (((‖w‖⁻¹ : ℝ)) : ℂ) • w ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  by_cases hne : (closure (dom ρ) ×ˢ Metric.sphere (0 : Fin n → ℂ) 1).Nonempty
  swap
  · refine ⟨1, one_pos, fun z hz w ↦ ?_⟩
    have hw : w = 0 := by
      by_contra hw
      exact hne ⟨(z, _), hz, hsph w hw⟩
    simp [hw]
  obtain ⟨p, hp, hmin⟩ := ((isCompact_closure_dom hρ).prod
    (isCompact_sphere (0 : Fin n → ℂ) 1)).exists_isMinOn hne hQc.continuousOn
  have hp0 : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim p.2 0) hp0
    · exact_mod_cast h
  have hm : 0 < Q p := by
    have h := (hρ.posDef p.1 hp.1).dotProduct_mulVec_pos (x := star p.2) (by simpa using hp0)
    have e : star (star p.2) ⬝ᵥ (betaMatrix ρ p.1 *ᵥ star p.2) =
        ∑ j, ∑ k, betaMatrix ρ p.1 j k * p.2 j * conj (p.2 k) := by
      simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [e] at h
    exact (Complex.pos_iff.1 h).1
  refine ⟨Q p / n, div_pos hm hn, fun z hz w ↦ ?_⟩
  change _ ≤ Q (z, w)
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hQ]
  have h1 : Q p ≤ Q (z, ((‖w‖⁻¹ : ℝ) : ℂ) • w) := hmin ⟨hz, hsph w hw⟩
  rw [hscale, inv_pow, le_inv_mul_iff₀ (by positivity)] at h1
  have h2 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 := by
    refine (sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (le_of_eq ?_)
    simp
  calc Q p / n * ∑ j, ‖w j‖ ^ 2 ≤ Q p / n * (n * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (div_pos hm hn).le
    _ = ‖w‖ ^ 2 * Q p := by field_simp
    _ ≤ Q (z, w) := h1

theorem exists_le_levi (hρ : IsDefining ρ) : ∃ c, 0 < c ∧ ∀ z ∈ closure (dom ρ),
    ∀ v : Finset (Fin n) → ℂ, c * ∑ J, (#J : ℝ) * ‖v J‖ ^ 2 ≤ levi ρ z v := by
  obtain ⟨c, hc, h⟩ := exists_le_re_betaMatrix hρ
  refine ⟨c, hc, fun z hz v ↦ ?_⟩
  rw [← sum_normSq_slice, mul_sum, levi, Complex.re_sum]
  exact sum_le_sum fun K _ ↦ h z hz (slice v K)

/-- The curvature of `ρ` is nonnegative on the domain. -/
theorem levi_nonneg (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (v : Finset (Fin n) → ℂ) :
    0 ≤ levi ρ z v := by
  obtain ⟨c, hc, h⟩ := exists_le_levi hρ
  exact le_trans (mul_nonneg hc.le (sum_nonneg fun _ _ ↦ by positivity))
    (h z (subset_closure hz) v)

/-- `∂̄(-log(-ρ)) = ∂̄ρ / (-ρ)`. -/
theorem dbarRho_logWeight_one (hρ : DifferentiableAt ℝ ρ z) (hz : ρ z < 0) :
    dbarRho (logWeight ρ 1) z = (((-ρ z)⁻¹ : ℝ) : ℂ) • dbarRho ρ z := by
  funext j
  refine dzbar_ofReal_comp (φ := fun r ↦ -(1 * Real.log (-r))) ?_ hρ
  have h := (((hasDerivAt_neg (ρ z)).log (neg_pos.2 hz).ne').const_mul 1).fun_neg
  convert h using 1
  ring

/-- The term of the Donnelly–Fefferman argument: for `ψ = -log(-ρ)` the square of the contraction
with `∂ψ` is at most `1/a` times the curvature of `-a log(-ρ)`. -/
theorem normSum_contract_logWeight_le (hρ : IsDefining ρ) (hz : z ∈ dom ρ) {a : ℝ} (ha : 0 < a)
    (v : Finset (Fin n) → ℂ) :
    normSum (contract (star (dbarRho (logWeight ρ 1) z)) v) ≤ a⁻¹ * levi (logWeight ρ a) z v := by
  have hz0 : ρ z < 0 := hz
  have h2 : ContDiffAt ℝ 2 ρ z := hρ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hs : star ((((-ρ z)⁻¹ : ℝ) : ℂ) • dbarRho ρ z) =
      (((-ρ z)⁻¹ : ℝ) : ℂ) • star (dbarRho ρ z) := by
    ext j
    simp
  rw [dbarRho_logWeight_one (h2.differentiableAt (by norm_num)) hz0, hs, smul_contract,
    normSum_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, neg_sq,
    levi_logWeight h2 hz0, inv_mul_cancel_left₀ ha.ne']
  exact le_add_of_nonneg_left
    (mul_nonneg (inv_nonneg.2 (neg_pos.2 hz0).le) (levi_nonneg hρ hz v))

/-- Cauchy–Schwarz for the Euclidean product of forms. -/
theorem sq_norm_formInner_one_le (f g : Finset (Fin n) → ℂ) :
    ‖formInner 1 f g‖ ^ 2 ≤ normSum f * normSum g := by
  have h : ‖formInner 1 f g‖ ≤ ∑ J, ‖f J‖ * ‖g J‖ := by
    rw [formInner_one]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun J _ ↦ by rw [norm_mul, RCLike.norm_conj])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `|θ|² ⟨f, v⟩ = ⟨θ∧f, θ∧v⟩ + ⟨θ*⌟f, θ*⌟v⟩`. -/
private theorem formInner_wedge_add_contract (θ : Fin n → ℂ) (f v : Finset (Fin n) → ℂ) :
    ((∑ j, ‖θ j‖ ^ 2 : ℝ) : ℂ) * formInner 1 f v =
      formInner 1 (wedge θ f) (wedge θ v) +
        formInner 1 (contract (star θ) f) (contract (star θ) v) := by
  have hS : ∑ j, star θ j * θ j = ((∑ j, ‖θ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [formInner_wedge_right isHermitian_one, one_mulVec, contract_wedge, hS, formInner_sub_left,
    formInner_smul_left, formInner_wedge_left isHermitian_one, one_mulVec, sub_add_cancel]

/-- `|θ∧f|² + |θ*⌟f|² = |θ|² |f|²`. -/
private theorem normSum_wedge_add_contract (θ : Fin n → ℂ) (f : Finset (Fin n) → ℂ) :
    normSum (wedge θ f) + normSum (contract (star θ) f) = (∑ j, ‖θ j‖ ^ 2) * normSum f := by
  have h (x : Finset (Fin n) → ℂ) : formInner 1 x x = (normSum x : ℂ) := by
    rw [formInner_one, normSum, Complex.ofReal_sum]
    exact sum_congr rfl fun J _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]
  have := formInner_wedge_add_contract θ f f
  rw [h, h, h] at this
  exact_mod_cast this.symm

/-- The final inequality of `exists_sq_norm_pairing_le`, for real numbers. -/
private theorem sq_le_of_bounds {P x y w S t c₀ N N' W m L c Λ T : ℝ}
    (hP : 0 ≤ P) (ht : 0 < t) (hc : 0 < c) (hc₀ : 0 < c₀) (hN : 0 ≤ N) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hSΛ : S ≤ Λ) (htT : t ≤ T) (hSt : c₀ ≤ S + t)
    (hsum : S * P ≤ x + y) (hw : w = t * P) (hx : x ^ 2 ≤ W * (S * N'))
    (hy : y ^ 2 ≤ S * N * m) (hPN : P ^ 2 ≤ N * N') (hN' : 0 ≤ N') (hm : 0 ≤ m)
    (hcN : c * N' ≤ t * L) (hmL : m ≤ t ^ 2 * L) :
    P ^ 2 ≤ (3 * (Λ / c + Λ + T / c) / c₀ ^ 2 + 1) * (t * (t * N + W)) * L := by
  have hΛ : 0 ≤ Λ := hS.trans hSΛ
  have hT : 0 ≤ T := ht.le.trans htT
  have hN'' : N' ≤ t * L / c := by rw [le_div_iff₀ hc, mul_comm]; exact hcN
  have hx' : x ^ 2 ≤ Λ / c * (L * (t * W)) := by
    refine hx.trans ((mul_le_mul_of_nonneg_left (mul_le_mul hSΛ hN'' hN' hΛ) hW).trans_eq ?_)
    ring
  have hy' : y ^ 2 ≤ Λ * (L * (t ^ 2 * N)) := by
    refine hy.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hSΛ hN) hmL hm
      (mul_nonneg hΛ hN)).trans_eq ?_)
    ring
  have hw' : w ^ 2 ≤ T / c * (L * (t ^ 2 * N)) := by
    have h1 : P ^ 2 ≤ N * (T * L / c) := hPN.trans (mul_le_mul_of_nonneg_left
      (hN''.trans (by gcongr)) hN)
    rw [hw, mul_pow]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg t)).trans_eq (by ring)
  have h1 : c₀ * P ≤ x + y + w := by
    refine (mul_le_mul_of_nonneg_right hSt hP).trans ?_
    rw [add_mul, ← hw]
    linarith
  have h2 : (c₀ * P) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
    refine (pow_le_pow_left₀ (mul_nonneg hc₀.le hP) h1 2).trans ?_
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]
  set M := L * (t * (t * N + W)) with hM
  have hM0 : 0 ≤ M := mul_nonneg hL (mul_nonneg ht.le (add_nonneg (mul_nonneg ht.le hN) hW))
  have hA : L * (t * W) ≤ M :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sq_nonneg t) hN]) hL
  have hB : L * (t ^ 2 * N) ≤ M :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht.le hW]) hL
  have h3 : (c₀ * P) ^ 2 ≤ 3 * (Λ / c + Λ + T / c) * M := by
    have e1 := hx'.trans (mul_le_mul_of_nonneg_left hA (div_nonneg hΛ hc.le))
    have e2 := hy'.trans (mul_le_mul_of_nonneg_left hB hΛ)
    have e3 := hw'.trans (mul_le_mul_of_nonneg_left hB (div_nonneg hT hc.le))
    linarith
  have h4 : P ^ 2 ≤ 3 * (Λ / c + Λ + T / c) / c₀ ^ 2 * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc₀ 2), mul_comm, ← mul_pow]
    exact h3
  calc P ^ 2 ≤ 3 * (Λ / c + Λ + T / c) / c₀ ^ 2 * M + M := le_add_of_le_of_nonneg h4 hM0
    _ = _ := by rw [hM]; ring

/-- The data term: `|⟨f, v⟩|² ≤ C (t|∂̄ρ∧f|² + t²|f|²) · levi (-log(-ρ))`, `t = -ρ`. The factor
`model ρ 2 z f` is `t^{1-α} model ρ (α + 1) z f`, and `model ρ (α + 1)` is comparable to the
integrand of `‖f‖²_{α+1}`. -/
theorem exists_sq_norm_pairing_le (hρ : IsDefining ρ) : ∃ C, 0 < C ∧ ∀ z ∈ dom ρ,
    ∀ f v : Finset (Fin n) → ℂ, f ∅ = 0 →
      ‖∑ J, f J * conj (v J)‖ ^ 2 ≤ C * model ρ 2 z f * levi (logWeight ρ 1) z v := by
  obtain ⟨c, hc, hlevi⟩ := exists_le_levi hρ
  obtain ⟨c₀, hc₀, hnd⟩ := exists_le_normSq_dbarRho hρ
  have hScont : Continuous fun z ↦ ∑ j, ‖dbarRho ρ z j‖ ^ 2 :=
    continuous_finsetSum _ fun j _ ↦ (contDiff_dbarRho hρ.contDiff j).continuous.norm.pow 2
  obtain ⟨Λ, hΛ⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn hScont.continuousOn
  obtain ⟨T, hT⟩ := (isCompact_closure_dom hρ).exists_bound_of_continuousOn
    hρ.contDiff.continuous.continuousOn
  obtain ⟨z₀, hz₀⟩ : (dom ρ).Nonempty := hρ.nonempty
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ z₀ (subset_closure hz₀))
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT z₀ (subset_closure hz₀))
  refine ⟨3 * (Λ / c + Λ + T / c) / c₀ ^ 2 + 1, by positivity, fun z hz f v hf ↦ ?_⟩
  have hz0 : ρ z < 0 := hz
  have ht : 0 < -ρ z := neg_pos.2 hz0
  have hzc := subset_closure hz
  set v' : Finset (Fin n) → ℂ := fun J ↦ if J = ∅ then 0 else v J with hv'
  have hslice : slice v' = slice v := by
    funext K j
    simp [slice, hv']
  have hpair : ∑ J, f J * conj (v J) = formInner 1 f v' := by
    rw [formInner_one]
    refine sum_congr rfl fun J _ ↦ ?_
    by_cases hJ : J = ∅ <;> simp [hv', hJ, hf]
  have hcontr : contract (star (dbarRho ρ z)) v' = contract (star (dbarRho ρ z)) v := by
    funext K
    simp only [contract_eq_sum_slice, hslice]
  have hlv : levi ρ z v' = levi ρ z v := by simp only [levi, hslice]
  have hLv : levi (logWeight ρ 1) z v' = levi (logWeight ρ 1) z v := by simp only [levi, hslice]
  have h2 : ContDiffAt ℝ 2 ρ z := hρ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hL := levi_logWeight h2 hz0 1 v
  rw [one_mul, ← neg_sq (ρ z)] at hL
  have hl0 := levi_nonneg hρ hz v
  set θ := dbarRho ρ z
  set m := normSum (contract (star θ) v) with hm
  set L := levi (logWeight ρ 1) z v
  have hm0 : 0 ≤ m := normSum_nonneg _
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hz1 : ρ z ≠ 0 := hz0.ne
  have htL : levi ρ z v ≤ -ρ z * L := by
    have e : -ρ z * L = levi ρ z v + (-ρ z)⁻¹ * m := by rw [hL]; field_simp; ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 ht.le) hm0)
  have hmL : m ≤ (-ρ z) ^ 2 * L := by
    have e : (-ρ z) ^ 2 * L = -ρ z * levi ρ z v + m := by rw [hL]; field_simp
    rw [e]
    exact le_add_of_nonneg_left (mul_nonneg ht.le hl0)
  have hcN : c * normSum v' ≤ -ρ z * L := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) ((hlevi z hzc v').trans (hlv ▸ htL))
    refine sum_le_sum fun J _ ↦ ?_
    by_cases hJ : J = ∅
    · simp [hv', hJ]
    · exact le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast (card_pos.2 (nonempty_of_ne_empty hJ)))
  have hS0 : 0 ≤ ∑ j, ‖θ j‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hid := formInner_wedge_add_contract θ f v'
  have hf2 := normSum_wedge_add_contract θ f
  have hv2 := normSum_wedge_add_contract θ v'
  have hmodel : model ρ 2 z f = -ρ z * (-ρ z * normSum f + normSum (wedge θ f)) := by
    rw [model, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [hpair, hmodel]
  refine sq_le_of_bounds (x := ‖formInner 1 (wedge θ f) (wedge θ v')‖)
    (y := ‖formInner 1 (contract (star θ) f) (contract (star θ) v')‖) (N' := normSum v')
    (w := -ρ z * ‖formInner 1 f v'‖) (S := ∑ j, ‖θ j‖ ^ 2) (m := m)
    (norm_nonneg _) ht hc hc₀ (normSum_nonneg _) (normSum_nonneg _) hL0 hS0
    ((le_abs_self _).trans (hΛ z hzc)) ((le_abs_self _).trans
      (by rw [abs_neg]; exact hT z hzc))
    (hnd z hzc) ?_ rfl ?_ ?_ (sq_norm_formInner_one_le _ _) (normSum_nonneg _) hm0 hcN hmL
  · rw [← Real.norm_of_nonneg hS0, ← Complex.norm_real, ← norm_mul, hid]
    exact norm_add_le _ _
  · refine (sq_norm_formInner_one_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (normSum_nonneg _))
    exact hv2 ▸ le_add_of_nonneg_right (normSum_nonneg _)
  · refine (sq_norm_formInner_one_le _ _).trans ?_
    rw [hcontr, ← hm]
    exact mul_le_mul_of_nonneg_right (hf2 ▸ le_add_of_nonneg_left (normSum_nonneg _)) hm0

end CH
