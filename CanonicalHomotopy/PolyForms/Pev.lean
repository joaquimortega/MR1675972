/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Polynomials in `(z, z̄)` as functions
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ}

/-- The value of a polynomial at `(z, z̄)`. -/
def pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z fun j ↦ conj (z j)) p

/-- The real derivative of a polynomial in `(z, z̄)`. -/
theorem hasFDerivAt_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivAt (pev p) L z ∧ ∀ v, L v =
      ∑ j, (pev (MvPolynomial.pderiv (.inl j) p) z * v j +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj (v j)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, fun v ↦ by simp [pev]⟩
    have : pev (n := n) (MvPolynomial.C a) = fun _ ↦ a := by ext; simp [pev]
    rw [this]
    exact hasFDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨L, hL, hL'⟩ := hp
    obtain ⟨M, hM, hM'⟩ := hq
    refine ⟨L + M, ?_, fun v ↦ ?_⟩
    · have : pev (p + q) = pev p + pev q := by ext; simp [pev]
      rw [this]
      exact hL.add hM
    · change L v + M v = _
      rw [hL', hM', ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [pev, map_add]; ring
  | mul_X p s hp =>
    obtain ⟨L, hL, hL'⟩ := hp
    obtain ⟨M, hM, hM'⟩ : ∃ M : (Fin n → ℂ) →L[ℝ] ℂ,
        HasFDerivAt (pev (MvPolynomial.X s)) M z ∧ ∀ v, M v =
          ∑ j, (pev (MvPolynomial.pderiv (.inl j) (MvPolynomial.X s)) z * v j +
            pev (MvPolynomial.pderiv (.inr j) (MvPolynomial.X s)) z * conj (v j)) := by
      classical
      rcases s with i | i
      · refine ⟨ContinuousLinearMap.proj i, ?_, fun v ↦ ?_⟩
        · have : pev (n := n) (MvPolynomial.X (.inl i)) = fun z ↦ z i := by ext; simp [pev]
          rw [this]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt
        · simp [pev, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
      · refine ⟨Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i), ?_,
          fun v ↦ ?_⟩
        · have : pev (n := n) (MvPolynomial.X (.inr i)) = fun z ↦ conj (z i) := by
            ext; simp [pev]
          rw [this]
          exact (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i)).hasFDerivAt
        · simp [pev, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]
    refine ⟨pev p z • M + pev (MvPolynomial.X s) z • L, ?_, fun v ↦ ?_⟩
    · have : pev (p * MvPolynomial.X s) = pev p * pev (MvPolynomial.X s) := by
        ext; simp [pev]
      rw [this]
      exact hL.mul hM
    · change pev p z * M v + pev (MvPolynomial.X s) z * L v = _
      rw [hL', hM', mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [pev, MvPolynomial.pderiv_mul, map_add, map_mul]; ring

theorem fderiv_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z v : Fin n → ℂ) :
    fderiv ℝ (pev p) z v = ∑ j, (pev (MvPolynomial.pderiv (.inl j) p) z * v j +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj (v j)) := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_pev p z
  rw [hL.fderiv, hL']

theorem fderiv_pev_single (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) (j : Fin n)
    (c : ℂ) : fderiv ℝ (pev p) z (Pi.single j c) =
      pev (MvPolynomial.pderiv (.inl j) p) z * c +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj c := by
  rw [fderiv_pev, sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

theorem dz_pev (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    dz j (pev p) = pev (MvPolynomial.pderiv (.inl j) p) := by
  ext z
  rw [dz, fderiv_pev_single, fderiv_pev_single, Complex.conj_I, map_one]
  linear_combination (-pev (MvPolynomial.pderiv (.inl j) p) z +
    pev (MvPolynomial.pderiv (.inr j) p) z) / 2 * Complex.I_mul_I

theorem dzbar_pev (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    dzbar j (pev p) = pev (MvPolynomial.pderiv (.inr j) p) := by
  ext z
  rw [dzbar, fderiv_pev_single, fderiv_pev_single, Complex.conj_I, map_one]
  linear_combination (pev (MvPolynomial.pderiv (.inl j) p) z -
    pev (MvPolynomial.pderiv (.inr j) p) z) / 2 * Complex.I_mul_I

theorem contDiff_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ContDiff ℝ ∞ (pev p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : pev (n := n) (MvPolynomial.C a) = fun _ ↦ a := by ext; simp [pev]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : pev (p + q) = pev p + pev q := by ext; simp [pev]
    rw [this]; exact hp.add hq
  | mul_X p s hp =>
    have : pev (p * MvPolynomial.X s) = pev p * pev (MvPolynomial.X s) := by ext; simp [pev]
    rw [this]
    refine hp.mul ?_
    rcases s with i | i
    · have : pev (n := n) (MvPolynomial.X (.inl i)) = fun z ↦ z i := by ext; simp [pev]
      rw [this]; exact contDiff_apply ℝ (fun _ ↦ ℂ) i
    · have : pev (n := n) (MvPolynomial.X (.inr i)) = fun z ↦ conj (z i) := by ext; simp [pev]
      rw [this]; exact Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℂ) i)

/-- The substitution `z = x + iy`, `z̄ = x - iy`, with `x = inl` and `y = inr`. -/
private def realSubst (n : ℕ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval (Sum.elim
    (fun j ↦ MvPolynomial.X (.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (.inr j))
    fun j ↦ MvPolynomial.X (.inl j) - MvPolynomial.C Complex.I * MvPolynomial.X (.inr j))

private theorem realSubst_injective : Function.Injective (realSubst n) := by
  let ψ : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval (Sum.elim
      (fun j ↦ MvPolynomial.C (1 / 2) * (MvPolynomial.X (.inl j) + MvPolynomial.X (.inr j)))
      fun j ↦ MvPolynomial.C (-Complex.I / 2) *
        (MvPolynomial.X (.inl j) - MvPolynomial.X (.inr j)))
  have hC (a b : ℂ) (h : a = b) : (MvPolynomial.C a : MvPolynomial (Fin n ⊕ Fin n) ℂ) =
    MvPolynomial.C b := by rw [h]
  have h1 : ψ.comp (realSubst n) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    have e1 : (MvPolynomial.C Complex.I * MvPolynomial.C (-Complex.I / 2) :
        MvPolynomial (Fin n ⊕ Fin n) ℂ) = MvPolynomial.C (1 / 2) := by
      rw [← MvPolynomial.C_mul]; exact hC _ _ (by linear_combination -Complex.I_mul_I / 2)
    have e2 : (MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 2) :
        MvPolynomial (Fin n ⊕ Fin n) ℂ) = 1 := by
      rw [← MvPolynomial.C_add, ← MvPolynomial.C_1]; exact hC _ _ (by norm_num)
    rcases s with j | j
    · simp only [realSubst, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
        map_add, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
      linear_combination (MvPolynomial.X (.inl j) - MvPolynomial.X (.inr j)) * e1 +
        MvPolynomial.X (.inl j) * e2
    · simp only [realSubst, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
        map_sub, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
      linear_combination (-(MvPolynomial.X (.inl j) - MvPolynomial.X (.inr j))) * e1 +
        MvPolynomial.X (.inr j) * e2
  intro p q h
  have h2 (r) : ψ (realSubst n r) = r := by
    have := congrArg (fun F ↦ F r) h1
    simpa using this
  rw [← h2 p, h, h2 q]

/-- A polynomial in `(z, z̄)` that vanishes on the open ball is zero. -/
theorem eq_zero_of_pev {p : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (h : ∀ z ∈ dom (rhoBall n), pev p z = 0) : p = 0 := by
  -- in the coordinates `z = x + iy`
  suffices h2 : realSubst n p = 0 from realSubst_injective (by rw [h2, map_zero])
  -- `realSubst n p` vanishes on a box of real points
  let ε : ℝ := 1 / (2 * (n + 1))
  have hε : 0 < ε := by positivity
  let s : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Set.Ioo 0 ε
  have hs : s.Infinite := (Set.Ioo_infinite hε).image Complex.ofReal_injective.injOn
  refine MvPolynomial.funext_set (fun _ ↦ s) (fun _ ↦ hs) fun x hx ↦ ?_
  choose t ht hxt using fun i ↦ hx i (Set.mem_univ i)
  let z : Fin n → ℂ := fun j ↦ t (.inl j) + t (.inr j) * Complex.I
  have hz : z ∈ dom (rhoBall n) := by
    change ∑ j, ‖z j‖ ^ 2 - 1 < 0
    have h3 (j : Fin n) : ‖z j‖ ^ 2 ≤ 1 / (2 * (n + 1)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have a1 := ht (.inl j)
      have a2 := ht (.inr j)
      have a3 : ε ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (0 : ℝ) ≤ n := by positivity
        linarith
      change _ ≤ ε
      nlinarith [a1.1, a1.2, a2.1, a2.2]
    have h4 := sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ h3 j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : (n : ℝ) * (1 / (2 * (n + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    linarith
  have h3 := h z hz
  have h4 : (MvPolynomial.eval x).comp (realSubst n).toRingHom =
      MvPolynomial.eval (Sum.elim z fun j ↦ conj (z j)) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [realSubst]) fun s ↦ ?_
    rcases s with j | j <;> simp [realSubst, z, ← hxt] <;> ring
  rw [map_zero, ← h3, pev, ← h4]
  rfl

end CH
