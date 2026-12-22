/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BoundaryKernel.Exterior

/-!
# The contracted boundary kernel and its adjoint

For a constant form `T` of degree `q` with `z̄⌟T = 0`, the form
`κ = c (1 - ζ·z̄)^{-m} (1 - ζ̄·z)^{-q-1} z ∧ T`, `m = α + n - q - 1`, is `∂̄`-closed, and
`∂̄*_α κ = e + R`, where `e = c m (1 - |z|²) (1 - ζ·z̄)^{-m-1} (1 - ζ̄·z)^{-q-1} T` and `R` is again
`∂̄`-closed. Here `z ∧ T` stands for `(∑ z_j dζ̄_j) ∧ T`.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ}

/-- `(1 - ζ·z̄)^{-m} (1 - ζ̄·z)^{-p}`. -/
noncomputable def scalarG (m : ℝ) (p : ℕ) (z ζ : Fin n → ℂ) : ℂ :=
  (1 - bdot z ζ) ^ (-m : ℂ) * ((1 - bdot ζ z) ^ p)⁻¹

/-- `|z|²`. -/
noncomputable def nsq (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2

/-- The exponent `m = α + n - q - 1`. -/
def expM (n : ℕ) (α : ℝ) (q : ℕ) : ℝ := α + n - q - 1

/-- The constant `q! Γ(α + n - q - 1)/Γ(n + α)`. -/
noncomputable def cst (n : ℕ) (α : ℝ) (q : ℕ) : ℝ :=
  q.factorial * Real.Gamma (α + n - q - 1) / Real.Gamma (n + α)

/-- The contracted (conjugate) boundary kernel `κ`. -/
noncomputable def kappa (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ cst n α q * scalarG (expM n α q) (q + 1) z ζ * wedge z T J

/-- The approximate identity `e`. -/
noncomputable def eForm (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ cst n α q * expM n α q * (1 - nsq z : ℝ) *
    scalarG (expM n α q + 1) (q + 1) z ζ * T J

/-- The closed remainder `R`. -/
noncomputable def remForm (α : ℝ) (q : ℕ) (z : Fin n → ℂ) (T : Finset (Fin n) → ℂ) : Form n :=
  fun J ζ ↦ -(cst n α q * expM n α q) * (scalarG (expM n α q + 1) q z ζ * T J +
    scalarG (expM n α q + 1) (q + 1) z ζ * wedge z (contract (fun j ↦ conj (ζ j)) T) J)

theorem conj_bdot (ζ z : Fin n → ℂ) : conj (bdot ζ z) = bdot z ζ := by
  simp [bdot, mul_comm]

theorem bdot_self (z : Fin n → ℂ) : bdot z z = (nsq z : ℝ) := by
  simp [bdot, nsq, Complex.conj_mul']

/-! ### Calculus -/

section Calculus

variable {g h : (Fin n → ℂ) → ℂ} {ζ : Fin n → ℂ}

theorem dz_mul (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dz j (fun x ↦ g x * h x) ζ = dz j g ζ * h ζ + g ζ * dz j h ζ := by
  simp only [dz, fderiv_fun_mul hg hh, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dzbar_mul (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dzbar j (fun x ↦ g x * h x) ζ = dzbar j g ζ * h ζ + g ζ * dzbar j h ζ := by
  simp only [dzbar, fderiv_fun_mul hg hh, add_apply, smul_apply, smul_eq_mul]
  ring

theorem dzbar_add (j : Fin n) (hg : DifferentiableAt ℝ g ζ) (hh : DifferentiableAt ℝ h ζ) :
    dzbar j (fun x ↦ g x + h x) ζ = dzbar j g ζ + dzbar j h ζ := by
  simp only [dzbar, fderiv_fun_add hg hh, add_apply]
  ring

theorem dz_const (j : Fin n) (c : ℂ) : dz j (fun _ ↦ c) ζ = 0 := by simp [dz]

theorem dzbar_const (j : Fin n) (c : ℂ) : dzbar j (fun _ ↦ c) ζ = 0 := by simp [dzbar]

/-- `ζ ↦ z̄·ζ`. -/
noncomputable def bdotL (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j, conj (z j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j

theorem bdotL_apply (z ζ : Fin n → ℂ) : bdotL z ζ = bdot z ζ := by
  simp [bdotL, bdot]

/-- `ζ ↦ ζ̄·z`. -/
noncomputable def bdotR (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp ((bdotL z).restrictScalars ℝ)

theorem bdotR_apply (z ζ : Fin n → ℂ) : bdotR z ζ = bdot ζ z := by
  simp [bdotR, bdotL_apply, conj_bdot]

theorem bdot_single (z : Fin n → ℂ) (j : Fin n) (c : ℂ) :
    bdot z (Pi.single j c) = conj (z j) * c := by
  rw [bdot, sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

theorem hasFDerivAt_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ)
    (hζ : 0 < (1 - bdot ζ z).re) :
    HasFDerivAt (scalarG m p z)
      ((m * scalarG (m + 1) p z ζ) • ((bdotL z).restrictScalars ℝ) +
        (p * scalarG m (p + 1) z ζ) • bdotR z) ζ := by
  have h0 : 0 < (1 - bdot z ζ).re := by
    rw [← conj_bdot]
    simpa using hζ
  have h2 : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hζ
  have d1 : HasFDerivAt (fun x ↦ 1 - bdot z x) (-(bdotL z).restrictScalars ℝ) ζ := by
    have := ((bdotL z).restrictScalars ℝ).hasFDerivAt (x := ζ)
    simpa [bdotL_apply] using this.const_sub 1
  have d2 : HasFDerivAt (fun x ↦ 1 - bdot x z) (-bdotR z) ζ := by
    have := (bdotR z).hasFDerivAt (x := ζ)
    simpa [bdotR_apply] using this.const_sub 1
  have e1 : HasDerivAt (fun w : ℂ ↦ w ^ (-m : ℂ)) (-m * (1 - bdot z ζ) ^ (-m - 1 : ℂ))
      (1 - bdot z ζ) := by
    simpa using (hasDerivAt_id _).cpow_const (c := (-m : ℂ)) (Or.inl h0)
  have e2 : HasDerivAt (fun w : ℂ ↦ (w ^ p)⁻¹) (-(p * (1 - bdot ζ z) ^ (p - 1)) /
      ((1 - bdot ζ z) ^ p) ^ 2) (1 - bdot ζ z) :=
    (hasDerivAt_pow p _).inv (pow_ne_zero _ h2)
  have f1 := (e1.hasFDerivAt.restrictScalars ℝ).comp ζ d1
  have f2 := (e2.hasFDerivAt.restrictScalars ℝ).comp ζ d2
  refine (f1.mul f2).congr_fderiv ?_
  ext v
  simp only [scalarG, add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
  have h3 : ((m + 1 : ℝ) : ℂ) = m + 1 := by push_cast; rfl
  have h4 : (p : ℂ) * (1 - bdot ζ z) ^ (p - 1) / ((1 - bdot ζ z) ^ p) ^ 2 =
      p * ((1 - bdot ζ z) ^ (p + 1))⁻¹ := by
    rcases p with _ | p
    · simp
    · rw [Nat.add_sub_cancel]; field_simp; ring
  rw [h3, show -((m : ℂ) + 1) = -m - 1 by ring, neg_div, h4]
  ring

theorem dz_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) (j : Fin n) :
    dz j (scalarG m p z) ζ = m * conj (z j) * scalarG (m + 1) p z ζ := by
  rw [dz, (hasFDerivAt_scalarG m p z hζ).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
    bdotL_apply, bdotR_apply, bdot_single, ← conj_bdot z, map_mul, Complex.conj_conj, map_one,
    Complex.conj_I]
  linear_combination (-(m * conj (z j) * scalarG (m + 1) p z ζ) / 2 +
    p * scalarG m (p + 1) z ζ * z j / 2) * Complex.I_sq

theorem dzbar_scalarG (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re)
    (j : Fin n) : dzbar j (scalarG m p z) ζ = p * z j * scalarG m (p + 1) z ζ := by
  rw [dzbar, (hasFDerivAt_scalarG m p z hζ).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
    bdotL_apply, bdotR_apply, bdot_single, ← conj_bdot z, map_mul, Complex.conj_conj, map_one,
    Complex.conj_I]
  linear_combination ((m * conj (z j) * scalarG (m + 1) p z ζ) / 2 -
    p * scalarG m (p + 1) z ζ * z j / 2) * Complex.I_sq

theorem scalarG_succ (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) :
    (1 - bdot ζ z) * scalarG m (p + 1) z ζ = scalarG m p z ζ := by
  have h2 : 1 - bdot ζ z ≠ 0 := fun h ↦ by simp [h] at hζ
  rw [scalarG, scalarG, pow_succ]
  field_simp

theorem scalarG_add_one (m : ℝ) (p : ℕ) (z : Fin n → ℂ) (hζ : 0 < (1 - bdot ζ z).re) :
    (1 - bdot z ζ) * scalarG (m + 1) p z ζ = scalarG m p z ζ := by
  have h0 : 0 < (1 - bdot z ζ).re := by
    rw [← conj_bdot]
    simpa using hζ
  have h1 : 1 - bdot z ζ ≠ 0 := fun h ↦ by simp [h] at h0
  rw [scalarG, scalarG, ← mul_assoc]
  congr 1
  nth_rewrite 1 [← Complex.cpow_one (1 - bdot z ζ)]
  rw [← Complex.cpow_add _ _ h1]
  congr 1
  push_cast
  ring

end Calculus

/-! ### The identities -/

section Identities

variable {T : Finset (Fin n) → ℂ} {z ζ : Fin n → ℂ}

theorem contract_eq_zero_of_card {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J + 1 ≠ q) : contract a v J = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  rw [hv _ (by rwa [card_insert_of_notMem (by simpa using hj)]), mul_zero]

theorem wedge_contract_eq_zero_of_card {a b : Fin n → ℂ} {v : Finset (Fin n) → ℂ}
    (hv : ∀ J, #J ≠ q → v J = 0) {J : Finset (Fin n)} (hJ : #J ≠ q) :
    wedge b (contract a v) J = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  rw [contract_eq_zero_of_card hv (by rwa [card_erase_add_one hj]), mul_zero]

/-- `∂̄κ = 0`. -/
theorem dbar_kappa (α : ℝ) (q : ℕ) (T : Finset (Fin n) → ℂ) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) : dbar (kappa α q z T) J ζ = 0 := by
  have hd := (hasFDerivAt_scalarG (expM n α q) (q + 1) z hζ).differentiableAt
  have h1 : ∀ j I, dzbar j (kappa α q z T I) ζ = cst n α q * ((q + 1 : ℕ) * z j *
      scalarG (expM n α q) (q + 1 + 1) z ζ) * wedge z T I := fun j I ↦ by
    unfold kappa
    rw [dzbar_mul j (hd.const_mul _) (by fun_prop), dzbar_mul j (by fun_prop) hd, dzbar_const,
      dzbar_const, dzbar_scalarG _ _ _ hζ]
    ring
  have h2 := congrFun (wedge_wedge_self z T) J
  rw [wedge, Pi.zero_apply] at h2
  simp_rw [dbar, h1]
  calc _ = cst n α q * (q + 1 : ℕ) * scalarG (expM n α q) (q + 1 + 1) z ζ *
        ∑ j ∈ J, sgn j J * z j * wedge z T (J.erase j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [h2, mul_zero]

/-- **The identity for the adjoint of the boundary kernel**, in every degree. -/
theorem dbarStarBall_kappa (α : ℝ) (hT : ∀ J, #J ≠ q → T J = 0)
    (hz : contract (fun j ↦ conj (z j)) T = 0) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) :
    dbarStarBall α (kappa α q z T) J ζ = eForm α q z T J ζ + remForm α q z T J ζ := by
  by_cases hJ : #J = q
  swap
  · have h1 : ∀ j ∈ Jᶜ, kappa α q z T (insert j J) = 0 := fun j hj ↦ by
      ext x
      rw [kappa, wedge_eq_zero_of_card hT, mul_zero, Pi.zero_apply]
      rw [card_insert_of_notMem (by simpa using hj)]
      omega
    rw [eForm, remForm, hT J hJ, wedge_contract_eq_zero_of_card hT hJ, dbarStarBall,
      sum_eq_zero fun j hj ↦ ?_]
    · simp
    · rw [h1 j hj]
      simp [dz]
  set m := expM n α q with hm
  have hd := (hasFDerivAt_scalarG m (q + 1) z hζ).differentiableAt
  have h1 : ∀ j I, dz j (kappa α q z T I) ζ = cst n α q * (m * conj (z j) *
      scalarG (m + 1) (q + 1) z ζ) * wedge z T I := fun j I ↦ by
    unfold kappa
    rw [dz_mul j (hd.const_mul _) (by fun_prop), dz_mul j (by fun_prop) hd, dz_const,
      dz_const, dz_scalarG _ _ _ hζ]
    ring
  have h2 : ∀ I, ∑ k, ζ k * dz k (kappa α q z T I) ζ + (α + n - (#J + 1)) * kappa α q z T I ζ =
      cst n α q * m * scalarG (m + 1) (q + 1) z ζ * wedge z T I := fun I ↦ by
    have h3 : ∑ k, ζ k * dz k (kappa α q z T I) ζ =
        cst n α q * m * scalarG (m + 1) (q + 1) z ζ * wedge z T I * bdot z ζ := by
      simp_rw [h1, bdot, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    have h4 : (α + n - (#J + 1) : ℂ) = m := by rw [hm, expM, hJ]; push_cast; ring
    rw [h3, h4, kappa, ← scalarG_add_one m (q + 1) z hζ]
    ring
  have h5 : dbarStarBall α (kappa α q z T) J ζ = cst n α q * m * scalarG (m + 1) (q + 1) z ζ *
      contract ((fun j ↦ conj (ζ j)) - fun j ↦ conj (z j)) (wedge z T) J := by
    rw [dbarStarBall, contract, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [h2, h1, Pi.sub_apply]
    ring
  rw [h5, contract_sub_left, contract_wedge, contract_wedge, hz]
  have h6 : ∑ j, conj (ζ j) * z j = bdot ζ z := rfl
  have h7 : ∑ j, conj (z j) * z j = (nsq z : ℝ) := bdot_self z
  have h8 : wedge z 0 = 0 := by ext I; simp [wedge]
  rw [h6, h7, h8, eForm, remForm, ← hm, ← scalarG_succ (m + 1) q z hζ]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

/-- `∂̄R = 0`. -/
theorem dbar_remForm (α : ℝ) (hT : ∀ J, #J ≠ q → T J = 0) (hζ : 0 < (1 - bdot ζ z).re)
    (J : Finset (Fin n)) : dbar (remForm α q z T) J ζ = 0 := by
  set m := expM n α q with hm
  have hd := fun p ↦ (hasFDerivAt_scalarG (m + 1) p z hζ).differentiableAt
  -- the form `z ∧ (ζ̄ ⌟ T)` is conjugate linear in `ζ`
  have hl : ∀ I (x : Fin n → ℂ), wedge z (contract (fun j ↦ conj (x j)) T) I =
      ∑ k, conj (x k) * wedge z (contract (Pi.single k 1) T) I := fun I x ↦ by
    simp_rw [wedge, contract_eq_sum_single (fun j ↦ conj (x j)), mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hld : ∀ I, HasFDerivAt (fun x : Fin n → ℂ ↦
      wedge z (contract (fun j ↦ conj (x j)) T) I)
      (bdotR fun k ↦ wedge z (contract (Pi.single k 1) T) I) ζ := fun I ↦ by
    have := (bdotR fun k ↦ wedge z (contract (Pi.single k 1) T) I).hasFDerivAt (x := ζ)
    exact this.congr_of_eventuallyEq (.of_forall fun x ↦ by
      simp only [bdotR_apply, hl]; rfl)
  have h0 : ∀ j I, dzbar j (fun x : Fin n → ℂ ↦
      wedge z (contract (fun j ↦ conj (x j)) T) I) ζ =
      wedge z (contract (Pi.single j 1) T) I := fun j I ↦ by
    rw [dzbar, (hld I).fderiv]
    simp only [bdotR_apply, ← conj_bdot _ (Pi.single j _), bdot_single, map_mul,
      Complex.conj_conj, map_one, Complex.conj_I]
    linear_combination (-(wedge z (contract (Pi.single j 1) T) I) / 2) * Complex.I_sq
  have h1 : ∀ j I, dzbar j (remForm α q z T I) ζ = -(cst n α q * m) *
      (q * z j * scalarG (m + 1) (q + 1) z ζ * T I +
        ((q + 1 : ℕ) * z j * scalarG (m + 1) (q + 1 + 1) z ζ *
          wedge z (contract (fun j ↦ conj (ζ j)) T) I +
        scalarG (m + 1) (q + 1) z ζ * wedge z (contract (Pi.single j 1) T) I)) := fun j I ↦ by
    have d1 : DifferentiableAt ℝ (fun x ↦ scalarG (m + 1) q z x * T I) ζ := (hd q).mul_const _
    have d2 : DifferentiableAt ℝ (fun x ↦ scalarG (m + 1) (q + 1) z x *
        wedge z (contract (fun j ↦ conj (x j)) T) I) ζ :=
      (hd (q + 1)).mul (hld I).differentiableAt
    unfold remForm
    rw [dzbar_mul j (by fun_prop) (d1.fun_add d2), dzbar_const, zero_mul, zero_add,
      dzbar_add j d1 d2,
      dzbar_mul j (hd q) (by fun_prop), dzbar_mul j (hd (q + 1)) (hld I).differentiableAt,
      dzbar_const, dzbar_scalarG _ _ _ hζ, dzbar_scalarG _ _ _ hζ, h0]
    ring
  -- `∑ dζ̄_j ∧ z ∧ (e_j ⌟ T) = -q z ∧ T`
  have h2 : ∑ j ∈ J, sgn j J * wedge z (contract (Pi.single j 1) T) (J.erase j) =
      -(q * wedge z T J) := by
    have h3 : ∀ j ∈ J, sgn j J * wedge z (contract (Pi.single j 1) T) (J.erase j) =
        -∑ k ∈ J.erase j, sgn k J * z k * (sgn j (J.erase k) *
          contract (Pi.single j 1) T ((J.erase k).erase j)) := fun j hj ↦ by
      rw [wedge, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hkj, hk⟩ := mem_erase.1 hk
      rw [sgn_erase hj, sgn_erase hk, erase_right_comm]
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [ite_eq_right h.not_gt, ite_eq_left h]; ring
      · rw [ite_eq_left h, ite_eq_right h.not_gt]; ring
    rw [sum_congr rfl h3, sum_neg_distrib, sum_comm' (t' := J) (s' := fun k ↦ J.erase k)
      (fun j k ↦ by simp only [mem_erase]; tauto), wedge, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sum, sum_wedge_contract_single]
    by_cases hc : #(J.erase k) = q
    · rw [hc]; ring
    · rw [hT _ hc]; ring
  have h4 := congrFun (wedge_wedge_self z (contract (fun j ↦ conj (ζ j)) T)) J
  rw [wedge, Pi.zero_apply] at h4
  simp_rw [dbar, h1]
  calc _ = -(cst n α q * m) * (q * scalarG (m + 1) (q + 1) z ζ * wedge z T J +
        ((q + 1 : ℕ) * scalarG (m + 1) (q + 1 + 1) z ζ * (∑ j ∈ J, sgn j J * z j *
          wedge z (contract (fun j ↦ conj (ζ j)) T) (J.erase j)) +
        scalarG (m + 1) (q + 1) z ζ *
          ∑ j ∈ J, sgn j J * wedge z (contract (Pi.single j 1) T) (J.erase j))) := by
        rw [wedge, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by rw [h4, h2]; ring

end Identities

end CH.Kernel
