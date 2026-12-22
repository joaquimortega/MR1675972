/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.DDbar.Smooth
public import CanonicalHomotopy.Remarks.Radial

/-!
# The form of Remark 2: algebra

For `T = dz̄_Q`, `u₀ = z̄⌟T`, `ω = ∑ z_j dz̄_j`, `s = |z|²` and a function `F` of one variable we
compute `∂̄(F(s)u₀) = F'ω∧u₀ + #Q F T` and
`∂̄*_α∂̄(F(s)u₀) = -(s(1-s)F'' + (n+1-(n+1+α)s)F' - #Q(α+n-#Q)F)u₀`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {α : ℝ} {F : ℝ → ℝ} {Q : Finset (Fin n)} {z : Fin n → ℂ}

/-- The coefficients of `z̄⌟dz̄_Q`. -/
def coneForm (Q : Finset (Fin n)) (z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  contract (fun j ↦ conj (z j)) (basisForm Q)

/-- The form `F(|z|²) z̄⌟dz̄_Q`. -/
def radialForm (F : ℝ → ℝ) (Q : Finset (Fin n)) : Form n := fun J z ↦
  (F (1 + rhoBall n z) : ℂ) * coneForm Q z J

/-- `∂̄` of the form `F(|z|²) z̄⌟dz̄_Q`. -/
def radialDbar (F : ℝ → ℝ) (Q : Finset (Fin n)) : Form n := fun J z ↦
  ((deriv F (1 + rhoBall n z) : ℝ) : ℂ) * wedge z (coneForm Q z) J +
    (F (1 + rhoBall n z) : ℂ) * (#Q * basisForm Q J)

/-! ### Exterior algebra -/

theorem contract_basisForm_of_card (a : Fin n → ℂ) {J : Finset (Fin n)} (h : #J + 1 ≠ #Q) :
    contract a (basisForm Q) J = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have : insert j J ≠ Q := fun e ↦ h (by
    rw [← e, Finset.card_insert_of_notMem (Finset.mem_compl.1 hj)])
  rw [basisForm, Pi.single_eq_of_ne this, mul_zero]

theorem coneForm_eq_zero {J : Finset (Fin n)} (h : #J + 1 ≠ #Q) : coneForm Q z J = 0 :=
  contract_basisForm_of_card _ h

theorem wedge_coneForm_eq_zero {J : Finset (Fin n)} (h : #J ≠ #Q) :
    wedge z (coneForm Q z) J = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [coneForm_eq_zero (by rwa [Finset.card_erase_add_one hj]), mul_zero]

theorem sum_sgn_mul_contract_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ J, sgn j J * contract (Pi.single j 1) v (J.erase j) = #J * v J := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [contract_single, ite_eq_right (Finset.notMem_erase j J), Finset.insert_erase hj,
    sgn_erase_self, ← mul_assoc, sgn_mul_self, one_mul]

theorem sum_contract_wedge_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ Jᶜ, sgn j J * wedge (Pi.single j 1) v (insert j J) = (n - #J) * v J := by
  have h : (n - #J : ℂ) = #Jᶜ := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (J.card_le_univ.trans (by simp))]
  rw [h, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [wedge_single, ite_eq_left (Finset.mem_insert_self j J),
    Finset.erase_insert (Finset.mem_compl.1 hj), sgn_insert_self, ← mul_assoc, sgn_mul_self,
    one_mul]

theorem sum_conj_mul_self (z : Fin n → ℂ) :
    ∑ j, conj (z j) * z j = ((1 + rhoBall n z : ℝ) : ℂ) := by
  simp [rhoBall, Complex.conj_mul']

theorem contract_wedge_coneForm (Q : Finset (Fin n)) (z : Fin n → ℂ) :
    contract (fun j ↦ conj (z j)) (wedge z (coneForm Q z)) =
      ((1 + rhoBall n z : ℝ) : ℂ) • coneForm Q z := by
  rw [contract_wedge, sum_conj_mul_self, coneForm, contract_self, wedge_zero, sub_zero]

/-! ### Derivatives -/

theorem one_add_rhoBall_mem (hz : z ∈ dom (rhoBall n)) : 1 + rhoBall n z ∈ Ico (0 : ℝ) 1 := by
  have h : rhoBall n z < 0 := hz
  have h' : 0 ≤ ∑ j, ‖z j‖ ^ 2 := by positivity
  constructor <;> simp only [rhoBall] at * <;> linarith

theorem one_add_rhoBall_mem' (hz : z ∈ dom (rhoBall n)) : 1 + rhoBall n z ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [(one_add_rhoBall_mem hz).1], (one_add_rhoBall_mem hz).2⟩

theorem contDiff_rhoBall' : ContDiff ℝ ∞ (rhoBall n) := (isDefining_rhoBall n).contDiff

theorem dzbar_radial {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (1 + rhoBall n z)) (j : Fin n) :
    dzbar j (fun w ↦ (G (1 + rhoBall n w) : ℂ)) z = deriv G (1 + rhoBall n z) * z j := by
  rw [dzbar_ofReal_comp (φ := fun t ↦ G (1 + t)) (hG.hasDerivAt.comp_const_add 1 _)
    (contDiff_rhoBall'.differentiable (by simp) z)]
  congr 1
  exact congrFun (dbarRho_rhoBall z) j

theorem dz_radial {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (1 + rhoBall n z)) (j : Fin n) :
    dz j (fun w ↦ (G (1 + rhoBall n w) : ℂ)) z = deriv G (1 + rhoBall n z) * conj (z j) := by
  rw [dz_ofReal, dzbar_radial hG, map_mul, Complex.conj_ofReal]

theorem contDiff_coneForm (Q J : Finset (Fin n)) : ContDiff ℝ ∞ fun z ↦ coneForm Q z J := by
  unfold coneForm contract
  refine ContDiff.sum fun j _ ↦ (contDiff_const.mul ?_).mul contDiff_const
  exact Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℂ) j)

theorem contDiff_wedge_coneForm (Q J : Finset (Fin n)) :
    ContDiff ℝ ∞ fun z ↦ wedge z (coneForm Q z) J := by
  unfold wedge
  exact ContDiff.sum fun j _ ↦ (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℂ) j)).mul
    (contDiff_coneForm Q _)

theorem dzbar_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dzbar j (fun w ↦ coneForm Q w J) z = contract (Pi.single j 1) (basisForm Q) J := by
  have h : (fun w ↦ coneForm Q w J) = fun w : Fin n → ℂ ↦
      ∑ k ∈ Jᶜ, (sgn k J * basisForm Q (insert k J)) * conj (w k) := by
    ext w; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hd : ∀ k : Fin n, DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k)) z := fun k ↦
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℂ) k)).differentiable one_ne_zero z
  rw [h, dzbar_sum _ fun k _ ↦ (hd k).const_mul _, contract]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dzbar_const_mul _ (hd k), dzbar_conj_coord, Pi.single_apply]
  simp only [eq_comm (a := j)]
  ring

theorem dz_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dz j (fun w ↦ coneForm Q w J) z = 0 := by
  have h : (fun w ↦ coneForm Q w J) = fun w : Fin n → ℂ ↦
      ∑ k ∈ Jᶜ, (sgn k J * basisForm Q (insert k J)) * conj (w k) := by
    ext w; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hd : ∀ k : Fin n, DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k)) z := fun k ↦
    (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℂ) k)).differentiable one_ne_zero z
  rw [h, dz_sum _ fun k _ ↦ (hd k).const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [dz_const_mul _ (hd k), dz_conj_coord, mul_zero]

theorem dz_wedge_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dz j (fun w ↦ wedge w (coneForm Q w) J) z = wedge (Pi.single j 1) (coneForm Q z) J := by
  have hd : ∀ k, DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ w k) z := fun k ↦
    (contDiff_apply ℝ (fun _ ↦ ℂ) k).differentiable one_ne_zero z
  have hc : ∀ K, DifferentiableAt ℝ (fun w ↦ coneForm Q w K) z := fun K ↦
    (contDiff_coneForm Q K).differentiable (by simp) z
  unfold wedge
  rw [dz_sum _ fun k _ ↦ ((hd k).const_mul _).fun_mul (hc _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dz_mul ((hd k).const_mul _) (hc _), dz_const_mul _ (hd k), dz_coneForm, dz_coord,
    Pi.single_apply]
  simp only [eq_comm (a := j)]
  ring

/-! ### `∂̄` and `∂̄*_α` -/

theorem dbar_radialForm (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (hz : z ∈ dom (rhoBall n))
    (J : Finset (Fin n)) : dbar (radialForm F Q) J z = radialDbar F Q J z := by
  have hd := (hF.contDiffAt (isOpen_Ioo.mem_nhds (one_add_rhoBall_mem' hz))).differentiableAt
    (by simp)
  have hd' : DifferentiableAt ℝ (fun w ↦ (F (1 + rhoBall n w) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hd.comp z
      ((contDiff_rhoBall'.differentiable (by simp) z).const_add 1))
  have hc : ∀ K, DifferentiableAt ℝ (fun w ↦ coneForm Q w K) z := fun K ↦
    (contDiff_coneForm Q K).differentiable (by simp) z
  have hJ : (#J : ℂ) * basisForm Q J = #Q * basisForm Q J := by
    by_cases h : J = Q
    · rw [h]
    · rw [basisForm, Pi.single_eq_of_ne h, mul_zero, mul_zero]
  rw [radialDbar, ← hJ, ← sum_sgn_mul_contract_single, wedge, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, dbar]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold radialForm
  rw [dzbar_mul hd' (hc _), dzbar_radial hd, dzbar_coneForm]
  ring

theorem dz_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (hz : z ∈ dom (rhoBall n))
    (K : Finset (Fin n)) (j : Fin n) : dz j (radialDbar F Q K) z =
      deriv (deriv F) (1 + rhoBall n z) * conj (z j) * wedge z (coneForm Q z) K +
        deriv F (1 + rhoBall n z) * wedge (Pi.single j 1) (coneForm Q z) K +
          deriv F (1 + rhoBall n z) * conj (z j) * (#Q * basisForm Q K) := by
  have hm := isOpen_Ioo.mem_nhds (one_add_rhoBall_mem' hz)
  have hd := (hF.contDiffAt hm).differentiableAt (by simp)
  have hd1 := ((hF.deriv_of_isOpen isOpen_Ioo (m := ∞) le_rfl).contDiffAt hm).differentiableAt
    (by simp)
  have hr := (contDiff_rhoBall'.differentiable (n := ∞) (by simp) z).const_add 1
  have h0 : DifferentiableAt ℝ (fun w ↦ (F (1 + rhoBall n w) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hd.comp z hr)
  have h1 : DifferentiableAt ℝ (fun w ↦ ((deriv F (1 + rhoBall n w) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (DifferentiableAt.comp (g := deriv F) z hd1 hr)
  have hw := (contDiff_wedge_coneForm Q K).differentiable (by simp) z
  unfold radialDbar
  rw [dz_add (h1.fun_mul hw) (h0.mul_const _), dz_mul h1 hw, dz_mul h0 (differentiableAt_const _),
    dz_const, dz_radial hd1, dz_radial hd, dz_wedge_coneForm]
  ring

/-- `∂̄*_α∂̄(F(s)u₀)` vanishes when `F` solves the hypergeometric equation. -/
theorem dbarStarBall_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1))
    (ode : ∀ s ∈ Ioo (-1 : ℝ) 1, s * (1 - s) * deriv (deriv F) s +
      ((n + 1) - (n + 1 + α) * s) * deriv F s = #Q * (α + n - #Q) * F s)
    (hz : z ∈ dom (rhoBall n)) (J : Finset (Fin n)) :
    dbarStarBall α (radialDbar F Q) J z = 0 := by
  have hode := ode _ (one_add_rhoBall_mem' hz)
  set s : ℝ := 1 + rhoBall n z
  set m : ℂ := α + n - (#J + 1)
  set u := coneForm Q z
  have c1 : ∑ j ∈ Jᶜ, sgn j J * conj (z j) * wedge z u (insert j J) = s * u J :=
    congrFun (contract_wedge_coneForm Q z) J
  have c2 := sum_contract_wedge_single u J
  have c3 : ∑ j ∈ Jᶜ, sgn j J * conj (z j) * basisForm Q (insert j J) = u J := rfl
  have e : ∀ K, ∑ k, z k * dz k (radialDbar F Q K) z = deriv (deriv F) s * s * wedge z u K +
      deriv F s * wedge z u K + deriv F s * s * (#Q * basisForm Q K) := fun K ↦ by
    have w1 : wedge z u K = ∑ k, z k * wedge (Pi.single k 1) u K := by
      conv_lhs => rw [wedge_eq_sum]
      simp
    have w2 : (s : ℂ) = ∑ k, conj (z k) * z k := (sum_conj_mul_self z).symm
    conv_rhs => rw [show ((deriv F s : ℝ) : ℂ) * wedge z u K =
      deriv F s * ∑ k, z k * wedge (Pi.single k 1) u K by rw [← w1], w2]
    simp only [dz_radialDbar hF hz, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have main : dbarStarBall α (radialDbar F Q) J z =
      -(deriv (deriv F) s * (s * u J) + deriv F s * ((n - #J) * u J) +
        deriv F s * #Q * u J) + (deriv (deriv F) s * s + deriv F s + m * deriv F s) * (s * u J) +
          (deriv F s * s + m * F s) * #Q * u J := by
    rw [← c1, ← c2, ← c3, dbarStarBall]
    simp only [e]
    simp only [dz_radialDbar hF hz, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [radialDbar, show 1 + rhoBall n z = s from rfl, show coneForm Q z = u from rfl, m]
    ring
  rw [main]
  by_cases h : #J + 1 = #Q
  · have h' : (#Q : ℂ) = #J + 1 := by rw [← h]; push_cast; rfl
    have hodeC : (s : ℂ) * (1 - s) * deriv (deriv F) s +
        ((n + 1) - (n + 1 + α) * s) * deriv F s = #Q * (α + n - #Q) * F s := by
      exact_mod_cast hode
    rw [h'] at hodeC ⊢
    simp only [m]
    linear_combination -u J * hodeC
  · have : u J = 0 := coneForm_eq_zero h
    simp [this]

end CH
