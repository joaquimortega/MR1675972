/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.InteriorKernel.Fibre

/-!
# The kernel (5.3) for `α > 1`

The values of the canonical solution in the ball are boundary values of the canonical solution
for the lifted form on the ball of `ℂⁿ⁺¹`, with the weight `α - 1`.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate Real

namespace CH.Kernel

variable {n q : ℕ} {α : ℝ} {f u : Form n} {z ζ : Fin n → ℂ}

theorem nsq_init_le (x : Fin (n + 1) → ℂ) : nsq (Fin.init x : Fin n → ℂ) ≤ nsq x := by
  rw [nsq, nsq, Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (by positivity)

theorem continuousOn_lift (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1})
    (K : Finset (Fin (n + 1))) : ContinuousOn (lift u K) {ζ | nsq ζ ≤ 1} := by
  unfold lift
  by_cases h : Fin.last n ∈ K
  · simp only [h, ite_true]
    exact continuousOn_const
  · simp only [h, ite_false]
    refine (hu _).comp (Continuous.continuousOn ?_) fun x hx ↦ (nsq_init_le x).trans hx
    exact continuous_pi fun j ↦ continuous_apply _

theorem norm_lift_le {M : ℝ} (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (K : Finset (Fin (n + 1))) : ∀ ζ ∈ dom (rhoBall (n + 1)), ‖lift f K ζ‖ ≤ |M| := by
  intro ζ hζ
  unfold lift
  split_ifs
  · simp
  · exact (hf _ _ (mem_dom_iff.2 ((nsq_init_le ζ).trans_lt (mem_dom_iff.1 hζ)))).trans
      (le_abs_self M)

/-- The boundary kernel has integrable density against bounded forms. -/
theorem integrableOn_density_kappa (hα : 0 < α) {M : ℝ}
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M) (hz : nsq z = 1)
    (T : Finset (Fin n) → ℂ) :
    IntegrableOn (density (rhoBall n) α f (kappa α q z T)) (dom (rhoBall n)) := by
  set c : ℝ := Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α)
  have hc : (c : ℂ) ≠ 0 := by
    have : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos hα))
    exact_mod_cast this.ne'
  refine ((integrableOn_kInt (q := q) hα hm hf hz T).const_mul (c : ℂ)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_dom] with ζ hζ
  have h1 : (fun J ↦ kappa α q z T J ζ) =
      (cst n α q * scalarG (expM n α q) (q + 1) z ζ) • wedge z T := by
    ext J; rfl
  rw [kInt, ← ballInner_smul, ← h1, ← const_mul_density f (kappa α q z T) hζ,
    inv_mul_cancel_left₀ hc]

/-- A coclosed form with continuous coefficients has no component of top degree. -/
theorem coclosed_top (hα : 0 < α) (hu : IsCoclosedL2 (rhoBall n) α u)
    (hc : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) :
    u Finset.univ z = 0 := by
  have hρ := isDefining_rhoBall n
  have hd := hu.1.degPart hρ n
  have hcl : IsClosedL2 (rhoBall n) α (degPart n u) := by
    refine ⟨hd, fun φ _ J ↦ ?_⟩
    have h : ∀ j ∈ J, degPart n u (J.erase j) = 0 := fun j hj ↦ by
      have h1 := card_erase_add_one hj
      have h2 := (card_le_univ J).trans_eq (Fintype.card_fin n)
      rw [degPart, ite_eq_right (by omega)]
    rw [sum_eq_zero fun j hj ↦ by simp [h j hj]]
    simp
  have h1 : ip (rhoBall n) α (degPart n u) (degPart n u) = 0 := by
    have h2 : degPart n (degPart n u) = degPart n u := by
      ext J : 1
      by_cases h : #J = n <;> simp [degPart, h]
    rw [ip_degPart_left, h2]
    exact hu.2 _ hcl
  have h3 := ae_eq_zero_of_ip_self hρ hα hd h1 Finset.univ
  have h4 : degPart n u Finset.univ = u Finset.univ := by simp [degPart]
  rw [h4] at h3
  exact Measure.eqOn_open_of_ae_eq h3 isOpen_dom ((hc _).mono dom_subset) continuousOn_const
    (mem_dom_iff.2 hz)

/-- **The kernel (5.3) for `α > 1`**: the values of the canonical solution. -/
theorem canonical_eq_opKInt (hα : 1 < α) (h : IsCanonical (rhoBall n) α f u) {M : ℝ}
    (hf : ∀ J, ∀ ζ ∈ dom (rhoBall n), ‖f J ζ‖ ≤ M)
    (hu : ∀ J, ContinuousOn (u J) {ζ | nsq ζ ≤ 1}) (hz : nsq z < 1) (J : Finset (Fin n)) :
    u J z = opKInt α f J z := by
  by_cases hJu : J = Finset.univ
  · rw [opKInt, ite_eq_left hJu, hJu]
    exact coclosed_top (by linarith) h.2.1 hu hz
  have hJ : #J < n := by
    have h1 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hJu)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  have hρ := isDefining_rhoBall n
  have hα1 : 0 < α - 1 := by linarith
  have hw : (√(1 - nsq z) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have hup := (theorem43_canonical hρ hα).2 h
  rw [rhoUp_rhoBall] at hup
  have hm := hup.2.2.choose_spec.1.1.aestronglyMeasurable
  have h1 := wedge_boundary_eq hα1 hup (norm_lift_le hf) (continuousOn_lift hu)
    (nsq_upPt hz.le) (card_insert_last J)
  have h2 : wedge (upPt z) (lift u · (upPt z)) (insert (Fin.last n) (lowSet J)) =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * u J z := by
    have h3 := topPart_wedge (upPt z) (lift u · (upPt z)) J
    rw [topPart_lift, lowPart_lift, init_upPt] at h3
    have h4 : wedge z (0 : Finset (Fin n) → ℂ) J = 0 := by simp [wedge]
    rw [h4, add_zero] at h3
    simpa [topPart, upPt] using h3
  have h5 : ip (rhoBall (n + 1)) (α - 1) (lift f) (kUp α z J) =
      ip (rhoBall n) α f (opM (rhoBall n) α (kUp α z J)) := by
    rw [← rhoUp_rhoBall]
    refine ip_lift_eq_ip_opM_of_integrable hρ hα ?_ ?_
    · rw [rhoUp_rhoBall]
      exact integrableOn_density_kappa hα1 hm (norm_lift_le hf) (nsq_upPt hz.le) _
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h6 : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ≠ z :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton z))
      filter_upwards [h6, ae_restrict_mem measurableSet_dom] with ζ hζz hζ I
      exact integrable_fibreForm_kUp hα hz (mem_dom_iff.1 hζ) hζz J I
  have h7 : ip (rhoBall n) α f (opM (rhoBall n) α (kUp α z J)) =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * opKInt α f J z := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h6 : ∀ᵐ ζ ∂volume.restrict (dom (rhoBall n)), ζ ≠ z :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton z))
    have h8 : conj ((-1) ^ #J * (√(1 - nsq z) : ℂ)) = (-1) ^ #J * (√(1 - nsq z) : ℂ) := by
      simp
    rw [opKInt, ite_eq_right hJu, pairing, ← h8, ← ip_smul_right]
    refine ip_congr_ae (fun _ ↦ .rfl) fun I ↦ ?_
    filter_upwards [h6, ae_restrict_mem measurableSet_dom] with ζ hζz hζ
    exact opM_kUp hα hz (mem_dom_iff.1 hζ) hζz hJ I
  have h9 : (-1) ^ #J * (√(1 - nsq z) : ℂ) * u J z =
      (-1) ^ #J * (√(1 - nsq z) : ℂ) * opKInt α f J z := by
    rw [← h2, ← h7, ← h5, h1]
    rfl
  exact mul_left_cancel₀ (mul_ne_zero (by simp) hw) h9

end CH.Kernel
