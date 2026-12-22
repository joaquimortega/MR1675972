/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Fibre

/-!
# Proposition 4.2: invariant forms

The forms `f ∈ L²_1(D)` correspond to the invariant forms in `L²_b(∂D̃)`; see
`blueprint/M12_Boundary.md`, section 10.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


variable {F : Form (n + 1)}

private theorem inv_measurePreserving (hρ : IsDefining ρ) {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun q : (Fin n → ℂ) × ℂ ↦ (q.1, c * q.2)) (fibProd ρ) (fibProd ρ) := by
  have : IsFiniteMeasure (volume.restrict (dom ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_dom_lt_top hρ⟩
  exact (MeasurePreserving.id _).prod (measurePreserving_mul_circleMeasure hc)

theorem fibreForm_rotPull (c : ℂ) (F : Form (n + 1)) (z : Fin n → ℂ) (τ : ℂ) :
    fibreForm ρ (rotPull c F) z τ = fibreForm ρ F z (c * τ) := by
  have h (J : Finset (Fin (n + 1))) : rotPull c F J (Fin.snoc z ((√(-ρ z) : ℂ) * τ)) =
      (if Fin.last n ∈ J then conj c else 1) *
        F J (Fin.snoc z ((√(-ρ z) : ℂ) * (c * τ))) := by
    simp only [rotPull, Fin.init_snoc, Fin.snoc_last, mul_left_comm c]
  have h1 (J : Finset (Fin n)) : Fin.last n ∉ J.map Fin.castSuccEmb := last_notMem_lowSet J
  have h2 : (fun I : Finset (Fin n) ↦ (-1) ^ #I * rotPull c F
      (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z ((√(-ρ z) : ℂ) * τ))) =
      conj c • fun I : Finset (Fin n) ↦ (-1) ^ #I *
        F (insert (Fin.last n) (I.map Fin.castSuccEmb))
          (Fin.snoc z ((√(-ρ z) : ℂ) * (c * τ))) := by
    funext I
    rw [h, ite_eq_left (mem_insert_self _ _), Pi.smul_apply, smul_eq_mul]
    ring
  funext J
  simp only [fibreForm]
  rw [h2, wedge_smul, h, ite_eq_right (h1 J), one_mul, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem isRotInvariant_lift (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : IsRotInvariant ρ (lift f) := by
  intro c _
  have h : rotPull c (lift f) = lift f := by
    funext J x
    by_cases hJ : Fin.last n ∈ J <;> simp [rotPull, lift, hJ]
  rw [h]
  exact Eventually.of_forall fun _ ↦ rfl

/-- An invariant form is `f̃|_b` with `f = MF`. -/
theorem IsRotInvariant.tangEq (hρ : IsDefining ρ) (hF : MemL2B (rhoUp ρ) F)
    (h : IsRotInvariant ρ F) : TangEq (rhoUp ρ) F (lift (opMB ρ F)) := by
  rw [tangEq_rhoUp_iff hρ]
  simp only [fibreForm_lift]
  set m : (Fin n → ℂ) × ℂ → Finset (Fin n) → ℂ := fun q ↦ fibreForm ρ F q.1 q.2
  have hmm : AEMeasurable m (fibProd ρ) :=
    AEMeasurable.of_eval fun J ↦ (((memL2B_rhoUp_iff hρ).1 hF).1 J).aemeasurable
  obtain ⟨m₁, hm₁, he⟩ := hmm
  have := isFiniteMeasure_fibProd hρ
  have hinv : ∀ᵐ c ∂circleMeasure, ∀ᵐ q ∂fibProd ρ, m₁ (q.1, c * q.2) = m₁ q := by
    filter_upwards [ae_norm_circleMeasure] with c hc
    have h1 := (tangEq_rhoUp_iff hρ).1 (h c hc)
    simp only [fibreForm_rotPull] at h1
    have h2 := (inv_measurePreserving hρ hc).quasiMeasurePreserving.ae he
    filter_upwards [h1, h2, he] with q h1 h2 h3
    rw [← h2, ← h3]
    exact h1
  have hs : MeasurableSet {p : ℂ × ((Fin n → ℂ) × ℂ) | m₁ (p.2.1, p.1 * p.2.2) = m₁ p.2} :=
    measurableSet_eq_fun (hm₁.comp (by fun_prop)) (hm₁.comp measurable_snd)
  have hsw := (Measure.ae_ae_comm hs).1 hinv
  have hfst : ∀ᵐ q ∂fibProd ρ, ∀ᵐ τ ∂circleMeasure, m (q.1, τ) = m₁ (q.1, τ) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod he)
  filter_upwards [hsw, hfst, he, ae_mem_fibProd hρ] with q h1 h2 h3 hq
  funext J
  change m q J = opMB ρ F J q.1
  have hτ : q.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hq.2])
  calc m q J = ∫ _, m₁ q J ∂circleMeasure := by rw [h3]; simp
    _ = ∫ c, m₁ (q.1, q.2 * c) J ∂circleMeasure := by
      refine integral_congr_ae (h1.mono fun c hc ↦ ?_)
      change m₁ q J = m₁ (q.1, q.2 * c) J
      rw [mul_comm, hc]
    _ = ∫ c, m₁ (q.1, c) J ∂circleMeasure :=
      (measurePreserving_mul_circleMeasure hq.2).integral_comp
        (measurableEmbedding_mulLeft₀ hτ) fun c ↦ m₁ (q.1, c) J
    _ = opMB ρ F J q.1 := by
      rw [opMB_eq]
      exact integral_congr_ae (h2.mono fun τ h ↦ congrFun h.symm J)

/-- **Proposition 4.2**, the correspondence: `f ↦ f̃|_b` is a bijection of `L²_1(D)` onto the
invariant forms of `L²_b(∂D̃)`. Uniqueness of `f` is `tangEq_lift_iff`. -/
theorem prop42 (hρ : IsDefining ρ) :
    MemL2B (rhoUp ρ) F ∧ IsRotInvariant ρ F ↔
      ∃ f, MemL2 ρ 1 f ∧ TangEq (rhoUp ρ) F (lift f) := by
  constructor
  · rintro ⟨hF, h⟩
    exact ⟨_, memL2_opMB hρ hF, h.tangEq hρ hF⟩
  · rintro ⟨f, hf, h⟩
    have h' : TangEq (rhoUp ρ) (lift f) F := Filter.EventuallyEq.symm h
    refine ⟨h'.memL2B ((prop41_i_mem_one hρ).2 hf), fun c hc ↦ ?_⟩
    rw [tangEq_rhoUp_iff hρ]
    have h1 := (tangEq_rhoUp_iff hρ).1 h
    simp only [fibreForm_lift] at h1
    have h2 := (inv_measurePreserving hρ hc).quasiMeasurePreserving.ae h1
    filter_upwards [h1, h2] with q h1 h2
    rw [fibreForm_rotPull, h1]
    exact h2

end CH
