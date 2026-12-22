/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.HilbertComplex.Canonical
public import CanonicalHomotopy.UpDown.AdjointM
public import CanonicalHomotopy.UpDown.FibreIntegral

/-!
# Up and down in dimension

Proposition 4.1 (ii)–(v) and Theorem 4.3; see `blueprint/M09_UpDown.md`, sections 6 and 7.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u : Form n}

/-! ## Coefficients of lifts -/

theorem lift_lowSet (f : Form n) (I : Finset (Fin n)) :
    lift f (lowSet I) = fun x ↦ f I (Fin.init x) := by
  ext x
  simp [lift]

theorem lift_insert_last (f : Form n) (I : Finset (Fin n)) :
    lift f (insert (Fin.last n) (lowSet I)) = 0 := by
  ext x
  simp [lift]

theorem lift_zero : lift (0 : Form n) = 0 := by
  ext J x
  simp [lift]

theorem lift_sub (f g : Form n) : lift (f - g) = lift f - lift g := by
  ext J x
  simp only [lift, Pi.sub_apply]
  split_ifs <;> simp

/-! ## Proposition 4.1 (ii) -/

/-- **Proposition 4.1 (ii)**, for forms of `L²_α`; it holds for every `α`. -/
theorem prop41_ii (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IsWeakDbar (dom (rhoUp ρ)) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g := by
  have hLf := hf.locallyIntegrableOn hρ
  have hLg := hg.locallyIntegrableOn hρ
  -- the identity for `J = I` is the identity for `push φ`
  have key : ∀ (φ : (Fin (n + 1) → ℂ) → ℂ), IsTest (dom (rhoUp ρ)) φ → ∀ I : Finset (Fin n),
      ((∫ x in dom (rhoUp ρ), lift g (lowSet I) x * φ x = -∑ j ∈ lowSet I, sgn j (lowSet I) *
        ∫ x in dom (rhoUp ρ), lift f ((lowSet I).erase j) x * dzbar j φ x) ↔
      ∫ z in dom ρ, g I z * push φ z = -∑ j ∈ I, sgn j I *
        ∫ z in dom ρ, f (I.erase j) z * dzbar j (push φ) z) := by
    intro φ hφ I
    have h1 : ∑ j ∈ lowSet I, sgn j (lowSet I) *
        ∫ x in dom (rhoUp ρ), lift f ((lowSet I).erase j) x * dzbar j φ x =
        ∑ j ∈ I, sgn j I * ∫ z in dom ρ, f (I.erase j) z * dzbar j (push φ) z := by
      rw [show lowSet I = I.map Fin.castSuccEmb from rfl, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← push_dzbar_castSucc hφ.1 hφ.2.1 j, ← setIntegral_rhoUp_mul hρ (hLf _) (hφ.dzbar _)]
      refine congrArg₂ _ (sgn_castSucc_lowSet j I) ?_
      rw [show (I.map Fin.castSuccEmb).erase (Fin.castSuccEmb j) = lowSet (I.erase j) from
        lowSet_erase I j, lift_lowSet]
      rfl
    rw [h1, lift_lowSet, setIntegral_rhoUp_mul hρ (hLg _) hφ]
  constructor
  · intro h ψ hψ I
    obtain ⟨φ, hφ, rfl⟩ := exists_push_eq hρ hψ
    exact (key φ hφ I).1 (h φ hφ _)
  · intro h φ hφ J
    obtain ⟨I, rfl | rfl⟩ := finset_up_cases J
    · exact (key φ hφ I).2 (h _ (isTest_push hφ) I)
    · have h1 := setIntegral_rhoUp_mul hρ (hLf I) (hφ.dzbar (Fin.last n))
      rw [push_dzbar_last hφ.1 hφ.2.1] at h1
      rw [Finset.sum_insert (last_notMem_lowSet I), Finset.erase_insert (last_notMem_lowSet I),
        lift_insert_last, lift_lowSet, h1, show lowSet I = I.map Fin.castSuccEmb from rfl,
        Finset.sum_map, Finset.sum_eq_zero]
      · simp
      · intro j _
        rw [show (insert (Fin.last n) (I.map Fin.castSuccEmb)).erase (Fin.castSuccEmb j) =
          insert (Fin.last n) (lowSet (I.erase j)) from insert_last_erase I j, lift_insert_last]
        simp

/-! ## Proposition 4.1 (iii) -/

theorem gradVec_rhoUp_castSucc (hρ : IsDefining ρ) {x : Fin (n + 1) → ℂ}
    (hx : Fin.init x ∈ closure (dom ρ)) (j : Fin n) :
    gradVec (rhoUp ρ) x (Fin.castSucc j) = gradVec ρ (Fin.init x) j := by
  simp [gradVec, betaMatrix_rhoUp_inv hρ hx, Fin.sum_univ_castSucc, dbarRho_rhoUp_castSucc hρ]

theorem sum_compl_eq {m : ℕ} (K : Finset (Fin m)) (F : Fin m → ℂ) :
    ∑ j ∈ Kᶜ, F j = ∑ j, if j ∈ K then 0 else F j := by
  have h : ∀ j, (if j ∈ K then 0 else F j) = if j ∈ Kᶜ then F j else 0 := by
    intro j
    by_cases hj : j ∈ K <;> simp [hj]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter]

theorem dbarStar_apply {m : ℕ} (r : (Fin m → ℂ) → ℝ) (a : ℝ) (h : Form m) (J : Finset (Fin m))
    (z : Fin m → ℂ) : dbarStar r a h J z =
      ∑ j ∈ Jᶜ, sgn j J * (-∑ k, ((betaMatrix r z)⁻¹ j k -
        gradVec r z j * conj (gradVec r z k) / bigB r z) * dz k (h (insert j J)) z +
      (a + m - (#J + 1)) / bigB r z * gradVec r z j * h (insert j J) z) := rfl

/-- **Proposition 4.1 (iii)** without regularity of `f`. -/
theorem lift_dbarStar (hρ : IsDefining ρ) (f : Form n) (J : Finset (Fin (n + 1)))
    {x : Fin (n + 1) → ℂ} (hx : x ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J x = dbarStar (rhoUp ρ) (α - 1) (lift f) J x := by
  have hz : Fin.init x ∈ closure (dom ρ) := init_mem_closure_dom (subset_closure hx)
  have h0 : ∀ (k : Fin (n + 1)) (y : Fin (n + 1) → ℂ), dz k (0 : (Fin (n + 1) → ℂ) → ℂ) y = 0 := by
    intro k y
    simp [dz]
  obtain ⟨I, rfl | rfl⟩ := finset_up_cases J
  · rw [lift_lowSet, dbarStar_apply (rhoUp ρ)]
    change dbarStar ρ α f I (Fin.init x) = _
    rw [dbarStar_apply, sum_compl_eq, sum_compl_eq,
      Fin.sum_univ_castSucc, ite_eq_right (last_notMem_lowSet I), lift_insert_last]
    simp only [h0, castSucc_mem_lowSet, lowSet_insert, lift_lowSet, sgn_castSucc_lowSet,
      Fin.sum_univ_castSucc, dz_comp_init, dz_last_comp_init, betaMatrix_rhoUp_inv hρ hz,
      blockUp_castSucc, gradVec_rhoUp_castSucc hρ hz, bigB_rhoUp hρ hz, card_lowSet, mul_zero,
      Finset.sum_const_zero, neg_zero, add_zero, Pi.zero_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    split_ifs
    · rfl
    · ring
  · rw [lift_insert_last, dbarStar_apply, Finset.sum_eq_zero]
    · rfl
    · intro j _
      have h : lift f (insert j (insert (Fin.last n) (lowSet I))) = 0 := by
        ext y
        simp [lift]
      simp [h, h0]

/-- **Proposition 4.1 (iii)**. -/
theorem prop41_iii (hρ : IsDefining ρ) (f : Form n) (J : Finset (Fin (n + 1)))
    {z : Fin (n + 1) → ℂ} (hz : z ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J z = dbarStar (rhoUp ρ) (α - 1) (lift f) J z :=
  lift_dbarStar hρ f J hz

/-! ## Proposition 4.1 (iv), (v) and Theorem 4.3 -/

theorem isClosedL2_lift_iff (hρ : IsDefining ρ) (hα : 1 < α) :
    IsClosedL2 (rhoUp ρ) (α - 1) (lift f) ↔ IsClosedL2 ρ α f := by
  rw [IsClosedL2, IsClosedL2, prop41_i_mem hρ hα]
  refine and_congr_right fun hf ↦ ?_
  rw [← prop41_ii hρ hf MemL2.zero, lift_zero]

/-- The lift of a test form is smooth up to the boundary of `D̃`. -/
theorem smoothUpTo_lift (hf : ∀ J, ContDiff ℝ ∞ (f J)) : SmoothUpTo (rhoUp ρ) (lift f) := by
  intro J
  obtain ⟨I, rfl | rfl⟩ := finset_up_cases J
  · rw [lift_lowSet]
    exact ((hf I).comp (initL n).contDiff).contDiffOn
  · rw [lift_insert_last]
    exact contDiff_const.contDiffOn

/-- `M` maps `𝒦_{α-1}(D̃)` into `𝒦_α(D)`. -/
theorem isClosedL2_opM (hρ : IsDefining ρ) (hα : 1 < α) {g : Form (n + 1)}
    (hg : IsClosedL2 (rhoUp ρ) (α - 1) g) : IsClosedL2 ρ α (opM ρ α g) := by
  have h0 : 0 < α := by linarith
  have hM := memL2_opM hρ hα hg.1
  refine ⟨hM, (isWeakDbar_iff_ip hρ h0 hM MemL2.zero).2 fun φ hφ ↦ ?_⟩
  have hφ2 : MemL2 ρ α (dbarStar ρ α φ) := MemL2.of_isTest hρ (isTest_dbarStar hρ hφ)
  have h1 := prop36 (α := α - 1) hρ.rhoUp (by linarith)
    (smoothUpTo_lift (ρ := ρ) fun J ↦ (hφ J).1)
  have h2 := h1.2.2 g 0 hg.1 MemL2.zero hg.2
  have h3 : ip (rhoUp ρ) (α - 1) g (lift (dbarStar ρ α φ)) = 0 := by
    have hD : MeasurableSet (dom (rhoUp ρ)) := measurableSet_dom hρ.rhoUp
    rw [ip_congr_ae (g' := dbarStar (rhoUp ρ) (α - 1) (lift φ)) (fun _ ↦ .rfl) fun J ↦ ?_, h2]
    · simpa using ip_smul_left (0 : ℂ) (0 : Form (n + 1)) (lift φ)
    · filter_upwards [ae_restrict_mem hD] with x hx
      exact lift_dbarStar hρ φ J hx
  have h4 := (prop54 hρ hα hφ2 hg.1).2
  rw [← ip_conj_symm hρ.rhoUp, h3, map_zero] at h4
  rw [← ip_conj_symm hρ (dbarStar ρ α φ), ← h4, map_zero]
  simpa using ip_smul_left (0 : ℂ) (0 : Form n) φ

/-- **Proposition 4.1 (iv)**, for `α > 1`. The case `α = 1` of the paper concerns `∂̄_b`. -/
theorem prop41_iv (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCoclosedL2 (rhoUp ρ) (α - 1) (lift f) ↔ IsCoclosedL2 ρ α f := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(prop41_i_mem hρ hα).1 h1, fun g hg ↦ ?_⟩
    rw [← ip_lift_lift hρ hα]
    exact h2 _ ((isClosedL2_lift_iff hρ hα).2 hg)
  · rintro ⟨h1, h2⟩
    refine ⟨(prop41_i_mem hρ hα).2 h1, fun g hg ↦ ?_⟩
    rw [(prop54 hρ hα h1 hg.1).2]
    exact h2 _ (isClosedL2_opM hρ hα hg)

/-- **Theorem 4.3** and **Proposition 4.1 (v)**, the projection on the `∂̄`-closed forms, for `α >
1`. -/
theorem theorem43_proj (hρ : IsDefining ρ) (hα : 1 < α) :
    IsProj (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsProj ρ α f u := by
  rw [IsProj, IsProj, prop41_i_mem hρ hα, isClosedL2_lift_iff hρ hα, ← lift_sub,
    prop41_iv hρ hα]

theorem lift_empty_eq_zero_iff : lift f ∅ = 0 ↔ f ∅ = 0 := by
  have h : lift f ∅ = fun x ↦ f ∅ (Fin.init x) := lift_lowSet f ∅
  rw [h]
  refine ⟨fun h ↦ funext fun z ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  simpa using congrFun h (Fin.snoc z 0)

/-- **Theorem 4.3**, the operator `K_α`, for `α > 1`. The case `α = 1` of the paper concerns `∂̄_b`.
-/
theorem theorem43_canonical (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCanonical (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsCanonical ρ α f u := by
  rw [IsCanonical, IsCanonical, prop41_iv hρ hα, lift_empty_eq_zero_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hu ↦ ⟨?_, ?_⟩
  · rintro ⟨p', hp', hup⟩
    have hf := (prop41_i_mem hρ hα).1 hp'.1
    obtain ⟨p, hp⟩ := exists_isProj hρ (by linarith) hf
    have h := ((theorem43_proj hρ hα).2 hp).ae_eq hρ.rhoUp (by linarith) hp'
    exact ⟨p, hp, (prop41_ii hρ hu.1 hp.2.1.1).1
      (hup.congr_ae (fun _ ↦ .rfl) fun J ↦ (h J).symm)⟩
  · rintro ⟨p, hp, hup⟩
    exact ⟨lift p, (theorem43_proj hρ hα).2 hp, (prop41_ii hρ hu.1 hp.2.1.1).2 hup⟩

end CH
