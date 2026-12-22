/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Weak
public import CanonicalHomotopy.UpDown

/-!
# Proposition 4.1 (iii)–(v) and Theorem 4.3 for `α = 1`

See `blueprint/M12_Boundary.md`, section 9.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


theorem isClosedB_lift_iff (hρ : IsDefining ρ) :
    IsClosedB (rhoUp ρ) (lift f) ↔ IsClosedL2 ρ 1 f := by
  rw [IsClosedB, IsClosedL2, prop41_i_mem_one hρ]
  refine and_congr_right fun hf ↦ ?_
  rw [← prop41_ii_one hρ hf MemL2.zero, lift_zero]

theorem isClosedL2_opMB (hρ : IsDefining ρ) {F : Form (n + 1)} (hF : IsClosedB (rhoUp ρ) F) :
    IsClosedL2 ρ 1 (opMB ρ F) := by
  have h := isWeakDbar_opMB hρ hF.1 MemL2B.zero hF.2
  have h0 : opMB ρ (0 : Form (n + 1)) = 0 := by rw [← lift_zero, opMB_lift]
  rw [h0] at h
  exact ⟨memL2_opMB hρ hF.1, h⟩

/-- `f ∈ Dom ∂̄*_1`, `∂̄*_1 f = g` if and only if `f̃|_b ∈ Dom ∂̄*_b`, `∂̄*_b f̃|_b = g̃|_b`. -/
theorem isAdjointDbarB_lift_iff (hρ : IsDefining ρ) :
    IsAdjointDbarB (rhoUp ρ) (lift f) (lift g) ↔ IsAdjointDbar ρ 1 f g := by
  rw [IsAdjointDbarB, IsAdjointDbar, prop41_i_mem_one hρ, prop41_i_mem_one hρ]
  refine and_congr_right fun hf ↦ and_congr_right fun hg ↦ ⟨fun h u v hu hv huv ↦ ?_,
    fun h U V hU hV hUV ↦ ?_⟩
  · rw [← prop41_i_one hρ, ← prop41_i_one hρ]
    exact h _ _ ((prop41_i_mem_one hρ).2 hu) ((prop41_i_mem_one hρ).2 hv)
      ((prop41_ii_one hρ hu hv).2 huv)
  · rw [← ipB_conj_symm hρ.rhoUp (lift g), ipB_lift_eq_ip_opMB hρ hg hU, ip_conj_symm hρ,
      h _ _ (memL2_opMB hρ hU) (memL2_opMB hρ hV) (isWeakDbar_opMB hρ hU hV hUV),
      ← ip_conj_symm hρ f, ← ipB_lift_eq_ip_opMB hρ hf hV, ipB_conj_symm hρ.rhoUp]

/-- **Proposition 4.1 (iii)** for `α = 1`: `(∂̄*_1 f)~|_b = ∂̄*_b f̃|_b` for `f ∈ 𝓔_*`. -/
theorem prop41_iii_one (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    IsAdjointDbarB (rhoUp ρ) (lift f) (lift (dbarStar ρ 1 f)) := by
  exact (isAdjointDbarB_lift_iff hρ).2 (prop36 hρ one_pos hf)

/-- **Proposition 4.1 (iv)** for `α = 1`. -/
theorem prop41_iv_one (hρ : IsDefining ρ) :
    IsCoclosedB (rhoUp ρ) (lift f) ↔ IsCoclosedL2 ρ 1 f := by
  rw [IsCoclosedB, IsCoclosedL2, prop41_i_mem_one hρ]
  refine and_congr_right fun hf ↦ ⟨fun h g hg ↦ ?_, fun h G hG ↦ ?_⟩
  · rw [← prop41_i_one hρ]
    exact h _ ((isClosedB_lift_iff hρ).2 hg)
  · rw [ipB_lift_eq_ip_opMB hρ hf hG.1]
    exact h _ (isClosedL2_opMB hρ hG)

/-- **Proposition 4.1 (v)** and **Theorem 4.3** for `P_1`, `α = 1`. -/
theorem theorem43_proj_one (hρ : IsDefining ρ) :
    IsProjB (rhoUp ρ) (lift f) (lift u) ↔ IsProj ρ 1 f u := by
  rw [IsProjB, IsProj, ← lift_sub, prop41_i_mem_one hρ, isClosedB_lift_iff hρ,
    prop41_iv_one hρ]

/-- `(K_1 f)~|_b = K_b f̃|_b`; no hypothesis of solvability is needed in this direction. -/
theorem isCanonicalB_lift (hρ : IsDefining ρ) (h : IsCanonical ρ 1 f u) :
    IsCanonicalB (rhoUp ρ) (lift f) (lift u) := by
  obtain ⟨-, hu, p, ⟨hf, hp, hfp⟩, hup⟩ := h
  have hs : lift f - lift (f - p) = lift p := by rw [← lift_sub, sub_sub_cancel]
  refine ⟨(prop41_i_mem_one hρ).2 hf, (prop41_iv_one hρ).2 hu, lift (f - p), ?_, ?_⟩
  · have hsc := (prop41_iv_one hρ).2 hfp
    refine ⟨hsc.1, MemL2B.zero, fun U V hU hV hUV ↦ ?_⟩
    have h0 : ipB (rhoUp ρ) U 0 = 0 := by
      rw [← ipB_conj_symm hρ.rhoUp]
      simpa using ipB_smul_left (ρ := rhoUp ρ) (0 : ℂ) (0 : Form (n + 1)) U
    rw [h0, ← ipB_conj_symm hρ.rhoUp,
      hsc.2 V ⟨hV, IsWeakDbarB.isWeakDbarB_zero hρ.rhoUp hU hV hUV⟩, map_zero]
  · rw [hs]
    exact (prop41_ii_one hρ hu.1 hp.1).2 hup

/-- **Theorem 4.3** for `α = 1`, formula (4.3): `(K_1 f)~|_b = K_b f̃|_b`. -/
theorem theorem43_canonical_one (hρ : IsDefining ρ) (hs : Solvable ρ 1) (h0 : f ∅ = 0) :
    IsCanonicalB (rhoUp ρ) (lift f) (lift u) ↔ IsCanonical ρ 1 f u := by
  refine ⟨fun h ↦ ?_, isCanonicalB_lift hρ⟩
  obtain ⟨u', hu'⟩ := exists_isCanonical hρ one_pos hs ((prop41_i_mem_one hρ).1 h.1) h0
  have ht := IsCanonicalB.tangEq hρ.rhoUp h (isCanonicalB_lift hρ hu')
  exact hu'.congr_ae h0 (fun _ ↦ .rfl) fun J ↦ ((tangEq_lift_iff hρ).1 ht J).symm

end CH
