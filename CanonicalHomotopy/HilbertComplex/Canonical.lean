/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.HilbertComplex.Dictionary

/-!
# The canonical homotopy operator

Existence, uniqueness and boundedness of `K_α`, the homotopy relation (1.3), Proposition 3.7 and
(3.6); see `blueprint/M03_HilbertComplex.md`, section 3.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff InnerProductSpace

namespace CH

variable {n q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v p : Form n}

/-! ## Changes on null sets -/

theorem IsClosedL2.congr_ae (h : IsClosedL2 ρ α f)
    (hfg : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J) : IsClosedL2 ρ α g :=
  ⟨h.1.congr_ae hfg, h.2.congr_ae hfg fun _ ↦ .rfl⟩

theorem IsCoclosedL2.congr_ae (h : IsCoclosedL2 ρ α f)
    (hfg : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J) : IsCoclosedL2 ρ α g :=
  ⟨h.1.congr_ae hfg, fun k hk ↦ by rw [← h.2 k hk, ip_congr_ae hfg fun _ ↦ .rfl]⟩

theorem IsProj.congr_ae {f' p' : Form n} (h : IsProj ρ α f p)
    (hf : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] f' J)
    (hp : ∀ J, p J =ᵐ[volume.restrict (dom ρ)] p' J) : IsProj ρ α f' p' :=
  ⟨h.1.congr_ae hf, h.2.1.congr_ae hp, h.2.2.congr_ae fun J ↦ (hf J).sub (hp J)⟩

theorem IsCanonical.congr_ae {f' u' : Form n} (h : IsCanonical ρ α f u) (h0 : f' ∅ = 0)
    (hf : ∀ J, f J =ᵐ[volume.restrict (dom ρ)] f' J)
    (hu : ∀ J, u J =ᵐ[volume.restrict (dom ρ)] u' J) : IsCanonical ρ α f' u' := by
  obtain ⟨-, h1, p, h2, h3⟩ := h
  exact ⟨h0, h1.congr_ae hu, p, h2.congr_ae hf fun _ ↦ .rfl, h3.congr_ae hu fun _ ↦ .rfl⟩

/-! ## The orthogonal projection on `𝒦_α` -/

/-- The projection on `𝒦_α` exists, without any assumption of solvability. -/
theorem exists_isProj (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    ∃ p, IsProj ρ α f p := by
  obtain ⟨p, hp, h⟩ := exists_rep hρ hα ((kerL2 hρ α).starProjection (hf.toL2 hρ))
  exact ⟨p, (isProj_iff hρ hα hf hp).2 h⟩

/-- Uniqueness of the projection. -/
theorem IsProj.ae_eq (hρ : IsDefining ρ) (hα : 0 < α) {p' : Form n} (h : IsProj ρ α f p)
    (h' : IsProj ρ α f p') (J : Finset (Fin n)) : p J =ᵐ[volume.restrict (dom ρ)] p' J := by
  refine (toL2_eq_iff hρ hα h.2.1.1 h'.2.1.1).1 ?_ J
  rw [(isProj_iff hρ hα h.1 _).1 h, (isProj_iff hρ hα h.1 _).1 h']

/-- A closed and coclosed form vanishes. -/
theorem ae_eq_zero_of_isClosedL2_of_isCoclosedL2 (hρ : IsDefining ρ) (hα : 0 < α)
    (h : IsClosedL2 ρ α f) (h' : IsCoclosedL2 ρ α f) (J : Finset (Fin n)) :
    f J =ᵐ[volume.restrict (dom ρ)] 0 :=
  ae_eq_zero_of_ip_self hρ hα h.1 (h'.2 f h) J

/-! ## The canonical operator -/

/-- The canonical operator has representatives: `K` applied to the class of `f`. -/
theorem exists_isCanonical_toL2 (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (hf : MemL2 ρ α f) (h0 : f ∅ = 0) :
    ∃ (u : Form n) (hu : MemL2 ρ α u), hu.toL2 hρ = K (hf.toL2 hρ) ∧ IsCanonical ρ α f u := by
  obtain ⟨u, hu, h⟩ := exists_rep hρ hα (K (hf.toL2 hρ))
  exact ⟨u, hu, h, (isCanonical_iff hρ hα hK h0 hf hu).2 h⟩

/-- Existence of the canonical operator, given the solvability of `∂̄`. -/
theorem exists_isCanonical (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) (h0 : f ∅ = 0) : ∃ u, IsCanonical ρ α f u := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  obtain ⟨u, -, -, hu⟩ := exists_isCanonical_toL2 hρ hα hK hf h0
  exact ⟨u, hu⟩

/-- Uniqueness of the canonical operator. -/
theorem IsCanonical.ae_eq (hρ : IsDefining ρ) (hα : 0 < α) {u v : Form n}
    (hu : IsCanonical ρ α f u) (hv : IsCanonical ρ α f v) (J : Finset (Fin n)) :
    u J =ᵐ[volume.restrict (dom ρ)] v J := by
  obtain ⟨-, hu1, p, hp, hup⟩ := hu
  obtain ⟨-, hv1, p', hp', hvp⟩ := hv
  have hL {k : Form n} (hk : MemL2 ρ α k) := hk.locallyIntegrableOn hρ
  have h1 := hup.congr_ae (fun _ ↦ .rfl) (hp.ae_eq hρ hα hp')
  have h2 : IsWeakDbar (dom ρ) (u - v) 0 := by
    have h := h1.sub (isOpen_dom hρ) hvp (hL hu1.1) (hL hp'.2.1.1) (hL hv1.1) (hL hp'.2.1.1)
    rwa [sub_self] at h
  have h3 : IsCoclosedL2 ρ α (u - v) := ⟨hu1.1.sub hρ hv1.1, fun k hk ↦ by
    rw [ip_sub_left hρ hu1.1 hv1.1 hk.1, hu1.2 k hk, hv1.2 k hk, sub_zero]⟩
  have h4 := ae_eq_zero_of_isClosedL2_of_isCoclosedL2 hρ hα ⟨h3.1, h2⟩ h3 J
  filter_upwards [h4] with z hz
  exact sub_eq_zero.1 hz

/-- The canonical operator is bounded in `L²_α`. -/
theorem exists_isCanonical_le (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) :
    ∃ C, ∀ f u, IsCanonical ρ α f u → √(ip ρ α u u).re ≤ C * √(ip ρ α f f).re := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  refine ⟨‖K‖, fun f u h ↦ ?_⟩
  have hf := h.2.2.choose_spec.1.1
  rw [sqrt_ip_self hρ hα h.2.1.1, sqrt_ip_self hρ hα hf,
    (isCanonical_iff hρ hα hK h.1 hf h.2.1.1).1 h]
  exact K.le_opNorm _

/-- The homotopy relation for an arbitrary splitting `f = f₀ + (f - f₀)`, `f - f₀` of positive
degree; `CH.homotopy` is the case of the component `f₀` of degree `0`. -/
theorem homotopy_of_sub (hρ : IsDefining ρ) (hα : 0 < α) {f₀ p v w : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g)
    (hp : IsProj ρ α f₀ p) (hv : IsCanonical ρ α g v) (hw : IsCanonical ρ α (f - f₀) w) :
    IsWeakDbar (dom ρ) w (f - p - v) := by
  obtain ⟨-, hv1, g', hg', hvg⟩ := hv
  obtain ⟨-, -, p', hp', hwp⟩ := hw
  have hL {k : Form n} (hk : MemL2 ρ α k) := hk.locallyIntegrableOn hρ
  have hD := isOpen_dom hρ
  have hpm := hp.2.1.1
  have hp'm := hp'.2.1.1
  -- `∂̄v = g`, because `g` is closed
  have h1 : IsProj ρ α g g := ⟨hg, ⟨hg, hfg.isWeakDbar_zero⟩, by
    rw [sub_self]
    exact ⟨MemL2.zero, fun k _ ↦ by simpa using ip_smul_left (0 : ℂ) (0 : Form n) k⟩⟩
  have h2 := hvg.congr_ae (fun _ ↦ .rfl) (hg'.ae_eq hρ hα h1)
  have hX : MemL2 ρ α (f - p - v) := (hf.sub hρ hpm).sub hρ hv1.1
  have hXp : MemL2 ρ α (f - p - v - p') := hX.sub hρ hp'm
  -- `f - p - v - p'` is closed
  have h3 : IsWeakDbar (dom ρ) (f - p - v - p') 0 := by
    have h := ((hfg.sub hD hp.2.1.2 (hL hf) (hL hg) (hL hpm) (hL MemL2.zero)).sub hD h2
      (hL (hf.sub hρ hpm)) (hL (hg.sub hρ MemL2.zero)) (hL hv1.1) (hL hg)).sub hD hp'.2.1.2
      (hL hX) (hL ((hg.sub hρ MemL2.zero).sub hρ hg)) (hL hp'm) (hL MemL2.zero)
    simpa using h
  -- and coclosed
  have h4 : IsCoclosedL2 ρ α (f - p - v - p') := by
    refine ⟨hXp, fun k hk ↦ ?_⟩
    have e : f - p - v - p' = (f - f₀ - p') + (f₀ - p) - v := by abel
    rw [e, ip_sub_left hρ (hp'.2.2.1.add hρ hp.2.2.1) hv1.1 hk.1,
      ip_add_left hρ hp'.2.2.1 hp.2.2.1 hk.1, hp'.2.2.2 k hk, hp.2.2.2 k hk, hv1.2 k hk]
    simp
  refine hwp.congr_ae (fun _ ↦ .rfl) fun J ↦ ?_
  filter_upwards [ae_eq_zero_of_isClosedL2_of_isCoclosedL2 hρ hα ⟨hXp, h3⟩ h4 J] with z hz
  exact (sub_eq_zero.1 hz).symm

/-- The homotopy relation **(1.3)**: `K_α ∂̄f + ∂̄K_α f = f - P_α f`. The operator `P_α` acts on the
component of degree `0`, and `K_α` on the components of positive degree. -/
theorem homotopy (hρ : IsDefining ρ) (hα : 0 < α) {p v w : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g)
    (hp : IsProj ρ α (fun J ↦ if J = ∅ then f ∅ else 0) p) (hv : IsCanonical ρ α g v)
    (hw : IsCanonical ρ α (f - fun J ↦ if J = ∅ then f ∅ else 0) w) :
    IsWeakDbar (dom ρ) w (f - p - v) :=
  homotopy_of_sub hρ hα hf hg hfg hp hv hw

/-! ## The adjoint of the canonical operator -/

/-- `K*_α f = v`: the Hilbert space adjoint of `K_α`, on forms without component of degree `0`. -/
def IsCanonicalAdj (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f v : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α v ∧ v ∅ = 0 ∧
    ∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v

/-- Two representatives of a class; the second one vanishes in degree `0`. -/
theorem exists_rep_of_mem_orthogonal (hρ : IsDefining ρ) (hα : 0 < α) {F : L2 ρ α}
    (hF : F ∈ (functionsL2 hρ α)ᗮ) :
    ∃ (v : Form n) (hv : MemL2 ρ α v), hv.toL2 hρ = F ∧ v ∅ = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_rep hρ hα F
  refine ⟨f - degPart 0 f, hf.sub hρ (hf.degPart hρ 0), ?_, by ext z; simp [degPart]⟩
  rw [← starProjection_functionsL2_orthogonal hρ hα hf, Submodule.starProjection_eq_self_iff.2 hF]

/-- A representative of `K* f` that vanishes in degree `0`. -/
theorem exists_isCanonicalAdj_toL2 (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (hf : MemL2 ρ α f) : ∃ (v : Form n) (hv : MemL2 ρ α v),
      hv.toL2 hρ = K.adjoint (hf.toL2 hρ) ∧ IsCanonicalAdj ρ α f v := by
  obtain ⟨v, hv, h, h0⟩ := exists_rep_of_mem_orthogonal hρ hα (hK.adjoint_mem (hf.toL2 hρ)).2
  refine ⟨v, hv, h, hf, hv, h0, fun g u hu ↦ ?_⟩
  have hg := hu.2.2.choose_spec.1.1
  rw [← inner_toL2 hρ hα hu.2.1.1 hf, ← inner_toL2 hρ hα hg hv, h,
    (isCanonical_iff hρ hα hK hu.1 hg hu.2.1.1).1 hu, ContinuousLinearMap.adjoint_inner_left]

/-- The relation `IsCanonicalAdj` in terms of the adjoint operator. -/
theorem IsCanonicalAdj.toL2_eq (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (h : IsCanonicalAdj ρ α f v) (hf : MemL2 ρ α f) (hv : MemL2 ρ α v) :
    hv.toL2 hρ = K.adjoint (hf.toL2 hρ) := by
  obtain ⟨v', hv', h', h1⟩ := exists_isCanonicalAdj_toL2 hρ hα hK hf
  rw [← h']
  have hd : MemL2 ρ α (v - v') := hv.sub hρ hv'
  have h0 : (v - v') ∅ = 0 := by rw [Pi.sub_apply, h.2.2.1, h1.2.2.1, sub_zero]
  obtain ⟨u, -, -, hu⟩ := exists_isCanonical_toL2 hρ hα hK hd h0
  have h2 : ip ρ α (v - v') (v - v') = 0 := by
    rw [ip_sub_right hρ hd hv hv', ← h.2.2.2 _ _ hu, ← h1.2.2.2 _ _ hu, sub_self]
  refine (toL2_eq_iff hρ hα hv hv').2 fun J ↦ ?_
  filter_upwards [ae_eq_zero_of_ip_self hρ hα hd h2 J] with z hz
  exact sub_eq_zero.1 hz

/-- `K*_α f` is `∂̄`-closed, `K*_α` being the adjoint of an operator that vanishes on `𝒦_α^⊥`. -/
theorem IsCanonicalAdj.isClosedL2 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (h : IsCanonicalAdj ρ α f v) : IsClosedL2 ρ α v := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  rw [isClosedL2_iff hρ hα h.2.1, h.toL2_eq hρ hα hK h.1 h.2.1]
  exact (hK.adjoint_mem _).1

/-- **Proposition 3.7** for a given value `v = K*_α f`. -/
theorem IsCanonicalAdj.isAdjointDbar (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (h : IsCanonicalAdj ρ α f v) (hp : IsProj ρ α f p) : IsAdjointDbar ρ α v (f - p) := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  have hpm := hp.2.1.1
  rw [isAdjointDbar_iff hρ hα h.2.1 (h.1.sub hρ hpm), toL2_sub hρ h.1 hpm,
    h.toL2_eq hρ hα hK h.1 h.2.1, (isProj_iff hρ hα h.1 hpm).1 hp]
  exact hK.isAdj_adjoint _

/-- **Proposition 3.7**: the adjoint `v = K*_α f` exists, is in `Dom ∂̄*_α`, and
`∂̄*_α K*_α f = f - p`, where `p` is the projection of `f` on `𝒦_α`; `p = ∂̄K_α f` in positive
degree and `p = P_α f` on functions. -/
theorem prop37 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {p : Form n}
    (hp : IsProj ρ α f p) : ∃ v, v ∅ = 0 ∧
      (∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v) ∧ IsAdjointDbar ρ α v (f - p) := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  obtain ⟨v, -, -, h⟩ := exists_isCanonicalAdj_toL2 hρ hα hK hp.1
  exact ⟨v, h.2.2.1, h.2.2.2, h.isAdjointDbar hρ hα hs hp⟩

/-! ## The operator `E_α` -/

/-- `E_α f = e`, where `E_α = K_α K*_α + K*_α K_α` and `K_α` is `0` on functions. -/
def IsGreen (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f e : Form n) : Prop :=
  ∃ s t k₁ k₂, IsCanonicalAdj ρ α f s ∧ IsCanonical ρ α s k₁ ∧
    IsCanonical ρ α (fun J ↦ if J = ∅ then 0 else f J) t ∧ IsCanonicalAdj ρ α t k₂ ∧ e = k₁ + k₂

theorem sub_degPart_zero (f : Form n) :
    (f - degPart 0 f) = fun J ↦ if J = ∅ then 0 else f J := by
  ext J z
  by_cases h : J = ∅ <;> simp [degPart, h]

theorem degPart_zero_eq (f : Form n) : degPart 0 f = fun J ↦ if J = ∅ then f ∅ else 0 := by
  ext J z
  by_cases h : J = ∅ <;> simp [degPart, h]

/-- `K f` depends only on the components of positive degree. -/
theorem map_sub_degPart (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (hf : MemL2 ρ α f) :
    K ((hf.sub hρ (hf.degPart hρ 0)).toL2 hρ) = K (hf.toL2 hρ) := by
  refine hK.eq_of_mem (hK.mem_orthogonal _) ?_
  have h := hK.mem_graph ((hf.sub hρ (hf.degPart hρ 0)).toL2 hρ)
  rw [← starProjection_functionsL2_orthogonal hρ hα hf] at h ⊢
  rwa [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)] at h

/-- `E_α` is defined on all of `L²_α`. -/
theorem exists_isGreen (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) : ∃ e, IsGreen ρ α f e := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  obtain ⟨s, hs1, -, hs2⟩ := exists_isCanonicalAdj_toL2 hρ hα hK hf
  obtain ⟨k₁, -, -, hk₁⟩ := exists_isCanonical_toL2 hρ hα hK hs1 hs2.2.2.1
  have hf' := hf.sub hρ (hf.degPart hρ 0)
  rw [sub_degPart_zero] at hf'
  obtain ⟨t, ht, -, ht'⟩ := exists_isCanonical_toL2 hρ hα hK hf' (by simp)
  obtain ⟨k₂, -, -, hk₂⟩ := exists_isCanonicalAdj_toL2 hρ hα hK ht
  exact ⟨k₁ + k₂, s, t, k₁, k₂, hs2, hk₁, ht', hk₂, rfl⟩

/-- The relation `IsGreen` in terms of the operator on `L2 ρ α`. -/
theorem IsGreen.toL2_eq (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K) {e : Form n}
    (h : IsGreen ρ α f e) (hf : MemL2 ρ α f) : ∃ he : MemL2 ρ α e,
      he.toL2 hρ = K (K.adjoint (hf.toL2 hρ)) + K.adjoint (K (hf.toL2 hρ)) := by
  obtain ⟨s, t, k₁, k₂, hs, hk₁, ht, hk₂, rfl⟩ := h
  have htm := ht.2.1.1
  have hf' := hf.sub hρ (hf.degPart hρ 0)
  have h1 : htm.toL2 hρ = K (hf.toL2 hρ) := by
    rw [← map_sub_degPart hρ hα hK hf]
    refine (isCanonical_iff hρ hα hK ?_ hf' htm).1 ?_
    · rw [sub_degPart_zero]; simp
    · rwa [sub_degPart_zero]
  refine ⟨hk₁.2.1.1.add hρ hk₂.2.1, ?_⟩
  rw [toL2_add hρ hk₁.2.1.1 hk₂.2.1, (isCanonical_iff hρ hα hK hk₁.1 hs.2.1 hk₁.2.1.1).1 hk₁,
    hs.toL2_eq hρ hα hK hf hs.2.1, hk₂.toL2_eq hρ hα hK htm hk₂.2.1, h1]

/-- **(3.6)**, first identity: `□_α E_α f = f - P_α f`. Here `a = ∂̄*_α e`, `b = ∂̄e`,
`c = ∂̄a`, `d = ∂̄*_α b`. -/
theorem IsGreen.box_eq (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {e f₀ p : Form n}
    (h : IsGreen ρ α f e) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0) (hp : IsProj ρ α f₀ p) :
    ∃ a b c d, IsAdjointDbar ρ α e a ∧ IsWeakDbar (dom ρ) e b ∧ IsWeakDbar (dom ρ) a c ∧
      IsAdjointDbar ρ α b d ∧ MemL2 ρ α c ∧ f - p = c + d := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  have hf : MemL2 ρ α f := by
    obtain ⟨s, -, -, -, hs, -⟩ := h
    exact hs.1
  rw [← degPart_zero_eq] at h₀
  subst h₀
  have hpm := hp.2.1.1
  obtain ⟨he, h1⟩ := h.toL2_eq hρ hα hK hf
  obtain ⟨h2, h3⟩ := hK.box_green (hf.toL2 hρ)
  rw [← h1] at h2 h3
  obtain ⟨a, ha, ha'⟩ := exists_rep hρ hα (K (hf.toL2 hρ))
  obtain ⟨b, hb, hb'⟩ := exists_rep hρ hα (K.adjoint (hf.toL2 hρ))
  obtain ⟨c, hc, hc'⟩ := exists_rep hρ hα ((kerL2 hρ α).starProjection
    ((functionsL2 hρ α)ᗮ.starProjection (hf.toL2 hρ)))
  have hd : MemL2 ρ α (f - p - c) := (hf.sub hρ hpm).sub hρ hc
  refine ⟨a, b, c, f - p - c, ?_, ?_, ?_, ?_, hc, by abel⟩
  · rwa [isAdjointDbar_iff hρ hα he ha, ha']
  · rwa [← mem_graphL2_iff hρ hα he hb, hb']
  · rw [← mem_graphL2_iff hρ hα ha hc, ha', hc']
    exact hK.mem_graph _
  · rw [isAdjointDbar_iff hρ hα hb hd, hb']
    have h4 : hd.toL2 hρ = hf.toL2 hρ - (kerL2 hρ α).starProjection (hf.toL2 hρ) := by
      rw [toL2_sub hρ (hf.sub hρ hpm) hc, toL2_sub hρ hf hpm, hc',
        (isProj_iff hρ hα (hf.degPart hρ 0) hpm).1 hp,
        starProjection_functionsL2_orthogonal hρ hα hf, toL2_sub hρ hf (hf.degPart hρ 0), map_sub]
      abel
    rw [h4]
    exact hK.isAdj_adjoint _

/-- **(3.6)**, second identity: `E_α □_α f = f - P_α f` for `f ∈ Dom □_α`. -/
theorem IsGreen.of_box (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    {a b c d e f₀ p : Form n} (ha : IsAdjointDbar ρ α f a) (hb : IsWeakDbar (dom ρ) f b)
    (hc : IsWeakDbar (dom ρ) a c) (hd : IsAdjointDbar ρ α b d) (hc' : MemL2 ρ α c)
    (he : IsGreen ρ α (c + d) e) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0)
    (hp : IsProj ρ α f₀ p) (J : Finset (Fin n)) :
    e J =ᵐ[volume.restrict (dom ρ)] (f - p) J := by
  obtain ⟨K, hK⟩ := exists_isCanon hρ hα hs
  rw [← degPart_zero_eq] at h₀
  subst h₀
  have hf := ha.1
  have hpm := hp.2.1.1
  have hcd := hc'.add hρ hd.2.1
  obtain ⟨hem, h1⟩ := he.toL2_eq hρ hα hK hcd
  refine (toL2_eq_iff hρ hα hem (hf.sub hρ hpm)).1 ?_ J
  rw [h1, toL2_add hρ hc' hd.2.1, hK.green_box ((isAdjointDbar_iff hρ hα hf ha.2.1).1 ha)
    ((mem_graphL2_iff hρ hα hf hd.1).2 hb) ((mem_graphL2_iff hρ hα ha.2.1 hc').2 hc)
    ((isAdjointDbar_iff hρ hα hd.1 hd.2.1).1 hd), toL2_sub hρ hf hpm,
    (isProj_iff hρ hα (hf.degPart hρ 0) hpm).1 hp,
    starProjection_functionsL2_orthogonal hρ hα hf, toL2_sub hρ hf (hf.degPart hρ 0),
    sub_sub_cancel]

/-- **(3.6)**: `□_α` is surjective on the complement of the holomorphic functions. Here `e` is
`E_α f`, `a = ∂̄*_α e` and `b = ∂̄e`. -/
theorem eq36 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {f₀ p : Form n}
    (hf : MemL2 ρ α f) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0) (hp : IsProj ρ α f₀ p) :
    ∃ e a b c d, IsAdjointDbar ρ α e a ∧ IsWeakDbar (dom ρ) e b ∧ IsWeakDbar (dom ρ) a c ∧
      IsAdjointDbar ρ α b d ∧ MemL2 ρ α c ∧ f - p = c + d := by
  obtain ⟨e, he⟩ := exists_isGreen hρ hα hs hf
  exact ⟨e, he.box_eq hρ hα hs h₀ hp⟩

end CH
