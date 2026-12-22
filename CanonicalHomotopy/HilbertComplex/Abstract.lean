/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The canonical operator of a Hilbert complex

`H` is a Hilbert space and `Γ ⊆ H × H` the graph of a closed operator `d` with `d² = 0`, kernel
`N`, and range `N ⊓ S`, where `S` is a closed subspace (in the application, the forms without
component of degree `0`) whose projection preserves `N`. The canonical operator `K` maps `f` to the
minimal solution of `du = P_N P_S f`; it is bounded by the closed graph theorem. See
`blueprint/M03_HilbertComplex.md`, section 1.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CH.HilbertComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Γ : Submodule ℂ (H × H)} {N S : Submodule ℂ H}
  [N.HasOrthogonalProjection] [S.HasOrthogonalProjection]

omit [CompleteSpace H] in
/-- The projections on `N` and `S` commute as soon as the second one preserves `N`. -/
theorem proj_comm (h3 : ∀ m ∈ N, S.starProjection m ∈ N) (f : H) :
    N.starProjection (S.starProjection f) = S.starProjection (N.starProjection f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h3 _ (N.starProjection_apply_mem f)) fun m hm ↦ ?_
  rw [← map_sub, Submodule.inner_starProjection_left_eq_right]
  exact Submodule.starProjection_inner_eq_zero f _ (h3 m hm)

/-- **Existence of the canonical operator** and its boundedness. -/
theorem exists_canonical (hΓ : IsClosed (Γ : Set (H × H))) (hN : ∀ f, f ∈ N ↔ (f, 0) ∈ Γ)
    (h1 : ∀ u f, (u, f) ∈ Γ → f ∈ N ⊓ S) (h2 : ∀ f ∈ N ⊓ S, ∃ u, (u, f) ∈ Γ)
    (h3 : ∀ m ∈ N, S.starProjection m ∈ N) :
    ∃ K : H →L[ℂ] H, ∀ f, K f ∈ Nᗮ ∧ (K f, N.starProjection (S.starProjection f)) ∈ Γ := by
  set E : Submodule ℂ (H × H) := Γ ⊓ Nᗮ.prod ⊤
  have hNc : IsClosed (N : Set H) := by
    have : (N : Set H) = (fun f ↦ (f, (0 : H))) ⁻¹' Γ := Set.ext hN
    rw [this]
    exact hΓ.preimage (by fun_prop)
  have hEc : IsClosed (E : Set (H × H)) :=
    hΓ.inter (N.isClosed_orthogonal.prod isClosed_univ)
  have hRc : IsClosed ((N ⊓ S : Submodule ℂ H) : Set H) := by
    refine hNc.inter ?_
    rw [← S.orthogonal_orthogonal]
    exact Sᗮ.isClosed_orthogonal
  have : CompleteSpace E := hEc.completeSpace_coe
  have : CompleteSpace (N ⊓ S : Submodule ℂ H) := hRc.completeSpace_coe
  let T : E →L[ℂ] (N ⊓ S : Submodule ℂ H) :=
    ((ContinuousLinearMap.snd ℂ H H).comp E.subtypeL).codRestrict _
      fun x ↦ h1 x.val.1 x.val.2 x.property.1
  have hker : T.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    have h0 : x.val.2 = 0 := congrArg Subtype.val hx
    have hxN : x.val.1 ∈ N := (hN _).2 (h0 ▸ x.property.1)
    have hx0 : x.val.1 = 0 := by
      have := x.property.2.1 _ hxN
      exact inner_self_eq_zero.1 this
    exact Subtype.ext (Prod.ext hx0 h0)
  have hran : T.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun f ↦ ?_
    obtain ⟨u, hu⟩ := h2 f.val f.property
    refine ⟨⟨(u - N.starProjection u, f.val), ?_, N.sub_starProjection_mem_orthogonal u, trivial⟩,
      rfl⟩
    have := Γ.sub_mem hu ((hN _).1 (N.starProjection_apply_mem u))
    simpa using this
  let T' := ContinuousLinearEquiv.ofBijective T hker hran
  have hmem : ∀ f, N.starProjection (S.starProjection f) ∈ N ⊓ S := fun f ↦
    ⟨N.starProjection_apply_mem _, by
      rw [proj_comm h3]
      exact S.starProjection_apply_mem _⟩
  let R : H →L[ℂ] (N ⊓ S : Submodule ℂ H) :=
    (N.starProjection.comp S.starProjection).codRestrict _ hmem
  refine ⟨((ContinuousLinearMap.fst ℂ H H).comp E.subtypeL).comp
    ((T'.symm : (N ⊓ S : Submodule ℂ H) →L[ℂ] E).comp R), fun f ↦ ?_⟩
  have h4 : T (T'.symm (R f)) = R f :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply T hker hran (R f)
  have h5 : (T'.symm (R f)).val.2 = N.starProjection (S.starProjection f) := congrArg Subtype.val h4
  refine ⟨(T'.symm (R f)).property.2.1, ?_⟩
  rw [← h5]
  exact (T'.symm (R f)).property.1

/-- `(f, g)` is in the graph of the adjoint of `d`. -/
def IsAdj (Γ : Submodule ℂ (H × H)) (f g : H) : Prop :=
  ∀ a b, (a, b) ∈ Γ → ⟪g, a⟫_ℂ = ⟪f, b⟫_ℂ

/-- `K` is the canonical operator. -/
structure IsCanon (Γ : Submodule ℂ (H × H)) (N S : Submodule ℂ H) [N.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] (K : H →L[ℂ] H) : Prop where
  mem_ker : ∀ f, f ∈ N ↔ (f, 0) ∈ Γ
  mem_inf : ∀ u f, (u, f) ∈ Γ → f ∈ N ⊓ S
  proj_mem : ∀ m ∈ N, S.starProjection m ∈ N
  mem_orthogonal : ∀ f, K f ∈ Nᗮ
  mem_graph : ∀ f, (K f, N.starProjection (S.starProjection f)) ∈ Γ

namespace IsCanon

variable {K : H →L[ℂ] H} {f u v a b : H}

omit [CompleteSpace H] in
/-- Uniqueness: `K f` is the only solution of `du = P_N P_S f` in `Nᗮ`. -/
theorem eq_of_mem (hK : IsCanon Γ N S K) (hu : u ∈ Nᗮ)
    (h : (u, N.starProjection (S.starProjection f)) ∈ Γ) : u = K f := by
  have h1 : u - K f ∈ N := (hK.mem_ker _).2 (by simpa using Γ.sub_mem h (hK.mem_graph f))
  exact sub_eq_zero.1 (inner_self_eq_zero.1
    ((Nᗮ.sub_mem hu (hK.mem_orthogonal f)) _ h1))

omit [CompleteSpace H] in
/-- `K` vanishes on `Nᗮ`. -/
theorem apply_eq_zero (hK : IsCanon Γ N S K) (hf : f ∈ Nᗮ) : K f = 0 := by
  refine (hK.eq_of_mem (Nᗮ.zero_mem) ?_).symm
  rw [proj_comm hK.proj_mem, (Submodule.starProjection_apply_eq_zero_iff N).2 hf, map_zero]
  exact Γ.zero_mem

omit [CompleteSpace H] in
/-- The homotopy formula on the domain of `d`: `K(da) = a - P_N a`. -/
theorem apply_of_mem (hK : IsCanon Γ N S K) (h : (a, b) ∈ Γ) :
    K b = a - N.starProjection a := by
  refine (hK.eq_of_mem (N.sub_starProjection_mem_orthogonal a) ?_).symm
  obtain ⟨hbN, hbS⟩ := hK.mem_inf _ _ h
  rw [Submodule.starProjection_eq_self_iff.2 hbS, Submodule.starProjection_eq_self_iff.2 hbN]
  simpa using Γ.sub_mem h ((hK.mem_ker _).1 (N.starProjection_apply_mem a))

/-- **Proposition 3.7**: `d*K*f = f - P_N f`. -/
theorem isAdj_adjoint (hK : IsCanon Γ N S K) (f : H) :
    IsAdj Γ (K.adjoint f) (f - N.starProjection f) := by
  intro a b h
  rw [ContinuousLinearMap.adjoint_inner_left, hK.apply_of_mem h, inner_sub_left, inner_sub_right,
    Submodule.inner_starProjection_left_eq_right]

/-- The range of `K*` is contained in `N ⊓ S`. -/
theorem adjoint_mem (hK : IsCanon Γ N S K) (f : H) : K.adjoint f ∈ N ⊓ S := by
  constructor
  · rw [← N.orthogonal_orthogonal]
    intro g hg
    rw [ContinuousLinearMap.adjoint_inner_right, hK.apply_eq_zero hg, inner_zero_left]
  · rw [← S.orthogonal_orthogonal]
    intro g hg
    have : K g = 0 := by
      refine (hK.eq_of_mem (Nᗮ.zero_mem) ?_).symm
      rw [(Submodule.starProjection_apply_eq_zero_iff S).2 hg, map_zero]
      exact Γ.zero_mem
    rw [ContinuousLinearMap.adjoint_inner_right, this, inner_zero_left]

omit [CompleteSpace H] in
/-- Elements of `Nᗮ` are in the domain of `d*` and `d*` vanishes there. -/
theorem isAdj_zero (hK : IsCanon Γ N S K) (hf : f ∈ Nᗮ) : IsAdj Γ f 0 := by
  intro a b h
  rw [inner_zero_left, Submodule.inner_left_of_mem_orthogonal (hK.mem_inf _ _ h).1 hf]

omit [CompleteSpace H] in
/-- The range of `d*` is contained in `Nᗮ`. -/
theorem mem_orthogonal_of_isAdj (hK : IsCanon Γ N S K) (h : IsAdj Γ f a) : a ∈ Nᗮ := by
  refine (Submodule.mem_orthogonal' N a).2 fun m hm ↦ ?_
  rw [h m 0 ((hK.mem_ker m).1 hm), inner_zero_right]

/-- **(3.6)**, first identity: with `V = K*f`, `e = KV + K*Kf` one has `d*e = Kf`, `de = V`,
`dKf = P_N P_S f`, `d*V = f - P_N f`. -/
theorem box_green (hK : IsCanon Γ N S K) (f : H) :
    IsAdj Γ (K (K.adjoint f) + K.adjoint (K f)) (K f) ∧
      (K (K.adjoint f) + K.adjoint (K f), K.adjoint f) ∈ Γ := by
  constructor
  · intro a b h
    have h1 := hK.isAdj_zero (hK.mem_orthogonal (K.adjoint f)) a b h
    have h2 := hK.isAdj_adjoint (K f) a b h
    rw [(Submodule.starProjection_apply_eq_zero_iff N).2 (hK.mem_orthogonal f), sub_zero] at h2
    rw [inner_add_left, ← h1, ← h2, inner_zero_left, zero_add]
  · obtain ⟨hN, hS⟩ := hK.adjoint_mem f
    have h1 := hK.mem_graph (K.adjoint f)
    rw [Submodule.starProjection_eq_self_iff.2 hS, Submodule.starProjection_eq_self_iff.2 hN] at h1
    simpa using Γ.add_mem h1 ((hK.mem_ker _).1 (hK.adjoint_mem (K f)).1)

/-- **(3.6)**, second identity: if `a = d*f`, `b = df`, `(a, c) ∈ Γ` and `h = d*b`, then
`E(c + h) = f - P_N(f - P_S f)` for `E = KK* + K*K`. -/
theorem green_box (hK : IsCanon Γ N S K) {c h : H} (ha : IsAdj Γ f a) (hb : (f, b) ∈ Γ)
    (hc : (a, c) ∈ Γ) (hh : IsAdj Γ b h) :
    K (K.adjoint (c + h)) + K.adjoint (K (c + h)) =
      f - N.starProjection (f - S.starProjection f) := by
  have haN := hK.mem_orthogonal_of_isAdj ha
  have h1 : K (c + h) = a := by
    rw [map_add, hK.apply_of_mem hc, hK.apply_eq_zero (hK.mem_orthogonal_of_isAdj hh), add_zero,
      (Submodule.starProjection_apply_eq_zero_iff N).2 haN, sub_zero]
  have h2 : K.adjoint c = 0 := by
    refine ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact hK.mem_orthogonal g _ (hK.mem_inf _ _ hc).1
  obtain ⟨hbN, hbS⟩ := hK.mem_inf _ _ hb
  have h3 : K.adjoint h = b := by
    refine ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hh _ _ (hK.mem_graph g),
      ← Submodule.inner_starProjection_left_eq_right,
      ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hbN,
      Submodule.starProjection_eq_self_iff.2 hbS]
  have h4 : K.adjoint a = N.starProjection (S.starProjection f) := by
    refine ext_inner_right ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ha _ _ (hK.mem_graph g), proj_comm hK.proj_mem f,
      Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right]
  rw [h1, map_add K.adjoint, h2, h3, zero_add, h4, hK.apply_of_mem hb, map_sub]
  abel

end IsCanon

end CH.HilbertComplex
