/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.BallL2.Density

/-!
# `L²_α` of the ball: density of polynomials and solvability of `∂̄`

The bounded extension of the polynomial operator `K_α` is the canonical operator, for every
`α > 0`, with `‖K_α‖² ≤ 1/α`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n q : ℕ} {α : ℝ} {f g h p u v : Form n}

theorem IsPoly.isClosedL2 (hα : 0 < α) (hf : IsPoly f) (h0 : CH.dbar f = 0) :
    IsClosedL2 (rhoBall n) α f :=
  ⟨hf.memL2 hα, by simpa [h0] using hf.isWeakDbar⟩

/-- `∂̄*_α w` is orthogonal to the closed forms. -/
theorem isCoclosedL2_dbarStarBall (hα : 0 < α) (hw : IsPoly u) :
    IsCoclosedL2 (rhoBall n) α (dbarStarBall α u) := by
  have hρ := isDefining_rhoBall n
  refine ⟨hw.dbarStarBall.memL2 hα, fun g hg ↦ ?_⟩
  have h := (hw.isAdjointDbar hα).2.2 g 0 hg.1 .zero hg.2
  rw [← ip_conj_symm hρ, h, zero_ip, map_zero]

theorem isProj_polyProj (hα : 0 < α) (hf : IsPoly f) :
    IsProj (rhoBall n) α f (polyProj α f) := by
  refine ⟨hf.memL2 hα, hf.polyProj.isClosedL2 hα (dbar_polyProj hα hf), ?_⟩
  rw [← dbarStarBall_polyKstar]
  exact isCoclosedL2_dbarStarBall hα (isPoly_polyKstar f)

theorem isCanonical_polyK (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (polyK α f) := by
  refine ⟨h0, isCoclosedL2_dbarStarBall hα (isPoly_polyN f), _, isProj_polyProj hα hf, ?_⟩
  rw [← dbar_polyK hα hf h0]
  exact (isPoly_polyK f).isWeakDbar

/-- `K*_α` is the adjoint of the canonical operator. -/
theorem ip_canonical_left (hα : 0 < α) (hf : IsPoly f) (hu : IsCanonical (rhoBall n) α g u) :
    ip (rhoBall n) α u f = ip (rhoBall n) α g (polyKstar α f) := by
  have hρ := isDefining_rhoBall n
  obtain ⟨-, hu', p, ⟨hg, hp, hgp⟩, hup⟩ := hu
  have hv := isPoly_polyKstar (α := α) f
  have h1 : f = polyProj α f + dbarStarBall α (polyKstar α f) := (polyProj_add_dbarStarBall f).symm
  have h2 : ip (rhoBall n) α u (polyProj α f) = 0 :=
    hu'.2 _ (hf.polyProj.isClosedL2 hα (dbar_polyProj hα hf))
  have h3 := (hv.isAdjointDbar hα).2.2 u p hu'.1 hp.1 hup
  have h4 := hgp.2 _ (hv.isClosedL2 hα (dbar_dbar_of_isPoly (isPoly_polyN f)))
  rw [ip_sub_left hρ hg hp.1 (hv.memL2 hα), sub_eq_zero] at h4
  conv_lhs => rw [h1]
  rw [ip_add_right hρ hu'.1 (hf.polyProj.memL2 hα) (hv.dbarStarBall.memL2 hα), h2, h3, h4,
    zero_add]

/-- Pythagoras: the projection has norm at most one. -/
theorem IsProj.norm_le_ball (hα : 0 < α) (h : IsProj (rhoBall n) α f p) :
    (ip (rhoBall n) α p p).re ≤ (ip (rhoBall n) α f f).re := by
  have hρ := isDefining_rhoBall n
  rw [← norm_toL2_sq_re hρ hα h.1, ← norm_toL2_sq_re hρ hα h.2.1.1,
    (isProj_iff hρ hα h.1 h.2.1.1).1 h]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

theorem polyK_sub (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyK α (f - g) = polyK α f - polyK α g := by
  have h := polyK_add hα hf (hg.const_smul (-1))
  rw [polyK_smul hα _ hg] at h
  simpa [sub_eq_add_neg] using h

/-- A sequence with `α ‖U k - U l‖² ≤ ‖F k - F l‖²` is Cauchy if `F` is. -/
private theorem cauchySeq_of_mul_norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E]
    (hα : 0 < α) {F U : ℕ → E} (hF : CauchySeq F)
    (hbound : ∀ k l, α * ‖U k - U l‖ ^ 2 ≤ ‖F k - F l‖ ^ 2) : CauchySeq U := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hF (√α * ε) (mul_pos (Real.sqrt_pos.2 hα) hε)
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have h1 := hN k hk l hl
  rw [dist_eq_norm] at h1 ⊢
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left ((hbound k l).trans_lt ?_) hα.le)
  calc ‖F k - F l‖ ^ 2 < (√α * ε) ^ 2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    _ = α * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]

/-- The bounded extension of `polyK`. -/
theorem exists_isCanonical_bound (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : f ∅ = 0) :
    ∃ u, IsCanonical (rhoBall n) α f u ∧
      α * (ip (rhoBall n) α u u).re ≤ (ip (rhoBall n) α f f).re := by
  have hρ := isDefining_rhoBall n
  choose p hp hp0 hpf using fun k : ℕ ↦
    exists_poly_approx hα hf (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hmp (k) := (hp k).memL2 hα
  have hmK (k) := (isPoly_polyK (α := α) (p k)).memL2 hα
  let F (k) : L2 (rhoBall n) α := (hmp k).toL2 hρ
  let U (k) : L2 (rhoBall n) α := (hmK k).toL2 hρ
  have hF : Tendsto F atTop (𝓝 (hf.toL2 hρ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 (k) : ‖F k - hf.toL2 hρ‖ ≤ √(1 / ((k : ℝ) + 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_sub_rev, ← toL2_sub hρ hf (hmp k), norm_toL2_sq_re hρ hα]
      exact (hpf k).le
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h1 ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  have hbound (k l) : α * ‖U k - U l‖ ^ 2 ≤ ‖F k - F l‖ ^ 2 := by
    simp only [U, F]
    rw [← toL2_sub hρ (hmK k) (hmK l), ← toL2_sub hρ (hmp k) (hmp l), norm_toL2_sq_re hρ hα,
      norm_toL2_sq_re hρ hα, ← polyK_sub hα (hp k) (hp l)]
    exact norm_polyK_le hα ((hp k).sub (hp l))
  have hU : CauchySeq U := cauchySeq_of_mul_norm_sub_sq_le hα hF.cauchySeq hbound
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hU
  obtain ⟨u, hu, rfl⟩ := exists_rep hρ hα V
  obtain ⟨q, hq⟩ := exists_isProj hρ hα hf
  have hcan (k) := isCanonical_polyK hα (hp k) (hp0 k ∅ h0)
  refine ⟨u, ⟨h0, ?_, q, hq, ?_⟩, ?_⟩
  · rw [isCoclosedL2_iff hρ hα hu]
    exact (Submodule.isClosed_orthogonal _).mem_of_tendsto hV
      (.of_forall fun k ↦ (isCoclosedL2_iff hρ hα (hmK k)).1 (hcan k).2.1)
  · rw [← mem_graphL2_iff hρ hα hu hq.2.1.1, (isProj_iff hρ hα hf hq.2.1.1).1 hq]
    refine (isClosed_graphL2 hρ).mem_of_tendsto (hV.prodMk_nhds
      (((kerL2 hρ α).starProjection.continuous.tendsto _).comp hF)) (.of_forall fun k ↦ ?_)
    have hP := isProj_polyProj hα (hp k)
    change (_, (kerL2 hρ α).starProjection (F k)) ∈ graphL2 hρ α
    rw [← (isProj_iff hρ hα (hmp k) hP.2.1.1).1 hP]
    refine (mem_graphL2_iff hρ hα (hmK k) hP.2.1.1).2 ?_
    rw [← dbar_polyK hα (hp k) (hp0 k ∅ h0)]
    exact (isPoly_polyK (p k)).isWeakDbar
  · rw [← norm_toL2_sq_re hρ hα hu, ← norm_toL2_sq_re hρ hα hf]
    refine le_of_tendsto_of_tendsto' ((hV.norm.pow 2).const_mul α) (hF.norm.pow 2) fun k ↦ ?_
    simp only [U, F]
    rw [norm_toL2_sq_re hρ hα, norm_toL2_sq_re hρ hα]
    exact norm_polyK_le hα (hp k)

/-- Existence of the canonical operator of the ball. -/
theorem exists_isCanonical_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : f ∅ = 0) :
    ∃ u, IsCanonical (rhoBall n) α f u :=
  (exists_isCanonical_bound hα hf h0).imp fun _ h ↦ h.1

/-- `‖K_α‖² ≤ 1/α` in the ball. -/
theorem IsCanonical.norm_le (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u) :
    α * (ip (rhoBall n) α u u).re ≤ (ip (rhoBall n) α f f).re := by
  have hρ := isDefining_rhoBall n
  obtain ⟨f0, -, p, ⟨hf, -⟩, -⟩ := id h
  obtain ⟨v, hv, hle⟩ := exists_isCanonical_bound hα hf f0
  have h1 := h.ae_eq hρ hα hv
  rwa [ip_congr_ae h1 h1]

theorem IsProj.sub_ball (hα : 0 < α) (h : IsProj (rhoBall n) α f p)
    (h' : IsProj (rhoBall n) α g v) : IsProj (rhoBall n) α (f - g) (p - v) := by
  have hρ := isDefining_rhoBall n
  rw [isProj_iff hρ hα (h.1.sub hρ h'.1) (h.2.1.1.sub hρ h'.2.1.1), toL2_sub hρ h.2.1.1 h'.2.1.1,
    toL2_sub hρ h.1 h'.1, map_sub, (isProj_iff hρ hα h.1 h.2.1.1).1 h,
    (isProj_iff hρ hα h'.1 h'.2.1.1).1 h']

theorem IsCanonical.sub_ball (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u)
    (h' : IsCanonical (rhoBall n) α g v) : IsCanonical (rhoBall n) α (f - g) (u - v) := by
  have hρ := isDefining_rhoBall n
  obtain ⟨h0, hu, p, hp, hup⟩ := h
  obtain ⟨h0', hv, p', hp', hvp⟩ := h'
  refine ⟨by rw [Pi.sub_apply, h0, h0', sub_zero], ?_, p - p', hp.sub_ball hα hp', ?_⟩
  · rw [isCoclosedL2_iff hρ hα (hu.1.sub hρ hv.1), toL2_sub hρ hu.1 hv.1]
    exact (kerL2 hρ α)ᗮ.sub_mem ((isCoclosedL2_iff hρ hα hu.1).1 hu)
      ((isCoclosedL2_iff hρ hα hv.1).1 hv)
  · rw [← mem_graphL2_iff hρ hα (hu.1.sub hρ hv.1) (hp.2.1.1.sub hρ hp'.2.1.1),
      toL2_sub hρ hu.1 hv.1, toL2_sub hρ hp.2.1.1 hp'.2.1.1]
    have h := (graphL2 hρ α).sub_mem ((mem_graphL2_iff hρ hα hu.1 hp.2.1.1).2 hup)
      ((mem_graphL2_iff hρ hα hv.1 hp'.2.1.1).2 hvp)
    rwa [Prod.mk_sub_mk] at h

/-- The canonical operator is the bounded extension of `polyK`. -/
theorem IsCanonical.norm_sub_polyK_le (hα : 0 < α) (h : IsCanonical (rhoBall n) α f u)
    (hp : IsPoly p) :
    α * (ip (rhoBall n) α (u - polyK α p) (u - polyK α p)).re ≤
      (ip (rhoBall n) α (f - p) (f - p)).re := by
  have hρ := isDefining_rhoBall n
  have hp' := hp.trunc (· ≠ 0)
  have h1 := (h.sub_ball hα (isCanonical_polyK hα hp' (by simp [trunc]))).norm_le hα
  rw [polyK_trunc_ne_zero hα hp] at h1
  obtain ⟨f0, -, -, ⟨hf, -⟩, -⟩ := id h
  have hfp := hf.sub hρ (hp.memL2 hα)
  -- removing the component of degree `0` of `f - p` does not increase the norm
  have e : f - trunc (· ≠ 0) p = f - p - degPart 0 (f - p) := by
    rw [sub_degPart_zero]
    ext J z
    by_cases hJ : J = ∅ <;> simp [trunc, hJ, f0]
  refine h1.trans ?_
  rw [e, ← norm_toL2_sq_re hρ hα (hfp.sub hρ (hfp.degPart hρ 0)), ← norm_toL2_sq_re hρ hα hfp,
    ← starProjection_functionsL2_orthogonal hρ hα hfp]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- The projection is the bounded extension of `polyProj`. -/
theorem IsProj.norm_sub_polyProj_le (hα : 0 < α) (h : IsProj (rhoBall n) α f u)
    (hp : IsPoly p) :
    (ip (rhoBall n) α (u - polyProj α p) (u - polyProj α p)).re ≤
      (ip (rhoBall n) α (f - p) (f - p)).re :=
  (h.sub_ball hα (isProj_polyProj hα hp)).norm_le_ball hα

/-- `∂̄` is solvable in `L²_α` of the ball, for every `α > 0` (Theorem 2.2, weak form).
It is a case of `solvable`; the proof here is a different one, with the explicit gap `α`. -/
theorem solvable_ball (hα : 0 < α) : Solvable (rhoBall n) α := by
  have hρ := isDefining_rhoBall n
  intro q f hd hf
  obtain ⟨u, ⟨-, hu, p, hp, hup⟩, -⟩ := exists_isCanonical_bound hα hf.1
    (hd ∅ (by simp))
  -- `f = Πf` because `f` is closed
  have h1 (J) : p J =ᵐ[volume.restrict (dom (rhoBall n))] f J := by
    have h2 : IsProj (rhoBall n) α f f := by
      refine ⟨hf.1, hf, ?_⟩
      rw [sub_self]
      exact ⟨.zero, fun g _ ↦ zero_ip g⟩
    have h3 := (isProj_iff hρ hα hf.1 hp.2.1.1).1 hp
    rw [← (isProj_iff hρ hα hf.1 hf.1).1 h2] at h3
    exact (toL2_eq_iff hρ hα hp.2.1.1 hf.1).1 h3 J
  have h4 := (hup.congr_ae (fun _ ↦ ae_eq_rfl) h1).degPart q
  rw [degPart_eq_self hd] at h4
  exact ⟨degPart q u, isDegree_degPart q u, hu.1.degPart hρ q, h4⟩

end CH
