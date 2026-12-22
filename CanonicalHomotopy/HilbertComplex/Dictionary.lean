/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Stub.AuthorB
public import CanonicalHomotopy.HilbertComplex.Abstract

/-!
# The `∂̄` complex as a Hilbert complex

The predicates `IsClosedL2`, `IsCoclosedL2`, `IsProj`, `IsCanonical`, `IsAdjointDbar` in terms of
the Hilbert space `L2 ρ α`; see `blueprint/M03_HilbertComplex.md`, section 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff InnerProductSpace

namespace CH

variable {n q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u v p : Form n}

/-! ## The graph of `∂̄`, its kernel, and the forms without functions -/

/-- The graph of the weak `∂̄` in `L²_α`, defined by testing with `∂̄*_α` of test forms. -/
def graphL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α × L2 ρ α) where
  carrier := {F | ∀ g : Form n, ∀ hg : ∀ J, IsTest (dom ρ) (g J),
    ⟪(MemL2.of_isTest (α := α) hρ (isTest_dbarStar (α := α) hρ hg)).toL2 hρ, F.1⟫_ℂ =
      ⟪(MemL2.of_isTest (α := α) hρ hg).toL2 hρ, F.2⟫_ℂ}
  add_mem' h h' g hg := by
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right, h g hg, h' g hg]
  zero_mem' g hg := by
    rw [Prod.fst_zero, Prod.snd_zero, inner_zero_right, inner_zero_right]
  smul_mem' c F h g hg := by
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, h g hg]

theorem isClosed_graphL2 (hρ : IsDefining ρ) :
    IsClosed (graphL2 hρ α : Set (L2 ρ α × L2 ρ α)) := by
  have : (graphL2 hρ α : Set (L2 ρ α × L2 ρ α)) =
      ⋂ g : Form n, ⋂ hg : ∀ J, IsTest (dom ρ) (g J), {F |
        ⟪(MemL2.of_isTest (α := α) hρ (isTest_dbarStar (α := α) hρ hg)).toL2 hρ, F.1⟫_ℂ =
          ⟪(MemL2.of_isTest (α := α) hρ hg).toL2 hρ, F.2⟫_ℂ} := by
    ext F
    simp only [mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun hg ↦
    isClosed_eq (by fun_prop) (by fun_prop)

theorem mem_graphL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) (hf : MemL2 ρ α f) :
    (hu.toL2 hρ, hf.toL2 hρ) ∈ graphL2 hρ α ↔ IsWeakDbar (dom ρ) u f := by
  rw [isWeakDbar_iff_ip hρ hα hu hf]
  refine forall_congr' fun g ↦ forall_congr' fun hg ↦ ?_
  dsimp only
  rw [inner_toL2 hρ hα, inner_toL2 hρ hα, eq_comm]

/-- `𝒦_α` as a closed subspace of `L²_α`. -/
def kerL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α) :=
  (graphL2 hρ α).comap (LinearMap.inl ℂ (L2 ρ α) (L2 ρ α))

theorem mem_kerL2 (hρ : IsDefining ρ) (F : L2 ρ α) :
    F ∈ kerL2 hρ α ↔ (F, 0) ∈ graphL2 hρ α := Iff.rfl

instance completeSpace_kerL2 (hρ : IsDefining ρ) : CompleteSpace (kerL2 hρ α) := by
  have h : IsClosed (kerL2 hρ α : Set (L2 ρ α)) :=
    (isClosed_graphL2 hρ).preimage (f := fun F : L2 ρ α ↦ (F, (0 : L2 ρ α))) (by fun_prop)
  exact h.completeSpace_coe

instance hasOrthogonalProjection_kerL2 (hρ : IsDefining ρ) :
    (kerL2 hρ α).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem toL2_congr (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (h : f = g) :
    hf.toL2 hρ = hg.toL2 hρ := by
  subst h
  rfl

/-- The class of the zero form. -/
theorem toL2_zero (hρ : IsDefining ρ) : (MemL2.zero (ρ := ρ) (α := α)).toL2 hρ = 0 :=
  (toL2_congr hρ _ (MemL2.zero.const_smul 0) (zero_smul ℂ (0 : Form n)).symm).trans
    ((toL2_const_smul hρ MemL2.zero 0).trans (zero_smul ℂ _))

/-- The classes of functions, that is of forms of degree `0`. -/
def functionsL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α) where
  carrier := {F | ∃ (f : Form n) (hf : MemL2 ρ α f), IsDegree 0 f ∧ hf.toL2 hρ = F}
  add_mem' := by
    rintro _ _ ⟨f, hf, h, rfl⟩ ⟨g, hg, h', rfl⟩
    exact ⟨f + g, hf.add hρ hg, fun J hJ ↦ by simp [h J hJ, h' J hJ], toL2_add hρ hf hg⟩
  zero_mem' := ⟨0, MemL2.zero, fun _ _ ↦ rfl, toL2_zero hρ⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, h, rfl⟩
    exact ⟨c • f, hf.const_smul c, fun J hJ ↦ by simp [h J hJ], toL2_const_smul hρ hf c⟩

instance hasOrthogonalProjection_functionsL2 (hρ : IsDefining ρ) :
    (functionsL2 hρ α)ᗮ.HasOrthogonalProjection := by
  have : CompleteSpace (functionsL2 hρ α)ᗮ :=
    (functionsL2 hρ α).isClosed_orthogonal.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- `f_0 = 0` for the component of degree `0`, in terms of the coefficient `f ∅`. -/
theorem degPart_zero_ae_iff : (∀ J, degPart 0 f J =ᵐ[volume.restrict (dom ρ)] 0) ↔
    f ∅ =ᵐ[volume.restrict (dom ρ)] 0 := by
  refine ⟨fun h ↦ by simpa [degPart] using h ∅, fun h J ↦ ?_⟩
  by_cases hJ : J = ∅
  · subst hJ
    simpa [degPart] using h
  · simp [degPart, hJ]

/-- The forms without component of degree `0`, up to null sets. -/
theorem mem_functionsL2_orthogonal_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    hf.toL2 hρ ∈ (functionsL2 hρ α)ᗮ ↔ f ∅ =ᵐ[volume.restrict (dom ρ)] 0 := by
  rw [← degPart_zero_ae_iff]
  constructor
  · intro h
    have hd := hf.degPart hρ 0
    have h1 := h _ ⟨_, hd, isDegree_degPart 0 f, rfl⟩
    rw [inner_toL2 hρ hα, ← degPart_eq_self (isDegree_degPart 0 f), ← ip_degPart_left] at h1
    exact ae_eq_zero_of_ip_self hρ hα hd h1
  · rintro h _ ⟨g, hg, hd, rfl⟩
    rw [inner_toL2 hρ hα, ← degPart_eq_self hd, ← ip_degPart_left,
      ip_congr_ae (f' := (0 : ℂ) • f) (g' := g) (fun J ↦ (h J).trans (by simp [Pi.zero_def]))
        fun J ↦ .rfl, ip_smul_left, zero_mul]

/-- The projection on the forms without component of degree `0`. -/
theorem starProjection_functionsL2_orthogonal (hρ : IsDefining ρ) (hα : 0 < α)
    (hf : MemL2 ρ α f) :
    (functionsL2 hρ α)ᗮ.starProjection (hf.toL2 hρ) =
      (hf.sub hρ (hf.degPart hρ 0)).toL2 hρ := by
  have hd := hf.degPart hρ 0
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := hd.toL2 hρ) ?_ ?_ ?_
  · refine (mem_functionsL2_orthogonal_iff hρ hα _).2 (.of_forall fun z ↦ ?_)
    simp [degPart]
  · exact Submodule.le_orthogonal_orthogonal _ ⟨_, hd, isDegree_degPart 0 f, rfl⟩
  · rw [toL2_sub hρ hf hd, sub_add_cancel]

/-! ## The dictionary -/

theorem isClosedL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    IsClosedL2 ρ α f ↔ hf.toL2 hρ ∈ kerL2 hρ α := by
  rw [mem_kerL2, ← toL2_zero hρ, mem_graphL2_iff hρ hα hf MemL2.zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

theorem isCoclosedL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    IsCoclosedL2 ρ α f ↔ hf.toL2 hρ ∈ (kerL2 hρ α)ᗮ := by
  constructor
  · rintro ⟨-, h⟩ G hG
    obtain ⟨g, hg, rfl⟩ := exists_rep hρ hα G
    rw [inner_toL2 hρ hα]
    exact h g ((isClosedL2_iff hρ hα hg).2 hG)
  · refine fun h ↦ ⟨hf, fun g hg ↦ ?_⟩
    rw [← inner_toL2 hρ hα hf hg.1]
    exact h _ ((isClosedL2_iff hρ hα hg.1).1 hg)

theorem isProj_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hp : MemL2 ρ α p) :
    IsProj ρ α f p ↔ hp.toL2 hρ = (kerL2 hρ α).starProjection (hf.toL2 hρ) := by
  constructor
  · rintro ⟨-, h1, h2⟩
    refine (Submodule.eq_starProjection_of_mem_orthogonal ((isClosedL2_iff hρ hα hp).1 h1)
      ?_).symm
    rw [← toL2_sub hρ hf hp]
    exact (isCoclosedL2_iff hρ hα (hf.sub hρ hp)).1 h2
  · intro h
    refine ⟨hf, (isClosedL2_iff hρ hα hp).2 ?_, (isCoclosedL2_iff hρ hα (hf.sub hρ hp)).2 ?_⟩
    · rw [h]
      exact Submodule.starProjection_apply_mem _ _
    · rw [toL2_sub hρ hf hp, h]
      exact Submodule.sub_starProjection_mem_orthogonal _

theorem isAdjointDbar_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f)
    (hg : MemL2 ρ α g) : IsAdjointDbar ρ α f g ↔
      HilbertComplex.IsAdj (graphL2 hρ α) (hf.toL2 hρ) (hg.toL2 hρ) := by
  constructor
  · rintro ⟨-, -, h⟩ U V hUV
    obtain ⟨u, hu, rfl⟩ := exists_rep hρ hα U
    obtain ⟨v, hv, rfl⟩ := exists_rep hρ hα V
    rw [inner_toL2 hρ hα, inner_toL2 hρ hα]
    exact h u v hu hv ((mem_graphL2_iff hρ hα hu hv).1 hUV)
  · refine fun h ↦ ⟨hf, hg, fun u v hu hv huv ↦ ?_⟩
    rw [← inner_toL2 hρ hα hu hg, ← inner_toL2 hρ hα hv hf]
    exact h _ _ ((mem_graphL2_iff hρ hα hu hv).2 huv)

/-! ## The canonical operator on `L2 ρ α` -/

/-- The projection on the forms without functions preserves `𝒦_α`. -/
theorem proj_mem_kerL2 (hρ : IsDefining ρ) (hα : 0 < α) {F : L2 ρ α} (hF : F ∈ kerL2 hρ α) :
    (functionsL2 hρ α)ᗮ.starProjection F ∈ kerL2 hρ α := by
  obtain ⟨f, hf, rfl⟩ := exists_rep hρ hα F
  have h1 := (isClosedL2_iff hρ hα hf).2 hF
  have h2 : IsClosedL2 ρ α (degPart 0 f) := by
    refine ⟨hf.degPart hρ 0, ?_⟩
    have h := h1.2.degPart 0
    rwa [show degPart 1 (0 : Form n) = 0 by ext J z; simp [degPart]] at h
  rw [starProjection_functionsL2_orthogonal hρ hα hf, toL2_sub hρ hf (hf.degPart hρ 0)]
  exact Submodule.sub_mem _ hF ((isClosedL2_iff hρ hα _).1 h2)

theorem mem_inf_of_mem_graphL2 (hρ : IsDefining ρ) (hα : 0 < α) {U F : L2 ρ α}
    (h : (U, F) ∈ graphL2 hρ α) : F ∈ kerL2 hρ α ⊓ (functionsL2 hρ α)ᗮ := by
  obtain ⟨u, hu, rfl⟩ := exists_rep hρ hα U
  obtain ⟨f, hf, rfl⟩ := exists_rep hρ hα F
  have h1 := (mem_graphL2_iff hρ hα hu hf).1 h
  exact ⟨(isClosedL2_iff hρ hα hf).1 ⟨hf, h1.isWeakDbar_zero⟩,
    (mem_functionsL2_orthogonal_iff hρ hα hf).2
      (h1.empty_ae_eq_zero (isOpen_dom hρ) (hf.locallyIntegrableOn hρ ∅))⟩

/-- The class of a form is the sum of the classes of its components. -/
theorem toL2_eq_sum_degPart (hρ : IsDefining ρ) (hf : MemL2 ρ α f) :
    hf.toL2 hρ = ∑ q ∈ range (n + 1), (hf.degPart hρ q).toL2 hρ := by
  have h : ∀ m, ∃ h : MemL2 ρ α (∑ q ∈ range m, degPart q f),
      h.toL2 hρ = ∑ q ∈ range m, (hf.degPart hρ q).toL2 hρ := by
    intro m
    induction m with
    | zero => exact ⟨MemL2.zero, toL2_zero hρ⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [Finset.sum_range_succ]
      exact ⟨h1.add hρ (hf.degPart hρ m), by rw [toL2_add hρ h1 (hf.degPart hρ m), h2]⟩
  obtain ⟨h1, h2⟩ := h (n + 1)
  rw [← h2]
  congr 1
  exact (sum_degPart f).symm

/-- `Solvable` for forms of mixed degree. -/
theorem exists_mem_graphL2 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {F : L2 ρ α}
    (hF : F ∈ kerL2 hρ α ⊓ (functionsL2 hρ α)ᗮ) : ∃ U, (U, F) ∈ graphL2 hρ α := by
  obtain ⟨f, hf, rfl⟩ := exists_rep hρ hα F
  have h1 := (isClosedL2_iff hρ hα hf).2 hF.1
  have h0 := degPart_zero_ae_iff.2 ((mem_functionsL2_orthogonal_iff hρ hα hf).1 hF.2)
  have h2 : ∀ q, ∃ U, (U, (hf.degPart hρ q).toL2 hρ) ∈ graphL2 hρ α := by
    rintro (_ | q)
    · refine ⟨0, ?_⟩
      rw [(toL2_eq_iff hρ hα (hf.degPart hρ 0) MemL2.zero).2 h0, toL2_zero hρ]
      exact Submodule.zero_mem _
    · have h := h1.2.degPart (q + 1)
      rw [show degPart (q + 1 + 1) (0 : Form n) = 0 by ext J z; simp [degPart]] at h
      obtain ⟨u, -, hu, hd⟩ := hs q _ (isDegree_degPart (q + 1) f) ⟨hf.degPart hρ (q + 1), h⟩
      exact ⟨hu.toL2 hρ, (mem_graphL2_iff hρ hα hu _).2 hd⟩
  choose U hU using h2
  refine ⟨∑ q ∈ range (n + 1), U q, ?_⟩
  rw [toL2_eq_sum_degPart hρ hf]
  have h3 := Submodule.sum_mem (graphL2 hρ α) (t := range (n + 1)) fun q _ ↦ hU q
  convert h3 using 1
  exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

/-- The canonical operator on `L²_α`; it is bounded. On functions it vanishes. -/
theorem exists_isCanon (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) :
    ∃ K : L2 ρ α →L[ℂ] L2 ρ α,
      HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K := by
  obtain ⟨K, hK⟩ := HilbertComplex.exists_canonical (isClosed_graphL2 hρ) (mem_kerL2 hρ)
    (fun _ _ ↦ mem_inf_of_mem_graphL2 hρ hα) (fun _ ↦ exists_mem_graphL2 hρ hα hs)
    fun _ ↦ proj_mem_kerL2 hρ hα
  exact ⟨K, mem_kerL2 hρ, fun _ _ ↦ mem_inf_of_mem_graphL2 hρ hα, fun _ ↦ proj_mem_kerL2 hρ hα,
    fun f ↦ (hK f).1, fun f ↦ (hK f).2⟩

/-- The relation `IsCanonical` in terms of the operator on `L²_α`. -/
theorem isCanonical_iff (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (h0 : f ∅ = 0) (hf : MemL2 ρ α f) (hu : MemL2 ρ α u) :
    IsCanonical ρ α f u ↔ hu.toL2 hρ = K (hf.toL2 hρ) := by
  have h1 : (functionsL2 hρ α)ᗮ.starProjection (hf.toL2 hρ) = hf.toL2 hρ :=
    Submodule.starProjection_eq_self_iff.2
      ((mem_functionsL2_orthogonal_iff hρ hα hf).2 (by rw [h0]))
  constructor
  · rintro ⟨-, h2, p, h3, h4⟩
    have hp := h3.2.1.1
    refine hK.eq_of_mem ((isCoclosedL2_iff hρ hα hu).1 h2) ?_
    rw [h1, ← (isProj_iff hρ hα hf hp).1 h3]
    exact (mem_graphL2_iff hρ hα hu hp).2 h4
  · intro h
    obtain ⟨p, hp, hp'⟩ := exists_rep hρ hα ((kerL2 hρ α).starProjection (hf.toL2 hρ))
    refine ⟨h0, (isCoclosedL2_iff hρ hα hu).2 (h ▸ hK.mem_orthogonal _), p,
      (isProj_iff hρ hα hf hp).2 hp', (mem_graphL2_iff hρ hα hu hp).1 ?_⟩
    have h2 := hK.mem_graph (hf.toL2 hρ)
    rwa [h1, ← hp', ← h] at h2

end CH
