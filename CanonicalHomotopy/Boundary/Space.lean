/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Level
public import CanonicalHomotopy.Adjoint

/-!
# The space `L²_b(∂D)` and the operators `P_b`, `S_b`, `K_b`

Algebra of `ipB` and `IsWeakDbarB`, uniqueness, and the homotopy relation; see
`blueprint/M12_Boundary.md`, section 5.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}


/-! ## `tang` and `TangEq` -/

theorem tang_add (f g : Form n) (x : Fin n → ℂ) :
    tang ρ (f + g) x = tang ρ f x + tang ρ g x := wedge_add _ _ _

theorem tang_smul (c : ℂ) (f : Form n) (x : Fin n → ℂ) :
    tang ρ (c • f) x = c • tang ρ f x := wedge_smul _ _ _

theorem tang_sub (f g : Form n) (x : Fin n → ℂ) :
    tang ρ (f - g) x = tang ρ f x - tang ρ g x := by
  sorry

/-- The components of `∂̄ρ ∧ f`. -/
theorem tang_degPart (q : ℕ) (f : Form n) (x : Fin n → ℂ) (K : Finset (Fin n)) :
    tang ρ (degPart q f) x K = if #K = q + 1 then tang ρ f x K else 0 := by
  sorry

theorem TangEq.densityB {f' g' : Form n} (hf : TangEq ρ f f') (hg : TangEq ρ g g') :
    CH.densityB ρ f g =ᵐ[bdryMeasure ρ] CH.densityB ρ f' g' := by
  sorry

theorem TangEq.ipB {f' g' : Form n} (hf : TangEq ρ f f') (hg : TangEq ρ g g') :
    CH.ipB ρ f g = CH.ipB ρ f' g' := by
  sorry

theorem TangEq.memL2B (h : TangEq ρ f g) (hf : MemL2B ρ f) : MemL2B ρ g := by
  sorry

theorem TangEq.isWeakDbarB {u' f' : Form n} (hu : TangEq ρ u u') (hf : TangEq ρ f f')
    (h : IsWeakDbarB ρ u f) : IsWeakDbarB ρ u' f' := by
  sorry

/-! ## The space `L²_b` -/

/-- The integrand of `(f, g)_b` is controlled by those of the norms. -/
theorem norm_densityB_le (hρ : IsDefining ρ) (f g : Form n) {x : Fin n → ℂ}
    (hx : x ∈ closure (dom ρ)) :
    ‖densityB ρ f g x‖ ≤ ‖densityB ρ f f x‖ + ‖densityB ρ g g x‖ := by
  sorry

/-- The form `⟨v, v⟩_β 2ⁿ det β` dominates the Euclidean norm of `v` on the closure of `D`. -/
theorem exists_sq_norm_le_formInner (hρ : IsDefining ρ) : ∃ C : ℝ, ∀ x ∈ closure (dom ρ),
    ∀ (v : Finset (Fin n) → ℂ) (K : Finset (Fin n)), ‖v K‖ ^ 2 ≤
      C * ‖formInner (betaMatrix ρ x)⁻¹ v v * (2 ^ n * (betaMatrix ρ x).det)‖ := by
  sorry

/-- On `∂D` the integrand of the norm is comparable with `|∂̄ρ ∧ f|²`. -/
theorem exists_sq_norm_tang_le (hρ : IsDefining ρ) :
    ∃ C, ∀ x ∈ closure (dom ρ), ∀ f : Form n, ∀ K,
      ‖tang ρ f x K‖ ^ 2 ≤ C * ‖densityB ρ f f x‖ := by
  sorry

theorem MemL2B.integrable_densityB (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    Integrable (densityB ρ f g) (bdryMeasure ρ) := by
  sorry

theorem MemL2B.memLp_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    MemLp (fun x ↦ tang ρ f x K) 2 (bdryMeasure ρ) := by
  sorry

theorem MemL2B.integrable_tang (hρ : IsDefining ρ) (hf : MemL2B ρ f) (K : Finset (Fin n)) :
    Integrable (fun x ↦ tang ρ f x K) (bdryMeasure ρ) := by
  sorry

theorem MemL2B.zero : MemL2B ρ (0 : Form n) := by
  sorry

theorem MemL2B.const_smul (hf : MemL2B ρ f) (c : ℂ) : MemL2B ρ (c • f) := by
  sorry

theorem MemL2B.add (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    MemL2B ρ (f + g) := by
  sorry

theorem MemL2B.sub (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g) :
    MemL2B ρ (f - g) := by
  sorry

theorem MemL2B.degPart (hρ : IsDefining ρ) (hf : MemL2B ρ f) (q : ℕ) :
    MemL2B ρ (degPart q f) := by
  sorry

theorem ipB_conj_symm (hρ : IsDefining ρ) (f g : Form n) : conj (ipB ρ f g) = ipB ρ g f := by
  sorry

theorem ipB_smul_left (c : ℂ) (f g : Form n) : ipB ρ (c • f) g = c * ipB ρ f g := by
  sorry

theorem ipB_add_left (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ (f + g) h = ipB ρ f h + ipB ρ g h := by
  sorry

theorem ipB_sub_left (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ (f - g) h = ipB ρ f h - ipB ρ g h := by
  sorry

theorem ipB_sub_right (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hg : MemL2B ρ g)
    (hh : MemL2B ρ h) : ipB ρ f (g - h) = ipB ρ f g - ipB ρ f h := by
  sorry

theorem ipB_degPart_left (q : ℕ) (f g : Form n) :
    ipB ρ (degPart q f) g = ipB ρ f (degPart q g) := by
  sorry

theorem tangEq_zero_of_ipB_self (hρ : IsDefining ρ) (hf : MemL2B ρ f) (h : ipB ρ f f = 0) :
    TangEq ρ f 0 := by
  sorry

/-! ## The operator `∂̄_b` -/

theorem IsWeakDbarB.sub (hρ : IsDefining ρ) {f' u' : Form n} (h : IsWeakDbarB ρ u f)
    (h' : IsWeakDbarB ρ u' f') (hu : MemL2B ρ u) (hf : MemL2B ρ f) (hu' : MemL2B ρ u')
    (hf' : MemL2B ρ f') : IsWeakDbarB ρ (u - u') (f - f') := by
  sorry

/-- `∂̄_b² = 0`. -/
theorem IsWeakDbarB.isWeakDbarB_zero (hρ : IsDefining ρ) (hu : MemL2B ρ u) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : IsWeakDbarB ρ f 0 := by
  sorry

theorem IsWeakDbarB.degPart (h : IsWeakDbarB ρ u f) (q : ℕ) :
    IsWeakDbarB ρ (degPart q u) (degPart (q + 1) f) := by
  sorry

/-- `∂̄_b u` has no component of degree `0`. -/
theorem IsWeakDbarB.tangEq_degPart_zero (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (h : IsWeakDbarB ρ u f) : TangEq ρ (CH.degPart 0 f) 0 := by
  sorry

/-- Every form of degree `≥ n - 1` is `∂̄_b`-closed. -/
theorem isWeakDbarB_zero_of_isDegree {q : ℕ} (hq : n ≤ q + 1) (hf : IsDegree q f) :
    IsWeakDbarB ρ f 0 := by
  sorry

/-! ## Uniqueness -/

theorem tangEq_zero_of_isClosedB_of_isCoclosedB (hρ : IsDefining ρ) (h : IsClosedB ρ f)
    (h' : IsCoclosedB ρ f) : TangEq ρ f 0 := by
  sorry

theorem IsProjB.tangEq (hρ : IsDefining ρ) {p' : Form n} (h : IsProjB ρ f p)
    (h' : IsProjB ρ f p') : TangEq ρ p p' := by
  sorry

theorem IsSzegoB.tangEq (hρ : IsDefining ρ) {s s' : Form n} (h : IsSzegoB ρ f s)
    (h' : IsSzegoB ρ f s') : TangEq ρ s s' := by
  sorry

theorem IsCanonicalB.tangEq (hρ : IsDefining ρ) {u' : Form n} (h : IsCanonicalB ρ f u)
    (h' : IsCanonicalB ρ f u') : TangEq ρ u u' := by
  sorry

/-- `K_b f = 0` if `∂̄*_b f = 0`. -/
theorem isCanonicalB_zero (hf : IsAdjointDbarB ρ f 0) : IsCanonicalB ρ f 0 := by
  sorry

/-- `∂̄_b K_b ∂̄_b f = ∂̄_b f`. -/
theorem IsCanonicalB.isWeakDbarB (hρ : IsDefining ρ) (hf : MemL2B ρ f)
    (hfg : IsWeakDbarB ρ f g) (hv : IsCanonicalB ρ g v) : IsWeakDbarB ρ v g := by
  sorry

/-- The homotopy relation of p. 251, `∂̄_b K_b f + K_b ∂̄_b f = f - P_b f - S_b f`, for `n ≥ 2`.
Here `P_b` acts on the component of degree `0` and `S_b` on that of degree `n - 1`. -/
theorem homotopyB (hρ : IsDefining ρ) (hn : 2 ≤ n) (hs : SolvableB ρ) {s w : Form n}
    (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s)
    (hv : IsCanonicalB ρ g v) (hw : IsCanonicalB ρ f w) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  sorry

end CH
