/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Pinned statements

The main theorems, before they move to their modules (see `blueprint/README.md`).
-/

public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n q : ℕ} {ρ : (Fin n → ℂ) → ℝ} {α : ℝ} {f g u : Form n}

/-! ### Section 2 -/

/-- **Lemma 2.1**, first formula. -/
theorem lemma21_inner (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0)
    (v w : Finset (Fin n) → ℂ) :
    formInner (omegaMatrix ρ z)⁻¹ v w = (-ρ z * formInner (betaMatrix ρ z)⁻¹ v w +
      formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) v) (wedge (dbarRho ρ z) w)) /
        bigB ρ z := by
  sorry

/-- **Lemma 2.1**, second formula: `(-ρ) dV = B βⁿ/n!`. -/
theorem lemma21_volume (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    -ρ z * (omegaMatrix ρ z).det = bigB ρ z * (betaMatrix ρ z).det := by
  sorry

/-- **Lemma 2.1**: `B` is smooth up to the boundary and positive. -/
theorem lemma21_bigB (hρ : IsDefining ρ) :
    ContDiffOn ℝ ∞ (bigB ρ) (closure (dom ρ)) ∧ ∀ z ∈ closure (dom ρ), 0 < bigB ρ z := by
  sorry

/-- `∂̄` is solvable in `L²_α` of the ball, for every `α > 0` (Theorem 2.2, weak form). -/
theorem solvable_ball (hα : 0 < α) : Solvable (rhoBall n) α := by
  sorry

/-! ### Section 3 -/

/-- **Proposition 3.1**: `dbarStar` is the formal adjoint of `∂̄`. -/
theorem prop31 (hρ : IsDefining ρ) (hf : ∀ J, ContDiffOn ℝ 1 (f J) (dom ρ))
    (hg : ∀ J, IsTest (dom ρ) (g J)) : ip ρ α (dbar f) g = ip ρ α f (dbarStar ρ α g) := by
  sorry

/-- **Proposition 3.2**. -/
theorem prop32 (j : Fin n) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ∀ J, ContDiffOn ℝ 2 (f J) U) (J : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ U) :
    lieDz j (dbarStarBall α f) J z = dbarStarBall (α + 1) (lieDz j f) J z := by
  sorry

/-- **Propositions 3.3 and 3.6**: every form smooth up to the boundary is in `Dom ∂̄*_α`. -/
theorem prop36 (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f) :
    IsAdjointDbar ρ α f (dbarStar ρ α f) := by
  sorry

/-- **Proposition 3.4**: for `α ≥ 1` the weak and the von Neumann adjoint coincide. -/
theorem prop34 (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f) :
    IsAdjointDbar ρ α f g := by
  sorry

/-- Existence of the canonical operator, given the solvability of `∂̄`. -/
theorem exists_isCanonical (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) (h0 : f ∅ = 0) : ∃ u, IsCanonical ρ α f u := by
  sorry

/-- Uniqueness of the canonical operator. -/
theorem IsCanonical.ae_eq (hρ : IsDefining ρ) (hα : 0 < α) {u v : Form n}
    (hu : IsCanonical ρ α f u) (hv : IsCanonical ρ α f v) (J : Finset (Fin n)) :
    u J =ᵐ[volume.restrict (dom ρ)] v J := by
  sorry

/-- The homotopy relation **(1.3)**: `K_α ∂̄f + ∂̄K_α f = f - P_α f`. -/
theorem homotopy (hρ : IsDefining ρ) (hα : 0 < α) {f₀ p v w : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g)
    (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0) (hp : IsProj ρ α f₀ p)
    (hv : IsCanonical ρ α g v) (hw : IsCanonical ρ α (f - f₀) w) :
    IsWeakDbar (dom ρ) w (f - p - v) := by
  sorry

/-- **Proposition 3.7**: the adjoint `v = K*_α f` exists, is in `Dom ∂̄*_α`, and
`∂̄*_α K*_α f = f - p`, where `p` is the projection of `f` on `𝒦_α`; `p = ∂̄K_α f` in positive
degree and `p = P_α f` on functions. -/
theorem prop37 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {p : Form n}
    (hp : IsProj ρ α f p) : ∃ v, v ∅ = 0 ∧
      (∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v) ∧ IsAdjointDbar ρ α v (f - p) := by
  sorry

/-- **(3.6)**: `□_α` is surjective on the complement of the holomorphic functions. Here `e` is
`E_α f`, `a = ∂̄*_α e` and `b = ∂̄e`. -/
theorem eq36 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {f₀ p : Form n}
    (hf : MemL2 ρ α f) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0) (hp : IsProj ρ α f₀ p) :
    ∃ e a b c d, IsAdjointDbar ρ α e a ∧ IsWeakDbar (dom ρ) e b ∧ IsWeakDbar (dom ρ) a c ∧
      IsAdjointDbar ρ α b d ∧ MemL2 ρ α c ∧ f - p = c + d := by
  sorry

/-! ### Section 4 -/

/-- `ρ̃` is a strictly plurisubharmonic defining function. -/
theorem IsDefining.rhoUp (hρ : IsDefining ρ) : IsDefining (rhoUp ρ) := by
  sorry

/-- **Proposition 4.1 (i)**. -/
theorem prop41_i (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    ip (rhoUp ρ) (α - 1) (lift f) (lift g) = ip ρ α f g := by
  sorry

/-- **Proposition 4.1 (i)**, the membership. -/
theorem prop41_i_mem (hρ : IsDefining ρ) (hα : 1 < α) :
    MemL2 (rhoUp ρ) (α - 1) (lift f) ↔ MemL2 ρ α f := by
  sorry

/-- **Proposition 4.1 (ii)**. -/
theorem prop41_ii (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IsWeakDbar (dom (rhoUp ρ)) (lift f) (lift g) ↔ IsWeakDbar (dom ρ) f g := by
  sorry

/-- **Proposition 4.1 (iii)**. -/
theorem prop41_iii (hρ : IsDefining ρ) (hf : ∀ J, ContDiffOn ℝ 1 (f J) (dom ρ))
    (J : Finset (Fin (n + 1))) {z : Fin (n + 1) → ℂ} (hz : z ∈ dom (rhoUp ρ)) :
    lift (dbarStar ρ α f) J z = dbarStar (rhoUp ρ) (α - 1) (lift f) J z := by
  sorry

/-- **Proposition 4.1 (iv)**. -/
theorem prop41_iv (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCoclosedL2 (rhoUp ρ) (α - 1) (lift f) ↔ IsCoclosedL2 ρ α f := by
  sorry

/-- **Theorem 4.3**, the operator `K_α`. -/
theorem theorem43_canonical (hρ : IsDefining ρ) (hα : 1 < α) :
    IsCanonical (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsCanonical ρ α f u := by
  sorry

/-- **Theorem 4.3** and **Proposition 4.1 (v)**, the projection on the `∂̄`-closed forms. -/
theorem theorem43_proj (hρ : IsDefining ρ) (hα : 1 < α) :
    IsProj (rhoUp ρ) (α - 1) (lift f) (lift u) ↔ IsProj ρ α f u := by
  sorry

/-- **Proposition 5.4**: `M` is the adjoint of `~`. -/
theorem prop54 (hρ : IsDefining ρ) (hα : 1 < α) (hf : MemL2 ρ α f) {g : Form (n + 1)}
    (hg : MemL2 (rhoUp ρ) (α - 1) g) :
    MemL2 ρ α (opM ρ α g) ∧ ip (rhoUp ρ) (α - 1) (lift f) g = ip ρ α f (opM ρ α g) := by
  sorry

/-! ### Section 5 -/

/-- The Bergman projection of the ball has the kernel (5.1). -/
theorem bergman_ball (hα : 0 < α) (hf : MemL2 (rhoBall n) α f) (h0 : IsDegree 0 f) :
    IsProj (rhoBall n) α f (opP α f) := by
  sorry

/-- **Theorem 5.1 (5.3)**: the canonical operator of the ball has the kernel (5.3). -/
theorem theorem51_interior (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    IsCanonical (rhoBall n) α f (opKInt α f) := by
  sorry

/-- **Theorem 5.1 (5.2)**: at boundary points the complex tangential part of `K_α f` is given by
the kernel (5.2). -/
theorem theorem51_boundary (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) {z : Fin n → ℂ}
    (hz : rhoBall n z = 0) : wedge z (u · z) = wedge z (opKBdry α f · z) := by
  sorry

/-- **Theorem 5.2** for `K_α`. -/
theorem theorem52_canonical (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ u, SmoothUpTo (rhoBall n) u ∧ IsCanonical (rhoBall n) α f u := by
  sorry

/-- **Theorem 5.2** for the orthogonal projections; in degree `0` this is `P_α`. -/
theorem theorem52_proj (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p, SmoothUpTo (rhoBall n) p ∧ IsProj (rhoBall n) α f p := by
  sorry

/-- **Theorem 5.2** for the adjoint `K*_α`. -/
theorem theorem52_adjoint (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ v ∅ = 0 ∧
      ∀ g u, IsCanonical (rhoBall n) α g u → ip (rhoBall n) α u f = ip (rhoBall n) α g v := by
  sorry

/-- **Theorem 5.2** for the equation `□_α v = f - P_α f`. -/
theorem theorem52_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) : ∃ v p,
    SmoothUpTo (rhoBall n) v ∧ IsProj (rhoBall n) α (fun J ↦ if J = ∅ then f ∅ else 0) p ∧
      ∀ J, EqOn (dbar (dbarStarBall α v) J + dbarStarBall α (dbar v) J) (f J - p J)
        (dom (rhoBall n)) := by
  sorry

/-! ### Section 6 -/

/-- **Theorem 6.1 (6.2)**: `∂/∂z_j K_α = K_{α+1} ∂/∂ζ_j`. -/
theorem theorem61_canonical (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) :
    IsCanonical (rhoBall n) (α + 1) (lieDz j f) (lieDz j u) := by
  sorry

/-- **Theorem 6.1 (6.1)**: `∂/∂z_j P_α = P_{α+1} ∂/∂ζ_j`, for forms of any degree. -/
theorem theorem61_proj (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsProj (rhoBall n) α f u) :
    IsProj (rhoBall n) (α + 1) (lieDz j f) (lieDz j u) := by
  sorry

section PQForms

variable {p : ℕ} {f θ : PQForm n}

/-- **Proposition 6.2** for `K_α`. -/
theorem prop62_canonical (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opK α f)) (-opK (α + 1) (pqD f)) := by
  sorry

/-- **Proposition 6.2** for the projections; on `(p,0)`-forms `opQ` is `P_α`. -/
theorem prop62_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opQ α f)) (opQ (α + 1) (pqD f)) := by
  sorry

/-- The homotopy formula for `(p,q)`-forms, `q ≥ 1`. -/
theorem homotopy_pq (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q) (hd : IsBidegree p q f) :
    EqBall (pqDbar (opK α f) + opK α (pqDbar f)) f := by
  sorry

/-- **Theorem 6.3 (a)**: `D_α` is a projection onto the `d`-closed forms. -/
theorem theorem63_a (hα : 0 < α) (hf : PQSmooth f) (hd : IsBidegree q q f) :
    PQSmooth (opD α f) ∧ EqBall (pqD (opD α f)) 0 ∧ EqBall (pqDbar (opD α f)) 0 ∧
      (EqBall (pqD f) 0 → EqBall (pqDbar f) 0 → EqBall (opD α f) f) := by
  sorry

/-- **Theorem 6.3 (b)**: `Π_α` is a projection onto the `∂∂̄`-closed forms. -/
theorem theorem63_b (hα : 0 < α) (hf : PQSmooth f) (hd : IsBidegree q q f) :
    PQSmooth (opPi α f) ∧ EqBall (pqD (pqDbar (opPi α f))) 0 ∧
      (EqBall (pqD (pqDbar f)) 0 → EqBall (opPi α f) f) := by
  sorry

/-- **Theorem 6.3 (c), (6.4)**: `M_α(i∂∂̄u) = u - Π_α u`. -/
theorem theorem63_c1 (hα : 0 < α) (hf : PQSmooth f) (hd : IsBidegree q q f) :
    EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f) := by
  sorry

/-- **Theorem 6.3 (c), (6.5)**: `i∂∂̄M_α θ = D_{α+1} θ = θ - R_{α+1} dθ`. -/
theorem theorem63_c2 (hα : 0 < α) (hθ : PQSmooth θ) (hq : 1 ≤ q) (hd : IsBidegree q q θ) :
    EqBall (Complex.I • pqD (pqDbar (opMdd α θ))) (opD (α + 1) θ) ∧
      EqBall (opD (α + 1) θ) (θ - opRd (α + 1) θ) := by
  sorry

end PQForms

end CH
