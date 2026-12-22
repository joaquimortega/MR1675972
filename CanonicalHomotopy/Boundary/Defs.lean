/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# The boundary complex: definitions

Complex tangential `(0,q)`-forms on `∂D`, the inner product `(f, g)_b`, `∂̄_b`, `P_b`, `S_b` and
`K_b`; see `blueprint/M12_Boundary.md`, section 1. This file imports only `CanonicalHomotopy.Defs`.

## Conventions

* A complex tangential form is represented by a form `f : Form n`, of which only the values on `∂D`
  matter, and of these only the covector `∂̄ρ ∧ f` (p. 250): `f` and `g` represent the same
  tangential form if `TangEq ρ f g`.
* `bdryMeasure ρ` is the measure `σ₀` on `∂D` with `dm = dσ₀ dt`, `t = -ρ` (Lebesgue measure
  `dm`). The measure `dσ = dS/|dρ|_β` of the paper is `2ⁿ det β · σ₀`.
* `(f, g)_b` is `(n-1)!/(2ⁿπⁿ) ∫ ⟨∂̄ρ ∧ f, ∂̄ρ ∧ g⟩_β dσ`, the limit of `(f, g)_α` as `α → 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ}

/-! ## The measure on `∂D` -/

/-- `σ` is the measure on `∂D` with `dm = dσ dt`, `t = -ρ`: the limit of the normalized Lebesgue
measures of the shells `{0 < -ρ < ε}`. -/
structure IsLevelMeasure (ρ : (Fin n → ℂ) → ℝ) (σ : Measure (Fin n → ℂ)) : Prop where
  isFiniteMeasure : IsFiniteMeasure σ
  ae_mem : ∀ᵐ x ∂σ, x ∈ frontier (dom ρ)
  tendsto : ∀ φ : (Fin n → ℂ) → ℝ, Continuous φ →
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ z in {z | -ε < ρ z ∧ ρ z < 0}, φ z) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂σ))

open scoped Classical in
/-- The measure `σ₀ = dS/|∇ρ|` on `∂D`. It exists for every defining function:
`exists_isLevelMeasure`. -/
def bdryMeasure (ρ : (Fin n → ℂ) → ℝ) : Measure (Fin n → ℂ) :=
  if h : ∃ σ, IsLevelMeasure ρ σ then h.choose else 0

/-! ## Complex tangential forms -/

/-- The covector `∂̄ρ ∧ f` at `x`, which determines `f|_b`. -/
def tang (ρ : (Fin n → ℂ) → ℝ) (f : Form n) (x : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  wedge (dbarRho ρ x) (f · x)

/-- `f|_b = g|_b` almost everywhere on `∂D`. -/
def TangEq (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) : Prop :=
  ∀ᵐ x ∂bdryMeasure ρ, tang ρ f x = tang ρ g x

/-- The integrand of `(f, g)_b`, `⟨∂̄ρ ∧ f, ∂̄ρ ∧ g⟩_β 2ⁿ det β`, without the constant. -/
def densityB (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) (x : Fin n → ℂ) : ℂ :=
  formInner (betaMatrix ρ x)⁻¹ (tang ρ f x) (tang ρ g x) * (2 ^ n * (betaMatrix ρ x).det)

/-- The inner product `(f, g)_b`. -/
def ipB (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) : ℂ :=
  (((n - 1).factorial : ℝ) / (2 ^ n * Real.pi ^ n) : ℝ) * ∫ x, densityB ρ f g x ∂bdryMeasure ρ

/-- `f|_b ∈ L²_b(∂D)`. -/
structure MemL2B (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop where
  aestronglyMeasurable : ∀ K, AEStronglyMeasurable (fun x ↦ tang ρ f x K) (bdryMeasure ρ)
  integrable : Integrable (densityB ρ f f) (bdryMeasure ρ)

/-- `f|_b` is smooth: the coefficients of `∂̄ρ ∧ f` on `∂D` are restrictions of functions that are
smooth on the closure of `D`. -/
def IsSmoothB (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop :=
  ∀ K, ∃ G : (Fin n → ℂ) → ℂ, ContDiffOn ℝ ∞ G (closure (dom ρ)) ∧
    ∀ x ∈ frontier (dom ρ), tang ρ f x K = G x

/-! ## The operator `∂̄_b` and its adjoint -/

/-- `∂̄_b u = f` in the sense of distributions on `∂D`:
`∫ (∂̄ρ ∧ f) φ dσ₀ = ∫ ∂̄φ ∧ (∂̄ρ ∧ u) dσ₀` for all smooth functions `φ`. -/
def IsWeakDbarB (ρ : (Fin n → ℂ) → ℝ) (u f : Form n) : Prop :=
  ∀ φ : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ φ → ∀ K,
    ∫ x, tang ρ f x K * φ x ∂bdryMeasure ρ =
      ∫ x, wedge (fun j ↦ dzbar j φ x) (tang ρ u x) K ∂bdryMeasure ρ

/-- `f|_b ∈ 𝒦_b = L²_b ∩ Ker ∂̄_b`. -/
def IsClosedB (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop := MemL2B ρ f ∧ IsWeakDbarB ρ f 0

/-- `f|_b ∈ 𝒦_b^⊥`. -/
def IsCoclosedB (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop :=
  MemL2B ρ f ∧ ∀ g, IsClosedB ρ g → ipB ρ f g = 0

/-- `f ∈ Dom ∂̄*_b` and `∂̄*_b f = g`, for the von Neumann adjoint. -/
def IsAdjointDbarB (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) : Prop :=
  MemL2B ρ f ∧ MemL2B ρ g ∧ ∀ u v, MemL2B ρ u → MemL2B ρ v →
    IsWeakDbarB ρ u v → ipB ρ u g = ipB ρ v f

/-! ## The operators `P_b`, `S_b`, `K_b` -/

/-- `p` is the orthogonal projection of `f` on `𝒦_b`; on functions it is `P_b f`. -/
def IsProjB (ρ : (Fin n → ℂ) → ℝ) (f p : Form n) : Prop :=
  MemL2B ρ f ∧ IsClosedB ρ p ∧ IsCoclosedB ρ (f - p)

/-- `s` is the orthogonal projection of `f` on `Ker ∂̄*_b`; on `(0,n-1)`-forms it is `S_b f`. -/
def IsSzegoB (ρ : (Fin n → ℂ) → ℝ) (f s : Form n) : Prop :=
  MemL2B ρ f ∧ IsAdjointDbarB ρ s 0 ∧ ∀ k, IsAdjointDbarB ρ k 0 → ipB ρ (f - s) k = 0

/-- `K_b f = u`: `u` is orthogonal to `𝒦_b` and `∂̄_b u = f - s` with `s ∈ Ker ∂̄*_b`. So `u` is the
minimal solution of `∂̄_b u = f` if `f` is in the range of `∂̄_b`, and `0` if `∂̄*_b f = 0`. -/
def IsCanonicalB (ρ : (Fin n → ℂ) → ℝ) (f u : Form n) : Prop :=
  MemL2B ρ f ∧ IsCoclosedB ρ u ∧ ∃ s, IsAdjointDbarB ρ s 0 ∧ IsWeakDbarB ρ u (f - s)

/-- The result on `∂̄_b` quoted from [13] on p. 250: the range of `∂̄_b` is `(Ker ∂̄*_b)^⊥`, and in
the degrees `1, …, n-2` it is `𝒦_b`. It is a hypothesis where it is used. -/
def SolvableB (ρ : (Fin n → ℂ) → ℝ) : Prop :=
  (∀ f, MemL2B ρ f → (∀ s, IsAdjointDbarB ρ s 0 → ipB ρ f s = 0) →
    ∃ u, MemL2B ρ u ∧ IsWeakDbarB ρ u f) ∧
  ∀ q, 1 ≤ q → q + 2 ≤ n → ∀ f, IsDegree q f → IsClosedB ρ f →
    ∃ u, MemL2B ρ u ∧ IsWeakDbarB ρ u f

/-! ## Forms on `∂D̃` -/

/-- The uniform probability measure on the unit circle of `ℂ`. -/
def circleMeasure : Measure ℂ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) •
    (volume.restrict (Ioc (-Real.pi) Real.pi)).map fun θ : ℝ ↦ Complex.exp (θ * Complex.I)

/-- The operator `M` of Proposition 5.4 for `α = 1`, the adjoint of `f ↦ f̃|_b`: the mean of
`a - (τ̄/√(-ρ)) ∂̄ρ ∧ b` over the circle `|τ| = 1`, for `g = a + dw̄ ∧ b`. -/
def opMB (ρ : (Fin n → ℂ) → ℝ) (g : Form (n + 1)) : Form n := fun J z ↦
  ∫ τ, (g (J.map Fin.castSuccEmb) (Fin.snoc z (√(-ρ z) * τ)) -
    conj τ / √(-ρ z) * wedge (dbarRho ρ z) (fun I ↦ (-1) ^ #I *
      g (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z (√(-ρ z) * τ))) J)
    ∂circleMeasure

/-- The pull-back of `g` by the rotation `r(z, w) = (z, c w)`, `|c| = 1`. -/
def rotPull (c : ℂ) (g : Form (n + 1)) : Form (n + 1) := fun J x ↦
  (if Fin.last n ∈ J then conj c else 1) * g J (Fin.snoc (Fin.init x) (c * x (Fin.last n)))

/-- `g|_b` is an invariant form on `∂D̃`. -/
def IsRotInvariant (ρ : (Fin n → ℂ) → ℝ) (g : Form (n + 1)) : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → TangEq (rhoUp ρ) (rotPull c g) g

end CH
