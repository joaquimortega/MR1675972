/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

M. Andersson, J. Boo, J. Ortega-Cerdà, *Canonical homotopy operators for the `∂̄` complex in
strictly pseudoconvex domains*, Bull. Soc. Math. France **126** (1998), 245–271 (MR1675972).

This file imports only `Mathlib` and contains the definitions that appear in the statements of
the main theorems; those of the results that no other proof uses are in `Omitted/Defs.lean`, and
`kahlerMatrix` is in `Adjoint/Divergence.lean`. The definitions that the main theorems use are
copied into `CHChallenge.lean`, so it must stay free of project imports.

## Conventions

* `ℂⁿ` is `Fin n → ℂ` with Lebesgue measure `volume`.
* A form `∑_J f_J dz̄_J` is the family `f : Finset (Fin n) → (Fin n → ℂ) → ℂ` of its coefficients,
  `dz̄_J` being the wedge product in increasing order; a `(0,q)`-form has `f J = 0` for `#J ≠ q`.
* `|dz_j| = 1` for the metric form `i ∑ dz_j ∧ dz̄_j`, whose volume form is `2ⁿ` times Lebesgue
  measure. These are the normalizations of the paper.
* The operator `K_α` is described by the relation `CH.IsCanonical`: `K_α f = u` when `u` is the
  minimal solution of `∂̄u = Πf`, `Π` being the orthogonal projection onto the `∂̄`-closed forms.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

/-! ## Forms and the operator `∂̄` -/

/-- Coefficients of a form `∑_J f_J dz̄_J` on `ℂⁿ`, all degrees together. -/
abbrev Form (n : ℕ) := Finset (Fin n) → (Fin n → ℂ) → ℂ

variable {n : ℕ}

/-- `f` is a `(0,q)`-form. -/
def IsDegree (q : ℕ) (f : Form n) : Prop := ∀ J, #J ≠ q → f J = 0

/-- The component of degree `q` of a form. -/
def degPart (q : ℕ) (f : Form n) : Form n := fun J ↦ if #J = q then f J else 0

/-- The derivative `∂g/∂z_j`. -/
def dz (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (fderiv ℝ g z (Pi.single j 1) - Complex.I * fderiv ℝ g z (Pi.single j Complex.I)) / 2

/-- The derivative `∂g/∂z̄_j`. -/
def dzbar (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (fderiv ℝ g z (Pi.single j 1) + Complex.I * fderiv ℝ g z (Pi.single j Complex.I)) / 2

/-- The sign `(-1)^#{i ∈ J | i < j}` of `dz̄_j ∧ dz̄_{J \ {j}} = ± dz̄_J`. -/
def sgn (j : Fin n) (J : Finset (Fin n)) : ℂ := (-1) ^ #{i ∈ J | i < j}

/-- The wedge product `(∑_j a_j dz̄_j) ∧ v` at a point. -/
def wedge (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) : ℂ :=
  ∑ j ∈ J, sgn j J * a j * v (J.erase j)

/-- The contraction of `v` at a point with the vector `∑_j a_j ∂/∂z̄_j`. -/
def contract (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) : ℂ :=
  ∑ j ∈ Jᶜ, sgn j J * a j * v (insert j J)

/-- `∂̄f`, for differentiable coefficients. -/
def dbar (f : Form n) : Form n := fun J z ↦ ∑ j ∈ J, sgn j J * dzbar j (f (J.erase j)) z

/-- The Lie derivative `∂f/∂z_j`. -/
def lieDz (j : Fin n) (f : Form n) : Form n := fun J ↦ dz j (f J)

/-! ## The metric -/

/-- The inner product of forms at a point, for the Gram matrix `G j k = ⟨dz̄_j, dz̄_k⟩`. -/
def formInner (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) : ℂ :=
  ∑ I, ∑ J, if h : #J = #I then
    (G.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det * v I * conj (w J) else 0

/-- The matrix `∂²ρ/∂z_j∂z̄_k` of the form `β = i∂∂̄ρ`. -/
def betaMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ dz j (dzbar k fun w ↦ (ρ w : ℂ)) z

/-- The components of `∂̄ρ`. -/
def dbarRho (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ := dzbar j (fun w ↦ (ρ w : ℂ)) z

/-- The matrix of the form `Ω = (-ρ) i∂∂̄ log(1/(-ρ))` of (1.2). -/
def omegaMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ -(ρ z : ℂ) * dz j (dzbar k fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) z

/-- The function `B = -ρ + |∂̄ρ|²_β` of Lemma 2.1. -/
def bigB (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  -ρ z + (∑ j, ∑ k, (betaMatrix ρ z)⁻¹ j k * dbarRho ρ z j * conj (dbarRho ρ z k)).re

/-! ## Domains -/

/-- `ρ` is a strictly plurisubharmonic defining function of the smoothly bounded domain
`{ρ < 0}`. -/
structure IsDefining (ρ : (Fin n → ℂ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  nonempty : {z | ρ z < 0}.Nonempty
  isBounded : Bornology.IsBounded {z | ρ z < 0}
  posDef : ∀ z ∈ closure {z | ρ z < 0}, (betaMatrix ρ z).PosDef
  fderiv_ne_zero : ∀ z ∈ frontier {z | ρ z < 0}, fderiv ℝ ρ z ≠ 0

/-- The domain `{ρ < 0}`. -/
def dom (ρ : (Fin n → ℂ) → ℝ) : Set (Fin n → ℂ) := {z | ρ z < 0}

/-- The defining function `|z|² - 1` of the unit ball. -/
def rhoBall (n : ℕ) (z : Fin n → ℂ) : ℝ := ∑ j, ‖z j‖ ^ 2 - 1

/-- The function `ρ̃(z,w) = ρ(z) + |w|²` on `ℂⁿ⁺¹`; `w` is the last coordinate. -/
def rhoUp (ρ : (Fin n → ℂ) → ℝ) (z : Fin (n + 1) → ℂ) : ℝ :=
  ρ (Fin.init z) + ‖z (Fin.last n)‖ ^ 2

/-- The form `f̃(z,w) = f(z)`. -/
def lift (f : Form n) : Form (n + 1) := fun J z ↦
  if Fin.last n ∈ J then 0 else f {j | Fin.castSucc j ∈ J} (Fin.init z)

/-! ## The spaces `L²_α` -/

/-- The integrand of `(f, g)_α`: `(-ρ)^α ⟨f, g⟩_Ω dV`, `dV = Ωⁿ/n!`, without the constant. -/
def density (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) (z : Fin n → ℂ) : ℂ :=
  ((-ρ z) ^ α : ℝ) * formInner (omegaMatrix ρ z)⁻¹ (f · z) (g · z) *
    (2 ^ n * (omegaMatrix ρ z).det)

/-- The inner product `(f, g)_α` of (1.1). -/
def ip (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) : ℂ :=
  (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
    ∫ z in dom ρ, density ρ α f g z

/-- `f ∈ L²_α`. -/
structure MemL2 (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Prop where
  aestronglyMeasurable : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))
  integrable : IntegrableOn (density ρ α f f) (dom ρ)

/-- Test functions on `D`. -/
def IsTest (D : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- `∂̄u = f` on `D` in the sense of distributions. -/
def IsWeakDbar (D : Set (Fin n → ℂ)) (u f : Form n) : Prop :=
  ∀ φ, IsTest D φ → ∀ J,
    ∫ z in D, f J z * φ z = -∑ j ∈ J, sgn j J * ∫ z in D, u (J.erase j) z * dzbar j φ z

/-- `f ∈ 𝒦_α = L²_α ∩ Ker ∂̄`. -/
def IsClosedL2 (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Prop :=
  MemL2 ρ α f ∧ IsWeakDbar (dom ρ) f 0

/-- `f ∈ 𝒦_α^⊥`. -/
def IsCoclosedL2 (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Prop :=
  MemL2 ρ α f ∧ ∀ g, IsClosedL2 ρ α g → ip ρ α f g = 0

/-- `P f = p`, the orthogonal projection of `f ∈ L²_α` onto `𝒦_α`. On functions it is the Bergman
projection `P_α`. -/
def IsProj (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f p : Form n) : Prop :=
  MemL2 ρ α f ∧ IsClosedL2 ρ α p ∧ IsCoclosedL2 ρ α (f - p)

/-- `K_α f = u`, the canonical homotopy operator: `∂̄u` is the projection of `f` on `𝒦_α` and `u`
is orthogonal to `𝒦_α`. Here `f` has no component of degree `0`: that component is `0` everywhere,
not only almost everywhere on `D`. -/
def IsCanonical (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f u : Form n) : Prop :=
  f ∅ = 0 ∧ IsCoclosedL2 ρ α u ∧ ∃ p, IsProj ρ α f p ∧ IsWeakDbar (dom ρ) u p

/-- `K*_α f = v`: the Hilbert space adjoint of `K_α`, on forms without component of degree `0`. -/
def IsCanonicalAdj (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f v : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α v ∧ v ∅ = 0 ∧
    ∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v

/-- `E_α f = e`, where `E_α = K_α K*_α + K*_α K_α` and `K_α` is `0` on functions. -/
def IsGreen (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f e : Form n) : Prop :=
  ∃ s t k₁ k₂, IsCanonicalAdj ρ α f s ∧ IsCanonical ρ α s k₁ ∧
    IsCanonical ρ α (fun J ↦ if J = ∅ then 0 else f J) t ∧ IsCanonicalAdj ρ α t k₂ ∧ e = k₁ + k₂

/-- `f ∈ Dom ∂̄*_α` and `∂̄*_α f = g`, for the von Neumann adjoint. -/
def IsAdjointDbar (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α g ∧ ∀ u v, MemL2 ρ α u → MemL2 ρ α v →
    IsWeakDbar (dom ρ) u v → ip ρ α u g = ip ρ α v f

/-- `f ∈ 𝓔_*`: the coefficients are smooth up to the boundary. -/
def SmoothUpTo (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop :=
  ∀ J, ContDiffOn ℝ ∞ (f J) (closure (dom ρ))

/-- Solvability of `∂̄` in `L²_α`, the weak form of Theorem 2.2 used to define `K_α`. -/
def Solvable (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) : Prop :=
  ∀ q, ∀ f, IsDegree (q + 1) f → IsClosedL2 ρ α f →
    ∃ u, IsDegree q u ∧ MemL2 ρ α u ∧ IsWeakDbar (dom ρ) u f

/-! ## The formal adjoint -/

/-- The vector `∂ρ⌟`: `v_j = ∑_k ⟨dz̄_j, dz̄_k⟩_β ∂ρ/∂z_k`. -/
def gradVec (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k, (betaMatrix ρ z)⁻¹ j k * conj (dbarRho ρ z k)

/-- The formal adjoint `∂̄*_α` on `(0,q)`-forms, by the formula of Proposition 3.1:
`-i(β - γ/B)⌟∂f + ((α + n - q)/B) ∂ρ⌟f`. -/
def dbarStar (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (-∑ k, ((betaMatrix ρ z)⁻¹ j k -
      gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z) * dz k (f (insert j J)) z +
    (α + n - (#J + 1)) / bigB ρ z * gradVec ρ z j * f (insert j J) z)

/-- The formal adjoint `∂̄*_α` in the ball, on `(0,q)`-forms: Proposition 3.1 for `ρ = |z|² - 1`. -/
def dbarStarBall (α : ℝ) (f : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (-dz j (f (insert j J)) z +
    conj (z j) * (∑ k, z k * dz k (f (insert j J)) z + (α + n - (#J + 1)) * f (insert j J) z))

/-! ## The kernels in the ball -/

/-- `ζ̄ · z`. -/
def bdot (ζ z : Fin n → ℂ) : ℂ := ∑ j, conj (ζ j) * z j

/-- `|a|² = (1 - |ζ|²)(1 - |z|²) / |1 - ζ̄·z|²`. -/
def absASq (ζ z : Fin n → ℂ) : ℝ := rhoBall n ζ * rhoBall n z / ‖1 - bdot ζ z‖ ^ 2

/-- The value `P_m^{α,β}(1 - 2t)` of the Jacobi polynomial,
`∑_k (-1)^k C(m,k) (α+β+m+1)_k (α+k+1)_{m-k} t^k / m!`. -/
def jacobiAt (m : ℕ) (α β t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℝ) *
    (ascPochhammer ℝ k).eval (α + β + m + 1) * (ascPochhammer ℝ (m - k)).eval (α + k + 1) *
      t ^ k / m.factorial

/-- `dζ_J`, as a covector at a point. -/
def basisForm (J : Finset (Fin n)) : Finset (Fin n) → ℂ := Pi.single J 1

/-- The coefficient of `dz̄_J` in the kernel (5.2), `q = #J`, as a form in `dζ`. The power
`(dz̄·dζ)^q` is read as `q! ∑ dz̄_J ⊗ dζ_J`, the
`dz̄_j` commuting with the `dζ_k` (NOTEBOOK N-55). -/
def kernelBdry (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let q := #J
  ((q.factorial * Real.Gamma (α + n - q - 1) / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ ((α + n - q - 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ (q + 1))) •
      wedge (fun j ↦ conj (z j)) (basisForm J)

/-- The coefficient of `dz̄_J` in the kernel (5.3), `q = #J`, as a form in `dζ`. The power
`(dz̄·dζ)^q` is read as `q! ∑ dz̄_J ⊗ dζ_J`, the
`dz̄_j` commuting with the `dζ_k` (NOTEBOOK N-55). -/
def kernelInt (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let q := #J
  let zb := fun j ↦ conj (z j)
  let ζb := fun j ↦ conj (ζ j)
  let P₁ : ℂ := jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z)
  let P₂ : ℂ := jacobiAt (n - q - 1) α (-n) (absASq ζ z)
  ((q.factorial * Real.Gamma α * Real.Gamma (n - q) / Real.Gamma (n + α) : ℝ) /
    ((1 - bdot ζ z) ^ ((n + α - q : ℝ) : ℂ) * (1 - bdot z ζ) ^ (q + 1) *
      ((1 - absASq ζ z) ^ n : ℝ))) •
    (((1 - bdot ζ z) * P₁) • wedge zb (basisForm J) +
      (rhoBall n z * P₂) • wedge ζb (basisForm J) +
      P₂ • wedge zb (wedge ζb (contract z (basisForm J))))

/-- `(f, k̄)_α` for a form `f` and a form `k = ∑ k_I dζ_I`; the convention of Remark 3. -/
def pairing (α : ℝ) (f : Form n) (k : (Fin n → ℂ) → Finset (Fin n) → ℂ) : ℂ :=
  ip (rhoBall n) α f fun J ζ ↦ conj (k ζ J)

/-- The operator with kernel (5.3). -/
def opKInt (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = Finset.univ then 0 else pairing α f fun ζ ↦ kernelInt α J ζ z

/-- The operator with kernel (5.2). -/
def opKBdry (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = Finset.univ then 0 else pairing α f fun ζ ↦ kernelBdry α J ζ z

/-- The Bergman projection of a function, with kernel (5.1). -/
def opP (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = ∅ then pairing α f fun ζ ↦ Pi.single ∅ ((1 - bdot ζ z) ^ (-(n + α : ℝ) : ℂ)) else 0

/-! ## The adjoint of `~` -/

/-- The operator `M` of Proposition 5.4, for `g = a + dξ̄ ∧ b` on `ℂⁿ⁺¹`; `ξ` is the last
coordinate. -/
def opM (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form (n + 1)) : Form n := fun J z ↦
  ((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
    (g (J.map Fin.castSuccEmb) (Fin.snoc z (√(-ρ z) * τ)) -
      conj τ / √(-ρ z) * wedge (dbarRho ρ z) (fun I ↦ (-1) ^ #I *
        g (insert (Fin.last n) (I.map Fin.castSuccEmb)) (Fin.snoc z (√(-ρ z) * τ))) J)

/-! ## `(p,q)`-forms in the ball -/

/-- Coefficients `f I J` of a form `∑ f_{IJ} dz̄_J ∧ dz_I` on `ℂⁿ`. -/
abbrev PQForm (n : ℕ) := Finset (Fin n) → Form n

/-- `f` is a `(p,q)`-form. -/
def IsBidegree (p q : ℕ) (f : PQForm n) : Prop := ∀ I J, #I ≠ p ∨ #J ≠ q → f I J = 0

/-- The coefficients are smooth on the closed ball. -/
def PQSmooth (f : PQForm n) : Prop := ∀ I, SmoothUpTo (rhoBall n) (f I)

/-- `f = g` on the open ball. -/
def EqBall (f g : PQForm n) : Prop := ∀ I J, EqOn (f I J) (g I J) (dom (rhoBall n))

/-- The complex conjugate form. -/
def pqConj (f : PQForm n) : PQForm n := fun I J z ↦ (-1) ^ (#I * #J) * conj (f J I z)

/-- `∂̄f`. -/
def pqDbar (f : PQForm n) : PQForm n := fun I ↦ dbar (f I)

/-- `∂f`. -/
def pqD (f : PQForm n) : PQForm n := fun I J z ↦
  (-1) ^ #J * ∑ k ∈ I, sgn k I * dz k (f (I.erase k) J) z

open Classical in
/-- `K_α`, acting on the coefficients of `dζ_I`: the representative that is smooth on the closed
ball. It vanishes on `(p,0)`-forms. -/
def opK (α : ℝ) (f : PQForm n) : PQForm n := fun I J z ↦
  if h : z ∈ closure (dom (rhoBall n)) ∧ ∃ u, SmoothUpTo (rhoBall n) u ∧
    IsCanonical (rhoBall n) α (fun J ↦ if J = ∅ then 0 else f I J) u then h.2.choose J z else 0

open Classical in
/-- The orthogonal projection on the `∂̄`-closed forms, acting on the coefficients of `dζ_I`: it is
`∂̄K_α` on `(p,q)`-forms with `q ≥ 1` and `P_α` on `(p,0)`-forms. -/
def opQ (α : ℝ) (f : PQForm n) : PQForm n := fun I J z ↦
  if h : z ∈ closure (dom (rhoBall n)) ∧ ∃ u, SmoothUpTo (rhoBall n) u ∧
    IsProj (rhoBall n) α (f I) u then h.2.choose J z else 0

/-- `K̄_α f`, the conjugate of `K_α f̄`. -/
def opKbar (α : ℝ) (f : PQForm n) : PQForm n := pqConj (opK α (pqConj f))

/-- The conjugate of `opQ`. -/
def opQbar (α : ℝ) (f : PQForm n) : PQForm n := pqConj (opQ α (pqConj f))

/-- `M_α = (i/2)(K̄_α K_{α+1} - K_α K̄_{α+1})`. -/
def opMdd (α : ℝ) (f : PQForm n) : PQForm n :=
  (Complex.I / 2) • (opKbar α (opK (α + 1) f) - opK α (opKbar (α + 1) f))

/-- `D_α = (Q̄_α Q_α + Q_α Q̄_α)/2`, where `Q_α = opQ α` is `∂̄K_α` on `(p,q)`-forms with `q ≥ 1`
and `P_α` on `(p,0)`-forms. On `(q,q)`-forms with `q ≥ 1` it is `(∂K̄_α ∂̄K_α + ∂̄K_α ∂K̄_α)/2`, as
in the paper; on functions both products are the projection on the constants, `P_α P̄_α`. -/
def opD (α : ℝ) (f : PQForm n) : PQForm n :=
  (1 / 2 : ℂ) • (opQbar α (opQ α f) + opQ α (opQbar α f))

/-- `Π_α = Q_α + Q̄_α - D_α`, the projection on the `∂∂̄`-closed forms. For `q ≥ 1` it is
`∂̄K_α + ∂K̄_α - D_α`, and on functions `P_α + P̄_α - P_α P̄_α`, that is (6.3). -/
def opPi (α : ℝ) (f : PQForm n) : PQForm n := opQ α f + opQbar α f - opD α f

/-- `R_α dθ`, by the formula after (6.5). It depends on `θ` only through `∂θ` and `∂̄θ`. -/
def opRd (α : ℝ) (f : PQForm n) : PQForm n :=
  opKbar α (pqD f) + opK α (pqDbar f) - (1 / 2 : ℂ) •
    (opKbar α (pqD (opK α (pqDbar f))) + opK α (pqDbar (opKbar α (pqD f))))

end CH

/-!
# The boundary complex

Complex tangential `(0,q)`-forms on `∂D`, the inner product `(f, g)_b`, `∂̄_b`, `P_b`, `S_b` and
`K_b`.

### Conventions

* A complex tangential form is represented by a form `f : Form n`, of which only the values on `∂D`
  matter, and of these only the covector `∂̄ρ ∧ f` (p. 250): `f` and `g` represent the same
  tangential form if `TangEq ρ f g`.
* `bdryMeasure ρ` is the measure `σ₀` on `∂D` with `dm = dσ₀ dt`, `t = -ρ` (Lebesgue measure
  `dm`). The measure `dσ = dS/|dρ|_β` of the paper is `2ⁿ det β · σ₀`.
* `(f, g)_b` is `(n-1)!/(2ⁿπⁿ) ∫ ⟨∂̄ρ ∧ f, ∂̄ρ ∧ g⟩_β dσ`, the limit of `(f, g)_α` as `α → 0`.
-/

open Filter
open scoped Topology ENNReal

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
the degrees `1, …, n-2` it is `𝒦_b`. Only the inclusions that are not
immediate are stated. It holds for every defining function: `solvableB`. -/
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

/-!
# The estimates (6.6)–(6.9)

The definitions that occur in the statements of (6.6)–(6.9) and of Proposition 6.4: the norm of a
`(p,q)`-form in the metric `Ω` of the ball, the volume of `Ω` and the surface measure of the
sphere.
-/

namespace CH

variable {n : ℕ}

/-- The square of the norm at `z`, for the metric `Ω` of the ball, of the form with coefficients
`F I J` of `dz̄_J ∧ dz_I`: with `s = 1 - |z|²` and Euclidean norms on the right,
`s² |F|² + s (|∂|z|² ∧ F|² + |∂̄|z|² ∧ F|²) + |∂|z|² ∧ ∂̄|z|² ∧ F|²`.
Its square root is comparable to the expression displayed after (6.9). It is the tensor product of
the norms of `Ω` on `(p,0)`- and on `(0,q)`-forms; see `CH.Kernel.nrmSq_eq_formInner`. -/
def pqNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) : ℝ :=
  (-rhoBall n z) ^ 2 * ∑ I, ∑ J, ‖F I J‖ ^ 2 +
  -rhoBall n z * (∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (F · J) I‖ ^ 2 +
    ∑ I, ∑ J, ‖wedge z (F I) J‖ ^ 2) +
  ∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (fun I' ↦ wedge z (F I') J) I‖ ^ 2

/-- The norm `|f|` at `z` of a `(p,q)`-form, for the metric `Ω` of the ball. -/
def pqNrm (f : PQForm n) (z : Fin n → ℂ) : ℝ := √(pqNrmSq z fun I J ↦ f I J z)

/-- The volume `dV = Ωⁿ/n!` of the ball, `2ⁿ/(1 - |z|²)` times Lebesgue measure. -/
def omegaVolume (n : ℕ) : Measure (Fin n → ℂ) :=
  (volume.restrict (dom (rhoBall n))).withDensity fun z ↦ ENNReal.ofReal (2 ^ n / -rhoBall n z)

/-- The surface measure of the unit sphere of `ℂⁿ`, `n ≥ 1`: `2n` times the image of Lebesgue
measure on the unit ball under `z ↦ z/|z|`, `|z|` the Euclidean length. This is the definition of
`MeasureTheory.Measure.toSphere`, which cannot be used here because the norm of `Fin n → ℂ` is not
Euclidean. The total mass is `2πⁿ/(n-1)!`; see `CH.sphereMeasure_univ`. -/
def sphereMeasure (n : ℕ) : Measure (Fin n → ℂ) :=
  (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map
    fun z ↦ ((√(∑ j, ‖z j‖ ^ 2))⁻¹ : ℝ) • z

end CH
