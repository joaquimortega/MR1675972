/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs
public import CanonicalHomotopy.Adjoint.Divergence

/-!
# Definitions for the results that no proof needs

The `(p,q)`-forms of Remark 1 with the metrics `Ω` and `ω = i∂∂̄ log(1/(-ρ))` (`kahlerMatrix`), the
fibre integrals of Remark 6 and the operator `H'_α` of Lemma 5.3; see `blueprint/M16_Omitted.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ}

/-! ## Remark 1 -/

/-- The inner product at a point of the forms `∑ v I J dz̄_J ∧ dz_I`, for the Gram matrix
`G j k = ⟨dz̄_j, dz̄_k⟩`; that of the `dz_j` is its conjugate. -/
def pqFormInner (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → Finset (Fin n) → ℂ) : ℂ :=
  ∑ I, ∑ I', if h : #I' = #I then
    conj (G.submatrix (I.orderEmbOfFin rfl) (I'.orderEmbOfFin h)).det * formInner G (v I) (w I')
  else 0

/-- `(-ρ)^α ⟨f, g⟩_Ω dV`, `dV = Ωⁿ/n!`, for `(p,q)`-forms. -/
def pqDensity (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : PQForm n) (z : Fin n → ℂ) : ℂ :=
  ((-ρ z) ^ α : ℝ) * pqFormInner (omegaMatrix ρ z)⁻¹ (f · · z) (g · · z) *
    (2 ^ n * (omegaMatrix ρ z).det)

/-- `(-ρ)^ℓ ⟨f, g⟩_ω ωⁿ/n!`, for `(p,q)`-forms. -/
def kahlerDensity (ρ : (Fin n → ℂ) → ℝ) (ℓ : ℝ) (f g : PQForm n) (z : Fin n → ℂ) : ℂ :=
  ((-ρ z) ^ ℓ : ℝ) * pqFormInner (kahlerMatrix ρ z)⁻¹ (f · · z) (g · · z) *
    (2 ^ n * (kahlerMatrix ρ z).det)

/-- The inner product `(f, g)_α` of (1.1) for `(p,q)`-forms. -/
def pqIp (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : PQForm n) : ℂ :=
  (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
    ∫ z in dom ρ, pqDensity ρ α f g z

/-- The inner product of the norm `‖f‖_{ℓ,ω}` of Remark 1. -/
def kahlerIp (ρ : (Fin n → ℂ) → ℝ) (ℓ : ℝ) (f g : PQForm n) : ℂ :=
  ∫ z in dom ρ, kahlerDensity ρ ℓ f g z

/-- A `(0,q)`-form as a `(p,q)`-form with `p = 0`. -/
def ofForm (f : Form n) : PQForm n := Pi.single ∅ f

/-! ## Remark 6 -/

/-- The integral `m_{γ,j,k}` of p. 263. -/
def mInt (γ j k : ℝ) (a : ℂ) : ℂ :=
  ((γ + 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ γ : ℝ) *
    ((1 - a * conj τ) ^ (-j : ℂ) * (1 - conj a * τ) ^ (-k : ℂ))

/-- `a = √(1-|ζ|²) √(1-|z|²) / (1 - ζ̄·z)`, p. 263. -/
def aFun (ζ z : Fin n → ℂ) : ℂ := (√(-rhoBall n ζ) * √(-rhoBall n z) : ℝ) / (1 - bdot ζ z)

/-! ## The operator `H'_α` of Lemma 5.3 -/

/-- The coefficient of `dz̄_J` in the kernel `h^b_α` of p. 261, `q = #J`, as a form in `dζ`. For
`q = 0` the paper writes `1/(q x^q)` as `log x`; it must be `-log x` (NOTEBOOK N-69). -/
def kernelHBdry (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let m : ℝ := α + n - #J - 1
  (if #J = 0 then
      -(Real.Gamma m / Real.Gamma (n + α) : ℝ) * Complex.log (1 - bdot z ζ) /
        (1 - bdot ζ z) ^ (m : ℂ)
    else ((#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) /
      ((1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot z ζ) ^ #J)) • basisForm J

/-- The operator `H^b_α` with kernel `h^b_α`; its values are of interest on `∂𝔹`. -/
def opHBdry (α : ℝ) (f : Form n) : Form n := fun J z ↦
  if J = Finset.univ then 0 else pairing α f fun ζ ↦ kernelHBdry α J ζ z

/-- The coefficient of `dz̄_J` in the kernel `h_α` of the operator `H'_α`, pp. 264–265, `q = #J`, as
a form in `dζ`, with the constants that the paper does not compute. -/
def kernelH (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  let m : ℝ := α + n - #J - 1
  let a := aFun ζ z
  if #J = 0 then
    (-(Real.Gamma m / Real.Gamma (n + α) : ℝ) / (1 - bdot ζ z) ^ (m : ℂ) *
      (((α - 1) / Real.pi : ℝ) * ∫ τ in Metric.ball (0 : ℂ) 1, ((1 - ‖τ‖ ^ 2) ^ (α - 2) : ℝ) *
        ((Complex.log (1 - bdot z ζ) + Complex.log (1 - conj a * τ)) *
          (1 - a * conj τ) ^ (-m : ℂ)))) • basisForm J
  else
    ((#J - 1).factorial * Real.Gamma m / Real.Gamma (n + α) : ℝ) •
      ((mInt (α - 2) m #J a / ((1 - bdot ζ z) ^ (m : ℂ) * (1 - bdot z ζ) ^ #J)) • basisForm J +
        ((m / α : ℝ) * mInt (α - 1) (m + 1) #J a /
          ((1 - bdot ζ z) ^ ((m + 1 : ℝ) : ℂ) * (1 - bdot z ζ) ^ #J)) •
            wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)))

/-- The operator `H'_α`. -/
def opH (α : ℝ) (f : Form n) : Form n := fun J z ↦ pairing α f fun ζ ↦ kernelH α J ζ z

/-! ## The estimate (1.4) -/

/-- `√(-ρ) |v|_E + |∂̄ρ ∧ v|_E` for the ball, `|·|_E` the Euclidean norm of a form. -/
def hsNorm (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ :=
  √(-rhoBall n z) * √(∑ J, ‖v J‖ ^ 2) + √(∑ J, ‖wedge (dbarRho (rhoBall n) z) v J‖ ^ 2)

end CH
