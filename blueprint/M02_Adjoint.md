# M02 Adjoint: the spaces L²_α, the formal adjoint, Section 3 up to Proposition 3.6

## Contents
0. Notation and definitions; approach compared with the paper
1. `Adjoint/Basic.lean`: the trivialization, the algebra of (f, g)_α, the Hilbert space, homogeneous components
2. `Adjoint/Divergence.lean`: the pointwise form of Proposition 3.1
3. `Adjoint/Formal.lean`: test functions, integration by parts, the weak ∂̄, Proposition 3.1, the ball, Proposition 3.2
4. `Adjoint/Boundary.lean`: integrals near the boundary, Propositions 3.3 and 3.6
5. `Adjoint/Approx.lean`: density of test forms; Proposition 3.4 for u smooth up to the boundary
6. `Adjoint/Compare.lean`: comparison of the pointwise norms
7. `Adjoint/Mollify.lean`: regularization
8. `Adjoint/WeakAdjoint.lean`: Proposition 3.4
9. NOTEBOOK candidates

## Lean files
In `CanonicalHomotopy/Adjoint/`, each importing the preceding one: `Basic.lean`, `Divergence.lean`, `Formal.lean`, `Boundary.lean`, `Approx.lean`, `Compare.lean`, `Mollify.lean`, `WeakAdjoint.lean`. `CanonicalHomotopy/Adjoint.lean` imports the last one.

## Dependencies
M01 (`Adjoint/Basic.lean` imports `CanonicalHomotopy/Fibre.lean`), `CanonicalHomotopy/Defs.lean` and Mathlib. No other module. The module is proved in Lean.

## Main theorems
| Lean | File | Paper |
|---|---|---|
| `prop31` | `Adjoint/Formal.lean` | Proposition 3.1 (p. 251) |
| `isDefining_rhoBall`, `dbarStar_rhoBall` | `Adjoint/Formal.lean` | the ball as an example |
| `prop32` | `Adjoint/Formal.lean` | Proposition 3.2 |
| `prop36` | `Adjoint/Boundary.lean` | Propositions 3.3 and 3.6 (p. 252) |
| `prop34`, `prop34_iff` | `Adjoint/WeakAdjoint.lean` | Proposition 3.4 (p. 253) |

## 0. Notation and definitions

t = −ρ, β = `betaMatrix`, Ω = `omegaMatrix`, a = `dbarRho`, c = `gradVec` = β⁻¹ā, B = `bigB` = t + a·c, W = `weight` = t^α 2ⁿ det Ω, so that `density ρ α f g` = W⟨f,g⟩_Ω. A *test function* is `IsTest (dom ρ)`: smooth with compact support in D.

From `Defs.lean`:

```lean
structure IsDefining (ρ : (Fin n → ℂ) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  nonempty : {z | ρ z < 0}.Nonempty
  isBounded : Bornology.IsBounded {z | ρ z < 0}
  posDef : ∀ z ∈ closure {z | ρ z < 0}, (betaMatrix ρ z).PosDef
  fderiv_ne_zero : ∀ z ∈ frontier {z | ρ z < 0}, fderiv ℝ ρ z ≠ 0

def dom (ρ : (Fin n → ℂ) → ℝ) : Set (Fin n → ℂ) := {z | ρ z < 0}

def density (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) (z : Fin n → ℂ) : ℂ :=
  ((-ρ z) ^ α : ℝ) * formInner (omegaMatrix ρ z)⁻¹ (f · z) (g · z) *
    (2 ^ n * (omegaMatrix ρ z).det)

def ip (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) : ℂ :=
  (Real.Gamma (n + α) / (2 ^ n * Real.pi ^ n * Real.Gamma α) : ℝ) *
    ∫ z in dom ρ, density ρ α f g z

structure MemL2 (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Prop where
  aestronglyMeasurable : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))
  integrable : IntegrableOn (density ρ α f f) (dom ρ)

def IsTest (D : Set (Fin n → ℂ)) (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

def IsWeakDbar (D : Set (Fin n → ℂ)) (u f : Form n) : Prop :=
  ∀ φ, IsTest D φ → ∀ J,
    ∫ z in D, f J z * φ z = -∑ j ∈ J, sgn j J * ∫ z in D, u (J.erase j) z * dzbar j φ z

def IsAdjointDbar (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α g ∧ ∀ u v, MemL2 ρ α u → MemL2 ρ α v →
    IsWeakDbar (dom ρ) u v → ip ρ α u g = ip ρ α v f

def SmoothUpTo (ρ : (Fin n → ℂ) → ℝ) (f : Form n) : Prop :=
  ∀ J, ContDiffOn ℝ ∞ (f J) (closure (dom ρ))

def gradVec (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k, (betaMatrix ρ z)⁻¹ j k * conj (dbarRho ρ z k)

def dbarStar (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (-∑ k, ((betaMatrix ρ z)⁻¹ j k -
      gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z) * dz k (f (insert j J)) z +
    (α + n - (#J + 1)) / bigB ρ z * gradVec ρ z j * f (insert j J) z)

def dbarStarBall (α : ℝ) (f : Form n) : Form n := fun J z ↦
  ∑ j ∈ Jᶜ, sgn j J * (-dz j (f (insert j J)) z +
    conj (z j) * (∑ k, z k * dz k (f (insert j J)) z + (α + n - (#J + 1)) * f (insert j J) z))
```

### Approach, compared with the paper
| Paper | Lean |
|---|---|
| Prop. 3.1 with frames and the Kähler identities | pointwise divergence identity, by induction on the degree of a constant form |
| Prop. 3.3 for large α, 3.6 by analytic continuation in α | one cutoff argument for all α > 0 |
| ∫ t^{α−1} < ∞ by straightening the boundary | divergence theorem for h(t)∂ρ, without coordinates |
| Prop. 3.4 through Friedrichs' lemma (Lemma 3.5) | regularization of the closed pair (u, ∂̄u), weak convergence, plain cutoff |

Lemma 3.5 is not used. The operator ∂̄ has constant coefficients, so convolution commutes with it and no commutator appears.

## 1. `Adjoint/Basic.lean`

`isOpen_dom` and `measurableSet_dom` follow from the continuity of ρ.

### 1.1 The trivialization

```lean
noncomputable def weight (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) : ℂ :=
  (((-ρ z) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ z).det)

noncomputable def weightedGram (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  weight ρ α z • gramMatrix (omegaMatrix ρ z)⁻¹

noncomputable def trivMatrix (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  CFC.sqrt (weightedGram ρ α z)

theorem posDef_weightedGram (hρ : IsDefining ρ) (α : ℝ) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    (weightedGram ρ α z).PosDef

def matMul (A : (Fin n → ℂ) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ) (f : Form n)
    (z : Fin n → ℂ) : EuclideanSpace ℂ (Finset (Fin n)) :=
  WithLp.toLp 2 ((f · z) ᵥ* A z)

theorem inner_matMul_trivMatrix (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : inner ℂ (matMul (trivMatrix ρ α) g z) (matMul (trivMatrix ρ α) f z) =
      density ρ α f g z

theorem memL2_iff_memLp (hρ : IsDefining ρ)
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ))) :
    MemL2 ρ α f ↔ MemLp (matMul (trivMatrix ρ α) f) 2 (volume.restrict (dom ρ))
```

*Proof.* G_z = W·gramMatrix(Ω⁻¹) is positive definite (`posDef_gramMatrix`, `weight_pos`) and continuous on D (`contDiffOn_weight`, `contDiffOn_gramMatrix_omegaMatrix_inv`). T_z = √G_z (`CFC.sqrt`) is Hermitian with T_z² = G_z, invertible, and continuous with continuous inverse. Then ⟨fT, gT⟩ = f G ḡ = density(f,g). Hence f ∈ L²_α if and only if fT ∈ L² on D.

*Uses:* M01 (`posDef_gramMatrix`, `posDef_omegaMatrix`, the regularity lemmas), `density_eq_weight_mul`, `trivMatrix_mul_self`, `isUnit_trivMatrix`, `continuousOn_trivMatrix_inv`.

### 1.2 The algebra of (f, g)_α and of L²_α

| Lemma | Content |
|---|---|
| `ipConst`, `ipConst_pos`, `ip_eq` | (f,g)_α = constant × ∫ density |
| `ip_smul_left`, `ip_smul_right`, `ip_conj_symm`, `density_conj_symm` | sesquilinearity, Hermitian symmetry |
| `ip_add_left`, `ip_sub_left`, `ip_add_right`, `ip_sub_right` | additivity on L²_α |
| `density_congr_ae`, `ip_congr_ae` | dependence on the classes a.e. only |
| `MemL2.zero`, `MemL2.const_smul`, `MemL2.neg`, `MemL2.add`, `MemL2.sub`, `MemL2.congr_ae` | L²_α is a vector space |
| `MemL2.memLp`, `MemL2.integrableOn_density` | the integrand of (f,g)_α is integrable for f, g ∈ L²_α |

### 1.3 The Hilbert space

```lean
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.

noncomputable def MemL2.toL2 (hρ : IsDefining ρ) (hf : MemL2 ρ α f) : L2 ρ α :=
  ((√(ipConst n α) : ℝ) : ℂ) • (hf.memLp hρ).toLp

theorem inner_toL2 (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    inner ℂ (hg.toL2 hρ) (hf.toL2 hρ) = ip ρ α f g

theorem exists_rep (hρ : IsDefining ρ) (hα : 0 < α) (F : L2 ρ α) :
    ∃ (f : Form n) (hf : MemL2 ρ α f), hf.toL2 hρ = F

theorem toL2_eq_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    hf.toL2 hρ = hg.toL2 hρ ↔ ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J

theorem norm_ip_le (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    ‖ip ρ α f g‖ ≤ √(ip ρ α f f).re * √(ip ρ α g g).re

theorem ae_eq_zero_of_ip_self (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f)
    (h : ip ρ α f f = 0) (J : Finset (Fin n)) : f J =ᵐ[volume.restrict (dom ρ)] 0
```

*Proof.* The class of f is √const · fT in Mathlib's `Lp`; `inner_toL2` is `inner_matMul_trivMatrix` integrated. Surjectivity: given F, the form F T⁻¹ (coefficientwise measurable) belongs to L²_α and has class F. `toL2_eq_iff` uses the invertibility of T. Cauchy–Schwarz and (f,f)_α = 0 ⟹ f = 0 a.e. are then the Hilbert space statements. Every Hilbert space fact used on L²_α comes from here.

*Uses:* §1.1, §1.2; `toL2_add`, `toL2_const_smul`, `toL2_sub`, `norm_toL2_sq`, `sqrt_ip_self`, `ip_self_nonneg`.

### 1.4 Homogeneous components

```lean
def degPart (q : ℕ) (f : Form n) : Form n := fun J ↦ if #J = q then f J else 0

theorem MemL2.degPart (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (q : ℕ) :
    MemL2 ρ α (degPart q f)

theorem ip_degPart_left (q : ℕ) (f g : Form n) :
    ip ρ α (degPart q f) g = ip ρ α f (degPart q g)

theorem ip_eq_zero_of_isDegree {p q : ℕ} (hpq : p ≠ q) (hf : IsDegree p f) (hg : IsDegree q g) :
    ip ρ α f g = 0
```

*Proof.* The minors with #I ≠ #J vanish, so forms of different degrees are orthogonal pointwise. Hence density(f,f) is the sum of the densities of `degPart q f` and of the rest, both ≥ 0, which gives `MemL2.degPart`. Also `isDegree_degPart`, `degPart_eq_self`, `sum_degPart`.

## 2. `Adjoint/Divergence.lean`: the pointwise form of Proposition 3.1

### 2.1 Derivatives of matrix functions

```lean
theorem dz_det {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k, DifferentiableAt ℝ (fun w ↦ A w j k) z) (i : Fin n) :
    dz i (fun w ↦ (A w).det) z = ((A z).adjugate * dzMat i A z).trace

theorem dzMat_inv {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ j k, ContDiffAt ℝ 1 (fun w ↦ A w j k) z) (h0 : (A z).det ≠ 0) (i : Fin n) :
    dzMat i (fun w ↦ (A w)⁻¹) z = -((A z)⁻¹ * dzMat i A z * (A z)⁻¹)
```

*Proof.* Jacobi's formula: differentiate the Leibniz expansion of the determinant (`dz_prod`) and regroup column by column (Cramer). For the inverse, differentiate A⁻¹A = 1, valid near z since det A ≠ 0.

### 2.2 The abstract identity

```lean
noncomputable def adjOp (H : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) (g : Form n)
    (z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  contract c (g · z) - ∑ k, contract (H *ᵥ Pi.single k 1) (fun J ↦ dz k (g J) z)

def contractCol (H : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (g : Form n) :
    Form n := fun J w ↦ contract (H w *ᵥ Pi.single k 1) (g · w) J

theorem sum_contract_contract_eq_zero {S : Fin n → Fin n → ℂ} (hS : ∀ p q, S p q = S q p)
    (v : Finset (Fin n) → ℂ) :
    ∑ p, ∑ q, S p q • contract (Pi.single p 1) (contract (Pi.single q 1) v) = 0

theorem adjOp_contractCol (hH : ∀ j k, DifferentiableAt ℝ (fun w ↦ H w j k) z)
    (hg : ∀ J, DifferentiableAt ℝ (g J) z)
    (hK : ∀ p q k, ∑ i, H z p i * dz i (fun w ↦ H w q k) z =
      ∑ i, H z q i * dz i (fun w ↦ H w p k) z) (k : Fin n) :
    adjOp (H z) c (contractCol H k g) z =
      -contract (H z *ᵥ Pi.single k 1) (adjOp (H z) c g z)
```

*Proof of* `adjOp_contractCol`. Here Tg = c⌟g − Σ_k (He_k)⌟∂_k g, and (K) is the hypothesis: Σ_i H_{pi}∂_iH_{qk} is symmetric in p, q. In T((He_k)⌟g) the derivative ∂_i falls on H or on g (`dz_contractCol`). The terms with ∂H form a sum Σ_{p,q} S_{pq} ι_p ι_q g with S symmetric by (K); it vanishes because contractions anticommute (`sum_contract_contract_eq_zero`). In the other terms (He_k)⌟ is moved to the front by `contract_contract`, with one change of sign.

```lean
theorem sum_dzbar_formInner (hW : DifferentiableAt ℝ W z)
    (hWr : ∀ᶠ w in 𝓝 z, conj (W w) = W w) (hHr : ∀ᶠ w in 𝓝 z, (H w).IsHermitian)
    (hH : ∀ j k, ContDiffAt ℝ 1 (fun w ↦ H w j k) z)
    (hK : ∀ p q k, ∑ i, H z p i * dz i (fun w ↦ H w q k) z =
      ∑ i, H z q i * dz i (fun w ↦ H w p k) z)
    (hdiv : ∀ q, ∑ j, dz j (fun w ↦ W w * H w q j) z = -W z * c q)
    (v : Finset (Fin n) → ℂ) (g : Form n) (hg : ∀ J, DifferentiableAt ℝ (g J) z) :
    ∑ j, dzbar j (fun w ↦ W w * formInner (H w) (wedge (Pi.single j 1) v) (g · w)) z =
      -W z * formInner (H z) v (adjOp (H z) c g z)
```

*Proof.* Induction on the degree of the constant form v (`form_induction`), for all g.
* v = 1 (`sum_dzbar_formInner_single_empty`): the left side is the conjugate of Σ_{j,q} ∂_j(W H_{qj} g_q). Use the product rule and the hypothesis `hdiv`: Σ_j ∂_j(W H_{qj}) = −W c_q.
* Sums and multiples: linearity.
* v → dz̄_k∧v: write dz̄_j∧dz̄_k∧v = −dz̄_k∧dz̄_j∧v and move dz̄_k to the other side by adjointness (`formInner_wedge_left`): it becomes the contraction with He_k acting on g. Apply the induction hypothesis to (He_k)⌟g, then `adjOp_contractCol`, then adjointness again.

*Uses:* M01 (`form_induction`, `formInner_wedge_left`, anticommutation), `differentiableAt_formInner`.

### 2.3 The metric ω = ∂∂̄ log(1/(−ρ))

```lean
noncomputable def kahlerMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ dz j (dzbar k fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) z

theorem dzMat_kahlerMatrix_symm (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (i l m : Fin n) :
    dzMat i (kahlerMatrix ρ) z l m = dzMat l (kahlerMatrix ρ) z i m

theorem sum_kahlerMatrix_inv_symm (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (p q k : Fin n) :
    ∑ i, (kahlerMatrix ρ z)⁻¹ p i * dz i (fun w ↦ (kahlerMatrix ρ w)⁻¹ q k) z =
      ∑ i, (kahlerMatrix ρ z)⁻¹ q i * dz i (fun w ↦ (kahlerMatrix ρ w)⁻¹ p k) z

theorem sum_dz_det_mul_inv (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (q : Fin n) :
    ∑ j, (dz j (fun w ↦ (kahlerMatrix ρ w).det) z * (kahlerMatrix ρ z)⁻¹ q j +
      (kahlerMatrix ρ z).det * dz j (fun w ↦ (kahlerMatrix ρ w)⁻¹ q j) z) = 0

theorem sum_dz_weight_mul_inv (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (l : ℝ) (C : ℂ) (q : Fin n) :
    ∑ j, dz j (fun w ↦ (C * (((-ρ w) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ w).det) *
      (kahlerMatrix ρ w)⁻¹ q j) z =
        -(C * (((-ρ z) ^ l : ℝ) : ℂ) * (kahlerMatrix ρ z).det) *
          (((l / -ρ z : ℝ) : ℂ) • ((kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))) q
```

*Proof.* κ = `kahlerMatrix` = Ω/t is positive definite in D (`kahlerMatrix_eq`, `posDef_kahlerMatrix`).
* ∂_iκ_{lm} = ∂_lκ_{im} since third derivatives commute.
* By `dzMat_inv`, Σ_i κ^{pi}∂_iκ^{qk} = −Σ κ^{pi}κ^{ql}∂_iκ_{lm}κ^{mk}, symmetric in p, q by the previous line. This is (K) for H = κ⁻¹.
* Jacobi gives ∂_j det κ = det κ · tr(κ⁻¹∂_jκ). Then Σ_j ∂_j(det κ · κ^{qj}) = 0 by the same symmetry.
* With ∂_j t^ℓ = −ℓ t^{ℓ−1} ā_j (conjugation: ā_j = ∂_jρ) this gives the divergence condition with c = (ℓ/t) κ⁻¹ā.

### 2.4 The identity for the weight of (f, g)_α

```lean
theorem adjOp_kahlerMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) (g : Form n)
    (J : Finset (Fin n)) :
    adjOp (kahlerMatrix ρ z)⁻¹ ((((α + n - (#J + 1)) / -ρ z : ℝ) : ℂ) •
      ((kahlerMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))) g z J =
        ((-ρ z : ℝ) : ℂ) * dbarStar ρ α g J z

theorem weight_mul_formInner (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ) {q : ℕ}
    {v : Finset (Fin n) → ℂ} (hv : ∀ J, #J ≠ q → v J = 0) (w : Finset (Fin n) → ℂ) :
    weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ v w =
      (2 ^ n * (((-ρ z) ^ (α + n - q) : ℝ) : ℂ) * (kahlerMatrix ρ z).det) *
        formInner (kahlerMatrix ρ z)⁻¹ v w

theorem sum_dzbar_weight_mul_formInner (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ)
    (I : Finset (Fin n)) (hg : ∀ J, DifferentiableAt ℝ (g J) z) :
    ∑ j, dzbar j (fun w ↦ weight ρ α w * formInner (omegaMatrix ρ w)⁻¹
      (wedge (Pi.single j 1) (Pi.single I 1)) (g · w)) z =
        -(weight ρ α z * formInner (omegaMatrix ρ z)⁻¹ (Pi.single I 1)
          (dbarStar ρ α g · z))
```

*Proof.* On forms of degree q one has ⟨,⟩_κ = t^q ⟨,⟩_Ω, and det Ω = tⁿ det κ; hence W⟨v,w⟩_Ω = 2ⁿ t^{α+n−q} det κ ⟨v,w⟩_κ (`weight_mul_formInner`, with `formInner_smul_metric`). Further κ⁻¹ = tΩ⁻¹ = t(β⁻¹ − cc*/B) and κ⁻¹ā = (t²/B)c, so on the components of degree #J the operator T of §2.2 is t·∂̄*_α (`adjOp_kahlerMatrix`). Apply §2.2 with H = κ⁻¹, W = 2ⁿ t^ℓ det κ, ℓ = α+n−(#I+1): for dz̄_j∧dz̄_I the exponent is ℓ, for dz̄_I it is ℓ+1. The result is
Σ_j ∂̄_j(W⟨dz̄_j∧dz̄_I, g⟩_Ω) = −W⟨dz̄_I, ∂̄*_α g⟩_Ω (here W = `weight`).

*Uses:* §2.2, §2.3, M01 (`omegaMatrix_inv_eq`, `omegaMatrix_inv_mulVec`), `kahlerMatrix_inv_eq`, `formInner_congr_right`, `wedge_eq_zero_of_card`.

## 3. `Adjoint/Formal.lean`

### 3.1 Test functions and the coefficients of ∂̄*_α
Test functions are stable under sums, constant multiples, products with functions smooth on D, conjugation, ∂_j, ∂̄_j and ∂̄: `IsTest.zero`, `IsTest.add`, `IsTest.sum`, `IsTest.const_mul`, `IsTest.mul_contDiffOn`, `IsTest.conj`, `IsTest.dz`, `IsTest.dzbar`, `isTest_dbar`; also `IsTest.eq_zero`, `IsTest.integrable`.

```lean
noncomputable def starCoef (ρ : (Fin n → ℂ) → ℝ) (j k : Fin n) (z : Fin n → ℂ) : ℂ :=
  (betaMatrix ρ z)⁻¹ j k - gradVec ρ z j * conj (gradVec ρ z k) / bigB ρ z

theorem dbarStar_eq (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form n) (J : Finset (Fin n)) :
    dbarStar ρ α g J = fun z ↦ ∑ j ∈ Jᶜ, (∑ k, -(sgn j J * starCoef ρ j k z) *
      dz k (g (insert j J)) z + sgn j J * ((α + n - (#J + 1)) * ((bigB ρ z : ℝ) : ℂ)⁻¹ *
        gradVec ρ z j) * g (insert j J) z)

theorem isTest_dbarStar (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J))
    (J : Finset (Fin n)) : IsTest (dom ρ) (dbarStar ρ α g J)

theorem MemL2.of_isTest (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J)) : MemL2 ρ α g

theorem MemL2.locallyIntegrableOn (hρ : IsDefining ρ) (hf : MemL2 ρ α f) (J : Finset (Fin n)) :
    LocallyIntegrableOn (f J) (dom ρ)
```

*Proof.* The coefficients β⁻¹ − cc*/B and B⁻¹c are smooth near each point of the closure of D (`contDiffAt_starCoef`, `contDiffAt_gradVec`, `contDiffAt_bigB_inv`), which gives `isTest_dbarStar`. For a test form density(g,g) is a test function. Local integrability: f = (fT)T⁻¹, with fT ∈ L², L² ⊂ L¹_loc and T⁻¹ continuous.

### 3.2 Integration by parts

```lean
theorem integral_dzbar_mul_isTest (hD : IsOpen D) {w : (Fin n → ℂ) → ℂ}
    (hw : ContDiffOn ℝ 1 w D) (hφ : IsTest D φ) (j : Fin n) :
    ∫ z in D, dzbar j w z * φ z = -∫ z in D, w z * dzbar j φ z
```

*Proof.* wφ, extended by 0, is C¹ with compact support, and the integral of a derivative of such a function vanishes (`integral_dzbar_eq_zero`, from `integral_fderiv_apply_eq_zero`, which is Mathlib's integration by parts against the constant 1). Then use the product rule.

### 3.3 The weak operator ∂̄

```lean
theorem IsWeakDbar.of_contDiffOn (hD : IsOpen D) (hf : ∀ J, ContDiffOn ℝ 1 (f J) D) :
    IsWeakDbar D f (dbar f)

theorem IsWeakDbar.isWeakDbar_zero (h : IsWeakDbar D u f) :
    IsWeakDbar D f 0

theorem IsWeakDbar.ae_eq (hD : IsOpen D) (h : IsWeakDbar D u f) (h' : IsWeakDbar D u g)
    (hf : ∀ J, LocallyIntegrableOn (f J) D) (hg : ∀ J, LocallyIntegrableOn (g J) D)
    (J : Finset (Fin n)) : f J =ᵐ[volume.restrict D] g J

theorem IsWeakDbar.degPart (h : IsWeakDbar D u f) (q : ℕ) :
    IsWeakDbar D (degPart q u) (degPart (q + 1) f)

theorem IsWeakDbar.empty_ae_eq_zero (hD : IsOpen D) (h : IsWeakDbar D u f)
    (hf : LocallyIntegrableOn (f ∅) D) : f ∅ =ᵐ[volume.restrict D] 0
```

*Proofs.* The first is §3.2 coefficient by coefficient. For ∂̄² = 0, test the equation ∂̄u = f with ∂̄_jφ; the double sum over j ≠ k in J is antisymmetric (signs by `sgn_eq_erase`, and ∂̄_j∂̄_kφ = ∂̄_k∂̄_jφ), so it vanishes. Uniqueness is `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. ∂̄ raises the degree by one, read off the weak equation. The coefficient of degree 0 of ∂̄u is 0 because the right side for J = ∅ is an empty sum. Linearity: `IsWeakDbar.zero`, `IsWeakDbar.add`, `IsWeakDbar.sub`, `IsWeakDbar.const_smul`, `IsWeakDbar.congr_ae`.

### 3.4 Proposition 3.1

```lean
noncomputable def pairCoef (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (g : Form n) (J : Finset (Fin n))
    (z : Fin n → ℂ) : ℂ :=
  ∑ K, weightedGram ρ α z J K * conj (g K z)

theorem sum_dzbar_pairCoef (hρ : IsDefining ρ) (hg : ∀ J, IsTest (dom ρ) (g J))
    (I : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ dom ρ) :
    ∑ j ∈ Iᶜ, sgn j (insert j I) * dzbar j (pairCoef ρ α g (insert j I)) z =
      -pairCoef ρ α (dbarStar ρ α g) I z

theorem ip_eq_ip_dbarStar_of_isTest (hρ : IsDefining ρ) (h : IsWeakDbar (dom ρ) u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ)) (hv : ∀ J, LocallyIntegrableOn (v J) (dom ρ))
    (hg : ∀ J, IsTest (dom ρ) (g J)) : ip ρ α v g = ip ρ α u (dbarStar ρ α g)
```

*Proof.* φ_J = `pairCoef` = Σ_K G_{JK} conj g_K is a test function for a test form g (`isTest_pairCoef`), with density(f,g) = Σ_J f_J φ_J (`density_eq_sum_pairCoef`). §2.4 reads Σ_{j∉I} sgn(j, I∪j) ∂̄_j φ_{I∪j} = −φ_I(∂̄*_α g). Then, if ∂̄u = v weakly,
∫density(v,g) = Σ_J ∫v_J φ_J = −Σ_J Σ_{j∈J} sgn(j,J) ∫u_{J∖j} ∂̄_jφ_J = −Σ_I ∫u_I Σ_{j∉I} sgn(j,I∪j) ∂̄_jφ_{I∪j} = ∫density(u, ∂̄*_α g)
(`setIntegral_density_right`, `setIntegral_density_dbarStar`, reindexing by `sum_sum_compl_insert`).

```lean
theorem prop31 (hρ : IsDefining ρ) (hf : ∀ J, ContDiffOn ℝ 1 (f J) (dom ρ))
    (hg : ∀ J, IsTest (dom ρ) (g J)) : ip ρ α (dbar f) g = ip ρ α f (dbarStar ρ α g)
```

*Proof.* The case u = f of class C¹, v = `dbar f` (§3.3).

```lean
theorem exists_pairCoef_eq (hρ : IsDefining ρ) (α : ℝ) (hφ : IsTest (dom ρ) φ)
    (J : Finset (Fin n)) : ∃ g : Form n, (∀ K, IsTest (dom ρ) (g K)) ∧
      ∀ K, pairCoef ρ α g K = if K = J then φ else 0

theorem isWeakDbar_iff_ip (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    (hv : MemL2 ρ α v) : IsWeakDbar (dom ρ) u v ↔
      ∀ g : Form n, (∀ J, IsTest (dom ρ) (g J)) → ip ρ α v g = ip ρ α u (dbarStar ρ α g)
```

*Proof.* Given a test function φ and J, the form g = conj(G⁻¹e_J φ) is a test form with φ_J = φ and φ_K = 0 otherwise. So the identity (v,g) = (u,∂̄*_αg) for this g is the weak equation for (φ,J). The converse is Proposition 3.1. The right side is stable under weak limits; hence ∂̄ is a closed operator on L²_α.

### 3.5 The ball

```lean
theorem isDefining_rhoBall (n : ℕ) : IsDefining (rhoBall n)

theorem dbarStar_rhoBall (α : ℝ) (f : Form n) : dbarStar (rhoBall n) α f = dbarStarBall α f
```

*Proof.* For ρ = |z|² − 1 one has a = z (`dbarRho_rhoBall`), β = 1 (`betaMatrix_rhoBall`), c = z̄, B = 1. On ∂𝔹 the differential of ρ does not vanish because dρ(z) = 2|z|² (`fderiv_eq_re_sum`). Substituting in `dbarStar` gives `dbarStarBall`.

### 3.6 Proposition 3.2

```lean
theorem prop32 (j : Fin n) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : ∀ J, ContDiffOn ℝ 2 (f J) U) (J : Finset (Fin n)) {z : Fin n → ℂ} (hz : z ∈ U) :
    lieDz j (dbarStarBall α f) J z = dbarStarBall (α + 1) (lieDz j f) J z
```

*Proof.* For J and k ∉ J differentiate −∂_kf + z̄_k(Σ_l z_l∂_lf + (α+n−q)f) with ∂_j, where q = #J+1 and f = f_{J∪k}. ∂_j z̄_k = 0 and ∂_j z_l = δ_{jl}, which produces one more ∂_jf, so α becomes α+1. The other terms commute with ∂_j (`dz_dz_comm`).

## 4. `Adjoint/Boundary.lean`

### 4.1 Integrals near the boundary

```lean
theorem integral_deriv_mul_norm_dbarRho (hρ : IsDefining ρ) {h g : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (g t) t) (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t ≤ δ, h t = 0) (h1 : ∀ t ≤ δ, g t = 0) (j : Fin n) :
    ∫ z in dom ρ, ((g (-ρ z) : ℝ) : ℂ) * (dbarRho ρ z j * conj (dbarRho ρ z j)) =
      ∫ z in dom ρ, ((h (-ρ z) : ℝ) : ℂ) * conj (betaMatrix ρ z j j)

theorem exists_le_normSq_dbarRho (hρ : IsDefining ρ) :
    ∃ c, 0 < c ∧ ∀ z ∈ closure (dom ρ), c ≤ ∑ j, ‖dbarRho ρ z j‖ ^ 2 + -ρ z

theorem exists_integral_comp_rho_le (hρ : IsDefining ρ) {T : ℝ}
    (hT : ∀ z ∈ closure (dom ρ), -ρ z ≤ T) :
    ∃ K, 0 ≤ K ∧ ∀ (g : ℝ → ℝ) (M : ℝ), Continuous g → (∀ t, 0 ≤ g t) →
      (∃ δ, 0 < δ ∧ ∀ t ≤ δ, g t = 0) → (∀ t, 0 ≤ t → t ≤ T → t * g t ≤ M) →
        ∫ t in 0..T, g t ≤ M → ∫ z in dom ρ, g (-ρ z) ≤ K * M

theorem integrableOn_rpow (hρ : IsDefining ρ) (hα : 0 < α) :
    IntegrableOn (fun z ↦ (-ρ z) ^ (α - 1)) (dom ρ)

theorem exists_volume_strip_le (hρ : IsDefining ρ) :
    ∃ C, ∀ ε, 0 < ε → volume.real {z | ε ≤ -ρ z ∧ -ρ z ≤ 2 * ε} ≤ C * ε
```

*Proofs.* h(t)ā_j has compact support in D (`isTest_comp_rho`), so ∫∂̄_j(h(t)ā_j) = 0, that is ∫g(t)|a_j|² = ∫h(t) conj β_{jj}, where g = h'. By compactness Σ|a_j|² + t ≥ c > 0 on the closure of D: where t = 0 we are on ∂D and a ≠ 0.
Now let g ≥ 0 be continuous, zero near 0, with sg(s) ≤ M on [0,T] and ∫_0^T g ≤ M (T ≥ sup t), and h(s) = ∫_0^s g. Then 0 ≤ h ≤ M and c∫g(t) ≤ Σ_j ∫g(t)|a_j|² + ∫t g(t) ≤ nM sup|β_{jj}| vol D + M vol D.
* For `integrableOn_rpow` take g_k = s^{α−1} min(1, max(0, (k+1)s − 1)) (`powCut`, `exists_integral_powCut_le`) and M = max(T^α, T^α/α). g_k = s^{α−1} on {t ≥ 2/(k+1)}; conclude with `AECover.integrable_of_integral_norm_bounded`.
* For the strip take g a trapezoid, 1 on [ε,2ε], supported in [ε/2,3ε], M = 3ε.

### 4.2 Bounds for the integrand

```lean
theorem exists_norm_density_le (hρ : IsDefining ρ) :
    ∃ K, 0 ≤ K ∧ ∀ α, ∀ z ∈ dom ρ, ∀ f g : Form n, ‖density ρ α f g z‖ ≤
      K * (-ρ z) ^ (α - 1) * ((∑ I, ‖f I z‖) * ∑ J, ‖g J z‖)

theorem norm_density_le (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) : ‖density ρ α f g z‖ ≤ ‖density ρ α f f z‖ + ‖density ρ α g g z‖

theorem MemL2.of_bounded (hρ : IsDefining ρ) (hα : 0 < α)
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ)))
    (hb : ∃ C, ∀ J, ∀ z ∈ dom ρ, ‖f J z‖ ≤ C) : MemL2 ρ α f

theorem tendsto_ip_right (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    {w : ℕ → Form n} {w₀ : Form n}
    (hm : ∀ k J, AEStronglyMeasurable (w k J) (volume.restrict (dom ρ)))
    {C : ℝ} (hb : ∀ k J, ∀ z ∈ dom ρ, ‖w k J z‖ ≤ C)
    (hw : ∀ J, ∀ z ∈ dom ρ, Filter.Tendsto (fun k ↦ w k J z) Filter.atTop (𝓝 (w₀ J z))) :
    Filter.Tendsto (fun k ↦ ip ρ α u (w k)) Filter.atTop (𝓝 (ip ρ α u w₀))
```

*Proofs.* By `density_eq`, in which B cancels, density is t^{α−1} times a sesquilinear form with coefficients continuous on the closure of D (`exists_norm_weightedGram_le`). `norm_density_le` is Cauchy–Schwarz after the trivialization. Bounded measurable forms are then in L²_α by §4.1. `tendsto_ip_right`: |density(u,w_k)| ≤ |density(u,u)| + |density(w_k,w_k)| and dominated convergence.

### 4.3 Derivatives up to the boundary

```lean
theorem uniqueDiffOn_closure_dom (hρ : IsDefining ρ) : UniqueDiffOn ℝ (closure (dom ρ))

theorem SmoothUpTo.exists_dbar (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (dbar f J) (g J) (dom ρ)

theorem SmoothUpTo.exists_lieDz (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) (j : Fin n) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (lieDz j f J) (g J) (dom ρ)

theorem SmoothUpTo.exists_dbarStar (hρ : IsDefining ρ) (hf : SmoothUpTo ρ f) :
    ∃ g, SmoothUpTo ρ g ∧ ∀ J, EqOn (dbarStar ρ α f J) (g J) (dom ρ)
```

*Proof.* At p ∈ ∂D every v with dρ(p)v < 0 is in the tangent cone of the closure, and an open half space spans ℂⁿ. Hence `fderivWithin` on the closure gives smooth extensions of the derivatives (`exists_contDiffOn_fderiv`). Consequences: `MemL2.of_smoothUpTo`, `MemL2.dbar_of_smoothUpTo`, `MemL2.dbarStar_of_smoothUpTo`.

### 4.4 Propositions 3.3 and 3.6

```lean
theorem dbarStar_cutoff (hρ : IsDefining ρ) {χ : ℝ → ℝ} {χ' : ℝ} {z : Fin n → ℂ}
    (hz : z ∈ dom ρ) (hχ : HasDerivAt χ χ' (-ρ z)) (hf : ∀ J, DifferentiableAt ℝ (f J) z)
    (J : Finset (Fin n)) :
    dbarStar ρ α (fun K w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) J z =
      ((χ (-ρ z) : ℝ) : ℂ) * dbarStar ρ α f J z +
        ((χ' * (-ρ z / bigB ρ z) : ℝ) : ℂ) * contract (gradVec ρ z) (f · z) J

theorem exists_step : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ≤ 1, χ s = 0) ∧ (∀ s, 2 ≤ s → χ s = 1) ∧
    (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧ (∀ s, 2 < s → deriv χ s = 0) ∧ (∀ s < 1, deriv χ s = 0) ∧
      ∃ C, 0 ≤ C ∧ ∀ s, |deriv χ s| ≤ C ∧ |s * deriv χ s| ≤ C

theorem prop36 (hρ : IsDefining ρ) (hα : 0 < α) (hf : SmoothUpTo ρ f) :
    IsAdjointDbar ρ α f (dbarStar ρ α f)
```

*Proof of* `dbarStar_cutoff`. By the Leibniz rule the derivative of χ(t) produces Σ_k (β⁻¹ − cc*/B)_{jk} ā_k = (Ω⁻¹ā)_j = (t/B)c_j (`sum_starCoef_mul`).

*Proof of* `prop36`. Let χ be a smooth step, 0 for s ≤ 1 and 1 for s ≥ 2, and w_k = χ((k+1)t) f, a test form. Then ∂̄*_α w_k = χ((k+1)t) ∂̄*_α f + sχ'(s)·B⁻¹c⌟f with s = (k+1)t. Both factors are bounded uniformly in k, B⁻¹c⌟f is smooth up to the boundary (`smoothUpTo_contract_gradVec`), and at each point of D, for k large, χ = 1 and χ' = 0. For every pair ∂̄u = v in L²_α one has (v,w_k) = (u,∂̄*_αw_k) (§3.4). Apply `tendsto_ip_right` to both sides.

*Uses:* §3.4, §4.2, §4.3.

## 5. `Adjoint/Approx.lean`

```lean
theorem ae_eq_zero_of_ip_isTest (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α u φ = 0) (J : Finset (Fin n)) :
    u J =ᵐ[volume.restrict (dom ρ)] 0

theorem exists_isTest_approx (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) ∧
      (ip ρ α (u - φ) (u - φ)).re < ε

theorem tendsto_ip_of_bounded (hρ : IsDefining ρ) (hα : 0 < α) {w : ℕ → Form n}
    (hw : ∀ k, MemL2 ρ α (w k)) (hu : MemL2 ρ α u) {M : ℝ}
    (hM : ∀ k, (ip ρ α (w k) (w k)).re ≤ M)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) →
      Filter.Tendsto (fun k ↦ ip ρ α (w k) φ) Filter.atTop (𝓝 (ip ρ α u φ)))
    (hf : MemL2 ρ α f) :
    Filter.Tendsto (fun k ↦ ip ρ α (w k) f) Filter.atTop (𝓝 (ip ρ α u f))
```

*Proofs.* A form orthogonal to all test forms has all coefficients orthogonal to all test functions (by `exists_pairCoef_eq`), so it is 0. Hence the subspace `testSubmodule` has trivial orthogonal complement and is dense. A bounded sequence that converges on a dense set of test forms converges weakly (split f = φ + (f − φ) and use Cauchy–Schwarz). Also `tendsto_ip_left`, the version of `tendsto_ip_right` in the first variable, and `exists_pos_forall_eq_zero`.

```lean
theorem exists_norm_density_wedge_le (hρ : IsDefining ρ) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ α, ∀ z ∈ dom ρ, ∀ E u : Form n, (∀ J, ‖u J z‖ ≤ C) →
      (∀ J, E J z = wedge (dbarRho ρ z) (u · z) J) →
        ‖density ρ α E E z‖ ≤ K * (-ρ z) ^ α

theorem exists_ip_commutator_le (hρ : IsDefining ρ) (hα : 1 ≤ α) (hu : SmoothUpTo ρ u) {A : ℝ}
    {η : ℝ → ℝ} (hη : ∀ s, |η s| ≤ A) (h1 : ∀ s < 1, η s = 0) (h2 : ∀ s, 2 < s → η s = 0) :
    ∃ M, ∀ k : ℕ, ∀ E : Form n, (∀ J, ∀ z ∈ dom ρ, E J z =
      (((k + 1) * η ((k + 1) * -ρ z) : ℝ) : ℂ) * wedge (dbarRho ρ z) (u · z) J) →
        (ip ρ α E E).re ≤ M

theorem dbar_cutoff (hρ : IsDefining ρ) {χ : ℝ → ℝ} {χ' : ℝ} {z : Fin n → ℂ}
    (hχ : HasDerivAt χ χ' (-ρ z)) (hf : ∀ J, DifferentiableAt ℝ (f J) z) (J : Finset (Fin n)) :
    dbar (fun K w ↦ ((χ (-ρ w) : ℝ) : ℂ) * f K w) J z =
      ((χ (-ρ z) : ℝ) : ℂ) * dbar f J z - χ' * wedge (dbarRho ρ z) (f · z) J

theorem ip_eq_ip_dbar_of_smoothUpTo (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f)
    (hg : MemL2 ρ α g)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f)
    (hu : SmoothUpTo ρ u) : ip ρ α u g = ip ρ α (dbar u) f
```

*Proofs.* Since a∧a∧u = 0, `density_eq` gives |a∧u|² = O(t^α), one power better than for a general form. Let E = (k+1)η((k+1)t) a∧u with η bounded and supported in [1,2]. It lives in {1/(k+1) ≤ t ≤ 2/(k+1)}, of volume O(1/(k+1)) (§4.1), so ‖E‖² ≤ C (k+1)² (k+1)^{−α} (k+1)^{−1} ≤ C. **This is where α ≥ 1 is used.**
For the identity, w_k = χ((k+1)t)u is a test form and ∂̄w_k = χ∂̄u + E_k with E_k = −(k+1)χ'((k+1)t) a∧u. So (w_k,g) = (∂̄w_k,f) = (χ∂̄u,f) + (E_k,f). E_k is bounded and tends to 0 on test forms, hence weakly, so (E_k,f) → 0. The other two terms converge by `tendsto_ip_left`.

*Uses:* `exists_step`, `SmoothUpTo.exists_dbar`, `exists_volume_strip_le`, `tendsto_ip_of_bounded`.

## 6. `Adjoint/Compare.lean`

```lean
noncomputable def normSum (x : Finset (Fin n) → ℂ) : ℝ := ∑ J, ‖x J‖ ^ 2

noncomputable def betaForm (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (x : Finset (Fin n) → ℂ) : ℂ :=
  2 ^ n * (betaMatrix ρ z).det * formInner (betaMatrix ρ z)⁻¹ x x

theorem exists_betaForm_bounds (hρ : IsDefining ρ) : ∃ c K, 0 < c ∧ 0 < K ∧
    ∀ z ∈ closure (dom ρ), ∀ x, c * normSum x ≤ ‖betaForm ρ z x‖ ∧
      ‖betaForm ρ z x‖ ≤ K * normSum x

noncomputable def model (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (z : Fin n → ℂ)
    (x : Finset (Fin n) → ℂ) : ℝ :=
  (-ρ z) ^ (α - 1) * (-ρ z * normSum x + normSum (wedge (dbarRho ρ z) x))

theorem exists_density_bounds (hρ : IsDefining ρ) : ∃ c K, 0 < c ∧ 0 < K ∧
    ∀ α, ∀ z ∈ dom ρ, ∀ f : Form n, c * model ρ α z (f · z) ≤ ‖density ρ α f f z‖ ∧
      ‖density ρ α f f z‖ ≤ K * model ρ α z (f · z)

theorem exists_density_translate_le (hρ : IsDefining ρ) (hα : 1 ≤ α) {C L : ℝ} (hC : 0 ≤ C)
    (hL : 0 ≤ L) : ∃ K, 0 ≤ K ∧ ∀ z ∈ dom ρ, ∀ w ∈ dom ρ, ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖z - w‖ ≤ L * ε → -ρ z ≤ C * -ρ w → ε ≤ C * -ρ w → ∀ f g : Form n,
        (∀ J, f J z = g J w) → ‖density ρ α f f z‖ ≤ K * ‖density ρ α g g w‖

theorem MemL2.mul_bounded (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {ζ : (Fin n → ℂ) → ℂ}
    (hm : AEStronglyMeasurable ζ (volume.restrict (dom ρ))) {C : ℝ}
    (hζ : ∀ z ∈ dom ρ, ‖ζ z‖ ≤ C) : MemL2 ρ α fun J z ↦ ζ z * u J z

theorem MemL2.wedge_bounded (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {b : Fin n → (Fin n → ℂ) → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (b j) (volume.restrict (dom ρ))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j, ∀ z ∈ dom ρ, ‖b j z‖ ≤ C) :
    MemL2 ρ α fun J z ↦ wedge (b · z) (u · z) J

theorem IsWeakDbar.smooth_mul (hD : IsOpen D) (h : IsWeakDbar D u v)
    (hu : ∀ J, LocallyIntegrableOn (u J) D) (hv : ∀ J, LocallyIntegrableOn (v J) D)
    {ζ : (Fin n → ℂ) → ℂ} (hζ : ContDiff ℝ ∞ ζ) :
    IsWeakDbar D (fun J z ↦ ζ z * u J z)
      (fun J z ↦ ζ z * v J z + wedge (dzbar · ζ z) (u · z) J)
```

*Proofs.*
* `exists_betaForm_bounds`: 2ⁿ det β |x|²_β is continuous and positive on the compact set (closure of D) × {|x| = 1}; then scale.
* `exists_density_bounds`: insert these bounds in `density_eq`. So the norm at z is comparable to t^{α−1}(t|x|² + |a∧x|²).
* `exists_density_translate_le`: a(z)∧x = a(w)∧x + O(ε|x|), since a is Lipschitz; ε² ≤ C t(w) because ε ≤ 1; and t(z)^{α−1} ≤ C^{α−1} t(w)^{α−1} because α − 1 ≥ 0.
* `MemL2.mul_bounded` is immediate. `MemL2.wedge_bounded` uses the comparison and a∧b∧u = −b∧a∧u.
* `IsWeakDbar.smooth_mul`: test ∂̄u = v with ζφ and use the Leibniz rule.

## 7. `Adjoint/Mollify.lean`

```lean
noncomputable def moll {c : Fin n → ℂ} (b : ContDiffBump c) (U : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ w, U w * ((b.normed volume (z - w) : ℝ) : ℂ)

theorem contDiff_moll (hU : LocallyIntegrable U) : ContDiff ℝ ∞ (moll b U)

theorem dzbar_moll (hU : LocallyIntegrable U) (j : Fin n) (z : Fin n → ℂ) :
    dzbar j (moll b U) z =
      ∫ w, U w * dzbar j (fun y ↦ ((b.normed volume y : ℝ) : ℂ)) (z - w)

theorem norm_integral_smul_sq_le {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Φ : E → ℝ} {X : E → H}
    (h0 : ∀ w, 0 ≤ Φ w) (hΦ : Integrable Φ μ) (h1 : ∫ w, Φ w ∂μ = 1)
    (hX : Integrable (fun w ↦ Φ w • X w) μ) (hX2 : Integrable (fun w ↦ Φ w * ‖X w‖ ^ 2) μ) :
    ‖∫ w, Φ w • X w ∂μ‖ ^ 2 ≤ ∫ w, Φ w * ‖X w‖ ^ 2 ∂μ

theorem norm_density_moll_le (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : z ∈ dom ρ)
    {c : Fin n → ℂ} (b : ContDiffBump c) {U : Form n} (hU : ∀ J, Integrable (U J))
    {H : (Fin n → ℂ) → ℝ} (hH : Integrable H)
    (h : ∀ w, z - w ∈ Metric.closedBall c b.rOut → ∀ F : Form n, (∀ J, F J z = U J w) →
      ‖density ρ α F F z‖ ≤ H w) (G : Form n) (hG : ∀ J, G J z = moll b (U J) z) :
    ‖density ρ α G G z‖ ≤ ∫ w, b.normed volume (z - w) * H w

theorem tendsto_integral_moll (hD : IsOpen D)
    (hb : Filter.Tendsto (fun k ↦ ‖c k‖ + (b k).rOut) Filter.atTop (𝓝 0)) (hp : IsTest D p)
    {a : (Fin n → ℂ) → ℂ} (ha : LocallyIntegrableOn a D) {U : ℕ → (Fin n → ℂ) → ℂ}
    (hU : ∀ k, Integrable (U k)) (hUa : ∀ k w, ‖U k w‖ ≤ ‖a w‖)
    (hlim : ∀ w ∈ D, ∀ᶠ k in Filter.atTop, U k w = a w) :
    Filter.Tendsto (fun k ↦ ∫ z, moll (b k) (U k) z * p z) Filter.atTop
      (𝓝 (∫ z, a z * p z))
```

*Proofs.* Φ is a normalized `ContDiffBump`, not necessarily centred at 0. Smoothness and derivatives are `HasCompactSupport.contDiff_convolution_right` and `HasCompactSupport.hasFDerivAt_convolution_right`. `norm_integral_smul_sq_le` is Jensen's inequality, proved from 2 Re⟨m,X⟩ − |m|² ≤ |X|², m the mean. Applied to X = (U(w))T_z it gives `norm_density_moll_le`: |U∗Φ|²_z ≤ ∫Φ(z−w) |U(w)|²_z dw, with |U(w)|²_z replaced by any integrable majorant H. Weak convergence: by Fubini (`integral_moll_mul`) ∫(U_k∗Φ_k)p = ∫U_k(w) (∫Φ_k(y)p(y+w)dy) dw; the inner integral tends to p(w) (`tendsto_mean`) and vanishes outside a fixed compact K ⊂ D for k large; dominated convergence.

## 8. `Adjoint/WeakAdjoint.lean`: Proposition 3.4

### 8.1 Translations into the domain

```lean
theorem exists_inward (hρ : IsDefining ρ) {p : Fin n → ℂ} (hp : p ∈ closure (dom ρ)) :
    ∃ (ν : Fin n → ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧ ∀ z ∈ closure (dom ρ), dist z p < r →
      ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r → z - ε • s ∈ dom ρ ∧
        -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s)
```

*Proof.* For p ∈ D take ν = 0. For p ∈ ∂D choose ν with dρ(p)ν = 2. Then dρ(z')s > 1 for z' near p and s near ν, and the mean value theorem gives ρ(z − εs) ≤ ρ(z) − ε. So C = 1.

### 8.2 The regularization of a localized form

```lean
noncomputable def cutBy (ρ : (Fin n → ℂ) → ℝ) (C ε : ℝ) (a : Form n) : Form n := fun J ↦
  {w | ε ≤ C * -ρ w}.indicator (a J)

theorem dbar_moll_eq (hρ : IsDefining ρ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (huv : IsWeakDbar (dom ρ) u v) (hu : ∀ J, LocallyIntegrableOn (u J) (dom ρ))
    {c : Fin n → ℂ} (b : ContDiffBump c) {z : Fin n → ℂ}
    (h : (∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ ∧ ε ≤ C * -ρ w) ∨
      ∀ w, z - w ∈ Metric.closedBall c b.rOut → w ∈ dom ρ → ∀ J, u J w = 0 ∧ v J w = 0)
    (J : Finset (Fin n)) :
    dbar (fun K ↦ moll b (cutBy ρ C ε u K)) J z = moll b (cutBy ρ C ε v J) z

theorem ip_moll_le (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) {C ε K : ℝ} (hC : 0 < C)
    (hε : 0 < ε) (hK : 0 ≤ K) {c : Fin n → ℂ} (b : ContDiffBump c)
    (h : ∀ z ∈ dom ρ, ∀ w, z - w ∈ Metric.closedBall c b.rOut →
      (w ∈ dom ρ ∧ ∀ F : Form n, (∀ J, F J z = u J w) →
        ‖density ρ α F F z‖ ≤ K * ‖density ρ α u u w‖) ∨ ∀ J, cutBy ρ C ε u J w = 0) :
    (ip ρ α (fun J ↦ moll b (cutBy ρ C ε u J)) (fun J ↦ moll b (cutBy ρ C ε u J))).re ≤
      ipConst n α * ∫ w in dom ρ, K * ‖density ρ α u u w‖

theorem tendsto_ip_moll (hρ : IsDefining ρ) (hu : MemL2 ρ α u) {C : ℝ}
    (hC : 0 < C) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {c : ℕ → Fin n → ℂ} {b : ∀ k, ContDiffBump (c k)}
    (hb : Filter.Tendsto (fun k ↦ ‖c k‖ + (b k).rOut) Filter.atTop (𝓝 0)) {φ : Form n}
    (hφ : ∀ J, IsTest (dom ρ) (φ J)) :
    Filter.Tendsto (fun k ↦ ip ρ α (fun J ↦ moll (b k) (cutBy ρ C (ε k) u J)) φ) Filter.atTop
      (𝓝 (ip ρ α u φ))

theorem ip_eq_of_local (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (h : ∀ w : Form n, SmoothUpTo ρ w → ip ρ α w g = ip ρ α (dbar w) f)
    {p ν : Fin n → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hin : ∀ z ∈ closure (dom ρ), dist z p < r → ∀ s, dist s ν < r → ∀ ε, 0 < ε → ε < r →
      z - ε • s ∈ dom ρ ∧ -ρ z ≤ C * -ρ (z - ε • s) ∧ ε ≤ C * -ρ (z - ε • s))
    (hu : MemL2 ρ α u) (hv : MemL2 ρ α v) (huv : IsWeakDbar (dom ρ) u v)
    (h0 : ∀ z ∈ dom ρ, r / 2 ≤ dist z p → ∀ J, u J z = 0 ∧ v J z = 0) :
    ip ρ α u g = ip ρ α v f
```

*Proofs.*
* `dbar_moll_eq`: in the first case the kernel w ↦ Φ(z−w) is a test function supported where ε ≤ Ct(w), and ∂̄u = v tested with it gives the identity. In the second case u and v vanish on the kernel, and both sides are 0.
* `ip_moll_le`: pointwise bound (§7), then Fubini.
* `tendsto_ip_moll`: `tendsto_integral_moll` applied to the pairing with φ_J.
* `ip_eq_of_local`: u and v vanish at distance ≥ r/2 from p. Put ε_k → 0 and Φ_k supported in the ball B(ε_kν, ε_kr/2), and u_k = (u·1_{t ≥ ε_k/C})∗Φ_k. It is smooth on ℂⁿ. For z ∈ D with |z−p| < r the kernel is supported in D, so ∂̄u_k(z) = v_k(z); for |z−p| ≥ r, u and v vanish on the kernel. (There the kernel may leave D; the localization makes this harmless.) By `exists_density_translate_le`, u_k and v_k are bounded in L²_α; they converge on test forms, hence weakly. Pass to the limit in (u_k,g) = (∂̄u_k,f) = (v_k,f); the first equality is the hypothesis for forms smooth up to the boundary.

*Uses:* §5, §6, §7, `exists_smul_eq`, `integrable_cutBy`.

### 8.3 Proposition 3.4

```lean
theorem exists_partition (hρ : IsDefining ρ) {r : (Fin n → ℂ) → ℝ}
    (hr : ∀ p ∈ closure (dom ρ), 0 < r p) :
    ∃ (t : Finset (Fin n → ℂ)) (ζ : t → (Fin n → ℂ) → ℝ), (∀ i : t, ↑i ∈ closure (dom ρ)) ∧
      (∀ i, ContDiff ℝ ∞ (ζ i)) ∧ (∀ i : t, tsupport (ζ i) ⊆ Metric.ball ↑i (r i)) ∧
        ∀ z ∈ closure (dom ρ), ∑ i, ζ i z = 1

theorem MemL2.leibniz (hρ : IsDefining ρ) (hu : MemL2 ρ α u) (hv : MemL2 ρ α v)
    {ζ : (Fin n → ℂ) → ℂ} (hζ : ContDiff ℝ ∞ ζ) :
    MemL2 ρ α (fun J z ↦ ζ z * u J z) ∧
      MemL2 ρ α (fun J z ↦ ζ z * v J z + wedge (dzbar · ζ z) (u · z) J)

theorem prop34 (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g)
    (h : ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f) :
    IsAdjointDbar ρ α f g
```

*Proof.* Take a finite smooth partition of unity ζ_i on the closure of D with supp ζ_i ⊂ B(p_i, r(p_i)/2), where r is given by `exists_inward`. u_i = ζ_iu and v_i = ζ_iv + ∂̄ζ_i∧u are in L²_α (`MemL2.leibniz`) and ∂̄u_i = v_i (`IsWeakDbar.smooth_mul`). By `ip_eq_ip_dbar_of_smoothUpTo` (§5) the hypothesis holds for forms smooth up to the boundary, so `ip_eq_of_local` gives (u_i,g) = (v_i,f). Since Σζ_i = 1 and Σ∂̄ζ_i = 0 in D, the sums are (u,g) and (v,f) (`ip_sum_left`).

```lean
theorem prop34_iff (hρ : IsDefining ρ) (hα : 1 ≤ α) (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) :
    IsAdjointDbar ρ α f g ↔
      ∀ φ : Form n, (∀ J, IsTest (dom ρ) (φ J)) → ip ρ α φ g = ip ρ α (dbar φ) f
```

*Proof.* (⇒) Apply the definition of `IsAdjointDbar` to `u = φ`, `v = ∂̄φ`. Both are in `L²_α` (`MemL2.of_isTest`, `isTest_dbar`), and
`∂̄φ` is the weak derivative of `φ` (`IsWeakDbar.of_contDiffOn`). (⇐) `prop34`. □

## NOTEBOOK candidates
* p. 251, Prop. 3.1, simplification: pointwise divergence identity by induction on the degree; no frames, no Kähler identities.
* p. 252, Props. 3.3 and 3.6, simplification: one cutoff argument proves both for all α > 0, without analytic continuation (agrees with N-25).
* p. 253, Prop. 3.4 and Lemma 3.5, simplification: Lemma 3.5 is not needed (it is false as stated for general operators, N-26); weak convergence and a plain cutoff suffice.
* ∫_D t^{α-1} < ∞ and vol{ε<t<2ε} = O(ε): from the divergence theorem, without straightening the boundary (used on p. 252).

These are simplifications of proofs; they correct no printed formula. Pages as in entries N-20, N-24, N-25, N-26.
