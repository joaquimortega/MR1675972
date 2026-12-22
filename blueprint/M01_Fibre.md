# M01 Fibre: forms at a point, the metric Ω, Lemma 2.1

## Contents
0. Notation and definitions
1. `Fibre/Algebra.lean`: signs, linearity, anticommutation, induction on the degree, the Gram matrix, adjointness, Cauchy–Binet, positivity, rank-one change of the metric
2. `Fibre/Wirtinger.lean`: the calculus of `dz`, `dzbar`
3. `Fibre/Metric.lean`: rank-one matrices, (2.2), Lemma 2.1, the integrand of (f, g)_α
4. NOTEBOOK candidates

## Lean files
`CanonicalHomotopy/Fibre/Algebra.lean`, `CanonicalHomotopy/Fibre/Wirtinger.lean`, `CanonicalHomotopy/Fibre/Metric.lean`; `CanonicalHomotopy/Fibre.lean` imports them.

## Dependencies
`CanonicalHomotopy/Defs.lean` and Mathlib. No other module. `Fibre/Algebra.lean` and `Fibre/Wirtinger.lean` import `Defs.lean` only; `Fibre/Metric.lean` imports these two.
The module is proved in Lean.

## Main theorems
| Lean | Paper |
|---|---|
| `lemma21_inner`, `lemma21_volume`, `lemma21_bigB` | §2, Lemma 2.1 (p. 249) |
| `omegaMatrix_eq` | §2, formula (2.2) |
| `density_eq` | working formula for the integrand of the inner product (1.1) |

Formulas (4.1) and (5.9), which concern `rhoUp`, belong to M09.

## 0. Notation and definitions

A form at a point is a family `v : Finset (Fin n) → ℂ` of coefficients, `v J` being that of dz̄_J. G is the Gram matrix G_{jk} = ⟨dz̄_j, dz̄_k⟩; for the metric β it is β⁻¹.
In §3, t = −ρ(z), a = `dbarRho ρ z`, c = `gradVec ρ z` = β⁻¹ā, B = `bigB ρ z` = t + a·c. Ω = `omegaMatrix ρ z`, β = `betaMatrix ρ z`.

The definitions used here, from `Defs.lean`:

```lean
def sgn (j : Fin n) (J : Finset (Fin n)) : ℂ := (-1) ^ #{i ∈ J | i < j}

def wedge (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) : ℂ :=
  ∑ j ∈ J, sgn j J * a j * v (J.erase j)

def contract (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) : ℂ :=
  ∑ j ∈ Jᶜ, sgn j J * a j * v (insert j J)

def formInner (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) : ℂ :=
  ∑ I, ∑ J, if h : #J = #I then
    (G.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det * v I * conj (w J) else 0

def betaMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ dz j (dzbar k fun w ↦ (ρ w : ℂ)) z

def dbarRho (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ := dzbar j (fun w ↦ (ρ w : ℂ)) z

def omegaMatrix (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ -(ρ z : ℂ) * dz j (dzbar k fun w ↦ ((Real.log (1 / -ρ w) : ℝ) : ℂ)) z

def bigB (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ :=
  -ρ z + (∑ j, ∑ k, (betaMatrix ρ z)⁻¹ j k * dbarRho ρ z j * conj (dbarRho ρ z k)).re

def gradVec (ρ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  ∑ k, (betaMatrix ρ z)⁻¹ j k * conj (dbarRho ρ z k)
```

## Approach, compared with the paper

The paper proves Lemma 2.1 in a frame with e₁ = ∂ρ/|∂ρ|_β. Such a frame does not exist at the critical points of ρ (NOTEBOOK N-12), and a frame requires the change of basis of all minors. The Lean proof uses no frame. It rests on three facts:
1. the expansion of a minor along a row (`sum_sgn_mul_gramMatrix`), which says that a∧· and (Gā)⌟· are adjoint for ⟨,⟩_G;
2. the anticommutation relations;
3. induction on the degree (`form_induction`).

## 1. `Fibre/Algebra.lean`

### 1.1 Signs
sgn(j,J) = (−1)^{#{i∈J : i<j}}. All statements follow from this formula: j itself is not counted, and inserting k into J changes the count by one exactly when k < j.

| Lemma | Content |
|---|---|
| `sgn_mul_self`, `conj_sgn` | sgn² = 1, sgn is real |
| `sgn_erase_self`, `sgn_insert_self` | sgn(j,J∖j) = sgn(j,J) = sgn(j,J∪j) |
| `sgn_insert` | for k ∉ J, sgn(j,J∪k) = −sgn(j,J) if k < j, else sgn(j,J) |
| `sgn_eq_erase` | the same relation for k ∈ J, read from J∖k |

```lean
theorem sgn_insert {j k : Fin n} {J : Finset (Fin n)} (hk : k ∉ J) :
    sgn j (insert k J) = (if k < j then -1 else 1) * sgn j J

theorem sgn_eq_erase {j k : Fin n} {J : Finset (Fin n)} (hk : k ∈ J) :
    sgn j J = (if k < j then -1 else 1) * sgn j (J.erase k)
```

### 1.2 Linearity
`wedge` and `contract` are bilinear: `wedge_add`, `wedge_smul`, `add_wedge`, `smul_wedge`, `contract_add`, `contract_smul`, `add_contract`, `smul_contract`, `wedge_zero`, `contract_zero`, `zero_wedge`, `zero_contract`, `wedge_neg`, `contract_neg`, and for finite sums `contract_sum`, `sum_contract`, `sum_wedge`. Each is a computation on the coefficients. On basis vectors:

```lean
theorem wedge_single (j : Fin n) (J : Finset (Fin n)) :
    wedge (Pi.single j 1) v J = if j ∈ J then sgn j J * v (J.erase j) else 0

theorem contract_single (j : Fin n) (J : Finset (Fin n)) :
    contract (Pi.single j 1) v J = if j ∈ J then 0 else sgn j J * v (insert j J)
```

Expanding a = Σ a_j e_j gives:

```lean
theorem wedge_eq_sum : wedge a v = ∑ j, a j • wedge (Pi.single j 1) v

theorem contract_eq_sum : contract a v = ∑ j, a j • contract (Pi.single j 1) v
```

### 1.3 Anticommutation relations

```lean
theorem contract_contract (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract b v) = -contract b (contract a v)

theorem contract_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (contract a v) = 0

theorem wedge_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    wedge a (wedge b v) = -wedge b (wedge a v)

theorem wedge_self (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : wedge a (wedge a v) = 0

theorem contract_wedge (a b : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    contract a (wedge b v) = (∑ j, a j * b j) • v - wedge b (contract a v)
```

*Proof.* By bilinearity (§1.2) it is enough to treat basis vectors j, k; these are the lemmas `contract_single_contract_single`, `wedge_single_wedge_single`, `contract_single_wedge_single`. Evaluate both sides at an index set J and distinguish j = k, j ∈ J, k ∈ J. When both sides have a non-zero term, `sgn_insert` and `sgn_eq_erase` give the signs, and exactly one of j < k, k < j holds. `contract_self` and `wedge_self` follow from x = −x. For `contract_wedge` the diagonal terms j = k add up to (Σ a_j b_j) v.

*Uses:* §1.1, §1.2.

### 1.4 Induction on the degree

```lean
theorem form_induction {P : (Finset (Fin n) → ℂ) → Prop} (h0 : P (Pi.single ∅ 1))
    (hadd : ∀ v w, P v → P w → P (v + w)) (hsmul : ∀ (c : ℂ) v, P v → P (c • v))
    (hw : ∀ j v, P v → P (wedge (Pi.single j 1) v)) (v : Finset (Fin n) → ℂ) : P v
```

*Proof.* First P(e_J) for every basis form, by induction on J: for j ∉ J, e_{J∪j} = sgn(j,J) · (e_j ∧ e_J), so `hw` and `hsmul` apply. Then P(0) from `hsmul` with c = 0, and v = Σ_J v_J e_J with `hadd`.

*Uses:* `wedge_single`, `sgn_mul_self`.

### 1.5 The Gram matrix of forms

```lean
def gramMatrix (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ :=
  Matrix.of fun I J ↦ if h : #J = #I then
    (G.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h)).det else 0

theorem formInner_eq_sum (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v w = ∑ I, ∑ J, gramMatrix G I J * v I * conj (w J)

theorem formInner_eq_dotProduct (G : Matrix (Fin n) (Fin n) ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v w = v ⬝ᵥ (gramMatrix G *ᵥ star w)
```

It is the matrix of all minors of G, zero between sets of different cardinality. Both formulas follow by unfolding `formInner`. They give sesquilinearity (`formInner_add_left`, `formInner_smul_left`, `formInner_add_right`, `formInner_smul_right`, the variants for differences, negatives, zero and finite sums (`formInner_sub_left`, `formInner_neg_left`, `formInner_zero_left`, `formInner_sum_left` and their right-hand analogues)), `formInner_single_empty_left` (on functions the product is v·w̄), `gramMatrix_eq_det`, `gramMatrix_eq_zero`, `gramMatrix_smul_apply` (gramMatrix(cG)_{IJ} = c^{#I} gramMatrix(G)_{IJ}).

### 1.6 Expansion of a minor along a row

```lean
theorem sum_sgn_mul_gramMatrix (G : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (I J : Finset (Fin n)) :
    ∑ k ∈ J, sgn k J * G j k * gramMatrix G I (J.erase k) =
      if j ∈ I then 0 else sgn j I * gramMatrix G (insert j I) J
```

*Proof.* If #J ≠ #I + 1 both sides vanish by `gramMatrix_eq_zero`. Otherwise enumerate J increasingly. Two facts turn the left side into a cofactor expansion: removing the b-th element of J leaves the enumeration `b.succAbove` (`orderEmbOfFin_erase`), and sgn(J_b, J) = (−1)^b (`sgn_orderEmbOfFin`).
* If j ∈ I, the sum is the expansion along the first row (`Matrix.det_succ_row_zero`) of the matrix with rows j, I_0, I_1, …; this matrix has two equal rows, so its determinant is 0 (`Matrix.det_zero_of_row_eq`).
* If j ∉ I, let p be the position of j in I∪j. Expand det G[I∪j, J] along the row p (`Matrix.det_succ_row`). The sign (−1)^p is sgn(j,I), and the two signs (−1)^p cancel.

*Uses:* `orderEmbOfFin_erase`, `sgn_orderEmbOfFin`, `sum_orderEmbOfFin`, `gramMatrix_eq_det`.

### 1.7 `wedge` and `contract` are adjoint

```lean
theorem formInner_wedge_single_left (G : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (v w : Finset (Fin n) → ℂ) : formInner G (wedge (Pi.single j 1) v) w =
      formInner G v (contract (fun k ↦ conj (G j k)) w)

theorem formInner_wedge_left {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G (wedge a v) w = formInner G v (contract (G *ᵥ star a) w)

theorem formInner_wedge_right {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (a : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner G v (wedge a w) = formInner G (contract (G *ᵥ star a) v) w
```

*Proof.* The first identity holds for every matrix G. Write the right side as Σ_I v_I Σ_J Σ_{k∉J} sgn(k,J) G_{jk} det G[I,J] conj w_{J∪k}. Put J' = J∪k (`sum_sum_compl_insert`) and apply §1.6 to the sum over k ∈ J'. The terms with j ∈ I vanish. In the others put I' = I∪j (`sum_ite_mem_erase`), which gives the left side. For G Hermitian, expand a = Σ a_j e_j: the contraction vector Σ_j ā_j conj(G_{j·}) is Gā. `formInner_wedge_right` follows by `formInner_conj_symm`.

```lean
theorem formInner_conj_symm {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (v w : Finset (Fin n) → ℂ) : conj (formInner G v w) = formInner G w v
```

*Uses:* §1.6, §1.2.

### 1.8 Cauchy–Binet

```lean
theorem gramMatrix_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    gramMatrix (A * B) = gramMatrix A * gramMatrix B

theorem gramMatrix_one : gramMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1
```

*Proof.* Induction on the row set I, for all J. For I = ∅ both sides are δ_{J∅} (`gramMatrix_empty_left`). Step I → I∪j: multiply by sgn(j,I) ≠ 0. By §1.6 the left side is Σ_{k∈J} sgn(k,J) (AB)_{jk} gramMatrix(AB)_{I,J∖k}. Expand (AB)_{jk} = Σ_l A_{jl}B_{lk} and use the induction hypothesis. Apply §1.6 to B (row l), then reindex by (l, K) ↔ (l, K∪l) (`sum_sum_compl_insert`) and apply §1.6 to A (row j). `gramMatrix_one` is the same induction.

### 1.9 Positivity

```lean
theorem gramMatrix_conjTranspose (G : Matrix (Fin n) (Fin n) ℂ) :
    gramMatrix Gᴴ = (gramMatrix G)ᴴ

theorem exists_isHermitian_mul_self {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, S.IsHermitian ∧ S * S = G

theorem posSemidef_gramMatrix {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    (gramMatrix G).PosSemidef

theorem posDef_gramMatrix {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    (gramMatrix G).PosDef

theorem formInner_self_nonneg {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef)
    (v : Finset (Fin n) → ℂ) : 0 ≤ formInner G v v

theorem formInner_self_pos {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {v : Finset (Fin n) → ℂ} (hv : v ≠ 0) : 0 < formInner G v v
```

*Proof.* `gramMatrix_conjTranspose` is `Matrix.det_conjTranspose` on each minor; hence gramMatrix G is Hermitian if G is (`isHermitian_gramMatrix`). For G ≥ 0 take S = `CFC.sqrt` G. By §1.8, gramMatrix G = (gramMatrix S)ᴴ (gramMatrix S) ≥ 0. If G > 0, then gramMatrix G⁻¹ · gramMatrix G = 1 (`gramMatrix_inv_mul`, from §1.8), so gramMatrix G is invertible, hence positive definite. The last two statements follow with `formInner_eq_dotProduct`. `formInner_one` records that the dz̄_J are orthonormal for G = 1.

```lean
theorem formInner_one (v w : Finset (Fin n) → ℂ) :
    formInner 1 v w = ∑ J, v J * conj (w J)
```

### 1.10 Rank-one change of the metric

```lean
theorem formInner_sub_vecMulVec {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) (s : ℝ)
    (c : Fin n → ℂ) (v w : Finset (Fin n) → ℂ) :
    formInner (G - (s : ℂ) • vecMulVec c (star c)) v w =
      formInner G v w - s * formInner G (contract c v) (contract c w)
```

*Proof.* G' = G − s c c* is Hermitian. Induction on the degree of v (§1.4), with w arbitrary.
* v = 1: c⌟1 = 0, and both sides are conj(w_∅).
* Sums and scalar multiples: linearity.
* v → b∧v with b = e_j. Here G'b̄ = Gb̄ − s (c*b̄) c. So ⟨b∧v, w⟩_{G'} = ⟨v, G'b̄⌟w⟩_{G'}, and the induction hypothesis gives ⟨v, G'b̄⌟w⟩_G − s⟨c⌟v, c⌟(G'b̄⌟w)⟩_G. Use c⌟c⌟ = 0 and c⌟(Gb̄)⌟ = −(Gb̄)⌟c⌟. On the other side, ⟨b∧v, w⟩_G − s⟨c⌟(b∧v), c⌟w⟩_G with c⌟(b∧v) = (c·b)v − b∧(c⌟v). Both sides equal ⟨v, Gb̄⌟w⟩ − s (c·b)⟨v, c⌟w⟩ + s⟨c⌟v, Gb̄⌟c⌟w⟩.

*Uses:* §1.3, §1.4, §1.7.

## 2. `Fibre/Wirtinger.lean`

Rules for `dz j` and `dzbar j`. They are the rules for `fderiv ℝ` applied to the two real directions; for `dzbar` there are corresponding lemmas, for instance `dzbar_add` and `dzbar_mul`.

| Lemma | Content |
|---|---|
| `dz_congr`, `dz_add`, `dz_sub`, `dz_neg`, `dz_mul`, `dz_const`, `dz_const_mul`, `dz_sum` | locality, linearity, Leibniz |
| `dz_conj`, `dzbar_conj` | ∂_j ḡ = conj(∂̄_j g) and conversely |
| `dz_coord`, `dzbar_coord`, `dz_conj_coord`, `dzbar_conj_coord` | derivatives of w_k and w̄_k |
| `dz_ofReal_comp`, `dzbar_ofReal_comp` | chain rule for φ∘r with r real |
| `dz_ofReal` | for r real, ∂_j r = conj(∂̄_j r) |
| `contDiffAt_dz`, `contDiff_dz`, `contDiffOn_dz` | C^{m+1} gives C^m |
| `measurable_dz` | the derivative of an arbitrary function is measurable (`measurable_fderiv_apply_const`) |
| `dz_dz_comm`, `dz_dzbar_comm`, `dzbar_dzbar_comm` | the derivatives commute on C² functions |

```lean
theorem dz_ofReal_comp {φ : ℝ → ℝ} {φ' : ℝ} {r : (Fin n → ℂ) → ℝ}
    (hφ : HasDerivAt φ φ' (r z)) (hr : DifferentiableAt ℝ r z) :
    dz j (fun w ↦ ((φ (r w) : ℝ) : ℂ)) z = φ' * dz j (fun w ↦ ((r w : ℝ) : ℂ)) z

theorem dz_dzbar_comm (hg : ContDiffAt ℝ 2 g z) :
    dz j (dzbar k g) z = dzbar k (dz j g) z
```

The commutation rules come from the symmetry of the second derivative (`ContDiffAt.isSymmSndFDerivAt`, through `fderiv_fderiv_comm`).

## 3. `Fibre/Metric.lean`

### 3.1 Rank-one update of a positive matrix
Here a ∈ ℂⁿ; β is invertible and t ≠ 0, or β > 0 and t ≥ 0 or t > 0.

```lean
theorem det_add_smul_vecMulVec (hβ : IsUnit β.det) (ht : t ≠ 0) :
    t * (β + (t : ℂ)⁻¹ • vecMulVec (star a) a).det =
      (t + a ⬝ᵥ (β⁻¹ *ᵥ star a)) * β.det

theorem inv_add_smul_vecMulVec (hβ : β.PosDef) (ht : 0 < t) :
    (β + (t : ℂ)⁻¹ • vecMulVec (star a) a)⁻¹ =
      β⁻¹ - (t + a ⬝ᵥ (β⁻¹ *ᵥ star a))⁻¹ •
        vecMulVec (β⁻¹ *ᵥ star a) (star (β⁻¹ *ᵥ star a))

theorem posDef_add_smul_vecMulVec (hβ : β.PosDef) (ht : 0 ≤ t) :
    (β + (t : ℂ)⁻¹ • vecMulVec (star a) a).PosDef
```

*Proof.* The determinant is the matrix determinant lemma (`Matrix.det_add_replicateCol_mul_replicateRow`). The inverse (Sherman–Morrison) is checked by multiplying out; t + a·β⁻¹ā > 0 by `dotProduct_inv_mulVec_star_nonneg`. Positivity: β > 0 plus a positive semidefinite matrix.

### 3.2 Smoothness of matrix entries

| Lemma | Content |
|---|---|
| `contDiffAt_det`, `contDiffAt_inv_apply`, `contDiffAt_gramMatrix` | the determinant, the entries of the inverse (det ≠ 0, Cramer) and the minors of a smooth matrix function are smooth |
| `contDiffAt_ofReal`, `contDiffAt_dbarRho`, `contDiffAt_betaMatrix`, `dz_rho` | smoothness of ∂̄ρ and β |

```lean
theorem isHermitian_betaMatrix (hρ : ContDiffAt ℝ 2 ρ z) : (betaMatrix ρ z).IsHermitian
```

*Proof.* conj β_{kj} = β_{jk} by `dz_conj`, `dzbar_conj`, `dz_dzbar_comm` and ρ real.

### 3.3 Formula (2.2) and the inverse of Ω

```lean
theorem omegaMatrix_eq (hρ : ContDiffAt ℝ 2 ρ z) (hz : ρ z < 0) :
    omegaMatrix ρ z = betaMatrix ρ z +
      ((-ρ z : ℝ) : ℂ)⁻¹ • vecMulVec (star (dbarRho ρ z)) (dbarRho ρ z)
```

*Proof.* Near z, ρ is C² and negative, and ∂̄_k log(1/(−ρ)) = (−ρ)⁻¹ a_k (chain rule). Differentiate with ∂_j: the result is ρ⁻² ā_j a_k + (−ρ)⁻¹ β_{jk}. Multiply by −ρ.

*Uses:* §2, `dz_congr`, `contDiffAt_dbarRho`.

```lean
theorem bigB_eq (hβ : (betaMatrix ρ z).PosDef) :
    (bigB ρ z : ℂ) = ((-ρ z : ℝ) : ℂ) +
      dbarRho ρ z ⬝ᵥ ((betaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z))

theorem bigB_pos (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : 0 < bigB ρ z

theorem posDef_omegaMatrix (hρ : IsDefining ρ) (hz : z ∈ dom ρ) : (omegaMatrix ρ z).PosDef

theorem omegaMatrix_inv_eq (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    (omegaMatrix ρ z)⁻¹ = (betaMatrix ρ z)⁻¹ -
      (((bigB ρ z)⁻¹ : ℝ) : ℂ) • vecMulVec (gradVec ρ z) (star (gradVec ρ z))

theorem omegaMatrix_inv_mulVec (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    (omegaMatrix ρ z)⁻¹ *ᵥ star (dbarRho ρ z) = ((-ρ z / bigB ρ z : ℝ) : ℂ) • gradVec ρ z
```

*Proof.* `bigB_eq`: B is defined with a real part; the sum is a·β⁻¹ā, which is real and ≥ 0. Hence B > 0 in D. The other statements are §3.1 applied to (2.2). For the last one use also `dotProduct_gradVec` (a·c = B + ρ) and `star_gradVec_dotProduct`.

```lean
theorem dotProduct_gradVec (hρ : IsDefining ρ) (hz : z ∈ dom ρ) :
    dbarRho ρ z ⬝ᵥ gradVec ρ z = ((bigB ρ z + ρ z : ℝ) : ℂ)
```

### 3.4 Lemma 2.1

```lean
theorem lemma21_inner (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0)
    (v w : Finset (Fin n) → ℂ) :
    formInner (omegaMatrix ρ z)⁻¹ v w = (-ρ z * formInner (betaMatrix ρ z)⁻¹ v w +
      formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) v) (wedge (dbarRho ρ z) w)) /
        bigB ρ z
```

*Proof.* By `omegaMatrix_inv_eq` and §1.10 with s = 1/B,
⟨v,w⟩_{Ω} = ⟨v,w⟩_β − ⟨c⌟v, c⌟w⟩_β / B.
By adjointness (§1.7, with Gā = c), `contract_wedge` and a·c = B − t,
⟨a∧v, a∧w⟩_β = ⟨v, c⌟(a∧w)⟩_β = (B − t)⟨v,w⟩_β − ⟨c⌟v, c⌟w⟩_β.
Eliminate the last term.

*Uses:* `omegaMatrix_inv_eq`, `formInner_sub_vecMulVec`, `formInner_wedge_left`, `formInner_wedge_right`, `contract_wedge`, `dotProduct_gradVec`.

```lean
theorem lemma21_volume (hρ : IsDefining ρ) {z : Fin n → ℂ} (hz : ρ z < 0) :
    -ρ z * (omegaMatrix ρ z).det = bigB ρ z * (betaMatrix ρ z).det
```

*Proof.* (2.2), `bigB_eq` and the determinant lemma of §3.1.

```lean
theorem lemma21_bigB (hρ : IsDefining ρ) :
    ContDiffOn ℝ ∞ (bigB ρ) (closure (dom ρ)) ∧ ∀ z ∈ closure (dom ρ), 0 < bigB ρ z
```

*Proof.* Smoothness: β is invertible on the closure of D, so the entries of β⁻¹ are smooth near each point of it (`contDiffAt_inv_apply`); hence `contDiffAt_bigB`. Positivity in D is `bigB_pos`. On ∂D, a ≠ 0 (`dbarRho_ne_zero`), so a·β⁻¹ā > 0, and −ρ ≥ 0 (`rho_nonpos`).

```lean
theorem fderiv_eq_re_sum (hρ : DifferentiableAt ℝ ρ z) (v : Fin n → ℂ) :
    fderiv ℝ ρ z v = 2 * (∑ j, dbarRho ρ z j * conj (v j)).re

theorem dbarRho_ne_zero (hρ : IsDefining ρ) (hz : z ∈ frontier (dom ρ)) : dbarRho ρ z ≠ 0
```

Here dρ(v) = 2 Re Σ a_j v̄_j, obtained by writing v in the real basis e_j, i e_j.

### 3.5 The integrand of (f, g)_α

```lean
theorem density_eq (hρ : IsDefining ρ) (α : ℝ) (f g : Form n) (hz : z ∈ dom ρ) :
    density ρ α f g z = 2 ^ n * ((-ρ z) ^ (α - 1) : ℝ) * (betaMatrix ρ z).det *
      (-ρ z * formInner (betaMatrix ρ z)⁻¹ (f · z) (g · z) +
        formInner (betaMatrix ρ z)⁻¹ (wedge (dbarRho ρ z) (f · z))
          (wedge (dbarRho ρ z) (g · z)))
```

On D: density = 2ⁿ (−ρ)^{α−1} det β · (t⟨f,g⟩_β + ⟨a∧f, a∧g⟩_β). The factor B cancels.

*Proof.* Insert `lemma21_inner` and det Ω = B det β / t (from `lemma21_volume`) into the definition of `density`.

### 3.6 Regularity of Ω⁻¹ and of the integrand

```lean
theorem contDiffOn_omegaMatrix_inv (hρ : IsDefining ρ) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z ↦ (omegaMatrix ρ z)⁻¹ j k) (dom ρ)

theorem contDiffOn_gramMatrix_omegaMatrix_inv (hρ : IsDefining ρ) (I J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (fun z ↦ gramMatrix (omegaMatrix ρ z)⁻¹ I J) (dom ρ)

theorem contDiffOn_weight (hρ : IsDefining ρ) (α : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ (((-ρ z) ^ α : ℝ) : ℂ) * (2 ^ n * (omegaMatrix ρ z).det))
      (dom ρ)

theorem aestronglyMeasurable_density (hρ : IsDefining ρ) (α : ℝ) {f g : Form n}
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom ρ)))
    (hg : ∀ J, AEStronglyMeasurable (g J) (volume.restrict (dom ρ))) :
    AEStronglyMeasurable (density ρ α f g) (volume.restrict (dom ρ))
```

*Proof.* The first from the formula Ω⁻¹ = β⁻¹ − cc*/B, all factors being smooth in D. The second by `contDiffAt_gramMatrix`. For the third, det Ω = (−ρ)⁻¹ B det β by `lemma21_volume`. The fourth: the density is the weight times Σ gramMatrix · f_I · conj g_J.

## NOTEBOOK candidates
* p. 249, Lemma 2.1, simplification: no frame needed (rank-one update); also repairs N-12 (e₁ undefined where ∂ρ = 0). Agrees with N-13.
