# M01 Fibre: forms at a point, the metric Ω, Lemma 2.1

* Files: `CanonicalHomotopy/Fibre/Algebra.lean`, `Fibre/Wirtinger.lean`, `Fibre/Metric.lean`; `Fibre.lean` imports them.
* Depends on: `Defs.lean`, Mathlib only (Tau Ceti has `Matrix.compound_mul`; the expansion lemma below gives Cauchy–Binet in
  20 lines, so the import is not needed).
* Provides: `lemma21_inner`, `lemma21_volume`, `lemma21_bigB` (pinned), `density_eq`, the calculus of `dz`, `dzbar`.
* **Status: every declaration is proved.** This document records the proofs for the reader and the reviewer.
* Formulas (4.1) and (5.9) and everything on `rhoUp` are in module M09 (author B), by decision of the coordinator.

## Overview; differences from the paper
The paper proves Lemma 2.1 in a frame with e₁ = ∂ρ/|∂ρ|_β. Such a frame does not exist at the critical points of ρ (NOTEBOOK N-12), and a
frame needs the change of basis of all the minors. Here no frame is used. Everything follows from
1. the expansion of a minor along a row (`sum_sgn_mul_gramMatrix`), which says that `a∧·` and `(G ā)⌟·` are adjoint for ⟨,⟩_G;
2. the anticommutation relations;
3. *induction on the degree* (`form_induction`): a linear property which holds for 1 and passes from v to dz̄_j∧v holds for all v.
Notation: G is the Gram matrix ⟨dz̄_j,dz̄_k⟩; for β it is β⁻¹. t = -ρ, a = `dbarRho ρ z`, c = `gradVec ρ z` = β⁻¹ā, B = t + a·c.

## 1. `Fibre/Algebra.lean`
**Signs.** `sgn_mul_self`: sgn² = 1. `sgn_erase_self`, `sgn_insert_self`: j itself does not count in #{i ∈ J | i < j}. `sgn_insert`: for k ∉ J,
sgn j (J∪k) = ∓ sgn j J, with - iff k < j. `sgn_eq_erase`: the same read backwards.

**Bilinearity.** `wedge_add`, `wedge_smul`, `add_wedge`, `smul_wedge`, `contract_*`, `sum_wedge`, `sum_contract`, `contract_sum`; hence
`wedge_eq_sum`: a∧v = Σ_j a_j dz̄_j∧v and `contract_eq_sum`. For basis vectors `wedge_single`, `contract_single` give the coefficients.

**Relations.** `contract_contract` (a⌟b⌟ = -b⌟a⌟), `contract_self` (a⌟a⌟ = 0), `wedge_wedge`, `wedge_self`,
`contract_wedge`: a⌟(b∧v) = (Σ a_jb_j)v - b∧(a⌟v). By bilinearity it is enough to take basis vectors; at an index set J, distinguish j = k, j ∈ J, k ∈ J;
when both terms survive, `sgn_insert`/`sgn_eq_erase` give opposite signs since exactly one of j < k, k < j holds.

**`form_induction`.** For J = {j}∪J', dz̄_J = sgn(j,J') dz̄_j∧dz̄_{J'}, so the property holds for each dz̄_J (induction on the set), then for sums.

**`gramMatrix G`** is the matrix of all minors det G[I,J] (0 if #I ≠ #J), and `formInner G v w = Σ gramMatrix G I J v_I conj(w_J)`
(`formInner_eq_sum`, `formInner_eq_dotProduct`).

**Expansion along a row** `sum_sgn_mul_gramMatrix`:
Σ_{k∈J} sgn(k,J) G_{jk} det G[I, J∖k] = 0 if j ∈ I, and = sgn(j,I) det G[I∪j, J] if j ∉ I.
*Proof.* If #J ≠ #I+1 both sides vanish. Else enumerate J increasingly; `orderEmbOfFin_erase` (J without its b-th element is enumerated by
`b.succAbove`, from `Finset.orderEmbOfFin_unique`) and `sgn_orderEmbOfFin` (sgn(J_b,J) = (-1)^b) turn the left side into a cofactor expansion.
If j ∈ I it is the expansion along the first row (`Matrix.det_succ_row_zero`) of the matrix with rows j, I_0, I_1, …, which has two equal rows
(`Matrix.det_zero_of_row_eq`). If j ∉ I, let p be the position of j in I∪j; use `Matrix.det_succ_row` along the row p; the sign (-1)^p is sgn(j,I).

**Adjointness** `formInner_wedge_single_left`: ⟨dz̄_j∧v, w⟩_G = ⟨v, conj(G_{j·})⌟w⟩_G for any matrix G. *Proof.* Write the right side as
Σ_I v_I Σ_J Σ_{k∉J} sgn(k,J)G_{jk} det G[I,J] conj w_{J∪k}; put J' = J∪k (`sum_sum_compl_insert`), apply the expansion, and put I' = I∪j
(`sum_ite_mem_erase`). For G Hermitian, `formInner_wedge_left`: ⟨a∧v,w⟩ = ⟨v,(Gā)⌟w⟩; `formInner_wedge_right` by `formInner_conj_symm`.

**Cauchy–Binet** `gramMatrix_mul`: gramMatrix(AB) = gramMatrix A · gramMatrix B, by induction on the row set I: expand the row j of AB, use the
induction hypothesis, and apply the expansion lemma to B and then to A. `gramMatrix_one` in the same way.

**Positivity.** For G ≥ 0 let S be a Hermitian square root (`CFC.sqrt`, `CFC.sqrt_mul_sqrt_self`): gramMatrix G = (gramMatrix S)ᴴ gramMatrix S ≥ 0; if G > 0
then gramMatrix G is invertible (inverse gramMatrix G⁻¹), hence positive definite: `posDef_gramMatrix`, `formInner_self_nonneg`, `formInner_self_pos`.

**Rank-one update** `formInner_sub_vecMulVec`: for G Hermitian, s real, any c, ⟨v,w⟩_{G-scc*} = ⟨v,w⟩_G - s⟨c⌟v, c⌟w⟩_G.
*Proof.* Induction on the degree of v, for all w. For v = 1 both sides are conj(w_∅). Step v → b∧v, b = dz̄_j, G' = G - scc*: G'b̄ = Gb̄ - s(c*b̄)c, so
⟨b∧v,w⟩_{G'} = ⟨v,G'b̄⌟w⟩_{G'} = ⟨v,G'b̄⌟w⟩_G - s⟨c⌟v, c⌟(G'b̄⌟w)⟩_G; use c⌟c⌟ = 0 and c⌟(Gb̄)⌟ = -(Gb̄)⌟c⌟. The other side is
⟨b∧v,w⟩_G - s⟨(b·c)v - b∧(c⌟v), c⌟w⟩_G. Both are ⟨v,Gb̄⌟w⟩ - s(b·c)⟨v,c⌟w⟩ + s⟨c⌟v, Gb̄⌟c⌟w⟩.

## 2. `Fibre/Wirtinger.lean`
Rules for `dz j`, `dzbar j` at a point under `DifferentiableAt ℝ`: `_add`, `_sub`, `_neg`, `_mul`, `_const_mul`, `_sum`, `_congr` (eventually equal functions),
`dz_conj` (∂_j ḡ = conj(∂̄_j g)), `dz_coord`, `dzbar_coord`, `dz_conj_coord`, `dzbar_conj_coord`, chain rule `dz_ofReal_comp` for φ∘r with r real, regularity
`contDiffAt_dz` (C^{m+1} → C^m; also `contDiffOn_`, `contDiff_`), measurability `measurable_dz` for *any* function (`measurable_fderiv_apply_const`), and
commutation `dz_dz_comm`, `dz_dzbar_comm`, `dzbar_dzbar_comm` for C² functions (`ContDiffAt.isSymmSndFDerivAt`).

## 3. `Fibre/Metric.lean`
**Rank-one matrices.** For β > 0, t > 0: `det_add_smul_vecMulVec` (matrix determinant lemma, `Matrix.det_add_replicateCol_mul_replicateRow`),
`inv_add_smul_vecMulVec` (Sherman–Morrison, checked by multiplication), `posDef_add_smul_vecMulVec`.

**(2.2)** `omegaMatrix_eq`: Ω = β + t⁻¹ ā aᵀ. ∂̄_k log(1/t) = t⁻¹a_k near z; ∂_j of it is t⁻²ā_ja_k + t⁻¹β_jk; multiply by t.

`bigB_eq` (B = t + a·c, the second term real ≥ 0), `bigB_pos`, `posDef_omegaMatrix`, `omegaMatrix_inv_eq` (Ω⁻¹ = β⁻¹ - cc*/B), `dotProduct_gradVec` (a·c = B - t),
`omegaMatrix_inv_mulVec` (Ω⁻¹ā = (t/B)c).

**`lemma21_inner`.** By the rank-one formula ⟨v,w⟩_Ω = ⟨v,w⟩_β - ⟨c⌟v,c⌟w⟩_β/B, and
⟨a∧v,a∧w⟩_β = ⟨v,c⌟(a∧w)⟩_β = (B-t)⟨v,w⟩_β - ⟨c⌟v,c⌟w⟩_β. Eliminate the last term.

**`lemma21_volume`** is the determinant lemma. **`lemma21_bigB`**: β⁻¹ has smooth entries near each point of closure D (`contDiffAt_inv_apply`, Cramer);
on ∂D, a ≠ 0 because dρ(v) = 2Re Σ a_j v̄_j (`fderiv_eq_re_sum`, `dbarRho_ne_zero`), so a·c > 0.

**`density_eq`** (working formula; B cancels): density ρ α f g = 2ⁿ t^{α-1} det β (t⟨f,g⟩_β + ⟨a∧f,a∧g⟩_β) on D.

**For M09:** `contDiffOn_omegaMatrix_inv`, `contDiffOn_gramMatrix_omegaMatrix_inv`, `contDiffOn_weight`, `aestronglyMeasurable_density`.

## NOTEBOOK candidates
* p. 249, Lemma 2.1, simplification: no frame needed (rank-one update); also repairs N-12 (e₁ undefined where ∂ρ = 0). Agrees with N-13.

## Requests
None.
