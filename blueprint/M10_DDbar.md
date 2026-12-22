# M10. §6: commutation with `∂/∂z_j` and the `∂∂̄`-equation in the ball

Paper: §6 (Theorem 6.1, Proposition 6.2, Theorem 6.3).

## Contents

0. Overview
1. Smooth forms on the ball (`DDbar/Smooth.lean`)
2. Theorem 6.1 (`DDbar/Theorem61.lean`)
3. `(p,q)`-forms and Proposition 6.2 (`DDbar/Operators.lean`)
4. Theorem 6.3 (`DDbar/Main.lean`)
- NOTEBOOK candidates
- Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`. `DDbar.lean`
imports the four parts.

| File | Contents |
|---|---|
| `DDbar/Smooth.lean` | smooth forms on the open ball |
| `DDbar/Theorem61.lean` | `∂/∂z_j` and the operators of weight α |
| `DDbar/Operators.lean` | `(p,q)`-forms, `opK`, `opQ`, Proposition 6.2 |
| `DDbar/Main.lean` | Theorem 6.3 |

## Dependencies

| File | Imports |
|---|---|
| `DDbar/Smooth.lean` | `Regularity.lean` (M06) |
| `DDbar/Theorem61.lean` | `DDbar/Smooth.lean` |
| `DDbar/Operators.lean` | `DDbar/Theorem61.lean` |
| `DDbar/Main.lean` | `DDbar/Operators.lean` |

`Regularity.lean` imports M01 to M04. Used from M02: `prop32`, `prop36`. Used from M03:
`IsCanonical.ae_eq`. Used from M06: `theorem52_canonical`, `theorem52_proj`, `theorem52_box`.
No kernel (M07, M08) and no boundary complex is used.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `theorem61_canonical`, `theorem61_proj` | `DDbar/Theorem61.lean` | Theorem 6.1 |
| `prop62_canonical`, `prop62_proj` | `DDbar/Operators.lean` | Proposition 6.2 |
| `opQ_eq_pqDbar_opK` | `DDbar/Operators.lean` | `opQ` is `∂̄K_α` in degree q ≥ 1 |
| `homotopy_pq`, `homotopy_pq_proj` | `DDbar/Operators.lean` | homotopy formula for `(p,q)`-forms |
| `theorem63_a`, `theorem63_b` | `DDbar/Main.lean` | Theorem 6.3 (a), (b) |
| `theorem63_c1`, `theorem63_c2` | `DDbar/Main.lean` | Theorem 6.3 (c): (6.4), (6.5) |

The definitions in `Defs.lean`:

```lean
def IsBidegree (p q : ℕ) (f : PQForm n) : Prop := ∀ I J, #I ≠ p ∨ #J ≠ q → f I J = 0
```

```lean
def PQSmooth (f : PQForm n) : Prop := ∀ I, SmoothUpTo (rhoBall n) (f I)
```

```lean
def EqBall (f g : PQForm n) : Prop := ∀ I J, EqOn (f I J) (g I J) (dom (rhoBall n))
```

```lean
def pqConj (f : PQForm n) : PQForm n := fun I J z ↦ (-1) ^ (#I * #J) * conj (f J I z)
```

```lean
def pqD (f : PQForm n) : PQForm n := fun I J z ↦
  (-1) ^ #J * ∑ k ∈ I, sgn k I * dz k (f (I.erase k) J) z
```

```lean
def opK (α : ℝ) (f : PQForm n) : PQForm n := fun I J z ↦
  if h : z ∈ closure (dom (rhoBall n)) ∧ ∃ u, SmoothUpTo (rhoBall n) u ∧
    IsCanonical (rhoBall n) α (fun J ↦ if J = ∅ then 0 else f I J) u then h.2.choose J z else 0
```

```lean
def opQ (α : ℝ) (f : PQForm n) : PQForm n := fun I J z ↦
  if h : z ∈ closure (dom (rhoBall n)) ∧ ∃ u, SmoothUpTo (rhoBall n) u ∧
    IsProj (rhoBall n) α (f I) u then h.2.choose J z else 0
```

```lean
def opMdd (α : ℝ) (f : PQForm n) : PQForm n :=
  (Complex.I / 2) • (opKbar α (opK (α + 1) f) - opK α (opKbar (α + 1) f))
```

```lean
def opD (α : ℝ) (f : PQForm n) : PQForm n :=
  (1 / 2 : ℂ) • (opQbar α (opQ α f) + opQ α (opQbar α f))
```

```lean
def opPi (α : ℝ) (f : PQForm n) : PQForm n := opQ α f + opQbar α f - opD α f
```

```lean
def opRd (α : ℝ) (f : PQForm n) : PQForm n :=
  opKbar α (pqD f) + opK α (pqDbar f) - (1 / 2 : ℂ) •
    (opKbar α (pqD (opK α (pqDbar f))) + opK α (pqDbar (opKbar α (pqD f))))
```

Notation: 𝔹 = `dom (rhoBall n)`, r = 1-|z|² = `-rhoBall n z`, K = `opK`, Q = `opQ`, K̄ = `opKbar`, Q̄ = `opQbar`, c = `pqConj`.

## 0. Overview
1. The paper proves Theorem 6.1 by testing against closed forms. In degree 0 this breaks down: the solution u = K_αf of a (0,1)-form is a function,
   "∂̄*u = 0" is empty, and u ⊥ A²_α must be used in another way (N-86). We use one device for all degrees: **a smooth form of 𝒦_α^⊥ is ∂̄*_α of a smooth
   form** (`IsCoclosedL2.exists_dbarStarBall`), from the smooth solution of □_α of Theorem 5.2. Then Prop. 3.2, ∂_j∂̄*_α = ∂̄*_{α+1}∂_j, and
   Prop. 3.6 at α+1 give at once that ∂_j maps the smooth part of 𝒦_α^⊥ into 𝒦_{α+1}^⊥. No density of polynomials, no formula (∂_jf,h) = (n+α)(f,z_jh).
2. Q_α is the projection in **all** degrees, so it is P_α on (p,0)-forms. With it the homotopy formula has the single form K∂̄f = f - Qf in every degree,
   and (a), (b), (6.4) of Theorem 6.3 hold for forms of every bidegree, functions included, with one proof. The paper treats q = 1 and q ≥ 2 apart.
3. Theorem 6.3 (a): (6.5) gives it only for the index α+1 > 1 and q ≥ 1 (N-107). We derive it from Prop. 6.2 for all α > 0.
4. The two displays of the proof on p. 269 carry interchanged labels and wrong signs (N-104, N-105); the correct identities are in section 4 below.

The hypothesis `hq` (q ≥ 1) of `theorem63_c2` is needed: the first equality of (6.5) is false for q = 0.

## 1. `DDbar/Smooth.lean`: smooth forms on the ball
**The ball.** `isOpen_dom_ball`; `convex_dom_rhoBall` (sublevel set of a convex function); `uniqueDiffOn_closure_rhoBall`: a convex set with nonempty interior
has unique derivatives (`uniqueDiffOn_convex`), the interior of the closure contains 0.

**Two classes.** `SmoothUpTo` (C^∞ on the closed ball, for `ContDiffOn`) is not preserved by `dz`, because `fderiv` on the boundary depends on the values
outside. So `FunSmooth u` means: u agrees on the *open* ball with some v, `ContDiffOn ℝ ∞ v (closure 𝔹)`; `BallSmooth f`: all coefficients are `FunSmooth`;
`BallEq f g`: equality on the open ball. Key lemma `FunSmooth.fderiv_apply`: z ↦ fderiv u z a is `FunSmooth`. *Proof.* Take z ↦ fderivWithin v (closure 𝔹) z a,
smooth on the closed ball by `ContDiffOn.fderivWithin` and unique differentiability; at a point of 𝔹 the closed ball is a neighbourhood, so it is fderiv v z a
(`fderivWithin_of_mem_nhds`) and v = u near z. Hence `FunSmooth.dz`, `.dzbar`; also `.add .mul .const_mul .sum .conjugate .coord`, by the same rules for
`ContDiffOn`. So `BallSmooth` is stable under ∂̄, ∂_j, ∂̄*_α, sums and multiples.

**Congruence.** `dz_eqOn`, `dzbar_eqOn`: functions equal on an open set have the same derivatives there. Hence `dbar_ballEq`, `lieDz_ballEq`, `dbarStarBall_ballEq`.

**Linearity.** `dz_const_smul`, `dzbar_const_smul` hold for every function (`fderiv_const_smul_field`); `dbar_smul`, `lieDz_smul`; `dbar_add_ballEq`, `dbar_sub_ballEq`,
`lieDz_add_ballEq`, `lieDz_sub_ballEq` on 𝔹 from differentiability there.

**`lieDz_dbar_ballEq`**: ∂_j∂̄f = ∂̄∂_jf on 𝔹, by `dz_sum` and `dz_dzbar_comm`.

**`sgn_mul_sgn_erase`**: for j ≠ k in J, sgn(j,J)sgn(k,J∖j) = -sgn(k,J)sgn(j,J∖k). *Proof.* By symmetry j < k. Then #{i ∈ J : i<k} = #{i ∈ J∖j : i<k}+1 and
#{i ∈ J∖k : i<j} = #{i ∈ J : i<j}.

**`dbar_dbar`**: ∂̄∂̄f = 0 on 𝔹. *Proof.* The value at J is Σ_{j,k∈J} F(j,k), with F(j,j) = 0 and F(j,k) = sgn(j,J)sgn(k,J∖j)∂̄_j∂̄_kf_{J∖{j,k}}. By the sign rule and
`dzbar_dzbar_comm`, F(j,k) = -F(k,j); exchange the sums (`Finset.sum_comm`) and use `self_eq_neg`.

## 2. `DDbar/Theorem61.lean`
**Classes a.e.** `AEForm ρ f g`: all coefficients agree a.e. in D. `IsClosedL2`, `IsCoclosedL2`, `IsProj`, `IsCanonical` depend only on the classes (`.congr`), from
`MemL2.congr_ae`, `IsWeakDbar.congr_ae`, `ip_congr_ae`.

**Linear algebra** (any ρ): `.add`, `.sub`, `.const_smul` for the four predicates. For `IsClosedL2.add` and `IsCanonical.add` the sum of weak equations needs local
integrability, given by `MemL2.locallyIntegrableOn`. `IsClosedL2.ae_zero`: f ∈ 𝒦 ∩ 𝒦^⊥ ⇒ (f,f) = 0 ⇒ f = 0 a.e. (`ae_eq_zero_of_ip_self`).
`IsProj.ae_unique`: if u, v are projections of f then u-v ∈ 𝒦 and u-v = (f-v)-(f-u) ∈ 𝒦^⊥.

**The sign τ** (`twist`): (τf)_J = (-1)^{#J}f_J. It is an involution, `density_twist`: density(τf,τg) = density(f,g) because only #I = #J contributes. For weak
equations, ∂̄u = f ⇒ ∂̄(τu) = -τf (`IsWeakDbar.twist`): #J = #(J∖j)+1. So τ preserves 𝒦 and 𝒦^⊥, commutes with projections (`IsProj.twist`), and
`IsCanonical f u → IsCanonical (τf) (-τu)`.

**Smooth and weak.** `BallSmooth.memL2` (`MemL2.of_smoothUpTo`), `BallSmooth.isWeakDbar` (`IsWeakDbar.of_contDiffOn`). `AEForm.ballEq`: two `BallSmooth` forms equal a.e. are
equal on 𝔹 (`Measure.eqOn_open_of_ae_eq`). `IsWeakDbar.ballEq`: if ∂̄u = f weakly, u, f smooth, then f = ∂̄u on 𝔹 (`IsWeakDbar.ae_eq`).
`BallSmooth.isClosedL2_iff`: a smooth f is in 𝒦_α iff ∂̄f = 0 on 𝔹.

**`BallSmooth.isCoclosedL2_dbarStarBall`**: s smooth ⇒ ∂̄*_αs ∈ 𝒦_α^⊥. *Proof.* Let g ∈ 𝒦_α. `prop36` says that s is in the domain of the von Neumann adjoint; apply its
definition to the pair u = g, v = 0: (g,∂̄*_αs) = (0,s) = 0. Conjugate (`ip_conj_symm`).

**`IsCoclosedL2.exists_dbarStarBall`**: if w is smooth and w ∈ 𝒦_α^⊥, there is s smooth with w = ∂̄*_αs on 𝔹. *Proof.* `theorem52_box` gives v, p smooth with p = P_αw_0 closed
and w = p + ∂̄∂̄*_αv + ∂̄*_α∂̄v. Put a = ∂̄∂̄*_αv, b = ∂̄*_α∂̄v. Then w - b = p + a ∈ 𝒦_α, and w - b ∈ 𝒦_α^⊥ since w and b are. Hence w = b a.e., so on 𝔹; s = ∂̄v.

**`IsCoclosedL2.lieDz`**: w ∈ 𝒦_α^⊥ smooth ⇒ ∂_jw ∈ 𝒦_{α+1}^⊥. *Proof.* w = ∂̄*_αs; by `prop32` ∂_jw = ∂̄*_{α+1}(∂_js) on 𝔹; apply the last but one lemma at α+1.

**`IsProj.lieDz`** (6.1): f = u + (f-u). ∂_ju is closed because ∂̄∂_ju = ∂_j∂̄u = 0; ∂_j(f-u) ∈ 𝒦_{α+1}^⊥. So ∂_ju is the projection of ∂_jf.

**`IsCanonical.lieDz`** (6.2): let p be the projection of f, `∂̄u = p`. By `theorem52_proj` (applied to a form smooth on the closed ball that agrees with f on 𝔹) and uniqueness p has a smooth
representative p', and p' = ∂̄u on 𝔹. Then ∂_ju ∈ 𝒦_{α+1}^⊥, ∂_jp' is the projection of ∂_jf in 𝒦_{α+1}, ∂̄∂_ju = ∂_j∂̄u = ∂_jp', and (∂_jf)_∅ = 0.

```lean
theorem theorem61_canonical (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) :
    IsCanonical (rhoBall n) (α + 1) (lieDz j f) (lieDz j u)
```

```lean
theorem theorem61_proj (hα : 0 < α) (j : Fin n) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsProj (rhoBall n) α f u) :
    IsProj (rhoBall n) (α + 1) (lieDz j f) (lieDz j u)
```

*Proof.* These are `IsCanonical.lieDz` and `IsProj.lieDz` for forms that are `SmoothUpTo`, hence `BallSmooth`. □

## 3. `DDbar/Operators.lean`
**(p,q)-forms.** f = Σ f_{IJ}dz̄_J∧dz_I. `PQBall`: all f_I are `BallSmooth`. `EqBall` is an equivalence compatible with +, -, scalars; there is a `Trans` instance, for `calc`.

**∂, ∂̄, conjugation.** cc = 1 since (-1)^{2#I#J} = 1. `pqD_pqConj`: ∂(cf) = c(∂̄f). *Proof.* At (I,J) both are sums over k ∈ I of sgn(k,I)conj(∂̄_kf_{J,I∖k}) with signs
(-1)^{#J}(-1)^{#(I∖k)#J} and (-1)^{#I#J}; these agree since #I = #(I∖k)+1. Conjugating, `pqDbar_pqConj`. Through c every property of ∂̄ passes to ∂: `pqD_congr`, `pqD_sub`.
`pqD_pqDbar`: ∂∂̄f = -∂̄∂f on 𝔹: both sides are double sums over k ∈ I, j ∈ J of sgn(k,I)sgn(j,J)∂_k∂̄_jf_{I∖k,J∖j} (`dz_dzbar_comm`), with signs (-1)^{#J} and
-(-1)^{#J-1}.

**K and Q.** `mask u` removes the degree 0 component. `opK`, `opQ` are defined by choice of a smooth representative.
* `pqSmooth_opK`, `pqSmooth_opQ`: Kf, Qf are smooth up to the boundary **for every f** (if there is no representative they are 0).
* `isCanonical_opK`: for f `PQBall`, `IsCanonical (mask f_I) (Kf)_I`. A representative exists by `theorem52_canonical` applied to the mask of a smooth extension.
  `isProj_opQ` in the same way from `theorem52_proj`.
* `opK_unique`, `opQ_unique`: a smooth u with the defining property equals (Kf)_I on 𝔹 (`IsCanonical.ae_eq`, `IsProj.ae_unique`, continuity). All identities below are proved by
  this characterization: `opK_congr`, `opQ_congr`, `opK_smul`, `opQ_sub`.
* `pqDbar_opQ`: ∂̄Q = 0. `opQ_eq_self`: Qf = f if ∂̄f = 0 (0 ∈ 𝒦^⊥, `isCoclosedL2_zero`).
```lean
theorem opK_pqDbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opK α (pqDbar f)) (f - opQ α f)
```

* **`opK_pqDbar`**: K∂̄f = f - Qf in all degrees. *Proof.* u = f_I - Qf_I is smooth, orthogonal to 𝒦_α, ∂̄u = ∂̄f_I, which is its own projection, and (∂̄f_I)_∅ = 0.
* **`pqDbar_opK`**: ∂̄Kf = Qf if f_{I∅} = 0 on 𝔹 for all I: then mask f_I = f_I, and ∂̄u is the projection by the definition of `IsCanonical`.
```lean
theorem homotopy_pq {p q : ℕ} (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q)
    (hd : IsBidegree p q f) : EqBall (pqDbar (opK α f) + opK α (pqDbar f)) f
```

* `homotopy_pq`: the sum of `pqDbar_opK` and `opK_pqDbar`, for bidegree (p,q), q ≥ 1. Then f_{I∅} = 0.

```lean
theorem opQ_eq_pqDbar_opK {p q : ℕ} (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q)
    (hd : IsBidegree p q f) : EqBall (opQ α f) (pqDbar (opK α f))
```

*Proof.* f_{I∅} = 0, because f has bidegree (p,q) and q ≥ 1. Apply `pqDbar_opK`. □

```lean
theorem homotopy_pq_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (opK α (pqDbar f)) (f - opQ α f)
```

*Proof.* This is `opK_pqDbar` for `PQSmooth` forms. □

**Proposition 6.2.** `pqD_eq_sum`: (∂f)_I = Σ_{k∈I} sgn(k,I) τ(∂_kf_{I∖k}).
`pqD_opQ`: ∂Q_α = Q_{α+1}∂. *Proof.* For each k, Theorem 6.1 for f_{I∖k}, then τ, then the scalar sgn(k,I), then the sum over k (`IsProj.sum`): Σ_k sgn(k,I)τ∂_k(Q_αf)_{I∖k} is the
projection in 𝒦_{α+1} of (∂f)_I; use `opQ_unique` at α+1.
`pqD_opK`: ∂K_α = -K_{α+1}∂. The same, with the additional sign of `IsCanonical.twist`; `mask` commutes with ∂_k and τ.
```lean
theorem prop62_canonical (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opK α f)) (-opK (α + 1) (pqD f))
```

```lean
theorem prop62_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (pqD (opQ α f)) (opQ (α + 1) (pqD f))
```

*Proof.* `pqD_opK` and `pqD_opQ`, since `PQSmooth` forms are `PQBall`. □

## 4. `DDbar/Main.lean`: Theorem 6.3
**Conjugate operators.** K̄ = cKc, Q̄ = cQc. By conjugation of section 3: `opKbar_congr`, `opQbar_congr`, `opKbar_smul`, `opQbar_sub`; `pqD_opQbar` ∂Q̄ = 0; `opQbar_eq_self`;
`opKbar_pqD` K̄∂f = f - Q̄f; `pqD_opKbar` ∂K̄f = Q̄f if f_{∅J} = 0; `pqDbar_opKbar` ∂̄K̄_α = -K̄_{α+1}∂̄; `pqDbar_opQbar` ∂̄Q̄_α = Q̄_{α+1}∂̄.
`opQ_eq_zero`: if f_I = 0 on 𝔹 for one I, then (Qf)_I = 0. `opQbar_eq_zero`: if f_{IJ} = 0 for one J and all I, then (Q̄f)_{IJ} = 0 for all I.

**The products.**
* (i) `opKbar_opK_ddbar`: K̄_αK_{α+1}∂∂̄f = -(f - Qf - Q̄f + Q̄Qf). *Proof.* K_{α+1}∂(∂̄f) = -∂K_α∂̄f = -∂(f-Qf), then K̄_α∂g = g - Q̄g with g = f - Qf.
* (ii) `opK_opKbar_ddbar`: K_αK̄_{α+1}∂∂̄f = f - Qf - Q̄f + QQ̄f. *Proof.* Conjugate (i) for cf: c∂∂̄c = ∂̄∂ = -∂∂̄.
* (iii) `ddbar_opKbar_opK`: ∂∂̄K̄_αK_{α+1}f = -Q̄_{α+1}Q_{α+1}f, if f_{I∅} = 0 for all I and f_{∅J} = 0 for all J. *Proof.* ∂̄K̄_α = -K̄_{α+1}∂̄, ∂̄K_{α+1}f = Q_{α+1}f, and
  ∂K̄_{α+1}g = Q̄_{α+1}g for g = Q_{α+1}f, which has g_{∅J} = 0 by `opQ_eq_zero`.
* (iv) `ddbar_opK_opKbar`: ∂∂̄K_αK̄_{α+1}f = Q_{α+1}Q̄_{α+1}f under the same hypothesis. *Proof.* ∂∂̄ = -∂̄∂, ∂K_α = -K_{α+1}∂, ∂K̄_{α+1}f = Q̄_{α+1}f, ∂̄K_{α+1}g = Q_{α+1}g for g = Q̄_{α+1}f,
  which has g_{I∅} = 0 by `opQbar_eq_zero`.

```lean
theorem theorem63_c1 (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f)
```

**(6.4)** `opMdd_ddbar` (which gives `theorem63_c1`), for every f in `PQBall`: M_α = (i/2)(K̄_αK_{α+1} - K_αK̄_{α+1}). By (i), (ii) and linearity,
M_α(i∂∂̄f) = (i/2)·i·[-(f-Qf-Q̄f+Q̄Qf) - (f-Qf-Q̄f+QQ̄f)] = f - Qf - Q̄f + (Q̄Q+QQ̄)f/2 = f - Π_αf.

```lean
theorem theorem63_a (hα : 0 < α) (hf : PQSmooth f) :
    PQSmooth (opD α f) ∧ EqBall (pqD (opD α f)) 0 ∧ EqBall (pqDbar (opD α f)) 0 ∧
      (EqBall (pqD f) 0 → EqBall (pqDbar f) 0 → EqBall (opD α f) f)
```

**(a)** `theorem63_a_general` (which gives `theorem63_a`), every bidegree, α > 0. D = (Q̄Q+QQ̄)/2 is smooth. ∂D = 0 (`pqD_opD`): ∂Q̄ = 0; ∂Q_αQ̄_αf = Q_{α+1}∂Q̄_αf = Q_{α+1}0 = 0. ∂̄D = 0 by conjugation, since
cDc = D. If ∂f = ∂̄f = 0 then Qf = f = Q̄f, so Df = f.

```lean
theorem theorem63_b (hα : 0 < α) (hf : PQSmooth f) :
    PQSmooth (opPi α f) ∧ EqBall (pqD (pqDbar (opPi α f))) 0 ∧
      (EqBall (pqD (pqDbar f)) 0 → EqBall (opPi α f) f)
```

**(b)** `theorem63_b_general` (which gives `theorem63_b`). Π = Q + Q̄ - D is smooth. ∂̄Πf = ∂̄Q̄f, and ∂∂̄Q̄f = -∂̄∂Q̄f = 0. If ∂∂̄f = 0, then M_α(i∂∂̄f) = 0 (K, K̄ of the form 0 are 0) and (6.4) gives f = Πf.

```lean
theorem theorem63_c2 (hα : 0 < α) (hθ : PQSmooth θ) (hq : 1 ≤ q) (hd : IsBidegree q q θ) :
    EqBall (Complex.I • pqD (pqDbar (opMdd α θ))) (opD (α + 1) θ) ∧
      EqBall (opD (α + 1) θ) (θ - opRd (α + 1) θ)
```

**(6.5)** `theorem63_c2`, θ of bidegree (q,q), q ≥ 1, so that θ_{I∅} = 0 and θ_{∅J} = 0. By (iii), (iv): i∂∂̄M_αθ = i(i/2)(-Q̄Q - QQ̄)θ = D_{α+1}θ, with Q at α+1.
Second equality, `opD_eq_sub_opRd`, every bidegree and every α > 0: Rdf = K̄∂f + K∂̄f - ½(K̄∂K∂̄f + K∂̄K̄∂f). Here K̄∂f = f-Q̄f, K∂̄f = f-Qf, K̄∂(f-Qf) = f-Qf-Q̄f+Q̄Qf,
K∂̄(f-Q̄f) = f-Q̄f-Qf+QQ̄f. The sum is f - ½(Q̄Q+QQ̄)f.

## NOTEBOOK candidates
* p. 266, N-86: the gap in degree 0 is closed by `IsCoclosedL2.exists_dbarStarBall`. Simplification: one proof for all degrees.
* p. 268: Theorem 6.3 (a), (b) and (6.4) hold for smooth forms of every bidegree (p,q), with the same formulas, if ∂̄K_α, ∂K̄_α are read as the projections Q_α, Q̄_α.
* p. 268–269: N-101 (q ≥ 1 in (6.5)), N-104, N-105, N-107 confirmed, by exact computation and by the Lean proof.

## Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `DDbar/Smooth.lean`

```lean
theorem isOpen_dom_ball : IsOpen (dom (rhoBall n))

theorem convex_dom_rhoBall : Convex ℝ (dom (rhoBall n))

theorem zero_mem_dom_rhoBall : (0 : Fin n → ℂ) ∈ dom (rhoBall n)

theorem uniqueDiffOn_closure_rhoBall : UniqueDiffOn ℝ (closure (dom (rhoBall n)))

theorem dz_eqOn {D : Set (Fin n → ℂ)} (hD : IsOpen D) {u v : (Fin n → ℂ) → ℂ} (h : EqOn u v D)
    (j : Fin n) : EqOn (dz j u) (dz j v) D

theorem dzbar_eqOn {D : Set (Fin n → ℂ)} (hD : IsOpen D) {u v : (Fin n → ℂ) → ℂ}
    (h : EqOn u v D) (j : Fin n) : EqOn (dzbar j u) (dzbar j v) D

theorem dz_const_smul (j : Fin n) (c : ℂ) (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dz j (c • u) z = c * dz j u z

theorem dzbar_const_smul (j : Fin n) (c : ℂ) (u : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    dzbar j (c • u) z = c * dzbar j u z

def FunSmooth (u : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ v, ContDiffOn ℝ ∞ v (closure (dom (rhoBall n))) ∧ EqOn u v (dom (rhoBall n))

theorem of_contDiffOn (h : ContDiffOn ℝ ∞ u (closure (dom (rhoBall n)))) : FunSmooth u

theorem congr (h : FunSmooth u) (e : EqOn v u (dom (rhoBall n))) : FunSmooth v

theorem contDiffOn (h : FunSmooth u) : ContDiffOn ℝ ∞ u (dom (rhoBall n))

theorem contDiffAt (h : FunSmooth u) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    ContDiffAt ℝ ∞ u z

theorem differentiableAt (h : FunSmooth u) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    DifferentiableAt ℝ u z

theorem zero : FunSmooth (0 : (Fin n → ℂ) → ℂ)

theorem add (hu : FunSmooth u) (hv : FunSmooth v) : FunSmooth (fun z ↦ u z + v z)

theorem mul (hu : FunSmooth u) (hv : FunSmooth v) : FunSmooth (fun z ↦ u z * v z)

theorem const_mul (c : ℂ) (hu : FunSmooth u) : FunSmooth (fun z ↦ c * u z)

theorem sum {ι : Type*} {s : Finset ι} {w : ι → (Fin n → ℂ) → ℂ}
    (h : ∀ i ∈ s, FunSmooth (w i)) : FunSmooth (fun z ↦ ∑ i ∈ s, w i z)

theorem conjugate (hu : FunSmooth u) : FunSmooth (fun z ↦ conj (u z))

theorem fderiv_apply (hu : FunSmooth u) (a : Fin n → ℂ) : FunSmooth (fun z ↦ fderiv ℝ u z a)

theorem dz (hu : FunSmooth u) (j : Fin n) : FunSmooth (dz j u)

theorem dzbar (hu : FunSmooth u) (j : Fin n) : FunSmooth (dzbar j u)

theorem coord (j : Fin n) : FunSmooth (fun z : Fin n → ℂ ↦ z j)

def BallSmooth (f : Form n) : Prop := ∀ J, FunSmooth (f J)

def BallEq (f g : Form n) : Prop := ∀ J, EqOn (f J) (g J) (dom (rhoBall n))

theorem SmoothUpTo.ballSmooth (h : SmoothUpTo (rhoBall n) f) : BallSmooth f

theorem BallSmooth.exists_smoothUpTo (h : BallSmooth f) :
    ∃ g, SmoothUpTo (rhoBall n) g ∧ BallEq f g

theorem BallSmooth.congr (h : BallSmooth f) (e : BallEq g f) : BallSmooth g

theorem BallSmooth.contDiffOn_one (h : BallSmooth f) (J : Finset (Fin n)) :
    ContDiffOn ℝ 1 (f J) (dom (rhoBall n))

theorem BallSmooth.lieDz (h : BallSmooth f) (j : Fin n) : BallSmooth (lieDz j f)

theorem BallSmooth.dbar (h : BallSmooth f) : BallSmooth (dbar f)

theorem BallSmooth.dbarStarBall (h : BallSmooth f) (α : ℝ) : BallSmooth (dbarStarBall α f)

theorem BallSmooth.add (hf : BallSmooth f) (hg : BallSmooth g) : BallSmooth (f + g)

theorem BallSmooth.const_smul (c : ℂ) (hf : BallSmooth f) : BallSmooth (c • f)

theorem BallSmooth.sub (hf : BallSmooth f) (hg : BallSmooth g) : BallSmooth (f - g)

theorem dbar_ballEq (h : BallEq f g) : BallEq (dbar f) (dbar g)

theorem lieDz_ballEq (h : BallEq f g) (j : Fin n) : BallEq (lieDz j f) (lieDz j g)

theorem dbarStarBall_ballEq (h : BallEq f g) (α : ℝ) :
    BallEq (dbarStarBall α f) (dbarStarBall α g)

theorem lieDz_dbar_ballEq (h : BallSmooth f) (j : Fin n) :
    BallEq (lieDz j (dbar f)) (dbar (lieDz j f))

theorem dbar_add_ballEq (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq (dbar (f + g)) (dbar f + dbar g)

theorem lieDz_add_ballEq (hf : BallSmooth f) (hg : BallSmooth g) (j : Fin n) :
    BallEq (lieDz j (f + g)) (lieDz j f + lieDz j g)

theorem dbar_smul (c : ℂ) (f : Form n) : dbar (c • f) = c • dbar f

theorem lieDz_smul (c : ℂ) (f : Form n) (j : Fin n) : lieDz j (c • f) = c • lieDz j f

theorem dbar_sub_ballEq (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq (dbar (f - g)) (dbar f - dbar g)

theorem lieDz_sub_ballEq (hf : BallSmooth f) (hg : BallSmooth g) (j : Fin n) :
    BallEq (lieDz j (f - g)) (lieDz j f - lieDz j g)

theorem sgn_mul_sgn_erase {j k : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) (hk : k ∈ J)
    (h : j ≠ k) : sgn j J * sgn k (J.erase j) = -(sgn k J * sgn j (J.erase k))

theorem dbar_dbar (h : BallSmooth f) : BallEq (dbar (dbar f)) 0
```

### `DDbar/Theorem61.lean`

```lean
def AEForm (ρ : (Fin n → ℂ) → ℝ) (f g : Form n) : Prop :=
  ∀ J, f J =ᵐ[volume.restrict (dom ρ)] g J

theorem AEForm.symm (h : AEForm ρ f g) : AEForm ρ g f

theorem AEForm.refl (f : Form n) : AEForm ρ f f

theorem AEForm.sub (h : AEForm ρ f g) (h' : AEForm ρ u v) : AEForm ρ (f - u) (g - v)

theorem AEForm.eventually (h : AEForm ρ f g) :
    ∀ᵐ z ∂volume.restrict (dom ρ), (f · z) = (g · z)

theorem BallEq.aeForm (h : BallEq f g) : AEForm (rhoBall n) f g

theorem BallEq.symm (h : BallEq f g) : BallEq g f

theorem BallEq.trans (h : BallEq f g) (h' : BallEq g u) : BallEq f u

theorem IsClosedL2.congr (h : IsClosedL2 ρ α f) (e : AEForm ρ f g) : IsClosedL2 ρ α g

theorem IsCoclosedL2.congr (h : IsCoclosedL2 ρ α f) (e : AEForm ρ f g) : IsCoclosedL2 ρ α g

theorem IsProj.congr (h : IsProj ρ α f p) (hf : AEForm ρ f g) (hp : AEForm ρ p u) :
    IsProj ρ α g u

theorem IsCanonical.congr (h : IsCanonical ρ α f u) (hf : AEForm ρ f g) (h0 : g ∅ = 0)
    (hu : AEForm ρ u v) : IsCanonical ρ α g v

theorem IsClosedL2.const_smul (c : ℂ) (h : IsClosedL2 ρ α f) : IsClosedL2 ρ α (c • f)

theorem IsClosedL2.add (hρ : IsDefining ρ) (hf : IsClosedL2 ρ α f) (hg : IsClosedL2 ρ α g) :
    IsClosedL2 ρ α (f + g)

theorem IsClosedL2.sub (hρ : IsDefining ρ) (hf : IsClosedL2 ρ α f) (hg : IsClosedL2 ρ α g) :
    IsClosedL2 ρ α (f - g)

theorem IsCoclosedL2.const_smul (c : ℂ) (h : IsCoclosedL2 ρ α f) : IsCoclosedL2 ρ α (c • f)

theorem IsCoclosedL2.add (hρ : IsDefining ρ) (hf : IsCoclosedL2 ρ α f)
    (hg : IsCoclosedL2 ρ α g) : IsCoclosedL2 ρ α (f + g)

theorem IsCoclosedL2.sub (hρ : IsDefining ρ) (hf : IsCoclosedL2 ρ α f)
    (hg : IsCoclosedL2 ρ α g) : IsCoclosedL2 ρ α (f - g)

theorem IsClosedL2.ae_zero (hρ : IsDefining ρ) (hα : 0 < α) (h : IsClosedL2 ρ α f)
    (h' : IsCoclosedL2 ρ α f) : AEForm ρ f 0

theorem IsProj.ae_unique (hρ : IsDefining ρ) (hα : 0 < α) (hu : IsProj ρ α f u)
    (hv : IsProj ρ α f v) : AEForm ρ u v

theorem IsProj.add (hρ : IsDefining ρ) (hf : IsProj ρ α f u) (hg : IsProj ρ α g v) :
    IsProj ρ α (f + g) (u + v)

theorem IsProj.const_smul (c : ℂ) (hf : IsProj ρ α f u) : IsProj ρ α (c • f) (c • u)

theorem IsCanonical.add (hρ : IsDefining ρ) (hf : IsCanonical ρ α f u)
    (hg : IsCanonical ρ α g v) : IsCanonical ρ α (f + g) (u + v)

theorem IsCanonical.const_smul (c : ℂ) (hf : IsCanonical ρ α f u) :
    IsCanonical ρ α (c • f) (c • u)

def twist (f : Form n) : Form n := fun J ↦ (-1 : ℂ) ^ #J • f J

theorem twist_twist (f : Form n) : twist (twist f) = f

theorem twist_sub (f g : Form n) : twist (f - g) = twist f - twist g

theorem twist_zero : twist (0 : Form n) = 0

theorem density_twist (f g : Form n) : density ρ α (twist f) (twist g) = density ρ α f g

theorem MemL2.twist (h : MemL2 ρ α f) : MemL2 ρ α (twist f)

theorem IsWeakDbar.twist {D : Set (Fin n → ℂ)} (h : IsWeakDbar D u f) :
    IsWeakDbar D (twist u) (-twist f)

theorem IsClosedL2.twist (h : IsClosedL2 ρ α f) : IsClosedL2 ρ α (twist f)

theorem IsCoclosedL2.twist (h : IsCoclosedL2 ρ α f) : IsCoclosedL2 ρ α (twist f)

theorem IsProj.twist (h : IsProj ρ α f p) : IsProj ρ α (twist f) (twist p)

theorem IsCanonical.twist (h : IsCanonical ρ α f u) : IsCanonical ρ α (twist f) (-twist u)

theorem BallSmooth.memL2 (hα : 0 < α) (h : BallSmooth f) : MemL2 (rhoBall n) α f

theorem BallSmooth.isWeakDbar (h : BallSmooth f) : IsWeakDbar (dom (rhoBall n)) f (CH.dbar f)

theorem BallSmooth.locallyIntegrableOn (h : BallSmooth f) (J : Finset (Fin n)) :
    LocallyIntegrableOn (f J) (dom (rhoBall n))

theorem AEForm.ballEq (h : AEForm (rhoBall n) f g) (hf : BallSmooth f) (hg : BallSmooth g) :
    BallEq f g

theorem BallEq.closure (h : BallEq f g) (hf : SmoothUpTo (rhoBall n) f)
    (hg : SmoothUpTo (rhoBall n) g) (J : Finset (Fin n)) :
    EqOn (f J) (g J) (closure (dom (rhoBall n)))

theorem IsWeakDbar.ballEq (h : IsWeakDbar (dom (rhoBall n)) u f) (hu : BallSmooth u)
    (hf : BallSmooth f) : BallEq f (dbar u)

theorem BallSmooth.isCoclosedL2_dbarStarBall (hα : 0 < α) (h : BallSmooth f) :
    IsCoclosedL2 (rhoBall n) α (CH.dbarStarBall α f)

theorem BallSmooth.isClosedL2_iff (hα : 0 < α) (h : BallSmooth f) :
    IsClosedL2 (rhoBall n) α f ↔ BallEq (CH.dbar f) 0

theorem IsCoclosedL2.exists_dbarStarBall (hα : 0 < α) (hw : SmoothUpTo (rhoBall n) w)
    (h : IsCoclosedL2 (rhoBall n) α w) : ∃ s, BallSmooth s ∧ BallEq w (dbarStarBall α s)

theorem IsCoclosedL2.lieDz (hα : 0 < α) (hw : BallSmooth w)
    (h : IsCoclosedL2 (rhoBall n) α w) (j : Fin n) :
    IsCoclosedL2 (rhoBall n) (α + 1) (CH.lieDz j w)

theorem IsProj.lieDz (hα : 0 < α) (j : Fin n) (hf : BallSmooth f) (hu : BallSmooth u)
    (h : IsProj (rhoBall n) α f u) : IsProj (rhoBall n) (α + 1) (CH.lieDz j f) (CH.lieDz j u)

theorem IsCanonical.lieDz (hα : 0 < α) (j : Fin n) (hf : BallSmooth f) (hu : BallSmooth u)
    (h : IsCanonical (rhoBall n) α f u) :
    IsCanonical (rhoBall n) (α + 1) (CH.lieDz j f) (CH.lieDz j u)
```

### `DDbar/Operators.lean`

```lean
def PQBall (f : PQForm n) : Prop := ∀ I, BallSmooth (f I)

theorem PQSmooth.pqBall (h : PQSmooth f) : PQBall f

theorem of_ballEq (h : ∀ I, BallEq (f I) (g I)) : EqBall f g

theorem ballEq (h : EqBall f g) (I : Finset (Fin n)) : BallEq (f I) (g I)

theorem refl (f : PQForm n) : EqBall f f

theorem symm (h : EqBall f g) : EqBall g f

theorem trans (h₁ : EqBall f g) (h₂ : EqBall g h) : EqBall f h

theorem add {f' g' : PQForm n} (h : EqBall f g) (h' : EqBall f' g') :
    EqBall (f + f') (g + g')

theorem sub {f' g' : PQForm n} (h : EqBall f g) (h' : EqBall f' g') :
    EqBall (f - f') (g - g')

theorem smul (c : ℂ) (h : EqBall f g) : EqBall (c • f) (c • g)

theorem neg (h : EqBall f g) : EqBall (-f) (-g)

theorem congr (h : PQBall f) (e : EqBall g f) : PQBall g

theorem add (hf : PQBall f) (hg : PQBall g) : PQBall (f + g)

theorem sub (hf : PQBall f) (hg : PQBall g) : PQBall (f - g)

theorem smul (c : ℂ) (hf : PQBall f) : PQBall (c • f)

theorem neg (hf : PQBall f) : PQBall (-f)

theorem dbar (hf : PQBall f) : PQBall (pqDbar f)

theorem d (hf : PQBall f) : PQBall (pqD f)

theorem conjugate (hf : PQBall f) : PQBall (pqConj f)

theorem PQSmooth.add (hf : PQSmooth f) (hg : PQSmooth g) : PQSmooth (f + g)

theorem PQSmooth.sub (hf : PQSmooth f) (hg : PQSmooth g) : PQSmooth (f - g)

theorem PQSmooth.smul (c : ℂ) (hf : PQSmooth f) : PQSmooth (c • f)

theorem PQSmooth.conjugate (hf : PQSmooth f) : PQSmooth (pqConj f)

theorem pqDbar_congr (h : EqBall f g) : EqBall (pqDbar f) (pqDbar g)

theorem pqDbar_smul (c : ℂ) (f : PQForm n) : pqDbar (c • f) = c • pqDbar f

theorem pqDbar_sub (hf : PQBall f) (hg : PQBall g) :
    EqBall (pqDbar (f - g)) (pqDbar f - pqDbar g)

theorem pqDbar_pqDbar (hf : PQBall f) : EqBall (pqDbar (pqDbar f)) 0

theorem pqConj_pqConj (f : PQForm n) : pqConj (pqConj f) = f

theorem pqConj_congr (h : EqBall f g) : EqBall (pqConj f) (pqConj g)

theorem pqConj_smul (c : ℂ) (f : PQForm n) : pqConj (c • f) = conj c • pqConj f

theorem pqConj_sub (f g : PQForm n) : pqConj (f - g) = pqConj f - pqConj g

theorem pqConj_add (f g : PQForm n) : pqConj (f + g) = pqConj f + pqConj g

theorem pqConj_neg (f : PQForm n) : pqConj (-f) = -pqConj f

theorem pqConj_zero : pqConj (0 : PQForm n) = 0

theorem pqD_pqConj (f : PQForm n) : pqD (pqConj f) = pqConj (pqDbar f)

theorem pqDbar_pqConj (f : PQForm n) : pqDbar (pqConj f) = pqConj (pqD f)

theorem pqD_congr (h : EqBall f g) : EqBall (pqD f) (pqD g)

theorem pqD_smul (c : ℂ) (f : PQForm n) : pqD (c • f) = c • pqD f

theorem pqD_sub (hf : PQBall f) (hg : PQBall g) : EqBall (pqD (f - g)) (pqD f - pqD g)

theorem pqD_pqDbar (hf : PQBall f) : EqBall (pqD (pqDbar f)) (-pqDbar (pqD f))

def mask (u : Form n) : Form n := fun J ↦ if J = ∅ then 0 else u J

theorem mask_empty (u : Form n) : mask u ∅ = 0

theorem mask_eq (h : u ∅ = 0) : mask u = u

theorem BallSmooth.mask (h : BallSmooth u) : BallSmooth (mask u)

theorem mask_congr (h : BallEq u v) : BallEq (mask u) (mask v)

theorem pqSmooth_opK (α : ℝ) (f : PQForm n) : PQSmooth (opK α f)

theorem pqSmooth_opQ (α : ℝ) (f : PQForm n) : PQSmooth (opQ α f)

theorem isCanonical_opK (hα : 0 < α) (hf : PQBall f) (I : Finset (Fin n)) :
    IsCanonical (rhoBall n) α (mask (f I)) (opK α f I)

theorem isProj_opQ (hα : 0 < α) (hf : PQBall f) (I : Finset (Fin n)) :
    IsProj (rhoBall n) α (f I) (opQ α f I)

theorem PQBall.opK (α : ℝ) (f : PQForm n) : PQBall (opK α f)

theorem PQBall.opQ (α : ℝ) (f : PQForm n) : PQBall (opQ α f)

theorem opK_unique (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)} (hu : BallSmooth u)
    (h : IsCanonical (rhoBall n) α (mask (f I)) u) : BallEq (opK α f I) u

theorem opQ_unique (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)} (hu : BallSmooth u)
    (h : IsProj (rhoBall n) α (f I) u) : BallEq (opQ α f I) u

theorem opK_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opK α f) (opK α g)

theorem opQ_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opQ α f) (opQ α g)

theorem opK_smul (hα : 0 < α) (c : ℂ) (hf : PQBall f) :
    EqBall (opK α (c • f)) (c • opK α f)

theorem opQ_sub (hα : 0 < α) (hf : PQBall f) (hg : PQBall g) :
    EqBall (opQ α (f - g)) (opQ α f - opQ α g)

theorem pqDbar_opQ (hα : 0 < α) (hf : PQBall f) : EqBall (pqDbar (opQ α f)) 0

theorem isCoclosedL2_zero : IsCoclosedL2 (rhoBall n) α (0 : Form n)

theorem opQ_eq_self (hα : 0 < α) (hf : PQBall f) (h : EqBall (pqDbar f) 0) :
    EqBall (opQ α f) f

theorem pqDbar_opK (hα : 0 < α) (hf : PQBall f) (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) :
    EqBall (pqDbar (opK α f)) (opQ α f)

theorem mask_lieDz (j : Fin n) (u : Form n) : mask (lieDz j u) = lieDz j (mask u)

theorem pqD_eq_sum (f : PQForm n) (I : Finset (Fin n)) :
    pqD f I = ∑ k ∈ I, sgn k I • twist (lieDz k (f (I.erase k)))

theorem IsProj.sum {ι : Type*} (s : Finset ι) {F G : ι → Form n}
    (h : ∀ i ∈ s, IsProj (rhoBall n) α (F i) (G i)) :
    IsProj (rhoBall n) α (∑ i ∈ s, F i) (∑ i ∈ s, G i)

theorem IsCanonical.sum {ι : Type*} (s : Finset ι) {F G : ι → Form n}
    (h : ∀ i ∈ s, IsCanonical (rhoBall n) α (F i) (G i)) :
    IsCanonical (rhoBall n) α (∑ i ∈ s, F i) (∑ i ∈ s, G i)

theorem pqD_opK (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqD (opK α f)) (-opK (α + 1) (pqD f))

theorem pqD_opQ (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqD (opQ α f)) (opQ (α + 1) (pqD f))
```

### `DDbar/Main.lean`

```lean
theorem pqSmooth_opKbar (α : ℝ) (f : PQForm n) : PQSmooth (opKbar α f)

theorem pqSmooth_opQbar (α : ℝ) (f : PQForm n) : PQSmooth (opQbar α f)

theorem opKbar_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opKbar α f) (opKbar α g)

theorem opQbar_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opQbar α f) (opQbar α g)

theorem opKbar_smul (hα : 0 < α) (c : ℂ) (hf : PQBall f) :
    EqBall (opKbar α (c • f)) (c • opKbar α f)

theorem opQbar_sub (hα : 0 < α) (hf : PQBall f) (hg : PQBall g) :
    EqBall (opQbar α (f - g)) (opQbar α f - opQbar α g)

theorem pqD_opQbar (hα : 0 < α) (hf : PQBall f) : EqBall (pqD (opQbar α f)) 0

theorem opQbar_eq_self (hα : 0 < α) (hf : PQBall f) (h : EqBall (pqD f) 0) :
    EqBall (opQbar α f) f

theorem opKbar_pqD (hα : 0 < α) (hf : PQBall f) :
    EqBall (opKbar α (pqD f)) (f - opQbar α f)

theorem pqD_opKbar (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ J, EqOn (f ∅ J) 0 (dom (rhoBall n))) :
    EqBall (pqD (opKbar α f)) (opQbar α f)

theorem pqDbar_opKbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqDbar (opKbar α f)) (-opKbar (α + 1) (pqDbar f))

theorem pqDbar_opQbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqDbar (opQbar α f)) (opQbar (α + 1) (pqDbar f))

theorem opQ_eq_zero (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)}
    (h : BallEq (f I) 0) : BallEq (opQ α f I) 0

theorem opQbar_eq_zero (hα : 0 < α) (hf : PQBall f) {J : Finset (Fin n)}
    (h : ∀ I, EqOn (f I J) 0 (dom (rhoBall n))) (I : Finset (Fin n)) :
    EqOn (opQbar α f I J) 0 (dom (rhoBall n))

theorem opKbar_opK_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opKbar α (opK (α + 1) (pqD (pqDbar f))))
      (-(f - opQ α f - opQbar α f + opQbar α (opQ α f)))

theorem opK_opKbar_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opK α (opKbar (α + 1) (pqD (pqDbar f))))
      (f - opQ α f - opQbar α f + opQ α (opQbar α f))

theorem ddbar_opKbar_opK (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) (h1 : BallEq (f ∅) 0) :
    EqBall (pqD (pqDbar (opKbar α (opK (α + 1) f)))) (-opQbar (α + 1) (opQ (α + 1) f))

theorem ddbar_opK_opKbar (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) (h1 : BallEq (f ∅) 0) :
    EqBall (pqD (pqDbar (opK α (opKbar (α + 1) f)))) (opQ (α + 1) (opQbar (α + 1) f))

theorem opMdd_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f)

theorem pqSmooth_opD (α : ℝ) (f : PQForm n) : PQSmooth (opD α f)

theorem pqD_add (hf : PQBall f) (hg : PQBall g) : EqBall (pqD (f + g)) (pqD f + pqD g)

theorem pqDbar_add (hf : PQBall f) (hg : PQBall g) :
    EqBall (pqDbar (f + g)) (pqDbar f + pqDbar g)

theorem pqD_opD (hα : 0 < α) (hf : PQBall f) : EqBall (pqD (opD α f)) 0

theorem pqDbar_opD (hα : 0 < α) (hf : PQBall f) : EqBall (pqDbar (opD α f)) 0

theorem theorem63_a_general (hα : 0 < α) (hf : PQBall f) :
    PQSmooth (opD α f) ∧ EqBall (pqD (opD α f)) 0 ∧ EqBall (pqDbar (opD α f)) 0 ∧
      (EqBall (pqD f) 0 → EqBall (pqDbar f) 0 → EqBall (opD α f) f)

theorem theorem63_b_general (hα : 0 < α) (hf : PQBall f) :
    PQSmooth (opPi α f) ∧ EqBall (pqD (pqDbar (opPi α f))) 0 ∧
      (EqBall (pqD (pqDbar f)) 0 → EqBall (opPi α f) f)

theorem opD_eq_sub_opRd (hα : 0 < α) (hf : PQBall f) : EqBall (opD α f) (f - opRd α f)
```
