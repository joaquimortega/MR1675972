# M10 DDbar: §6 of the paper, commutation with ∂/∂z_j and the ∂∂̄-equation in the ball

* Files: `CanonicalHomotopy/DDbar/Smooth.lean`, `DDbar/Theorem61.lean`, `DDbar/Operators.lean`, `DDbar/Main.lean`; `DDbar.lean` imports them.
* Provides (pinned): `theorem61_canonical`, `theorem61_proj`, `prop62_canonical`, `prop62_proj`, `homotopy_pq`, `theorem63_a`, `theorem63_b`,
  `theorem63_c1`, `theorem63_c2`. The statements were moved verbatim from `Statements.lean`.
* Depends on: M01, M02 (interface copied in `Stub/F.lean`), `prop32`, `prop36` (M02), `IsCanonical.ae_eq` (M03), `theorem52_canonical`,
  `theorem52_proj`, `theorem52_box` (Theorem 5.2, author D). Nothing else; no kernels, no boundary complex.
* **Status: every declaration of the four files is proved**, from the declarations listed above, which are `sorry`ed in `Statements.lean` and
  `Stub/F.lean` on this branch. Built against
  the modules of author A (commit 37030af), only `theorem52_canonical`, `theorem52_proj`, `theorem52_box`, `IsCanonical.ae_eq` remain `sorry`ed. This document records the proofs.

Notation: 𝔹 = `dom (rhoBall n)`, r = 1-|z|² = `-rhoBall n z`, K = `opK`, Q = `opQ`, K̄ = `opKbar`, Q̄ = `opQbar`, c = `pqConj`.

## Overview; differences from the paper
1. The paper proves Theorem 6.1 by testing against closed forms. In degree 0 this breaks down: the solution u = K_αf of a (0,1)-form is a function,
   "∂̄*u = 0" is empty, and u ⊥ A²_α must be used in another way (N-86). We use one device for all degrees: **a smooth form of 𝒦_α^⊥ is ∂̄*_α of a smooth
   form** (`IsCoclosedL2.exists_dbarStarBall`), from the smooth solution of □_α of Theorem 5.2. Then Prop. 3.2, ∂_j∂̄*_α = ∂̄*_{α+1}∂_j, and
   Prop. 3.6 at α+1 give at once that ∂_j maps the smooth part of 𝒦_α^⊥ into 𝒦_{α+1}^⊥. No density of polynomials, no formula (∂_jf,h) = (n+α)(f,z_jh).
2. Q_α is the projection in **all** degrees, so it is P_α on (p,0)-forms. With it the homotopy formula has the single form K∂̄f = f - Qf in every degree,
   and (a), (b), (6.4) of Theorem 6.3 hold for forms of every bidegree, functions included, with one proof. The paper treats q = 1 and q ≥ 2 apart.
3. Theorem 6.3 (a): (6.5) gives it only for the index α+1 > 1 and q ≥ 1 (N-107). We derive it from Prop. 6.2 for all α > 0.
4. The two displays of the proof on p. 269 carry interchanged labels and wrong signs (N-104, N-105); the correct identities are in section 4 below.

All pinned statements were checked in exact rational arithmetic on polynomial forms, for n = 1 (α = 1/2, 7/3), n = 2 (α = 1/2, 1, 7/3),
n = 3 (α = 1/2, 5/3) and all bidegrees; the first equality of (6.5) is false for q = 0, as expected (`hq` is needed).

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

`theorem61_canonical`, `theorem61_proj` are the special cases for `SmoothUpTo`.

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
* **`opK_pqDbar`**: K∂̄f = f - Qf in all degrees. *Proof.* u = f_I - Qf_I is smooth, orthogonal to 𝒦_α, ∂̄u = ∂̄f_I, which is its own projection, and (∂̄f_I)_∅ = 0.
* **`pqDbar_opK`**: ∂̄Kf = Qf if f_{I∅} = 0 on 𝔹 for all I: then mask f_I = f_I, and ∂̄u is the projection by the definition of `IsCanonical`.
* `homotopy_pq`: the sum of the last two, for bidegree (p,q), q ≥ 1.

**Proposition 6.2.** `pqD_eq_sum`: (∂f)_I = Σ_{k∈I} sgn(k,I) τ(∂_kf_{I∖k}).
`pqD_opQ`: ∂Q_α = Q_{α+1}∂. *Proof.* For each k, Theorem 6.1 for f_{I∖k}, then τ, then the scalar sgn(k,I), then the sum over k (`IsProj.sum`): Σ_k sgn(k,I)τ∂_k(Q_αf)_{I∖k} is the
projection in 𝒦_{α+1} of (∂f)_I; use `opQ_unique` at α+1.
`pqD_opK`: ∂K_α = -K_{α+1}∂. The same, with the additional sign of `IsCanonical.twist`; `mask` commutes with ∂_k and τ.
`prop62_canonical`, `prop62_proj` are these for `PQSmooth`.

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

**(6.4)** `opMdd_ddbar`, for every f in `PQBall`: M_α = (i/2)(K̄_αK_{α+1} - K_αK̄_{α+1}). By (i), (ii) and linearity,
M_α(i∂∂̄f) = (i/2)·i·[-(f-Qf-Q̄f+Q̄Qf) - (f-Qf-Q̄f+QQ̄f)] = f - Qf - Q̄f + (Q̄Q+QQ̄)f/2 = f - Π_αf.

**(a)** `theorem63_a_general`, every bidegree, α > 0. D = (Q̄Q+QQ̄)/2 is smooth. ∂D = 0 (`pqD_opD`): ∂Q̄ = 0; ∂Q_αQ̄_αf = Q_{α+1}∂Q̄_αf = Q_{α+1}0 = 0. ∂̄D = 0 by conjugation, since
cDc = D. If ∂f = ∂̄f = 0 then Qf = f = Q̄f, so Df = f.

**(b)** `theorem63_b_general`. Π = Q + Q̄ - D is smooth. ∂̄Πf = ∂̄Q̄f, and ∂∂̄Q̄f = -∂̄∂Q̄f = 0. If ∂∂̄f = 0, then M_α(i∂∂̄f) = 0 (K, K̄ of the form 0 are 0) and (6.4) gives f = Πf.

**(6.5)** `theorem63_c2`, θ of bidegree (q,q), q ≥ 1, so that θ_{I∅} = 0 and θ_{∅J} = 0. By (iii), (iv): i∂∂̄M_αθ = i(i/2)(-Q̄Q - QQ̄)θ = D_{α+1}θ, with Q at α+1.
Second equality, `opD_eq_sub_opRd`, every bidegree and every α > 0: Rdf = K̄∂f + K∂̄f - ½(K̄∂K∂̄f + K∂̄K̄∂f). Here K̄∂f = f-Q̄f, K∂̄f = f-Qf, K̄∂(f-Qf) = f-Qf-Q̄f+Q̄Qf,
K∂̄(f-Q̄f) = f-Q̄f-Qf+QQ̄f. The sum is f - ½(Q̄Q+QQ̄)f.

## Lean statements
As in `Statements.lean`; not changed. Generalizations worth quoting:
```lean
theorem opK_pqDbar (hα : 0 < α) (hf : PQBall f) : EqBall (opK α (pqDbar f)) (f - opQ α f)
theorem opMdd_ddbar (hα : 0 < α) (hf : PQBall f) : EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f)
theorem opD_eq_sub_opRd (hα : 0 < α) (hf : PQBall f) : EqBall (opD α f) (f - opRd α f)
```

## NOTEBOOK candidates
* p. 266, N-86: the gap in degree 0 is closed by `IsCoclosedL2.exists_dbarStarBall`. Simplification: one proof for all degrees.
* p. 268: Theorem 6.3 (a), (b) and (6.4) hold for smooth forms of every bidegree (p,q), with the same formulas, if ∂̄K_α, ∂K̄_α are read as the projections Q_α, Q̄_α.
* p. 268–269: N-101 (q ≥ 1 in (6.5)), N-104, N-105, N-107 confirmed, by exact computation and by the Lean proof.

## Requests
* Coordinator: `hd : IsBidegree q q f` is not used in `theorem63_a`, `theorem63_b`, `theorem63_c1` (the linter warns). I kept the pinned statements; I recommend dropping `hd` there.
* Coordinator: at integration delete `Stub/F.lean`, replace its import in `DDbar/Smooth.lean` and `Remarks/TopDegree.lean` by `public import CanonicalHomotopy.Adjoint` (and, while they are
  there, `CanonicalHomotopy.Statements`), and add `CanonicalHomotopy.DDbar` to the root.
* A, B, D: the names and forms listed in "Depends on".
