# Referee 2: Sections 5 and 6, Remarks 2 and 4 (statements only)

Repository at 8674faa, file `CHChallenge.lean`. The scan was read as page images (journal pp. 254–270). H = checked by hand.
Scripts: `scratch/rv2/kern.py`, `scratch/rv2/more.py`, `scratch/rv2/props.lean`.

**Result: no blocker, no major, 11 minor findings.** Sections 1–4 are about 8674faa; the working tree changed during the review, see Section 5.

## 1. Table of statements

| Paper | Lean | Differences | Verdict |
|---|---|---|---|
| (5.1) p. 259, P_α on functions | `opP`, `bergman_ball` | f ∈ L²_α, α > 0; equality of L² classes, not at every z | faithful |
| Thm 5.1 (5.2) p. 259, α ≥ 0 | `kernelBdry`, `opKBdry`, `theorem51_boundary` | α > 0 (N-54); f, u smooth on the closed ball; every point of the sphere; tangential = after ∂̄ρ∧ | faithful |
| Thm 5.1 (5.3) p. 259–260 | `kernelInt`, `opKInt`, `theorem51_interior` | α > 0; f smooth; a.e. in z (F1) | faithful, slightly weak |
| Jacobi display p. 260 | `jacobiAt` | explicit sum in t = \|a\|² instead of Rodrigues' formula; equal | faithful |
| Remark 3 p. 259 | `pairing` | the relation T_αf(z) = (f, conj t_α)_α; ∫ f∧T not stated (print is wrong there, N-53) | faithful |
| Thm 5.2 p. 260, α ≥ 0 | `theorem52_canonical`, `_proj`, `_adjoint`, `_box` | α > 0 (N-62); `_box`: some smooth v, not identified with E_αf (F2) | faithful, box weak |
| Remark 4 p. 260–261 | `remark4_boundary`, `_singularity`, `_disc`, `_disc_operator` | n = 1 formula corrected (N-66); values P(1), P(-1) not stated | faithful to the corrected text |
| Lemma 5.3 p. 262 | none | not listed as missing (F6) | missing |
| Prop. 5.4 p. 263 | `opM`, `prop54` | α > 1 as in the print | faithful |
| Remarks 5, 6; (5.5)–(5.7), (5.9) | none; (5.8) is `homotopy` | (5.5): README says not used; (5.9): content of M01 there; the others not listed (F6) | missing |
| Thm 6.1 (6.1), (6.2) p. 266 | `theorem61_proj`, `theorem61_canonical` | (6.1) in all degrees; smooth representative given as hypothesis (harmless, §2.3) | faithful, stronger |
| ∂̄K+K∂̄ = I−P on (p,q), p. 267 | `homotopy_pq` | q ≥ 1 only (F3) | partial |
| Prop. 6.2 p. 267 | `prop62_canonical`, `prop62_proj` | on the open ball; second for the projections in all degrees | faithful, stronger |
| (6.3) p. 266 | `opPi` for q = 0 with `theorem63_b` | explicit form and orthogonality of Π_α not stated | not separate (F6) |
| Thm 6.3 (a), (b), (6.4) p. 268 | `theorem63_a`, `_b`, `_c1` | all forms, not only (q,q); D, Π by projections (F4, F5) | faithful, stronger; docstrings F5 |
| Thm 6.3 (6.5), R_{α+1}d | `theorem63_c2`, `opRd` | hypothesis q ≥ 1 added; necessary (N-101) | faithful to the corrected text |
| (6.6), (6.7), Prop. 6.4 pp. 269–270 | none | listed as second wave (M13) in README §1 | missing, listed |
| Remark 2 p. 254: Prop. 3.4 fails for 0<α<1 | `remark2_sharp` | all n, 1 ≤ q ≤ n, not only (0,n)-forms: also refutes (3.7) | stronger, right |
| Remark 2: kernel of ∂̄*_α in the disc | `remark2_kernel_disc` | every α > 0; a.e.; for α ≥ 1 it forces h = 0 | faithful |
| Remark 2: ∂̄ not surjective, 0<α≤1 | `remark2_not_surjective` | ∃ f, the example f = ∂̄h̄ is not named; n ≥ 1 needed | faithful |

## 2. The points to settle

**2.1 Kernels.** Write (dz̄·dζ)^q = q! Σ_J dz̄_J ⊗ dζ_J (dz̄ commuting with dζ).
* First two terms: coefficient of dz̄_J equal to q!·z̄·dζ∧dζ_J and q!·ζ̄·dζ∧dζ_J, factors (1−ζ̄·z)P^{α−1,−n} and −(1−|z|²)P^{α,−n} = `rhoBall z`·P₂. Same as Lean.
* Third term: (dz̄·dζ)^{q−1}∧∂̄|z|²∧ζ̄·dζ. Moving dz̄_j to the front of dz̄_{J∖j} and ζ̄·dζ to the front of dζ_{J∖j} gives (−1)^{q−1} twice. What is left is
  + q!·z̄·dζ∧ζ̄·dζ∧(z⌟dζ_J), which is `wedge zb (wedge ζb (contract z (basisForm J)))` with the sign +.
* c_{n,α,q} = Γ(α)Γ(n−q)/Γ(n+α) after cancellation; exponents n+α−q, q+1, n and α+n−q−1, q+1: same as Lean.
* The parameters (α−1,−n) and (α,−n) were also derived from the hypergeometric forms of pp. 263–264 (relative error 2e−15, n ≤ 4, all q). `jacobiAt` = scipy's Jacobi polynomial, 4e−15.

Numerics for (5.3), own code and quadrature centred at z, a generic z. The targets come from the hand formula ∂̄*_α = −Σ∂_jι_j+(E+α+n−q)ι
(ι = contraction with z̄):

| f | K_αf by hand | cases |
|---|---|---|
| ∂̄(z̄₁z₂) = z₂dz̄₁ | z̄₁z₂ | n = 2, 3 |
| z₁dz̄_J, 1 ∈ J, #J = q+1 | Σ_j ±(z₁z̄_j − δ_{1j}/(α+n−q))/(q+1) dz̄_{J∖j}, q = degree of the solution | n = 1, 2, 3, all q |
| z̄₂dz̄₁, **not closed** | ½ z̄₁z̄₂ | n = 2, 3 |
| z̄₃dz̄₁∧dz̄₂, **not closed** | (z̄₁z̄₃dz̄₂ − z̄₂z̄₃dz̄₁)/3 | n = 3 |

For α = 0.5, 1, 1.7 all errors are ≤ 4e−14. For (5.2), n = 2, |z| = 1, q = 0, 1, α = 1, 1.7, 2.5: the tangential parts agree to 1e−14, the full values
differ for q = 1 (by about 0.1), so the ∂̄ρ∧ in the statement is necessary and right. `remark4_boundary` holds pointwise for n = 1, 2, 3 (5e−15).

**2.2 `pairing`.** (f, conj k)_α = C∫(−ρ)^α Σ_{I,I'} det(Ω^{−1})_{II'} f_I k_{I'} dV: linear in f and in k. This is T_αf = (f, conj t_α)_α of Remark 3,
taken separately for each coefficient dz̄_J. The only choice is that dz̄_J is taken out without a sign. If all 1-forms anticommute, taking it out gives (−1)^{q(q+1)/2},
and the operator would have the wrong sign for q ≡ 1, 2 mod 4; the test with q = 1 (dz̄₁∧dz̄₂ type) decides for the commuting convention. The paper
does not say which one it uses. N-55 records this correctly. The Lean docstrings do not mention it (F7).

**2.3 Hypotheses hu, h of Theorem 5.1 (5.2) and Theorem 6.1.** Harmless. Let f be smooth with f_∅ = 0 (contained in `IsCanonical`). `theorem52_canonical` gives a smooth u,
`IsCanonical.ae_eq` shows that two of them are equal a.e. in the ball, hence on the closed ball by continuity (it is the closure of its interior). So the
hypotheses only name the smooth representative of K_αf. The same for `theorem61_proj` with `theorem52_proj` and `IsProj.ae_eq`.

**2.4 `opK`, `opQ`.** Well defined for smooth f by the same argument; the value 0 outside the closed ball is not used. They are applied also to forms such
as `pqDbar f`, whose values on the sphere are junk (`fderiv` at the boundary); this has no effect, since `IsCanonical` and `IsProj` only see the open ball up to null sets.
The spaces, `ip` and `IsWeakDbar` are graded, so `opQ` is P_α on the component of degree (p,0) and the projection on Ker ∂̄, that is ∂̄K_α, on (p,q), q ≥ 1 (definition of K_α).
* q ≥ 1: `opD` = ½(∂K̄_α∂̄K_α+∂̄K_α∂K̄_α) on (q,q)-forms, as printed.
* q = 0: `opD` = ½(P̄_αP_α+P_αP̄_α). For smooth f both products are the constant (f,1)_α, so this is P_αP̄_α, as printed, and `opPi` = P_α+P̄_α−P_αP̄_α = (6.3).
  The printed Π_α = ∂̄K_α+∂K̄_α−D_α taken literally is wrong for q = 0 (N-100, right).
* "In every bidegree" is mathematically correct, but the docstring must say how to read it: F5.

**2.5 Signs of (p,q)-forms.** conj(a dz̄_I∧dz_J) = ā dz_I∧dz̄_J = (−1)^{#I#J} ā dz̄_J∧dz_I; ∂(a dz̄_J∧dz_I) = (−1)^{#J}Σ_k ∂_ka dz̄_J∧dz_k∧dz_I.
Both are the Lean formulas. Example n = 1: f = z̄ dz, `f {0} ∅ = z̄`: ∂̄f = dz̄∧dz (coefficient 1); f̄ = z dz̄, ∂f̄ = dz∧dz̄ = −dz̄∧dz, and conj(dz̄∧dz) = dz∧dz̄. Example u = |z|²: ∂u = z̄dz, ∂̄∂u = dz̄∧dz;
∂̄u = z dz̄, ∂∂̄u = dz∧dz̄ = −∂̄∂u. For n = 2 the three definitions, conj ∂̄ = ∂ conj and ∂∂̄ = −∂̄∂ were compared with an independent exterior algebra on random polynomial forms in all bidegrees: equal.

**2.6 Algebra of Theorem 6.3.** With Q = I−K∂̄, Q̄ = I−K̄∂: M_α(i∂∂̄u) = ½[(I−Q̄)(I−Q)+(I−Q)(I−Q̄)]u = (I−Q−Q̄+D)u, which is (6.4) in all bidegrees. i∂∂̄M_αθ = ½(Q̄Q+QQ̄)θ at α+1, for q ≥ 1. The constant ½i, the sign of
the commutator and `opRd` are right. For q = 0, M_αθ = 0 and D_{α+1}θ = the mean value, so `hq` is needed. The labels of the two displays on p. 269 are interchanged, as N-104 says.

**2.7 Remark 2.** H: put u = F(|z|²) z̄⌟dz̄_J, #J = q. Then ∂̄*_α∂̄u = 0 is t(1−t)F''+(n+1−(1+α+n)t)F'−q(α+n−q)F = 0, so F = ₂F₁(q, α+n−q; n+1; t), c−a−b = 1−α, F' ~ C(1−t)^{−α}, C ≠ 0. The normal part of f = ∂̄u has
|f|²-weight (1−t)^{α−2α}, integrable for α < 1. So f is closed, in L²_α, formally coclosed and ≠ 0: the guess (3.7) is false for **all** 1 ≤ q ≤ n−1, and N-37 is right. Disc: ∫∂̄φ·f̄(1−|z|²)^α = 0 gives f = (1−|z|²)^{−α}h̄. Third claim: for
functions `MemL2 (α−1)` is ∫(1−|z|²)^{α−2}|u|² < ∞ (the factor det Ω = 1/(1−|z|²)), the space of the paper; the Γ-factor of `ip` at α−1 ≤ 0 is not in `MemL2`, so no junk.

**2.8 Remark 4, n = 1.** H: (1−ζ̄z)z̄−(1−|z|²)ζ̄ = z̄−ζ̄ and 1−|a|² = |ζ−z|²/|1−ζ̄z|², hence k = dζ/(α(1−ζ̄z)^α(z−ζ)). The printed z̄dζ/(α(1−ζ̄z)^α(ζ−z)) is false (value at one point: 0.814+0.923i, corrected the same, printed −0.049−0.613i). N-66 is right.
`remark4_disc_operator`: Γ(1+α)/(πΓ(α))·1/α = 1/π. Right. `remark4_singularity`: at ζ = z the Lean kernel is 0 (division by 0), so the bound 0 ≤ C/0 = 0 is harmless; n ≥ 1 follows from J ≠ univ; sup norm.

**2.9 Junk values and degenerate cases.** Re(1−ζ̄·z) > 0 when one of the points is in the open ball: principal branch, no ambiguity. All Γ arguments that matter are > 0 for α > 0, q ≤ n−1; for q = n the kernels are 0 in Lean (Γ(0) = 0, resp. z̄·dζ∧dζ_{univ} = 0), and the
operators are defined as 0 there. The kernel integrals converge (N-119 at |z| = 1; |ζ−z|^{1−2n} inside), otherwise the values above would not come out. n = 0: the ball is a point, forms are numbers, all statements are trivially true. Mixed degrees: everything is graded, except the meaning of "d-closed" (F5).
No statement is vacuous.

## 3. Findings

**F1 (minor).** `theorem51_interior` gives (5.3) for a.e. z. The paper gives the value at every interior point. The pointwise version is inside the proof (`Kernel.affine_eq_opKInt`), so it costs nothing to state. I did not compile the additions proposed in F1, F3, F4 (another build was replacing the oleans); their ingredients `affine_eq_opKInt`, `opK_pqDbar`, `pqDbar_opK` were read in the source.
```lean
/-- **Theorem 5.1 (5.3)**, at every point of the ball. -/
theorem theorem51_interior_pointwise (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (h : IsCanonical (rhoBall n) α f u) (J : Finset (Fin n)) :
    EqOn (u J) (opKInt α f J) (dom (rhoBall n))
```
Not recorded in NOTEBOOK or README.

**F2 (minor).** `theorem52_box`: the paper says that E_α = K_αK*_α+K*_αK_α preserves regularity; Lean gives some smooth v with □_αv = f−P_αf. The paper's claim follows (E_αf = v−P_αv, with `theorem52_proj`), but the docstring should say it:
"for smooth `f` the equation `□_α v = f - P_α f` has a solution smooth up to the boundary; `E_α f` is `v - P_α v`".

**F3 (minor).** `homotopy_pq` omits (p,0)-forms, where the paper's formula reads K_α∂̄f = f−P_αf. Add (it is `opK_pqDbar`, valid in all bidegrees):
```lean
theorem homotopy_pq_proj (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (opK α (pqDbar f)) (f - opQ α f)
```

**F4 (minor, but the most useful addition).** That `opD`, `opPi`, `opQbar` are the paper's operators rests on the sentence "it is ∂̄K_α on (p,q)-forms with q ≥ 1" in the docstring of `opQ`. The sentence is true and proved (`pqDbar_opK`), but it is not among the 50 statements. Add:
```lean
/-- `opQ` is `∂̄K_α` on `(p,q)`-forms with `q ≥ 1`. -/
theorem opQ_eq_dbar_opK {p q : ℕ} (hα : 0 < α) (hf : PQSmooth f) (hq : 1 ≤ q)
    (hd : IsBidegree p q f) : EqBall (opQ α f) (pqDbar (opK α f))
```

**F5 (minor, wording).** Docstrings of `theorem63_a`, `theorem63_b`, `theorem63_c1`: "in every bidegree" is correct only with the projections in place of ∂̄K_α, ∂K̄_α: with the literal ∂̄K_α = 0 on (p,0)-forms the claims fail. Also, (a) has no bidegree hypothesis, and for sums of forms of different
bidegrees "∂f = 0 and ∂̄f = 0" is stronger than df = 0: for n = 1 and f = z̄dz+zdz̄ = d|z|², df = 0 but ∂̄(z̄dz) ≠ 0 and D_αf ≠ f. Proposed:
* `opD`: "`D_α = (Q̄_α Q_α + Q_α Q̄_α)/2`, where `Q_α = opQ α` is `∂̄K_α` on `(p,q)`-forms with `q ≥ 1` and `P_α` on `(p,0)`-forms, and `Q̄_α` is its conjugate. On `(q,q)`-forms with `q ≥ 1` this is the operator of the paper; on functions both products are the projection on the constants, so it is `P_α P̄_α`."
* `opPi`: "`Π_α = Q_α + Q̄_α - D_α`: the paper's `∂̄K_α + ∂K̄_α - D_α` for `q ≥ 1`, and `P_α + P̄_α - P_α P̄_α` (6.3) on functions."
* `theorem63_a`: "**Theorem 6.3 (a)**: `D_α` is a projection onto the forms with `∂f = 0` and `∂̄f = 0`; for a form of pure bidegree this means `df = 0`. The paper states it for `(q,q)`-forms. It holds in every bidegree `(p,q)` if `∂̄K_α` is read as `P_α` on `(p,0)`-forms and `∂K̄_α` as `P̄_α` on `(0,q)`-forms, as in `opQ`, `opQbar`."
* `theorem63_b`, `theorem63_c1`: "… The paper states it for `(q,q)`-forms; it holds in every bidegree, with `∂̄K_α` and `∂K̄_α` read as in `opQ`, `opQbar`."

N-125 has the reading of the projections; add the remark on sums of different bidegrees there.

**F6 (minor, coverage).** Not in Lean and not listed in blueprint/README.md §1: **Lemma 5.3** (numbered; NOTEBOOK N-91 says that it is not needed), (5.6), (5.7), Remark 5, Remark 6, the kernels p_b, s_b (p. 259), (6.3) as a separate statement with orthogonality (hence that M_α gives the *minimal* solution for q = 1, p. 267),
"M_α, D_α, Π_α map real forms to real forms" (p. 268), and "any K̄_αK_β solves the ∂∂̄-equation" (p. 268, sign wrong in print, N-102). Proposed row of the table: "Lemma 5.3, (5.6), (5.7), Remarks 5, 6, (6.3) and the unnumbered remarks on pp. 267–268 | not stated: not needed for the proofs here (N-91), and Remark 5 is only quoted from [6]".

**F7 (minor, docstring).** `kernelBdry`, `kernelInt`: add "`(dz̄·dζ)^q` is read as `q! ∑ dz̄_J ⊗ dζ_J`, the `dz̄_j` commuting with the `dζ_k`; if all 1-forms anticommute, the coefficient has the additional sign `(-1)^(q(q+1)/2)` (NOTEBOOK N-55)."

**F8 (minor, docstring).** `theorem51_boundary`: say that `u` is the smooth representative of K_αf, which exists by `theorem52_canonical` and is unique; the same for the two parts of Theorem 6.1.

**F9 (minor, docstring).** `remark2_sharp` should say that it is stronger than the print: "also for `1 ≤ q ≤ n-1`, so that the guess (3.7) of the paper is false (NOTEBOOK N-37)".

**F10 (minor, docstring).** `theorem63_c2` should say that `1 ≤ q` is needed and not in the print (N-101). `opRd` depends on θ only through ∂θ and ∂̄θ; the docstring could say this, since the paper writes R_αdθ.

**F11 (minor, docstring).** `theorem51_boundary`, `theorem51_interior`, `theorem52_*`: say that the print has α ≥ 0 and that α > 0 is necessary (N-54, N-62).

## 4. Check of the NOTEBOOK entries

Short derivations not given above. N-53: dz̄_J∧dz_J = (−1)^{q(q+1)/2}Π(dz_j∧dz̄_j) and dz_j∧dz̄_j = −i·(i dz_j∧dz̄_j), so c_q = (−1)^{q(q+1)/2}i^q = 1, −i, 1, −i for q = 0,…,3; the degree of T forces Ω_{n−q−1}.
N-57: the leading coefficient contains (α+β+m+1)_m with m = n−q−1, β = −n: (α−q−1)_m, resp. (α−q)_m; for α = 1, q = 0, n = 2 it is 0.
N-65: |ζ|²|z|²−|ζ̄·z|² is |z|² times the squared distance of ζ to ℂz, hence ≤ |z|²|ζ−z|². N-107: ∂̄∂K̄_α = −∂∂̄K̄_α = ∂K̄_{α+1}∂̄, and ∂̄ of ∂̄K_αf is 0.
N-102: ∂̄f = θ and ∂u = f give ∂̄∂u = θ, so ∂∂̄u = −θ.

After forming the list above I compared it with NOTEBOOK.md. Recorded, and correct by my own check: N-37, N-38, N-39, N-53 (degree of Ω, c_q), N-54, N-55, N-56, N-57, N-62, N-65, N-66, N-100, N-101, N-102, N-104, N-105, N-107, N-125. The other entries on pp. 258–270 (typos, steps of proofs, statements
that are not formalized: N-51, N-52, N-58 to N-61, N-63, N-64, N-67 to N-88, N-103, N-106, N-108 to N-113, N-115 to N-124) were read, not recomputed. Not recorded: F1, F2, the second half of F5, and that the items of F6 are not formalized (some of the items themselves are discussed, e.g. N-70, N-72, N-81, R-14, R-15). Among the entries I checked none is false.


## 5. Addendum: working tree after 8674faa (uncommitted, read 2026-12-22)

The draft of this report was already used: the working tree contains the statements `theorem51_interior_eqOn` (F1), `homotopy_pq_proj` (F3), `opQ_eq_pqDbar_opK` (F4), and docstrings, README rows and a NOTEBOOK line for F2 and F5–F11.
I read the diff of `CHChallenge.lean`, `NOTEBOOK.md` and `blueprint/README.md` for Sections 5, 6 and Remarks 2, 4. The definitions of kernels, operators and (p,q)-forms have changed only in their docstrings, no old statement in my part has changed, and the three new statements
say what F1, F3, F4 ask for. The library was being rebuilt, so I have **not** seen the new proofs compile. The new `IsGreen`, `IsCanonicalAdj` and the statements about (3.6) belong to the other referee.

**F12 (minor, new).** Docstring of `theorem61_proj`: "Here `p` is the smooth representative of the projection": the variable is called `u`. Replace `p` by `u`.
