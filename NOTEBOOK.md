# NOTEBOOK — errata, gaps and remarks on MR1675972

M. Andersson, J. Boo, J. Ortega-Cerdà, *Canonical homotopy operators for the ∂̄ complex in strictly pseudoconvex domains*,
Bull. Soc. Math. France 126 (1998), 245–271. Pages are journal pages (PDF page = journal page − 243). The text audited is the print.

**Types**: *erratum* (false or wrong as printed), *gap* (missing or insufficient argument, or a claim without proof), *typo*, *clarification*,
*simplification*. **[S]**: affects a numbered statement, a definition or an explicit formula that one may want to state.
**Checked**: H = by hand; C(name) = by computer, script `scratch/num/name.py` of the auditor (local) or the coordinator's `scratch/numerics`.
Notation: t = −ρ, on the ball r = 1−|z|²; dm = Lebesgue measure; dz̄_J in increasing order.

## 1. Introduction (pp. 245–249)

**N-01** p. 246, clarification. "Ω is just distance to the boundary times the Bergman metric" (ball). With ρ = |z|²−1 it is (1−|z|²)/(n+1) times
the Bergman metric i∂∂̄ log K(z,z), and 1−|z|² = (1−|z|)(1+|z|) is only comparable to the distance. Checked: H.

**N-02** p. 246, clarification. "The Henkin–Skoda formula provides the L²-minimal solution for ∂̄ in the ball" (Euclidean L², that is α = 1). True for
(0,1)-forms, because the norm of *functions* in L²_1 is the Euclidean one; false for (0,q+1)-forms with q ≥ 1: for n = 2,
f = z₁dz̄₁∧dz̄₂, u = K_1f = (½|z₁|²−¼)dz̄₂ − ½z₁z̄₂dz̄₁ has Euclidean product with ∂̄z̄₂ equal to a multiple of ½·⅓−¼ ≠ 0. Checked: H, C(e_ddbar).

**N-03** p. 246, clarification. ρ must satisfy dρ ≠ 0 on ∂D and be strictly plurisubharmonic on all of D̄ ("defining function"); ∂ρ has zeros inside D.
Cf. N-12. Checked: H.

**N-04** p. 247, clarification [S]. Conventions used silently: K_αf = 0 for functions f, and P_αf = 0 for (0,q)-forms with q ≥ 1. Without them (1.3) and (3.5) do
not make sense in all degrees. Also K_α is bounded on L²_α (needed for K*_α, p. 253): by Theorem 2.2, or by the closed graph theorem. Checked: H.

**N-05** p. 248, typo. "identified with the subspace L²(∂D̃) consisting of functions" → "with the subspace *of* L²(∂D̃) consisting of the functions".

**N-06** p. 248, typo. "This is the done in Section 5" → "This is done in Section 5".

**N-07** p. 248, typo. "It is well-known and used by many authors the fact that if" → "It is well known, and used by many authors, that if".

**N-08** pp. 247–248, clarification [S]. (1.5) and (5.2) describe k_α for z ∈ ∂𝔹 only as *complex tangential* forms in z, i.e. modulo ∂̄|z|². At |z| = 1 the last term of (5.3),
q P(1) z̄·dζ∧(dz̄·dζ)^{q−1}∧∂̄|z|²∧ζ̄·dζ, is not zero, it only vanishes tangentially. Checked: H.

**N-09** p. 247, clarification. (1.4) names no measures: surface measure on ∂D and Lebesgue measure on D (not dV). Checked: H, scaling as in N-108.

## 2. Boundary behaviour of the metric (pp. 249–251)

**N-10** p. 250, erratum [S]. *Definition of (f,g)_b.* Printed: (f,g)_b = (n−1)!/(2ⁿπⁿ) ∫⟨f,g⟩dσ = (n−1)!/(2ⁿπⁿ) ∫⟨∂̄ρ∧f,∂̄ρ∧g⟩_β dσ/B, "when α tends to 0".
Correct limit: (n−1)!/(2ⁿπⁿ) ∫_{∂D}⟨f,g⟩ **B** dσ = (n−1)!/(2ⁿπⁿ) ∫_{∂D}⟨∂̄ρ∧f,∂̄ρ∧g⟩_β dσ. Reason: t^α⟨f,g⟩dV = t^{α−1}⟨f,g⟩Bβⁿ/n! by (2.1), βⁿ/n! = dt dσ at ∂D
(coarea formula, dσ = dS/|dρ|_β), and Γ(n+α)/Γ(α)·∫₀ t^{α−1}dt → (n−1)!. Test: n = 1, ρ = c(|z|²−1), f = g = 1: ‖1‖²_α = c^{α+1} → c, here B = c and
∫dσ = 2π, so both printed expressions give 1. No effect in the ball (B = 1). If B is not 1 on ∂D (even constant) the printed definition makes Prop. 4.1 (i), and for non-constant B also (iii), (iv), (v) and Thm 4.3 fail or lose their
meaning at α = 1, and the statement "Letting α = 0 the proposition gives ∂̄*_b" (p. 251) wrong. Checked: H.

**N-11** p. 249, clarification. The first formula of (2.1) also needs the off-diagonal products: ē_I are orthogonal for ⟨,⟩, ⟨,⟩_β, and the ∂̄ρ∧ē_I are orthogonal for ⟨,⟩_β.
Both are clear, since e₁ is parallel to ∂ρ. Checked: H.

**N-12** p. 249, gap. The frame uses e₁ = ∂ρ/|∂ρ|_β, undefined at critical points of ρ in D (they exist: ρ attains its minimum). There γ = 0, B = −ρ and the formulas
are trivial with any frame. Checked: H.

**N-13** p. 249, simplification. (2.1) is linear algebra: Ω = β + γ/(−ρ) is a rank-one update; matrix determinant lemma and Sherman–Morrison give the volume and the metric on
1-forms, Cauchy–Binet the rest. Checked: H; C(general_rho) for non-diagonal β, n = 2.

**N-14** p. 250, gap [S]. Theorem 2.2 is not proved ("readily proved by integral formulas, see [4], [5]", two preprints; "an extra argument" of [12]). C must be independent of f,
0 ≤ q ≤ n−1, and the estimate is only informative if ‖f‖_{α+1} < ∞. The library proves it for every
defining function, by the method of Donnelly and Fefferman, with one C = C(ρ, α) for all f and all degrees, if ‖f‖_{α+1} < ∞. Solvability for f only in L²_loc, also stated on p. 250, follows
with a weight χ(−log(−ρ)), χ convex and growing fast enough. For the ball the weak form (solvability in L²_α) has an elementary proof (N-90). Checked: Lean (`theorem22`, `theorem22_loc`).

**N-15** p. 251, clarification [S]. ∂̄_bK_b+K_b∂̄_b = I−P_b−S_b requires n ≥ 2. For n = 1, ∂̄_b = 0 on L²(∂D), P_b = S_b = I and the right side is −I. Checked: H.

**N-16** p. 250, clarification. "∂̄_bu = f is solvable iff f ⊥ Ker ∂̄*_b … closed range": [13] is quoted without the case distinction n = 2, where closed range of ∂̄_b (true for boundaries of
domains) does not follow from the subelliptic estimate on (0,1)-forms, which needs n ≥ 3. The result is true for every `D` and every n, also n = 2, and the library proves it without the ∂̄-Neumann problem: `f` is extended to a
closed form in L²(D) (theorem of Riesz), ∂̄u = F is solved in D with ∫_{0<−ρ<ε}|u|² ≤ Cε∫|F|² (a twisted Morrey–Kohn estimate, in all degrees q ≥ 0 of u), and u has a weak limit on ∂D. In degree 0 and in degree n the statement
"solvable iff f ⊥ Ker ∂̄*_b" is empty (f = 0 on ∂D). Checked: Lean (`solvableB`).

## 3. The adjoint (pp. 251–255)

**N-20** p. 251, erratum [S]. *Prop. 3.1 is false on (p,q)-forms with p ≥ 1, q ≥ 1.* In (3.4) the factor −ρ stands inside the commutator with ∂:
i[∂,(−ρ)Λ′] = (−ρ)i[∂,Λ′] − i∂ρ∧Λ′ with Λ′ = (β−γ/B)¬. The correct formula is
  ∂̄*_α = i[∂,(β−γ/B)¬] + ((α+n−p−q)/B)∂ρ¬ **− (i/(−ρ)) ∂ρ∧(β−γ/B)¬**.
The extra term vanishes for p = 0 (Λ′ kills (0,q)-forms). For p ≥ 1, n ≥ 2 its coefficients are singular at ∂D, so the sentence after the proposition ("coefficients smooth up to the boundary") also fails.
Test n = 1, f = φdz∧dz̄: integration by parts gives (rφ_z−(α+1)z̄φ)dz, the printed formula (rφ_z−αz̄φ)dz. Correction for the statement: "acting on a (0,q)-form", or add the term.
Everything in the paper after it uses p = 0 only (in §6 K_α acts on coefficients). Checked: H (n = 1); C(a_adj), exact, ball, n = 2, (p,q) = (1,1),(1,2),(2,1): printed false, corrected true; p = 0 printed true.

**N-21** p. 252, erratum [S]. *Prop. 3.2* ("acts as a Lie derivative on forms") holds for (0,q)-forms; for the true ∂̄*_α it is false on (1,1)- and (1,2)-forms, n = 2, because of the term of N-20.
Checked: H and C(hodge_check) for p = 0; C(a_adj) for p = 1.

**N-22** p. 252, erratum. (3.4): the second term has both 1/b and (−ρ). Since 1/b = −ρ, read (1/b) i Σ_{j≥2}(e_j∧ē_j)¬. The final equality of (3.4) is right:
1/a = ρ²/B = (−ρ)(1−|∂ρ|²_β/B). Checked: H.

**N-23** p. 252, clarification. "∂̄ρ¬∂ is the Lie derivative along Σζ_j∂/∂ζ_j" is right on (0,q)-forms, where iγ¬∂f = ∂ρ¬(Ef), E = Σζ_j∂_j. Then ∂_jE = (E+1)∂_j gives Prop. 3.2. Checked: H, C(hodge_check).

**N-24** p. 252, clarification. Prop. 3.3: the boundary integrand carries the factor t^{α−1}, hence α > 1; the continuation uses that ∂̄*_α is affine in α and that ∫t^{α−1}g dm is analytic in Re α > 0.
Checked: H.

**N-25** p. 252, simplification. Props. 3.3 and 3.6 for all α > 0 at once, without continuation: with a cutoff χ_ε = χ(t/ε), χ′ supported in [1,2], (2.1) gives
|⟨∂̄χ_ε∧g,φ⟩| = |χ′(t/ε)|(t/ε)B^{−1}|⟨∂̄ρ∧g,φ⟩_β| = |χ′(t/ε)|(t/ε)B^{−1}|⟨g,∂ρ¬φ⟩_β|. For g ∈ 𝓔_* this is bounded, supported in ε < t < 2ε. For g ∈ L²_α (Prop. 3.6) it is *not* bounded, but ∂ρ¬φ is tangential
(∂ρ¬∂ρ¬φ = 0), so it is ≤ C|∂̄ρ∧g|_β, and ∫_{ε<t<2ε}t^{α−1}|∂̄ρ∧g|dm ≤ (∫_{ε<t<2ε}t^{α−1})^{1/2}(∫t^{α−1}|∂̄ρ∧g|²)^{1/2} → 0. Checked: H.

**N-26** p. 253, erratum [S]. *Lemma 3.5 is false as stated* (general 𝒫), for every α ≥ 1. Let D be the unit disc, α/2 < c < (α+1)/2, 𝒫 = ∂̄*_c, that is 𝒫(f dz̄) = −(1−|z|²)∂_zf + c z̄f,
and f = (1−|z|²)^{−c}dz̄. Then ‖f‖²_α = const∫r^{α−2c}dm < ∞ and 𝒫f = 0. If f_j ∈ 𝓔 and f_j → f, 𝒫f_j → 0 in L²_α, then by Prop. 3.3 with the exponent c and g = z̄:
∫r^{c−1}(𝒫f_j)z dm = ∫r^c f_j dm. The left side is ≤ ‖𝒫f_j‖_{L²(r^{α−1})}(∫r^{2c−1−α})^{1/2} → 0 (2c > α); the right side tends to ∫r^c r^{−c}dm = π (2c−α > −1). Contradiction.
The reason: L²_α is anisotropic, t^{α−1}(t|f|²+|∂̄ρ∧f|²)dm, and the commutator of 𝒫 with a mollifier, bounded by |f|, may land in a component with the larger weight.
*Correction to use:* state the lemma for ∂̄ only: if α ≥ 1 and f, ∂̄f ∈ L²_α, there are smooth f_j with compact support in D such that f_j → f and ∂̄f_j → ∂̄f in L²_α. Prop. 3.4 follows at once. Checked: H (twice), Lean (`lemma35`; `lemma35_printed_false` with c = α/2 + 1/4).

**N-27** p. 253, gap. Prop. 3.4 is therefore not "an immediate consequence" of Prop. 3.3 and Lemma 3.5, and the proof of the lemma is omitted in the paper. Prop. 3.4 is true: use only 𝒫 = ∂̄, which has constant
coefficients. (a) Forms in 𝓔 are dense in the graph norm of ∂̄ for α ≥ 1 (partition of unity, inward shift by ε, mollification; |∂̄ρ(z)−∂̄ρ(z−εν)|²|g|² ≤ Cε²|g|² ≤ C′ε·t(z−εν)|g|²,
and t(z)^{α−1} ≤ t(z−εν)^{α−1}); (b) cut off smooth forms logarithmically: ‖∂̄η_ε∧g‖²_α ≤ C log(1/ε)^{−2}∫_{ε²}^{ε}t^{α−2}dt → 0. Hence test forms are dense for α ≥ 1. Checked: H.

**N-28** p. 253, typo. "Since the the image".

**N-29** p. 253, erratum. Proof of Prop. 3.6: "(∂̄*_{α′}φ,g)_{α′} = 0 for α′ ≥ 1" → "(∂̄*_{α′}φ,g)_{α′} = (φ,∂̄g)_{α′}". The right side is not 0 unless ∂̄g = 0. Checked: H.

**N-30** p. 253, gap. The same proof: both sides are analytic in Re α′ > α only, and the conclusion is wanted at the endpoint α′ = α; one needs continuity there (dominated convergence,
integrands ≤ C t^α⟨·,·⟩dV). Checked: H.

**N-31** p. 253, clarification. "φ, ∂̄*_αφ ∈ L²_α does not imply ∂̄*_{α′}φ ∈ L²_{α′} for α′ > α": since ∂̄*_{α′}φ−∂̄*_αφ = (α′−α)∂ρ¬φ/B, it does imply it for α′ ≥ α+1; it fails
for α < α′ < α+1, which is what blocks the continuation. Checked: H.

**N-32** p. 253, gap. Proof of Prop. 3.7, "If f is a function, then the equality is just (1.3)". It is not: (1.3) contains K_α∂̄f and needs f ∈ Dom ∂̄; (3.5) contains ∂̄*_αK*_αf for all f ∈ L²_α.
Same duality argument: (K*_αf,∂̄g) = (f,K_α∂̄g) = (f,g−P_αg) = (f−P_αf,g) for g ∈ Dom ∂̄. Checked: H.

**N-33** p. 254, gap. (3.6) is only claimed ("by similar arguments"). Proof: K_αK_α = 0; Range K_α ⊂ 𝒦^⊥, Range K*_α ⊂ 𝒦; so ∂̄∂̄*E f = ∂̄(∂̄*K*)Kf = ∂̄K_αf and ∂̄*∂̄E f = ∂̄*(∂̄K)K*f = ∂̄*K*_αf, and (3.5).
For the second formula, E□f−(f−Pf) is in Ker □ = 𝒦∩𝒦^⊥ in positive degree, and is orthogonal to A²_α in degree 0. Checked: H.

**N-34** p. 254, typo. "folows" → "follows".

**N-35** p. 254, typo. "If K*_b, □_b and E*_b are defined": E_b, not E*_b (the operator is self-adjoint and it is E_b that replaces E_α).

**N-36** p. 254, typo. "replaced by f−P_b−S_b" → "f−P_bf−S_bf".

**N-37** p. 254, erratum [S]. *Remark 2: the guess "it is true even in the intermediate cases 0<α<1", (3.7), is false, for all n and all 1 ≤ q ≤ n.* In the ball let s = |z|²,
u₀ = Σ_{j≤q}(−1)^{j−1}z̄_j dz̄_1∧…dz̄̂_j…∧dz̄_q, F(s) = ₂F₁(q,α+n−q;n+1;s) and f = ∂̄(F u₀). Then ∂̄*_α(Fu₀) = 0 and
□_α(s^ku₀) = (k+q)(k+α+n−q)s^ku₀ − k(k+n)s^{k−1}u₀, so ∂̄*_αf = □_α(Fu₀) = 0 in 𝔹. Since c−a−b = 1−α ∈ (0,1), F is bounded and F′ ~ C(1−s)^{−α} with C ≠ 0
(connection coefficient Γ(n+1)Γ(α−1)/(Γ(q)Γ(α+n−q))). The normal part of f is O(t^{−α}), of weight t^α, and the tangential part is bounded, of weight t^{α−1}: f ∈ L²_α. So f ∈ 𝒦_α,
f ≠ 0, ∂̄*_αf = 0 and f ∉ 𝒦_α^⊥. Consequently Prop. 3.4 fails for 0 < α < 1 in every degree 1 ≤ q ≤ n (the paper: "at least not for (0,n)-forms"), and the image of ∂̄ in L²_{ℓ,ω} is not dense in 𝒦_α.
For n = q = 1 this is the example of the paper. Checked: H; C(d_box), exact recursion for n ≤ 4, all q, k ≤ 3.

**N-38** p. 254, clarification. "f = (1−|z|²)^{−α}h̄" means f = (1−|z|²)^{−α}h̄ dz̄. The computation and the integrability condition are right. Checked: H.

**N-39** pp. 254–255, clarification. The last example of Remark 2 is for (0,1)-forms (q = 1, ℓ = α+n−1); orthogonality of g and h̄ is used on balls |ζ| < R, then R → 1. It is right. Checked: H.

## 4. Up and down in dimension (pp. 255–258)

**N-40** p. 256, typo. "It follows from Theorem 4.1" → "from part (i)" (there is no Theorem 4.1; it is Proposition 4.1).

**N-41** p. 256, clarification. β_n = βⁿ/n! (and Ω_{n−q} = Ω^{n−q}/(n−q)! in Remark 3) are not defined. Checked: H.

**N-42** p. 256, gap. Part (ii), "obvious": for non-smooth forms ∂̄f̃ = g̃ ⇒ ∂̄f = g is tested with φ(z)χ(w); the converse by integrating the test form in w. Part (iv), the case α = 1 "is similar", needs only
∂̄M = M∂̄_b, not an analogue of Prop. 3.6 for ∂̄_b (corrected; checked by a referee). Part (i) at α = 1 needs the corrected (,)_b of N-10. Checked: H.

**N-115** p. 256, clarification. Proof of Prop. 4.1 (iii): "φ only contains differentials of w" does not cover the mixed terms of γ̃ = i(∂ρ+w̄dw)∧(∂̄ρ+w dw̄). What is used is that φ¬f̃ = 0 as soon as φ has a factor dw or dw̄. Checked: H.

**N-43** p. 257, clarification. "∂̄Mg = M∂̄g if ∂̄g ∈ L²_{α−1}" also needs g ∈ L²_{α−1}, the domain of M. Checked: H.

**N-44** p. 257, typo (4 places). f|_b for a form on D should be f̃|_b: "then clearly f|_b ∈ 𝓔ᵇ_*(∂D̃)", "f|_b is bounded if and only if", "if and only if f|_b ∈ L²_b(∂D̃)", and
"clear that f̃ ∈ 𝓔ᵇ_*(∂D̃)" (f̃|_b).

**N-45** pp. 257–258, gap. Prop. 4.2, smoothness: proved only for n = 1, D the disc ("for simplicity"), and "clearly b(z) is smooth on D̄" needs an argument too. Correction to use: for every D and n, without collar
coordinates and without Whitney's theorem on even functions: the means ∫∫_{|τ|=1} τ^m c(z,√(−λρ) τ)|dτ|dκ(λ), m even, of a smooth c are smooth on D̄, because their first derivatives are means of the same kind of derivatives of c.
The coefficients of b and a are such means of the coefficients of Φ and of their first derivatives. Details in `blueprint/M12_Boundary.md`, sections 11 and 12. Checked: H (twice).

**N-46** p. 257, clarification. In Φ = w dw̄∧a+b the coefficient a may be singular at w = 0 (a = c/w for a smooth coefficient c of dw̄); this is the source of the loss of half a unit. Checked: H.

**N-47** p. 258, clarification [S]. The displays of Theorem 4.3 carry no numbers, but (4.2), (4.3) are cited on pp. 258, 260, 262. (4.2) is the pair for α > 1, (4.3) the pair for α = 1. Checked: preprint labels.

**N-48** p. 258, erratum. Proof of Thm 4.3: "K_αf as well as K_{α−1}f̃ vanish" → K̃_{α−1}f̃. Checked: H.

**N-49** p. 258, erratum. "using (4.3) we can obtain the same results for all α": the formula used for general α is (4.2), with the boundary values of K̃_{α−1}; (4.3) only gives α = 1. Conversely the
"repeated use of (4.2)" for integers must start from (4.3). Checked: H.

**N-50** p. 258, typo. "similarily" → "similarly". "wellknown" (pp. 258, 259, 260) → "well known".

## 5. Integral representation in the ball (pp. 258–266)

**N-51** p. 259, erratum [S]. s_b(ζ,z) = δ(z)∧δ(ζ)((1−ζ·z̄)^{−n}. (a) unbalanced parenthesis; (b) δ = Σ(−1)^{j+1}ζ_j dζ̂_j is an (n−1,0)-form, not (0,n−1); (c) since S_bf is a (0,n−1)-form with
antiholomorphic coefficients, the first factor must be conjugated: s_b = \overline{δ(z)}∧δ(ζ)(1−ζ·z̄)^{−n}. The constant is right: ⟨δ̄,δ̄⟩ = 1 on ∂𝔹 and ‖1‖_b = 1, so h̄δ̄ is
reproduced by Cauchy–Szegő. Checked: H.

**N-52** p. 259, typo. "Pf(z) = (f,…)_α" → P_αf(z). "are the the boundary values". "We thus have adopt" → "adopted". "(f, t(·,z)‾)_α" → t_α.

**N-53** p. 259, erratum [S]. Remark 3, last sentence. For (0,q+1)-forms f the kernel is T = C·c_{q+1}(−ρ)^α t_α∧Ω_{n−q−1}, C = Γ(n+α)/(2ⁿπⁿΓ(α)); printed T = t_α∧Ω_{n−q}. (With Ω_{n−q} the degree is
wrong: (0,q+1)+(q+1,0)+(n−q,n−q).) The values c_q = 1 (q even), −i (q odd) are right: c_q = (−1)^{q(q+1)/2}i^q. Checked: H, C(c_signs) for q ≤ 5.

**N-54** p. 259, erratum [S]. Theorem 5.1, "let α ≥ 0": must be α > 0. L²_0 is not defined; at α = 0 the term q = n−1 of (5.2) has the factor Γ(0) and c_{n,0,q} contains Γ(0). For q ≤ n−2 the kernel (5.2) has a limit, the kernel of K_b;
the pole at q = n−1 is what produces S_b in the limit of (5.5). Checked: H.

**N-55** pp. 248, 259, 261, clarification [S]. *Signs.* (1.5), (5.2), (5.3) are right if the dz̄_j are treated as commuting with the dζ_k (coefficient of dz̄_J in (dz̄·dζ)^q equal to q!dζ_J). In the
exterior algebra where all 1-forms anticommute (used in the display of k̃ on p. 263), extracting dz̄_J gives the global factor (−1)^{q(q+1)/2}, the same for the three terms of (5.3), so the printed kernels have the
wrong sign for q ≡ 1, 2 mod 4. Checked: C(c_signs), q ≤ 3, n = 4; the coordinator's kernel_check finds the ratio −1 for n = 2, q = 1 with anticommuting forms, and bdry/int/n3 checks agree with the commuting convention.
*Correction to use:* do not declare that dz̄_j and dζ_k commute. The 2nd and 3rd displays for k^q_α on p. 263 and the symmetry of h^q on p. 265 need anticommuting forms and would become wrong by (−1)^q.
Keep the displays and state the sign in Remark 3: if k^q = Σ dz̄_J∧k_J, the operator is (−1)^{q(q+1)/2} Σ dz̄_J (f, k̄_J)_α, and for h^q it is (−1)^{q(q−1)/2} Σ dz̄_J (f, h̄_J)_α. Change this together with N-53 (one text, in
`reviews/rv3_errata.md`); (1.5) needs a pointer to Remark 3. Checked: H (twice), C, q ≤ 5.

**N-56** p. 260, clarification. In c_{n,α,q} the factor Γ(n+α−q−1) cancels: c_{n,α,q} = Γ(α)Γ(n−q)/Γ(n+α). Not to be confused with the unspecified c_{n,q,α} of p. 264. Checked: H.

**N-57** p. 260, erratum [S]. "polynomials in |a|² of degree n−1−q" → "of degree at most n−1−q": the leading coefficient of P^{α−1,−n}_{n−q−1} is a multiple of (α−q−1)_{n−q−1}, that of P^{α,−n}_{n−q−1} of (α−q)_{n−q−1}, which vanish for some
integers α (α = 1, q = 0, n = 2: P^{0,−2}_1 ≡ 1). Checked: H, C(b_series).

**N-58** pp. 260, 264, erratum. Broken references. The Jacobi display has no number (it was (5.4); the print jumps from (5.3) to (5.5)). Page 264, "the Jacobi polynomials (5.1)" means this display. "its rational expression in (5.4) and
plug it into (5.3)" means the formula F = (Γ(α+1)Γ(m+1)/Γ(α+1+m))P and the last display of p. 263. Checked: preprint labels.

**N-59** p. 260, gap [S]. (5.5) and "K^b_α maps 𝓔_* into 𝓔ᵇ_*" are the "starting point" of the proof of Thm 5.1 and are only quoted ("well known", [9], [7]). (I means the restriction f ↦ f|_b.) Not needed: N-91. Checked: H.

**N-60** p. 260, typo. "When α → 0 this tends to ∂̄_bK_b+K_b∂̄": K_b∂̄_b. "that K^b maps": K^b_α. "solution operator for ∂̄_b found by Skoda and Henkin": it solves ∂̄u = f in 𝔹 and gives u|_b.

**N-61** p. 260, erratum. "K^b_α has an analytic extension to Re α > −n": false if n ≥ 2, already on (0,1)-forms for n = 2: f = z₁z̄₂dz̄₁ gives K_αf = ½|z₁|²z̄₂ − z̄₂/(2(1+α)). Another example with n = 2, f = z₁dz̄₁∧dz̄₂: K_αf = ½z₁(z̄₁dz̄₂−z̄₂dz̄₁) − dz̄₂/(2(1+α)), with tangential part
∂̄ρ∧K_αf = z₁α/(2(1+α)) dz̄₁∧dz̄₂ on ∂𝔹: a pole at α = −1. (For z₁^k dz̄₁∧…∧dz̄_n the eigenvalue of □_α is n(k+α).) Only an alternative route in the paper; nothing depends on it.
*Correction to use:* delete the sentence. Computed examples suggest Re α > −1, which is not proved. Checked: H (twice), C(e_ddbar).

**N-62** p. 260, erratum [S]. Theorem 5.2, "for any α ≥ 0" → α > 0 (as N-54).

**N-63** p. 260, gap [S]. Theorem 5.2 has no complete proof: for α ≥ 1 it rests on N-59 and Prop. 4.2 (N-45); for 0 < α < 1 "by looking directly at the formula … one can check"; for K*_α "it is then easy to check". The case 0 < α < 1 is then used
in the proof of Theorem 5.1 (p. 262). "Preserve regularity" means 𝓔_* → 𝓔_*. Complete proof from L² theory: N-92. Checked: H.

**N-64** p. 260, typo. "adjoint of the kernel for K_{α−1}" → K̃_{α−1} (operator in 𝔹̃).

**N-65** p. 261, erratum. Remark 4: for k = 𝒪(|ζ−z|^{−2n+1}) one needs the *lower* bound 1−|a|² ≥ c|ζ−z|² on compact subsets of 𝔹×𝔹, not 1−|a|² = 𝒪(|ζ−z|²). Both hold:
1−|a|² = (|ζ−z|² − |ζ|²|z|² + |ζ̄·z|²)/|1−ζ̄·z|² ≥ (1−|z|²)|ζ−z|²/|1−ζ̄·z|², as |ζ|²|z|²−|ζ̄·z|² ≤ |z|²|ζ−z|². Also needed, besides the two facts quoted: the bracket
(1−ζ̄·z)z̄−(1−|z|²)ζ̄ vanishes at ζ = z. Checked: H.

**N-66** p. 261, erratum [S]. *Remark 4, kernel for n = 1.* Printed (1/α) z̄dζ/((1−ζ̄z)^α(ζ−z)). Correct: **(1/α) dζ/((1−ζ̄z)^α(z−ζ))**: opposite sign *and* no factor z̄. From (5.3):
(1−ζ̄z)z̄−(1−|z|²)ζ̄ = z̄−ζ̄, and (z̄−ζ̄)/|ζ−z|² = 1/(z−ζ). At |z| = 1 it agrees with (5.2): z̄/(1−ζz̄) = 1/(z−ζ). Checked: H; C(b_series): K_2(dζ̄) = z̄ and K_2(ζ̄dζ̄) = z̄²/2
at z = 0.3+0.2i with the corrected kernel and with (5.3), not with the printed one.

**N-67** p. 261, clarification. Remark 5: "none of these kernels coincide with the kernel for K_α" needs n ≥ 2. For n = 1 every (0,1)-form is closed, the minimal solution operator is unique, and all these kernels coincide with K_α
(and with the Kohn operator if α = 1). For n ≥ 2 the claim is quoted from the preprint [6], without proof. Checked: H.

**N-68** p. 261, typo. "constructions … that gives" → "give"; "The first choice give back" → "gives"; "this operator map smooth forms onto" → "maps … into" (twice; also p. 268, "map real forms onto real ones").

**N-69** p. 261, erratum. h^b_α at q = 0: the factor 1/q and "1/x⁰ means log x". For ∂_ζh^b_α = k^b_α the term q = 0 must be −(Γ(α+n−1)/Γ(n+α)) log(1−ζ·z̄)/(1−ζ̄·z)^{α+n−1}: read
1/(q x^q) as **−log x** (= log(1/x)) for q = 0. For q ≥ 1 the relation is right. Checked: H; for the kernel of H'_α in the ball, Lean (`remark6_kernel`).

**N-70** p. 261, gap. (5.6) "follows from Proposition 3.3": the kernel h^b_α(·,z), z ∈ ∂𝔹, is not in 𝓔_*, it is singular at ζ = z. One must first take |z| < 1, or cut off. The same for the smoothness of H^b_αf ("even H^b_α maps"). Checked: H.

**N-71** p. 262, erratum. "P̃_αf = P_{α−1}f̃" → (P_αf)~ = P̃_{α−1}f̃. Checked: H.

**N-72** p. 262, typo [S]. Lemma 5.3: "(H′_αf,φ)_α = (f,H′_αφ)" → "(f,H′_αφ)_α".

**N-73** p. 262, gap. "since 𝓔_* is dense we find that Π is the orthogonal projection onto 𝒦_α": density and self-adjointness give an orthogonal projection onto the closure of 𝒦_α∩𝓔_*, and that this is 𝒦_α is not shown. Repair: for φ,ψ ∈ 𝓔_*,
(∂̄*(φ−Πφ),ψ) = (φ,(I−Π)∂̄ψ) = 0 by (5.8), so ∂̄*(φ−Πφ) = 0 and φ−Πφ ⊥ Range ∂̄ = 𝒦_α by Prop. 3.6. Checked: H.

**N-74** p. 262, clarification. "K′_αf is equal to K_αf if f is smooth" is argued for closed f. For f ∈ 𝒦_α^⊥∩𝓔_*, K′_αf = H′_α∂̄*_αf = 0 by (5.7), and the splitting of f is smooth because Π is. Checked: H.

**N-75** p. 262, erratum. "∂K_α is the orthogonal projection onto K′_α" → "∂̄K′_α is the orthogonal projection onto 𝒦_α". Checked: H.

**N-76** p. 262, gap. Case 0 < α ≤ 1: that K′_αf is analytic in α > 0 with values in 𝓔_*, strongly enough to continue (5.8) (derivatives in z) and self-adjointness, is asserted; it relies on N-63. Checked: H.

**N-77** p. 263, erratum. First display (k̃^{b,q}_{α−1}): A must multiply everything, and the term with dz̄_{n+1} lacks z̄·dζ:
A{ z̄·dζ∧(dz̄·dζ)^q + (z̄_{n+1}(dz̄·dζ)^q + q **z̄·dζ∧**(dz̄·dζ)^{q−1}∧dz̄_{n+1})∧dw }. (Expand (z̄·dζ+z̄_{n+1}dw)∧(dz̄·dζ+dz̄_{n+1}∧dw)^q.) Checked: H.

**N-78** p. 263, typo. Second display: "z̄∧(dz̄·dζ)^q" → z̄·dζ∧(dz̄·dζ)^q; third display: "z̄dζ" → z̄·dζ; "∧m′" → a product with the function m′.

**N-79** p. 263, erratum. m′_{α−2,j,k} = (aj/α)m_{α,j+1,k} → **(aj/α)m_{α−1,j+1,k}**. The next display uses the right index. Checked: H (coefficients), C(b_series).

**N-80** p. 264, clarification. The Euler integral for F(m,b,c,z) requires c > b, here α > q+1, which is not assumed (q ≤ n−1, α > 1). Use the series, which gives m_{γ,j,k} = F(j,k,γ+2,|a|²) directly. The symbol
m denotes both a number and the integrals m_{γ,j,k}. Checked: H, C(b_series).

**N-116** p. 264, typo. "obtained in the same manner from H^{b,q}_{α−1}(z,z_{n+1})" → H̃^{b,q}_{α−1} (operator in 𝔹̃).

**N-81** p. 265, erratum. Remark 6: Φ′(|a|²) = ((α+n)/π)∫… → **−((α+n−1)/π)∫…**. From −Σ_{k≥1}(α+n−1)_k/(k(α)_k)|a|^{2k}. Checked: H, C(b_series) (n = 2, α = 2.3: −2.10628; printed value +2.74455), Lean (`remark6_phi`).

**N-82** p. 265, erratum. ∂m_{α,j,k} = (jk/α)m_{α+1,j+1,k+1}∂|a|² → **jk/(α+2)** (or shift: ∂m_{α−2,j,k} = (jk/α)m_{α−1,j+1,k+1}∂|a|²). Checked: H, C(b_series), Lean (`remark6_dm`).

**N-83** p. 265, clarification. "the first term is … equal to log(1−ζ·z̄)": up to the factor (π/(α−1))c_{n,0,α}(1−ζ̄·z)^{−(α+n−1)}. Checked: H.

**N-84** p. 266, clarification. a+dξ̄∧b ↦ a−(−ρ)^{−1}ξ̄∂̄ρ∧b is the *pointwise* orthogonal projection onto forms without dξ̄. The projection of L²_{α−1}(D̃) onto the image of ~ is (Mg)~, with the average in ξ. Checked: H.

## 6. Homotopy formulas for ∂∂̄ (pp. 266–270)

**N-85** p. 266, erratum. (∂f/∂z_j,h)_{α+1} = (f,z_jh)_α → **(n+α)**(f,z_jh)_α, for h holomorphic. (Γ(n+α+1)/Γ(α+1)·α = (n+α)Γ(n+α)/Γ(α).) Harmless for (6.1). Checked: H.

**N-86** p. 266, gap. Proof of Thm 6.1 for (0,1)-forms: u = K_αf is a function, orthogonal to A²_α; "by the same argument" (∂̄*u = 0, Props. 3.2, 3.4) is empty in degree 0. That ∂u/∂z_j ⊥ A²_{α+1} follows from N-85:
(∂_ju,h)_{α+1} = (n+α)(u,z_jh)_α = 0. So (6.2) uses the identity behind (6.1); deducing (6.1) from (6.2) alone is not possible as written. Checked: H.

**N-87** p. 266, clarification. In the proof ∂f/∂z_j and ∂f/∂ζ_j are the same. "Smooth" means 𝓔 (smooth up to the boundary). M_α∂∂̄u = u−Π_αu in [2], [3] is normalized with ∂∂̄, the M_α of p. 268 with i∂∂̄. Checked: H.

**N-88** p. 267, typo. "PROPOSISITION 6.2"; last line of the display "−K(∂a∧…)" → −K_{α+1}(…).

**N-100** p. 268, erratum [S]. Π_α = ∂̄K_α+∂K̄_α−D_α for q = 0: K_α = K̄_α = 0 on functions, so the formula would give −P_αP̄_α. For q = 0 one must put Π_α = P_α+P̄_α−P_αP̄_α, i.e. (6.3), as is said on p. 269. In general
Π_α = Q+Q̄−D with Q = I−K_α∂̄. Checked: H, C(e_ddbar).

**N-101** p. 268, erratum [S]. (6.5) requires q ≥ 1: for functions M_αθ = 0 but D_{α+1}θ = P_{α+1}P̄_{α+1}θ. (6.4) holds for q ≥ 0. Checked: H; C(e_ddbar), exact, n = 1, 2, α = 1/3, 3/2.

**N-102** p. 268, erratum. "any operator K̄_αK_β solves the ∂∂̄-equation … ∂̄f = θ, ∂u = f, which means that ∂∂̄u = θ": ∂̄∂u = θ, that is **∂∂̄u = −θ**. So −K̄_αK_β (or K_αK̄_β) solves it; consistent with
M_α = (i/2)(K̄_αK_{α+1}−K_αK̄_{α+1}). Checked: H, C(e_ddbar).

**N-103** p. 268, typo. "Proposition 7.1" → Proposition 6.2.

**N-104** p. 269, erratum. Proof of Thm 6.3: the labels are interchanged. The first display proves (6.5), the second (6.4) ("To see (6.4)", "From this, (6.4) follows", "which implies (6.5)"). Checked: H.

**N-105** p. 269, erratum. Second display, two signs. Correct: K̄_αK_{α+1}∂∂̄ = −K̄_α∂K_α∂̄ = **−**(I−∂K̄_α)(I−∂̄K_α) = **−I + ∂K̄_α+∂̄K_α − ∂K̄_α∂̄K_α**. (6.4) itself is right. Checked: H; C(e_ddbar).

**N-106** p. 269, erratum. "if q ≥ 2 … The case q = 1: replace ∂̄K_α, ∂K̄_α by P_α, P̄_α" is attached to the wrong display. The first display (θ of bidegree (q,q)) holds for all q ≥ 1; the distinction is needed in the second, for u of bidegree
(q−1,q−1). Checked: H, C(e_ddbar) (q = 1).

**N-107** p. 269, gap [S]. "(a) and (b) are immediate consequences of (6.4), (6.5)": (6.5) concerns D_{α+1}, so it gives dD_α = 0 only for α > 1 and q ≥ 1. For all α > 0: ∂̄(∂K̄_α∂̄K_α) = −∂∂̄K̄_α∂̄K_α = ∂K̄_{α+1}∂̄∂̄K_α = 0 by
Prop. 6.2 and conjugates, and θ−D_αθ = R_αdθ by (1.3). For q = 0, D_α is the projection on the constants. (b) follows from (6.4) and (6.5). Checked: H, C(e_ddbar) with α = 1/3.

**N-108** p. 269, erratum [S]. (6.6): with |·| and dV the norm and volume of Ω, the right side should be ∫(1−|z|²)^{**ℓ+1/2**}|f|dV. The printed estimate, with ℓ−1/2, is not false but weaker, and it does not imply (6.8): two steps must gain ℓ → ℓ+1/2 → ℓ+1. Scaling test
(n = 1, u = (1−z̄w)^{−N}, |w| → 1, δ = 1−|w|, N large): left ~ δ^{ℓ+1−N}, right with exponent e ~ δ^{e+1/2−N}, equal for e = ℓ+1/2. (ℓ−1/2 is right if on the right side dV is replaced by dm.) Checked: H (scaling and use; the estimate itself is not
proved in the paper, N-111).

**N-109** p. 269, erratum [S]. (6.7): the measures are interchanged (dV on ∂𝔹, dσ on 𝔹). Read ∫_{∂𝔹}|K_αf|dσ ≤ C∫_𝔹(1−|z|²)^{−1/2}|f|dm with Lebesgue measure, in accordance with (1.4), or (1−|z|²)^{1/2}|f|dV.
Similarly the sharp form of (6.9) has dm, or (1−|z|²)|θ|dV; as printed (dV = Ωⁿ/n!) it is true but weaker. Checked: H.

**N-110** p. 270, erratum. The small operator is not the commutator but the *sum* ∂|z|²∧K_αf + K_α(∂|ζ|²∧f): K_α lowers the degree by one, so for f = a dζ̄^J∧dζ^I the two terms are
(−1)^{|J|−1}z̄_kK_α(a dζ̄^J)∧dz_k∧dz^I and (−1)^{|J|}K_α(ζ̄_ka dζ̄^J)∧dz_k∧dz^I; the sum has the kernel ±(z̄_k−ζ̄_k)k_α, the difference ±(z̄_k+ζ̄_k)k_α. (Same sign as in ∂K_α = −K_{α+1}∂.) Checked: H.

**N-111** pp. 269–270, gap [S]. (6.6), (6.7) and Prop. 6.4 are only sketched, with details in the unpublished [4], [5], [6]. In (6.7), (6.9) there is no ℓ, so "α large depending on ℓ" means α > α₀. In Prop. 6.4, q ≥ 1.
Complete proofs of the corrected estimates, from (5.3), are in `blueprint/M13_Estimates.md`: (6.6) for α > ℓ+1/2 on (0,q)-forms and α > ℓ+1 on (p,q)-forms; (6.7) for α > 1/2, resp. α > 1; (6.8) for α > ℓ+1/2 if q = 1,
α > ℓ+1 if q ≥ 2; (6.9) for α > 1/2, resp. α > 1; forms smooth up to the boundary. The thresholds do not depend on n. Checked: H (twice), numerically for n ≤ 3.

**N-112** p. 270, typo. "Proposition 6.5 follows" → Proposition 6.4. (6.9) ends with a period in the middle of the sentence.

**N-113** pp. 267–268, clarification. "∂̄K_α+K_α∂̄ = I−P_α still holds" on (p,q)-forms: with P_α = 0 for q ≥ 1, and ∂̄(a dz̄^J∧dz^I) = (∂̄(a dz̄^J))∧dz^I. This K_α, p ≥ 1, acts on coefficients and is *not* the canonical operator of the
metric Ω on (p,q)-forms. Checked: H, C(e_ddbar).

## Bibliography (pp. 270–271)

**N-114** typo. [12] "Donelly" → Donnelly (also p. 250), and the pages are missing. [19] "H. Levy" → H. Lewy; "Nauk. SSR" → Nauk SSSR. [18] (Ligocka) is never cited. Checked: text search for [18]; names from general knowledge, not against the sources.

## Simplifications of the whole argument

**N-90** simplification. *Polynomial Hodge theory in the ball.* On polynomial (0,q)-forms ∂̄*_α = −Σ∂_jι_j+(E+α+n−q)Σz̄_jι_j preserves polynomials, and □_α is triangular for the bidegree, with eigenvalues in {(b+q)(a+α+n−q), (b+q)(a+α+n−q−1)}, so it has a spectral gap for all
α > 0. This gives solvability of ∂̄ in L²_α(𝔹), K_α, P_α, K*_α, E_α on polynomials and Theorem 6.1, without Theorem 2.2. Checked: C(hodge_check) n = 2, 3; C(e_ddbar) inverts □_α this way and verifies Prop. 6.2 and Thm 6.3 exactly.

**N-91** simplification. The boundary kernel (5.2) can be verified directly: tested against vectors tangential at z the conjugate kernel κ is ∂̄_ζ-closed, and ∂̄*_ακ is an approximate identity plus terms orthogonal to K_αf. So neither (5.5) nor H^b_α nor Lemma 5.3 is needed.
Checked: H for q = 0, where ∂̄*κ = r(z)/(Ā^{n+α}A) − Ā^{−(n+α)}, A = 1−ζ̄·z; q ≥ 1 as in the blueprint README, not re-derived here.

**N-92** simplification. Theorem 5.2 for all α > 0 from Theorem 6.1 on polynomials: K_α commutes with ∂_j up to α → α+1, and with the fields z_j∂_k−z̄_k∂̄_j; a Hardy inequality trades weights for derivatives. No kernel and no continuation in α.
Checked: H (outline; details in module M06).

## Rejected candidates (checked, the print is right)

* **R-01** normalization in (1.1): ‖1‖_α = 1 in the ball. H.
* **R-02** (2.2), a = B/ρ², b = 1/(−ρ), and (2.4), exponent n−p−q+α; "for all ℓ > n−q" in Remark 1. H.
* **R-03** (3.1), (3.2) for all (p,q): signs of i[∂,ω¬_ω] and of the weight term. H; C(a_adj) through the corrected formula of N-20.
* **R-04** (3.3), and ē₁¬_ωe_j = (1/a)δ_{1j}. H.
* **R-05** the constant 2π/(α−1) and Γ(n+α)/Γ(α) in Prop. 4.1 (i); (4.1); B̃ = B. H.
* **R-06** Prop. 4.1 (iv): Prop. 3.6 is needed, and applicable, because φ̃ is smooth but not compactly supported in D̃. H.
* **R-07** c_q in Remark 3 (see N-53).
* **R-08** the constants in (5.2), (5.3), the parameters (α−1,−n), (α,−n), and the relative signs of the three terms. H from p. 263; the coordinator's numerics n = 2 (α ≥ 0.3), n = 3 (`n3_check` closed forms and `n3_orth`). The lines "orth q=1" of `n3_*.log`
  (error 0.6–0.7) come from a test form that is not invariant under the torus action the quadrature assumes, not from the kernel; `n3_orth` corrects it.
* **R-09** P^{α−1,−n}_{n−q−1}(1) and the equality of the values at −1. H, C(b_series), n ≤ 4.
* **R-10** m_{γ,j,k} = F(j,k,γ+2,|a|²), Euler's transformation with exponent −n, and the relation F–Jacobi. H, C(b_series).
* **R-11** Prop. 5.4 and (5.9): constants, sign, ξ versus ξ̄. H.
* **R-12** h^q_α(z,ζ) = (−1)^q\overline{h^q_α(ζ,z)}, right only with anticommuting forms (see N-55). H.
* **R-13** Prop. 6.2: both signs; the formulas for M_α, D_α (q ≥ 1), R_{α+1}d. H, C(e_ddbar).
* **R-14** (6.3): P_αP̄_α = P̄_αP_α is the projection on the constants. H.
* **R-15** M_α (q = 1) gives the L²_α-minimal solution of i∂∂̄u = θ: by (6.4), as Π_α on functions is orthogonal. H.
* **R-16** Theorem 2.2 rephrased with ‖·‖_{ℓ,ω}, and "for α > 1 the image is equal to 𝒦_α" in Remark 2. H.
* **R-17** Remark 2: completeness of ω, |∂log(−1/ρ)|_ω ≤ 1. H.
* **R-18** |θ|² ~ ρ²|θ|²_β+(−ρ)(…)+… on p. 270 for (p,q)-forms. H.
* **R-19** ∂_ζh^b_α = k^b_α for q ≥ 1. H.
* **R-20** Prop. 3.4 is true as stated although Lemma 3.5 is not (N-27). H.

## Findings made while formalizing

New entries. "Checked: Lean" refers to a declaration of the library.

**N-117** p. 263, gap. Proposition 5.4 is stated for g ∈ L²_{α−1}(D̃) but applied to k^b_{α−1}(·,Z), |Z| = 1, which is not in L²_{α−1}. The formula for M holds as soon as the
density of (f̃,g)_{α−1} is integrable, which is the case for bounded f. Harmless. Checked: Lean (`ip_lift_eq_ip_opM_of_integrable`).

**N-118** p. 263. *Withdrawn.* This entry said that Proposition 5.4 is stated without proof. The proof is printed on pp. 265–266, after Remark 6, and it is correct. Checked: scan; Lean (`prop54`).

**N-119** p. 259, clarification. The integral (5.2) converges absolutely at |z| = 1 only because ζ∧z = (ζ−z)∧z: the coefficients are O(|1−ζ̄·z|^{−(n+α)}), and the pairing gains |1−ζ̄·z|^{1/2}.

**N-120** p. 255, simplification. Proposition 4.1 (iii) needs no regularity up to the boundary; it is a pointwise identity in D̃. Checked: Lean (`prop41_iii`).

**N-121** p. 256, clarification. "∂̄Mg = 0 in the distribution sense means (∂̄*_αφ,Mg)_α = 0": this passes from the pairing ∫f φ dm to the weighted product, whose coefficients depend on z. It is correct,
and it is a lemma. Checked: Lean (`isWeakDbar_iff_ip`).

**N-122** p. 250, simplification. In the ball, solvability in L²_α for all α > 0 follows from linear algebra on polynomial forms, with ‖K_α‖², ‖K*_α‖² ≤ 1/α. This is weaker than (2.3), which is `theorem22`, but the constant 1/α is explicit. Checked: Lean (`solvable_ball`, `IsCanonical.norm_le`).

**N-123** p. 260, simplification. All of Theorem 5.2 follows from one statement: every f ∈ 𝓔_* is □_αv + h with v ∈ 𝓔_* and h a holomorphic function in 𝓔. Then K_αf = ∂̄*_αv, K*_αf = ∂̄v,
and ∂̄∂̄*_αv + h is the projection of f onto 𝒦_α
(so P_αf = h for a function f). Of the rotation fields only z_j∂_j − z̄_j∂̄_j are needed. This closes N-63 for all α > 0. Checked: Lean (`exists_smooth_decomp`, `theorem52_*`).

**N-124** p. 262, simplification. The continuation of (5.3) to 0 < α ≤ 1 can be done on the affine family W_β = ∂̄*_βv, F_β = □_βv, where F_α = f; (5.8) and self-adjointness need not be continued.
This avoids N-76. Checked: Lean (`exists_affine_family`, `theorem51_interior`).

**N-125** p. 268, clarification. Theorem 6.3 (a), (b) and (6.4) hold in every bidegree (p,q) if ∂̄K_α and ∂K̄_α are read as the projections. Checked: Lean (`theorem63_a_general`, `theorem63_b_general`, `opMdd_ddbar`).
In (a), "closed" then means ∂f = 0 and ∂̄f = 0. For a sum of different bidegrees this is stronger than df = 0: for n = 1 and f = d|z|², df = 0 but D_αf ≠ f.

**N-126** p. 264, erratum. "F(m,b,c,z) is polynomial in z of degree −m" → "of degree at most −m" (as N-57). Checked: H.

**N-127** p. 260, typo. "operator in B̃" → 𝔹̃.

**N-128** pp. 245–246, typos in the French abstract. "formes tangentielle" → "formes tangentielles"; "dans les cas des fonctions" → "dans le cas des fonctions"; "pour les ∂̄ canoniques" → "pour le ∂̄, canoniques".

**N-129** p. 271, typo. [10] "matématicas" → "matemáticas". The pages of [19] look doubtful, but this was not checked against a source, so they are not changed.

**N-130** typos. Résumé, p. 245–246: "les valeurs … sont donnés" → "sont données". P. 257: "a and b only depends" → "depend". P. 269: "straight forward" → "straightforward".

**N-131** p. 251, clarification. K_b is defined by its values on the range of ∂̄_b and on Ker ∂̄*_b. This is all of L²_b only if the range is closed, which is part of the result quoted from [13] (now proved, N-16). So K_b is defined on L²_b. Checked: Lean (`exists_isCanonicalB`).

**N-132** p. 262, clarification. Lemma 5.3: H'_α is defined through H^b_{α−1} on the sphere of ℂⁿ⁺¹, so its kernel has the degrees 0 ≤ q ≤ n, and H'_α is not 0 on (0,n)-forms. Its kernel, with constants, is
in `blueprint/M16_Omitted.md`; k_α = ∂_ζh_α for ζ ≠ z. The first sentence of Remark 6 holds for 1 ≤ q ≤ n−1 (`remark6_jacobi`); for q = n = 1, α = 2 the first integral is F(1,1;2;x) = −log(1−x)/x. The proof of the regularity needs the kernel to be integrable on the sphere and the invariance under the unitary group. Checked: C(check_E), Lean (`lemma53_symm`, `lemma53_smooth`, `opHBdry_lift`, `remark6_kernel`).

**Independent check.** Three referees who did not write the list examined it and the Lean statements (`reviews/rv1_…`, `rv2_…`, `rv3_…`); N-132 and the Lean references in N-14, 26, 69, 81, 82: `rv22_…`. Not checked independently: N-03, 09, 24, 25, 30, 33, 42, 43, 46, 59, 67, 70, 73, 74, 76, 84, 90–92, 113, 114, 119.
