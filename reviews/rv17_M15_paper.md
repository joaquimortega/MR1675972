# rv17: review of `scratch/M15_paper_proof.md` (`SolvableB ρ` for every defining function and every n)

Independent referee, 25 December 2026. Read: the paper proof, `Defs.lean`, `Solvability.lean`, `Solvability/*`, `Boundary/*`, `Adjoint/{Mollify,WeakAdjoint}`, the PaperLib files of the
three-weight argument, `blueprint/M14_Solvability.md`, NOTEBOOK N-16, N-122. No Lean was compiled for this review; all Lean statements about cost are estimates.

## Verdict
**Correct after repairs.** I found no false estimate and no circularity: all exponents of t, the integrations by parts and the uniformity in a, ε, s are right. Three majors (F1–F3) are gaps in the text or in
what the library supplies; none changes the method. The repairs are written in full below.

**Do not formalize part A as it is written.** Section 2 gives one estimate (twisted Morrey–Kohn) that proves E(q) for all q ≥ 0 at once, with a constant that depends only on the lower bound c of
`levi ρ`. It replaces A1, A2 (Steps 0–3), the limit a → 0 and the uniformity of the constants of (T22) on D^s. Part B stays. The idea (the twisted estimate of Ohsawa–Takegoshi type) was suggested by a second reviewer model; the
proof below was worked out and checked by me: by hand, exactly on polynomial forms (the identity) and numerically on the ball (the conclusion for q = 0). It has had no independent referee.

## 1. Findings on the proof as written

**F1 (major; text). D^s = {ρ < s} is in general not a small neighbourhood of D̄.** `IsDefining` says nothing about ρ outside D̄: there ρ may be 0 or tend to 0 (even at infinity), need not be psh, and {ρ<s} may be
unbounded. *Repair.* `posDef` holds on the compact D̄ and is an open condition, and ∇ρ ≠ 0 on ∂D. So there is an open bounded N ⊃ D̄ with: `levi ρ v ≥ c Σ_K|v_K|²` on N̄ (c > 0), ρ > 0 on N̄∖D̄. (Near p ∈ ∂D the set {ρ<0} is one
side of a hypersurface, hence ρ > 0 on the other side; cover ∂D.) Let s0 = min_{∂N} ρ > 0 and, for 0 < s < s0, **U_s = {z ∈ N | ρ(z) < s}**. Then {z ∈ N | ρ ≤ s'} is compact for s' < s0, U_s ⊃ D̄, and
Ψ = -A log(s-ρ) is an `IsPshExhaustion` of U_s for A large. ∩U_s = D̄ and |∂D| = 0, so ‖∂̄ω‖_{L²(U_s)} → ‖∂̄ω‖_{L²(D)}. With section 2 nothing else about U_s is needed (no `IsDefining (ρ-s)`).

**F2 (major; for Lean). The constants are not uniform in the form in which the library states them.** "All constants are uniform for D^s" is true, but `theorem22`, `exists_le_levi`, `exists_sq_norm_pairing_le`,
`exists_neg_rho_le` … are `∃ C` for each ρ. B2 needs one C for all s, and A2 one C for all exponents α ∈ [1,3]. On the author's route these statements must be restated with explicit data (c, sup t, sup|θ|, inf(|θ|²+t)).
On the route of section 2 the constant is 70/c, with the c of F1: nothing to do.

**F3 (major; for Lean). (T22) is used for the *minimal* solution v_a, and with a second bound; `theorem22` gives neither.** Three properties of the same v_a are used: ∫t^{a-1}|v|² < ∞, ∫t^a|v|² ≤ C‖F''‖² with C independent
of a, and ⟂. *Repair (it also removes (\*)).* On D_δ = {ρ < -δ} let u_δ be minimal in L²(t^a) (`exists_minimal_isWeakDbar`; the weight is bounded).
 (i) `exists_isWeakDbar_sublevel` in its proof bounds ∫_{D_δ}t^{a-1}|u_δ|² by C_a∫t^a|F''|²; the minimal solution is chosen inside `exists_isWeakDbar_of_levi_add` and must be exported.
 (ii) ∫_{D_δ}t^a|u_δ|² ≤ C∫t^a|F''|² with C independent of a, δ: compare with the solution of `exists_isWeakDbar_of_levi` for the weight -a log t + ρ (ρ is bounded and strictly psh; -a log t alone gives only C/a).
 (iii) u_δ ⟂ G in L²(D_δ,t^a) for **every** G holomorphic on D with ∫t^{1+a}|G|² < ∞, because G ∈ L²(D_δ). Let δ → 0 weakly: by (i) the part near ∂D is ≤ (∫t^{a-1}|u_δ|²)^{1/2}(∫_{t<η}t^{a+1}|G|²)^{1/2} → 0 uniformly in δ.
 So v = lim u_δ has (i), (ii) and ∫v Ḡ t^a = 0 for all G ∈ A²(t^{1+a}). Finiteness in (i), without uniformity in a, is enough.

**F4 (minor). The density claim (\*) is true, but not needed** (F3 (iii)). If kept: no passage to D^{cs}; (T22) with α = 1+a on D gives w_s ∈ L²(t^a) directly, with ∫t^a|w_s|² ≤ C∫t^{1+a}|∂̄G_s|² → 0.

**F5 (minor). A1: the library's estimate is not enough as it stands.** `compound_three_weight_curvature_est_of_nonneg` assumes ∂̄g = 0 (`hg_cl`). The extension to ∂̄g = F is valid: `cutoff_compound_hormander_estimate`
already has a slot β for ∂̄g, and ‖ηF+∂̄η∧g‖² ≤ (1+e)‖ηF‖²+(1+1/e)‖∂̄η∧g‖². With T*v_k = 0 the test form is ψ = 0. But `exists_minimal_isWeakDbar` needs a bounded weight, and φ₂ = φ+r∘Ψ is not bounded: one has to
project in the weighted space. Weak compactness of v_k for fixed ε: levi φ ≥ (c/ε)e^{-T/ε}|v|² > 0 on compact sets. The Morrey–Kohn identity (`morrey_kohn_hormander_identity`) has constant 1 and all degrees: sufficient.

**F6 (minor). B2, Hodge star.** *K must be the representative for the β-metric in the image of θ∧, conjugate linear in K, and must be tested on pairs (u,v) of mixed degree. *Repair: no star.* g ↦ ∫(θ∧g∧K)_{top}dσ is a bounded functional on L²_b,
so by Riesz there is s ∈ L²_b with ipB g s = ∫(θ∧g∧K)_{top}dσ for all g ∈ L²_b. If ∂̄_b u = v, use `IsWeakDbarB` with φ = the coefficients of K, multiplied by a cut-off that is 1 near D̄:
ipB v s = ±∫(θ∧u∧∂̄K)_{top}dσ = 0. This is `IsAdjointDbarB s 0`, so the hypothesis gives ∫(θ∧f∧K)_{top}dσ = ipB f s = 0. Only the component of f of degree p enters. For p = n-1 only this case is used, never ∂̄_b f = 0.

**F7 (minor). B2: K = ∂̄w.** ω-v_s is closed in L²(U_s), of degree ≥ 1; solve ω-v_s = ∂̄w₀ on U_s in L² (Hörmander, no uniformity needed) and convolve once: K = ∂̄(w₀*χ) near D̄. No second mollification or larger domain.
K and w are smooth only near D̄; the test functions of `IsWeakDbarB` are smooth on ℂⁿ: multiply by a cut-off.

**F8 (minor). B2: the trace bound uses σ(B(y,r)) ≤ C r^{2n-1}**, which is not in the library. *Repair without it.* For K₁ = v_s*χ_{cs} and η = η₀(ρ/s), with η₀(0)=1 and η₀ = 0 outside a small interval,
`integral_bdryMeasure_mul_dbarRho` with ψ_j = η|K₁|²θ̄_j gives ∫_{∂D}|K₁|²|θ|²dσ = ∫_D Σ∂̄_jψ_j ≤ C s^{-1}∫_{shell}|K₁|² + C∫_{shell}|K₁||∇K₁| ≤ C' s^{-1}∫_{|ρ|<s}|v_s|² (Young; |∇χ_{cs}| ~ 1/s), and |θ|² ≥ c' on ∂D.

**F9 (minor). B1: use the smooth cut-off χ(t/ε) of `weak_integral_mul_cutoff`** (0 for s ≤ 1, 1 for s ≥ 2) instead of min(t/ε,1). That lemma (now private), with u = v_ε, v = F, Φ = ∂̄_jφ, antisymmetrized in j, gives
∫χ(t/ε)(∂̄φ∧F)_J = ∫ε^{-1}χ'(t/ε)(∂̄φ∧θ∧v_ε)_J with sign +, and there is no error at t = 0. For the limit no measures are needed: Λ_J(φ) = lim ∫ε^{-1}χ'(t/ε)v_{ε,J}φ along an ultrafilter satisfies
|Λ_J(φ)| ≤ C‖F‖‖φ‖_{L²(σ)} (`tendsto_shell_bdryMeasure` for |φ|²), and `exists_riesz` (private, `ThreeWeight.lean`) gives u_J ∈ L²(σ).

**F10 (minor). B3.** p = 0: tang of ∂̄_b u vanishes in degree 0 (`space_ipB_degPart_zero`, private), so every s of degree 0 is in Ker ∂̄_b*, and f_∅ = 0 a.e. p = n: θ∧f = 0 pointwise. 1 ≤ p ≤ n-1: `space_adj_degPart` and
`ipB_degPart_left` show f_p ⟂ Ker ∂̄_b*. Sum the solutions. n = 1: the second half is empty, the first says f_∅ = 0 a.e. and u = 0 works. n = 0: ∂D is empty, σ = 0. All true.

**F11 (minor). Step 0.** Right: |∇^k e''| ≤ C t^{-k}(mean of |e|² on B)^{1/2} for k = 1, 2, and ∫mean_B|F|² ≤ C∫|F|² since t is comparable on B(z,2ct) for c·Lip(t) ≤ 1/4. "Balls" must be Euclidean (the norm of `Fin n → ℂ` is the
sup norm), and χ radial for the Euclidean norm.
**F12 (minor). Step 1.** No balls and no ∇F'' are needed: for η = t^{(1+a)/2}·cut-off, ∫|∂_j(ηv)|² = ∫|∂̄_j(ηv)|².
**F13 (minor). Step 3.** Right: Δg = ε^{-1}|∇t|²1_{t<ε}+O(1), g ≤ t, errors at level η are ≤ (C/ε)∫_{t<2η}|v|²+(Cη/ε)∫_{t<2η}|v||F''| → 0 for fixed ε. All other terms are bounded in absolute value, so no sign can fail. v is smooth because F'' is (Weyl).

**Points of A2 that were attacked and hold.**
Weights: v minimal in t^a, bounded in t^{a-1}; K_{2+a} (any solution, not minimal) with ∫t^{1+a}|K g|² ≤ C∫t^{2+a}|g|² ≤ CT^a∫t²|g|², α = 2+a ∈ (2,3]; w̃ with α = 1+a ∈ (1,2], ∫t^a|w̃|² ≤ C∫t^{1+a}|h|². The constant of (T22) blows up only for α → 0,
and that case enters only through finiteness. H = ∂_jv-K g is holomorphic and in L²(t^{1+a}) by Step 1, so H = PH is legitimate. Boundary term: ≤ (∫_{t<ε}t^{a-1}|v|²)^{1/2}(∫_{t<ε}t^{1+a}|h|²)^{1/2} → 0. a → 0: lower semicontinuity on compact sets.
Circularity: none; E(0) for a given F uses only (T22) for exponents a, 1+a, 2+a. The conclusion ∫t|∇v|² ≤ C∫|F|² is Kohn's gain of 1/2 for the canonical solution, a known truth.

## 2. Simplification: one estimate for all degrees q ≥ 0 (recommended)

**Theorem T.** Let U ⊂ ℂⁿ be open with an `IsPshExhaustion`, ρ smooth near U, levi ρ(z,v) ≥ c Σ_K Σ_j|v_{jK}|² on U (c > 0), 0 < s-ρ =: t ≤ T on U. For ε > 0 and F ∈ L²(U) closed of degree q+1, q ≥ 0, there is u of degree q with ∂̄u = F and
∫_U |u|²/(τ+A) ≤ (2/c)∫_U|F|², where τ = t+ε+ε log(1+t/ε), A = 8(t+ε)²/ε. On {t<ε}, τ+A ≤ 35ε. Hence **E(q): ε^{-1}∫_{t<ε}|u|² ≤ (70/c)∫|F|²**, and u ∈ L²(U).

*Pointwise facts.* k(t) = τ has k' = 1+ε/(t+ε) ∈ [1,2], -k'' = ε/(t+ε)². So -levi τ(v) = k' levi ρ(v)-k''|θ*⌟v|². Put X = (∂τ)⌟g (`contract (star (dbarRho τ))`), |X|² = k'²|θ*⌟g|². With e₀ = ε²/(16(T+ε)²), for 0 < e ≤ e₀:
 (a) -levi τ(g) ≥ c|g|²_sl + (1+e)|X|²/A + e|X|²/τ, where |g|²_sl = Σ_KΣ_j|slice g K j|² ≥ |g|² in degrees ≥ 1; (b) (τ+A)/τ ≤ M := 1+8(T+ε)/ε.
**This works for q = 0**, because the curvature is evaluated on the test form g, of degree q+1 ≥ 1, and not on the solution.
*Identity.* Morrey–Kohn with the weight Φ = -log τ+χ+ψ, times τ: ϑ_Φ g = ϑ_{χ+ψ}g - X/τ and τ levi(-log τ)(g) = -levi τ(g)+|X|²/τ. The two terms |X|²/τ cancel.

*Proof.* As in `ThreeWeight.lean` with W = 0. ψ = γ∘Ψ, χ = r∘Ψ; φ₁ = χ-ψ ≥ 0, φ₂ = χ, φ₃ = χ+ψ; ramps with `b` = 2M.
1. α a test form of degree q+1, g its projection on the closed forms of L²(e^{-φ₂}) (`exists_projected_closed_form`): ∂̄g = 0, ϑ_{φ₂}g = h := ϑ_{φ₂}α weakly.
2. `hasWeakDelBarAdjOn_add_weight` with φ₂ and ψ-log τ: ϑ_Φ g = h+Y-X/τ, Y = (∂ψ)⌟g. `cutoff_compound_hormander_estimate` with the weight Φ and the cut-offs η_m:
 ∫η_m² τ levi Φ(g) e^{-φ₃} ≤ (1+e)∫η_m²τ|h+Y-X/τ|²e^{-φ₃} + C_e sup τ (m+1)^{-1}‖g‖²_{φ₂}.
3. Pointwise |X/τ-w|² ≤ (1+τ/A)|X|²/τ²+(1+A/τ)|w|², so τ|h+Y-X/τ|² ≤ |X|²/τ+|X|²/A+(τ+A)|h+Y|², and |h+Y|² ≤ 2|h|²+2|Y|².
 Σ_K|Y_K|² ≤ |∂ψ|²|g|²_sl, and (1+e)·2(τ+A)|∂ψ|² ≤ 4Mτ|∂ψ|² ≤ τ r'(Ψ): absorbed by τ levi χ ≥ τ r'(Ψ)|g|²_sl. By (a) the X-terms are absorbed. Let m → ∞, then e → 0:
 c∫|g|²_sl e^{-φ₃} ≤ 2∫(τ+A)|h|²e^{-φ₃} = 2∫(τ+A)|e^{-ψ}h|²e^{-φ₁}.
4. |(F,α)_{φ₂}| = |(F,g)_{φ₂}| ≤ (∫|F|²e^{-φ₁})^{1/2}(∫|g|²e^{-φ₃})^{1/2} ≤ ‖F‖((2/c)∫(τ+A)|e^{-ψ}h|²e^{-φ₁})^{1/2}. Riesz for α ↦ (τ+A)^{1/2}e^{-ψ}h: a solution u_k = (τ+A)^{1/2}x with ∫|u_k|²(τ+A)^{-1}e^{-φ₁} ≤ (2/c)‖F‖².
 φ₁ = 0 on {Ψ ≤ k}; k → ∞ by `exists_isWeakDbar_of_forall_nat` with the weight log(τ+A). ∎

Use: U = D (s = 0) in B1, U = U_s with 2s in place of ε in B2. Without an extra uniformity argument the constant is the same.
The existing Donnelly–Fefferman lemma does not give this: with κ constant it loses a factor (T/ε)^{1-κ}, and κ → 1 or κ = κ(z) in the choices I tried loses powers of log(1/ε). The twist (the terms -levi τ and A) is needed.

## 3. What was checked, and how
By hand: every inequality of A1, A2, B1–B3 and of section 2. Scripts in `scratch/rv17/` (logs beside them; each under a minute):
- `signs.py` (exact rational arithmetic, `sgn`, `wedge`, `contract`, `dbar` of Defs.lean, ball, n = 1,2,3, all degrees): Stokes formula of B1, `IsWeakDbarB u (∂̄u)`, the identity of B1 with ε = 1 and sign +,
 ∫θ∧∂̄u∧K dσ = 0 for closed K, the twisted identity. All hold. In the Stokes test 3 of 9 (n = 2) and 6 of 12 (n = 3) cases have a non-zero side (n = 1: θ∧F = 0 always); the closed-K test fails for non-closed K in 10 of 12 cases, as it should.
- `e0_ball.py`: E(0) on the ball, n = 1,2,3, blocks g(|z|²)H_{p,q} (all p, q used, up to 200), modulo holomorphic functions for q = 0, ε from 0.3 to 10⁻⁴: sup of ε^{-1}∫_{t<ε}|v|²/∫|∂̄v|² ≤ 1.0005, attained at z̄_1 (exact value there 1-O(ε)). With the weight 1/(τ+A), A = 4(t+ε)²/ε,
 the sup is ≤ 0.218; the estimate with that A predicts ≤ 1/c = 1. (A first version lost the constants by ill-conditioning; there is now a self-test with v = z̄_1.)
- `step2_exact.py`: the result of Step 2 on the ball. For v = g(|z|²)H_{p,q} there is an exact identity (integration by parts; confirmed on the matrices to 10⁻⁸):
 ∫t^{1+a}|∂v|²-∫t^{1+a}|∂̄v|² = (1+a)(p-q)∫t^a|v|². So R = (∫t^{1+a}|∇v|²+∫t^a|v|²)/∫|∂̄v|² is ≤ 2 for q > p, and only p ≥ q needs the minimality of v_a. For p ≥ q (p up to 5000, q up to 200, n = 1,2,3)
 the computed sup of R is 1.96 (region |z|² ≥ 0.02), for all a from 1 to 0.003: uniform as a → 0 and in p.
 (`step2_ball.py`, `step2_large.py` are superseded: their values of R up to 3.45 for large p+q are round-off and violate the identity. They are kept only for ∫t^{a-1}|v_a|², which grows as a → 0, as the text says.)
- `twisted_pointwise.py`: (a), (b) and τ+A ≤ 35ε on a grid, ε from 10⁻⁸ to 0.5.

Not tested numerically: E(q) for q ≥ 1, domains other than the ball, the three-weight limits (by hand only).
Known facts. *Degree n-1*: with θ∧f = dz̄_1∧…∧dz̄_n, ∫θ∧f∧1 dσ ≠ 0, so exactness fails there; the proof stops at the right place, since K has degree 0 and is not ∂̄-exact. (N-122 is about solvability in the ball, not about this failure; N-16 is the
right reference for n = 2.) *n = 2*: p = 1 needs only E(0) and f ⟂ Ker ∂̄_b*. *Rossi's example*: not contradicted; E is an estimate on a Stein domain of ℂⁿ bounded by ∂D, and Rossi's structures bound no such domain. *Sphere*: the
eigenvalue of ∂̄_b*∂̄_b on H_{p,q} is comparable to q(p+n-1), with a gap for n ≥ 2, consistent with closed range.

## 4. Cost in Lean (rough; new or changed lines)

**Part A by section 2: about 900–1500 lines.** Hardest first.
| Lemma | Lines | Help from the library |
|---|---|---|
| A1′ twisted three-weight curvature estimate (steps 1–3) | 350–600 | `compound_three_weight_curvature_est_of_nonneg` (1060 lines). 350–600 counts a generalization in place by τ, A; a changed copy adds about 1000 more, `cutoff_compound_hormander_estimate`, `hasWeakDelBarAdjOn_add_weight` |
| A2′ assembly for one k, change of measure, k → ∞ (step 4) | 300–500 | `exists_ramps` (the parameter b is there), `exists_projected_closed_form`, `exists_representative`, `exists_isWeakDbar_of_forall_nat`, `hasWeakDelBarFormOn_of_pairing` |
| A3′ pointwise: Levi form of -log τ and of k(-ρ), (a), (b) | 150–250 | `levi_logWeight`, `contract_eq_sum_slice`, `sum_normSq_slice`, `dzbar_ofReal_comp` |
| A4′ E(q) on U_s with the constant 70/c | 100–150 | `exists_isPshExhaustion_sublevel` |

**Part A as the author wrote it: about 2400–3700 lines.** Step 0 (mollification with variable radius) 500–800; A1 with ∂̄g ≠ 0 and unbounded φ₂ 500–800; Steps 1–2 500–700; minimal solution with F3 (i)–(iii) 350–500; Step 3 300–450; explicit constants on U_s 200–300; a → 0 100–150.

**Part B (common): about 1400–2100 lines.**
| Lemma | Lines | Help |
|---|---|---|
| B1 (F9), with weak limits and Riesz | 300–400 | `weak_integral_mul_cutoff`, `tendsto_shell_bdryMeasure`, `exists_volume_shell_le`, `exists_riesz` (two are private) |
| K closed near D̄, K = ∂̄w, cut-offs (F7), ω*χ → ω | 250–350 | `dbar_moll_eq` and `Adjoint/Mollify.lean`, `exists_isWeakDbar_of_levi` |
| trace bound (F8) | 200–300 | `integral_bdryMeasure_mul_dbarRho`, `norm_integral_smul_sq_le` |
| ℓ(K) = 0 in both cases, s by Riesz (F6) | 200–300 | `exists_projB`, `Boundary/Space.lean`; closedness of the kernel of a functional |
| F by Riesz, coefficients of complementary degree, signs | 200–250 | `exists_riesz_pi`, `sum_sum_compl_insert` |
| N, U_s, |∂D| = 0, ∂̄ω on U_s (F1) | 150–250 | compactness lemmas of `Adjoint` |
| degrees, `SolvableB` (F10) | 120–200 | `degPart` lemmas |

Total: **2300–3600 lines with section 2 (about 1000 more if the PaperLib theorem is copied and not generalized), 3800–5800 without.**
Order of work: first state and prove A3′ and A1′ (this is where a mistake in section 2 would show), then E, then B. Have section 2 refereed by someone else before the Lean, as was done here for part A.
