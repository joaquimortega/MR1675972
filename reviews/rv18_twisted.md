# rv18: second review of Theorem T (section 2 of `rv17_M15_paper.md`), the twisted Morrey-Kohn estimate

## Verdict
**Correct.** Every step holds, for all degrees q ≥ 0, with the constants 2/c and 70/c as stated, on D and on U_s. It gives exactly the pinned `exists_isWeakDbar_shell`.
**Blockers: none. Majors: one, about the library and not about the mathematics (G1).** The other findings are minor: details that the text leaves out, and two simplifications.
Recommended (τ, A): **exponential**, a third choice (section 3). The rational choice is also correct; the choice matters only in `Twist.lean`.

Independent referee, 25 December 2026. Read: rv17 section 2 and F1, the paper proof, `M15_RULES.md`, `Defs.lean`, `Solvability/{Curvature,ThreeWeight,Hormander}.lean`, the quoted PaperLib statements
(for `compound_three_weight_curvature_est_of_nonneg` also the proof). No Lean was written or compiled.

## 1. Findings

**G1 (major for the Lean plan, mathematics not affected). `exists_representative` cannot be used as it is.** rv17 (table, A2′) lists it as help. It is private and takes a `Data U Ψ W H vt q`, which contains `sq_le : |⟨vt,g⟩|² ≤ H·curv W g`.
With W = 0 the right side is 0, so `Data` forces vt = 0; and its weights W+r∘Ψ±γ∘Ψ have no place for the factor τ+A. The same holds for `norm_pairing_le`, `memLp_data`, `memLp_theta`, `exists_pairing_map`.
*Repair.* State the duality step again for two arbitrary weights φ (class C²) and φ₁ (continuous) on U: test with e^{-(φ-φ₁)}ϑ_φα in L²(e^{-φ₁}). The proof is the old one; it uses only (φ-φ₁)+φ₁ = φ.
Then the twist needs no change of unknown u = (τ+A)^{1/2}x: take φ = χ and **φ₁ = χ-ψ+log(τ+A)**, because ‖e^{-(φ-φ₁)}ϑ_χα‖²_{φ₁} = ∫|ϑ_χα|²e^{-(2φ-φ₁)} = ∫(τ+A)|ϑ_χα|²e^{-(χ+ψ)}.
`exists_riesz_pi`, `theta_properties`, `hasWeakDelBarFormOn_of_pairing`, `exists_cutoff_seq`, `exists_ramps`, `integrableOn_conj_mul` are private but general enough: make them public. (`Shell.lean` of author A already does the repair this way.)

**G2 (minor, simplification). The limit e → 0 is not needed.** Use |h+Y|² ≤ (3/2)|h|²+3|Y|² instead of 2|h|²+2|Y|². For a FIXED e ≤ 1/3: (1+e)·3/2 ≤ 2 gives the constant 2/c exactly, and (1+e)·3 ≤ 4 keeps the ramps b = 2M.
Another way: keep the factor 2 and accept 2(1+e)/c with a fixed small e; then 70/c needs (τ+A ≤ 34.5ε on the strip) e ≤ 1/69. Both are right.

**G3 (minor). T.** The pinned statement allows T < 0 when U = ∅. Then e₀, M of rv17 are meaningless (division by 0 for T = -ε; M can be negative). *Repair:* replace T by max(T,0) before e, M are defined; `hrT` stays true.
If U ≠ ∅, then T > 0 automatically. No relation between T and ε is needed: (a), (b) hold for T < ε and T > ε.

**G4 (minor). Step 2 needs g, θ in UNWEIGHTED L²(V).** g is only in L²(e^{-χ}) and χ is unbounded, so `cutoff_compound_hormander_estimate` cannot be applied on U. *Repair:* apply it on V = {Ψ < m+2}. {Ψ ≤ m+2} is a compact subset of U, so χ, ψ, log τ and their
derivatives are bounded there, g ∈ L²(V), and θ = h+Y-X/τ ∈ L²(V). The theorem asks for Φ ∈ C² only on the open set, so unbounded weights are allowed.

**G5 (minor). Order of the absorption and the limit m → ∞.** *Repair:* absorb pointwise, before integrating (step 3 of section 2). With a cut-off all integrands are integrable by G4. For m → ∞ nothing beyond dominated convergence is needed:
∫|g|²e^{-(χ+ψ)} ≤ ∫|g|²e^{-χ} < ∞ is known beforehand, since ψ ≥ 0; the right side is finite because h = ϑ_χα is continuous with compact support in U and τ+A is continuous.
The boundedness of τ is used once: e^{-Φ}|∇η_m|² = τe^{-ψ}|∇η_m|²e^{-χ} ≤ sup τ·(m+1)^{-1}e^{-χ}. The boundedness of A is used in M and in "u ∈ L²(U)".

**G6 (minor). Order of the choices.** M depends on T and ε, never on k, m, α or F. The order must be: ε, T → τ, A, e, M → level k → ramps with b = 2M → m → ∞ (for each α) → Riesz → k → ∞. The final constant does not contain M, e or T.

**G7 (minor, wording).** "Morrey–Kohn with the weight Φ, times τ": there is no multiplication; e^{-Φ} = τe^{-(χ+ψ)}. The sentence is right in this sense.

**G8 (minor, F1).** For n = 0, ∂N = ∅ and "s0 = min_{∂N} ρ" is not defined: take s0 = 1. The rest of F1 is right. In particular Ψ = -a log(s-ρ) has i∂∂̄Ψ ≥ (ac/T)i∂∂̄|z|², so a ≥ T/c gives the constant 1 that `IsPshExhaustion` requires, and
{z ∈ U_s : Ψ ≤ σ} = {z ∈ N : ρ ≤ s-e^{-σ/a}} is compact. a may depend on s; it does not enter the estimate.

**G9 (minor, evidence). `scratch/rv18/ellipsoid.py` is wrong for modes |m| > 20**; see section 4. Its value 5.2 at m = 300 is a numerical artifact. For larger m the script even "violates" the theorem (10.4 > 2, 137 > 70). With two correct methods the supremum is ≤ 1.

## 2. Clean statement and proof

Notation: |v|² = Σ_J|v_J|², |v|²_sl = Σ_KΣ_j|v_{jK}|² = Σ_J #J|v_J|² (`sum_normSq_slice`), L(φ)(v) = `levi φ z v`, (∂φ⌟v)_K = Σ_j ∂_jφ v_{jK} = `contract (star (dbarRho φ z)) v K`, ϑ_φg = -Σ_j ±(∂_j-∂_jφ)g_{jK} (`weightedDelBarAdj`).

**Twist.** (τ, A; c, e, M, B) on U: τ ∈ C²(U), A continuous, τ > 0, A > 0, τ ≤ B, τ+A ≤ Mτ, 0 < e ≤ 1/3, c > 0, and for z ∈ U and every v
 (a) c|v|²_sl + ((1+e)/A + e/τ)|∂τ⌟v|² ≤ -L(τ)(v).

**Theorem T.** Let U have an `IsPshExhaustion` Ψ and a twist, F ∈ L²(U) closed of degree q+1, q ≥ 0. Then there is u ∈ L²(U) of degree q, ∂̄u = F on U, ∫_U|u|²/(τ+A) ≤ (2/c)∫_U|F|².
U need not be bounded, and nothing is assumed about ∂U.

*Step 1, weights.* Fix k. `exists_ramps` with b = 2M gives γ, r. Put ψ = γ∘Ψ, χ = r∘Ψ. On U: 0 ≤ ψ ≤ χ; both are 0 on {Ψ ≤ k}; L(ψ)(v) ≥ 0; L(χ)(v) ≥ r'(Ψ)|v|²_sl ≥ 4M|∂ψ|²|v|²_sl.
The cut-offs η_m satisfy e^{-ψ}Σ_j(|∂_jη_m|²+|∂̄_jη_m|²) ≤ 1/(m+1) for m ≥ k+2. Let Φ = χ+(ψ-log τ) ∈ C²(U), so e^{-Φ} = τe^{-(χ+ψ)}.

*Step 2, projection.* α a C² test form of degree q+1 with compact support in U, h = ϑ_χα. χ ≥ 0, so F ∈ L²(e^{-χ}). `exists_projected_closed_form` (weight χ, closed data F) gives g ∈ L²(e^{-χ}) with ∂̄g = 0, ϑ_χg = h weakly and (F,α)_χ = (F,g)_χ.
`hasWeakDelBarAdjOn_add_weight` with φ = χ and the added weight ψ-log τ gives ϑ_Φg = θ := h+Y-X/τ, where Y = ∂ψ⌟g, X = ∂τ⌟g.

*Step 3, pointwise.* For z ∈ U, all v of degree q+1 and all w of degree q, with Y = ∂ψ⌟v, X = ∂τ⌟v:
 (P) **c|v|²_sl + (1+e)τ|w+Y-X/τ|² ≤ τL(Φ)(v) + 2(τ+A)|w|².**
Proof. L(-log τ)(v) = -L(τ)(v)/τ+|X|²/τ², so τL(Φ)(v) = τL(χ)(v)+τL(ψ)(v)-L(τ)(v)+|X|²/τ.
 With H = w+Y: (τ+A)|H|²+|X|²/τ+|X|²/A-τ|H-X/τ|² = |AH+X|²/A ≥ 0. Hence (1+e)τ|H-X/τ|² ≤ (1+e)(τ+A)|H|²+|X|²/τ+((1+e)/A+e/τ)|X|².
 The first |X|²/τ is the one in τL(Φ): **the two terms cancel exactly.** The last term and c|v|²_sl are ≤ -L(τ)(v) by (a).
 (1+e)(τ+A)|H|² ≤ (1+e)(3/2)(τ+A)|w|²+3(1+e)(τ+A)|Y|² ≤ 2(τ+A)|w|²+4Mτ|∂ψ|²|v|²_sl, by Cauchy–Schwarz for each K, and 4Mτ|∂ψ|²|v|²_sl ≤ τL(χ)(v). ∎
 The inequality also holds for each multi-index K separately (one vector v_{·K}, one number w_K).

*Step 4, a priori estimate.* `cutoff_compound_hormander_estimate` on V = {Ψ < m+2}, weight Φ, β = 0, cut-off η = η_m, and |ηθ-∂η⌟g|² ≤ (1+e)η²|θ|²+(1+1/e)|∂η⌟g|²:
 ∫η²τL(Φ)(g)e^{-(χ+ψ)} ≤ (1+e)∫η²τ|θ|²e^{-(χ+ψ)} + C_{n,e}·B/(m+1)·∫_U|g|²e^{-χ}. With (P) for v = g(z), w = h(z), times η²e^{-(χ+ψ)}:
 c∫η_m²|g|²e^{-(χ+ψ)} ≤ 2∫(τ+A)|h|²e^{-(χ+ψ)} + C_{n,e}·B/(m+1)·‖g‖²_χ (|g|² ≤ |g|²_sl because the degree is q+1 ≥ 1). Let m → ∞ (G5):
 (E) **c∫_U|g|²e^{-(χ+ψ)} ≤ 2∫_U(τ+A)|ϑ_χα|²e^{-(χ+ψ)}.**
 No sign problem in degree q = 0 (curvature is evaluated on g, of degree 1), none for q+1 = n (the ∂̄ term is absent).

*Step 5, duality.* χ+ψ ≤ 2χ, so |(F,α)_χ| = |(F,g)_χ| ≤ ‖F‖(∫|g|²e^{-2χ})^{1/2} ≤ ‖F‖(∫|g|²e^{-(χ+ψ)})^{1/2} ≤ (2/c)^{1/2}‖F‖·(∫(τ+A)|ϑ_χα|²e^{-(χ+ψ)})^{1/2}.
 With φ₁ = χ-ψ+log(τ+A) the last factor is the norm of e^{-(χ-φ₁)}ϑ_χα in L²(e^{-φ₁}). Riesz (G1): u_k with ∫_U|u_k|²e^{-φ₁} ≤ (2/c)‖F‖² and (u_k,ϑ_χα)_χ = (F,α)_χ for all α. This is ∂̄u_k = F on ALL of U, for q = 0 too: test with
 α = e^{χ}η̄ dz̄_I (`hasWeakDelBarFormOn_of_pairing`; this is why χ must be C²).

*Step 6, k → ∞.* On V_k = {Ψ < k}: φ₁ = log(τ+A), so ∫_{V_k}|u_k|²/(τ+A) ≤ (2/c)‖F‖². `exists_isWeakDbar_of_forall_nat` with the weight log(τ+A), continuous on U, gives u. Since τ+A ≤ MB on U, u ∈ L²(U). ∎

**E(q).** If τ+A ≤ Cε on {t < ε}, then ∫_{t<ε}|u|² ≤ (2C/c)ε∫|F|². C = 35: 70/c. C = 25 (section 3): 50/c.

**The pinned statement.** r = ρ or ρ-s; {z ∈ U | -ε < r z} = {t < ε}; `70 / c * ε` parses as (70/c)ε. All its hypotheses are used, and no other is needed. Special cases:
- `hcr` quantifies over v of all degrees. On degree 0 both sides are 0; for mixed v both sides are sums over the degrees. It is what `exists_le_levi` provides, and it implies the inequality for one vector.
- U = ∅: G3; all integrals are 0. q+1 > n (in particular n = 0): F = 0 by `IsDegree`, the index sets of length q+1 are empty, and u = 0 is a solution. The general proof also covers these cases.
- `IsWeakDbar` asks all J: for #J ≠ q+1 both sides are 0 if u and F have exact degrees (cut u with `degPart`, as in `Hormander.lean`).
- Regularity: r ∈ C²(U) is enough (Φ must be C²). C^∞ is assumed, more than enough.

**The "Use" paragraph is right.** U_s with 2s in place of ε: the shell is {-s < ρ < s} in N, and s^{-1}∫|v_s|² ≤ (140/c)∫_{U_s}|F|², c the constant of F1 on N̄, the same for all s. T enters only through M, e, B.
The last remark there (the Donnelly–Fefferman lemma is not enough) was not checked; nothing rests on it.

**Quoted library statements** (hypotheses compared one by one)
| Statement | Enough? |
|---|---|
| `cutoff_compound_hormander_estimate` | yes, on V (G4): Φ C² on V, g, β, θ ∈ L²(V), all q, constant 1 |
| `hasWeakDelBarAdjOn_add_weight` | yes: old weight continuous, added weight C² on U, sign +∂ψ⌟g |
| `exists_projected_closed_form` | yes: weight C² on U, may be unbounded; F closed in L²(e^{-χ}) |
| `exists_ramps` | yes: b ≥ 0 arbitrary, `2b·|∂ψ|² ≤ r'(Ψ)` |
| `exists_representative` | **no** (G1) |
| `exists_isWeakDbar_of_forall_nat` | yes: weight only continuous on U |
| `compound_three_weight_curvature_est_of_nonneg` | no: it needs L(ρt) ≥ 0 and has the same weight for projection and curvature. Model for the proof only; with (P) its absorption term `AbsTerm` disappears |

## 3. The choice of (τ, A)

t = -r ∈ (0,T], T ≥ 0, s = t+ε, x = e^{-t/ε} = exp(r/ε), θ = ∂̄r.
| | logarithmic (rv17) | rational (`tw.py`) | **exponential** |
|---|---|---|---|
| τ | s+ε log(1+t/ε) | s+ε-ε²/s | **t+ε(2-x)** |
| k′ | 1+ε/s | 1+ε²/s² | **1+x** |
| -k″ | ε/s² | 2ε²/s³ | **x/ε** |
| A | 8s²/ε | 4s³/ε² | **8ε/x** |
| e | ε²/(16(T+ε)²) | ε²/(8(T+ε)²) | **e^{-T/ε}/9** |
| M | 1+8(T+ε)/ε | 1+4(T+ε)²/ε² | **1+8e^{T/ε}** |
| B | 2T+ε | T+2ε | **T+2ε** |
| τ+A on t < ε | ≤ 35ε | ≤ 34.5ε | **≤ 25ε** |
| constant of E(q) | 70/c | 69/c | **50/c** |

In all three k′ ∈ [1,2] and k′²/A ≤ 4/A = -k″/2. All three are correct with the pinned 70/c.
**Recommended: exponential.** The functions are smooth on all of ℝ and involve no denominator t+ε, so derivatives need no side condition; the curvature inequality is linear in x and e; the constant is better.
What is lost: M and 1/(τ+A) are exponentially large/small far from the boundary. This is harmless: M is not in the result, and part B uses only the shell and the qualitative u ∈ L²(U).
The gain is modest: an estimate of 30–60 lines, only in `Twist.lean`, not tested in Lean. Author A has the rational choice, which is right; keeping it breaks nothing.

**Exact facts for the exponential choice, with proofs.** κ(y) = -y+ε(2-exp(y/ε)); **τ = κ∘r, A = 8ε exp(-r/ε), e = exp(-T/ε)/9, M = 1+8exp(T/ε), B = T+2ε**, ε > 0, T ≥ 0, -T ≤ r < 0. Let x₀ = exp(-T/ε); then 0 < x₀ ≤ x < 1.
1. κ′(y) = -(1+exp(y/ε)), κ″(y) = -exp(y/ε)/ε for all y ∈ ℝ; τ ∈ C²(U), A continuous (as r is).
2. ε ≤ τ ≤ T+2ε: 1 ≤ 2-x ≤ 2 and 0 < t ≤ T.
3. A > 0 and τ+A ≤ Mτ: A = 8ε/x ≤ (8/x₀)ε ≤ (8/x₀)τ.
4. 0 < e ≤ 1/9, because x₀ ≤ 1 (here T ≥ 0 is used).
5. If -ε < r: x > e^{-1}, so A < 8·2.7183ε < 22ε and τ < ε+2ε. Hence τ+A ≤ 25ε.
6. Scalar inequality: (1+x)²((1+e)/A+e/τ) ≤ x/ε. *Proof.* (1+x)² ≤ 4, τ ≥ ε: the left side is ≤ ((1+e)x/2+4e)/ε. As x ≤ 1, (1+e)x/2+4e ≤ x/2+(9/2)e = x/2+x₀/2 ≤ x.
7. Curvature (a). By the chain rule L(κ∘r)(v) = κ′(r)L(r)(v)+κ″(r)|∂r⌟v|² and ∂τ⌟v = κ′(r)∂r⌟v. So -L(τ)(v) = (1+x)L(r)(v)+(x/ε)|∂r⌟v|² and |∂τ⌟v|² = (1+x)²|∂r⌟v|².
 L(r)(v) ≥ c|v|²_sl ≥ 0 gives (1+x)L(r)(v) ≥ c|v|²_sl, and 6 gives (x/ε)|∂r⌟v|² ≥ ((1+e)/A+e/τ)|∂τ⌟v|². Add. ∎
With the factor 2(1+e)/c of author A's `exists_isWeakDbar_twisted` the constant is 2·(10/9)·25 = 55.6 ≤ 70. The chain rule is `TauCeti.leviForm_scalar_comp_apply` for any choice; -log τ is `levi_logWeight` with ρ := -τ, a := 1.

**Facts for the rational choice as in `Twist.lean`** (e = ε²/(128(T+ε)²)), in case it is kept. With y = ε/s ∈ [ε/(T+ε),1]: k′ = 1+y², -k″ = 2y³/ε, A = 4ε/y³, τ ≥ s = ε/y.
 k′²((1+e)/A+e/τ) ≤ ((1+e)y³+4ey)/ε ≤ 2y³/ε ⟺ e(1+4/y²) ≤ 1, true since e ≤ y²/128 ≤ 1/128. On t ≤ ε: τ ≤ 5ε/2, A ≤ 32ε, sum 69ε/2, and 69(1+1/128) = 69.54 ≤ 70.
 I read the statements of `Twist.lean`, `TwistedThreeWeight.lean`, `Shell.lean` (state of today) only to compare them with this section: the twist, `twist_scalar_ineq`, `twisted_apriori`, the weight in `norm_pairing_data_le` and the final constant agree. This is not a review of those files.

## 4. What was checked, and how

**By hand:** every line of rv17 section 2, F1, the proof in section 2 above, the table of section 3, the hypotheses of the quoted statements.

**New scripts** (`scratch/rv18/`, logs beside them; each under a minute):
- `algebra.py` (sympy, exact): L(-log τ), ϑ_{φ-log τ}, the formulas for L(τ) and X for the three choices, the square |AH+X|²/A. All true.
- `twist3.py`: derivatives exact; k′ ≥ 1, (a), (b), bound of τ, bound on the strip for the three choices on a grid, T/ε from 1/50 to 300. All hold.
- `psd.py`: (P) as a Hermitian form in (v,w), built from the definitions, with the fixed e and without the factor (1+e) on the right (G2). n ≤ 4, all q < n: smallest eigenvalue ≥ 0 in 3×8000 cases. The controls k″ → -k″, A/8, e = 1, r′ = 0 all fail as they should.
 The control X → -X does not fail: the estimate uses only |X|, so a sign error in X could not make it false.
- `ball_apriori.py`: c(q+1)∫|g|² ≤ ∫τ|∂̄g|²+∫(τ+A)|ϑg|² on the ball for polynomial forms with ∂ρ⌟g = 0 on the sphere, **n = 1,2,3 and all q** (E(1) for n = 3 had never been tested), ε = 0.3, 0.03, 0.003, log and exp.
 Smallest ratio 1.53 (must be ≥ 1), at n = 3, q = 1. With A = 0 it falls to 0.23–0.37 at ε = 0.003, so A is really needed and the test can fail.
- `edge2.py`: the large modes of the ellipsoid.

**The run ellipsoid_0.5/eps=0.003: neither growth nor the edge of the list, but an artifact.** For |m| > 20 the mesh in φ ends with one element [6/√m, π/2]; the 4-point rule sees its hat function at a point where it is not small, and gives a false ratio ≈ const/ε
(predicted 5.4, 8.1, 84 for (ε,m) = (0.003,333), (0.0003,333), (0.0003,3333); the old code gives 5.8, 9.1, 88; both meshes agree because this element is never refined). Two correct computations, the same code without the element and an independent Ritz method, agree to 2 %
(b = 1/2, modes (m,0), m up to 10⁴): the supremum depends essentially on εm only: for the strip ≈ 0.95, 0.63, 0.32, 0.10 at εm = 0.1, 1, 3, 10 (bound 70), with the weight 1/(τ+A) at most 0.10 (bound 2); ε = 0.003 and 0.0003 give the same values. No growth.

**Old scripts of this review:**
- accepted: `identity.py` (column ID: error ≤ 2·10⁻⁷, the smallest control 3·10⁻⁴; log with more digits in `identity_sci.log`. Its column INE has ratios of several hundred and shows nothing); `pointwise.py` (superseded by `psd.py`); `tw.py`;
 `disc_fem.py` (n = 1, q = 0, non-radial; margin of a factor 19, but the control A = 0 falls below the bound).
- `ellipsoid.py`: accepted for |m| ≤ 20 and for the column TOP (minimum at m = 0); **rejected** for the column FUN with |m| > 20. A warning was added at the top of the file.

**Not tested numerically:** three-weight limits and duality (by hand only); q ≥ 1 on domains other than the ball, except the top degree on the ellipsoid.
