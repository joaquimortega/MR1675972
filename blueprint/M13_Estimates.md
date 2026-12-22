# M13. Proposition 6.4 and the estimates (6.6)–(6.9) (printed pp. 269–270)

Sections (a)–(c): mathematics, revised after `reviews/rv4_M13.md`. Section (d): the Lean statements and one proof per declaration, for the implementers. The paper gives no proof ("a straight forward estimation, see [4], [5]"; "for the details we refer to [6]",
all unpublished). Everything below is proved from (5.3) and results already in the library. Nothing is missing for the statements (a);
what is *not* claimed is listed in (a.6).

**Notation.** r = 1−|ζ|², s = 1−|z|², A = 1−ζ̄·z, h = ζ−z, t = rs/|A|² (`absASq`), d = √(1−t); dm Lebesgue measure on 𝔹, dσ surface measure on ∂𝔹, dV = Ωⁿ/n! = 2ⁿdm/r (the 2ⁿ of `weight`).
z∧ is the wedge with Σz_j dz̄_j (up to the library's conjugations), z̄⌟ its Euclidean adjoint, |·|_e the Euclidean norm of the coefficients (dz̄_j has norm 1).

## (a) Statements

### (a.1) The norm
|·| in (6.6)–(6.9) is the norm of Ω. For a (0,q)-form, |v|_z² = B_z(v,v) = s|v|_e² + |z∧v|_e² (`ballInner z v v`; this is `formInner` for Ω⁻¹).
For a (p,q)-form θ = Σθ_{IJ}:
  |θ|_z² = s²|θ|_e² + s(|∂|z|²∧θ|_e² + |∂̄|z|²∧θ|_e²) + |∂|z|²∧∂̄|z|²∧θ|_e²,
the tensor product of the two norms; its square root is equivalent to the display after (6.9). On ∂𝔹 only the last term survives (for p = 0: |z∧v|_e).
In Lean: `CH.pqNrm` (`Estimates/Defs.lean`). It is invariant under `pqConj`.

### (a.2) What is proved
n ≥ 1; C depends on n, α, ℓ only. Every estimate is given with dm; the dV form follows from dV = 2ⁿdm/r; the constants 2ⁿ are absorbed in C, and "=" between a dm and a dV integral below is up to 2ⁿ.

**(6.6′)** Let ℓ > 0 and α > ℓ+1/2 if p = 0, α > ℓ+1 if p ≥ 1. For (p,q)-forms f, q ≥ 1,
  ∫_𝔹 (1−|z|²)^{ℓ−1}|K_αf| dm ≤ C ∫_𝔹 (1−|z|²)^{ℓ−1/2}|f| dm,  that is  **∫(1−|z|²)^ℓ|K_αf|dV ≤ C∫(1−|z|²)^{ℓ+1/2}|f|dV**.
 Version K (kernel): f with coefficients `AEStronglyMeasurable` on 𝔹, K_αf := `opKInt` on coefficients; no other hypothesis (in ℝ≥0∞; if the right side is finite the integral converges absolutely for a.e. z).
 Version S (smooth): f `PQSmooth`, K_αf := `opK α f`.

**(6.6″)** (uniform in ℓ) For δ > 0 there is C = C(n,α,δ) with ℓ∫s^{ℓ−1}|K_αf|dm ≤ C∫r^{ℓ−1/2}|f|dm for all ℓ > 0 with ℓ+1/2+δ ≤ α (p = 0), ℓ+1+δ ≤ α (p ≥ 1). This is what (c.7) uses; it implies (6.6′).

**(6.7′)** Let α > 1/2 if p = 0, α > 1 if p ≥ 1. For f `PQSmooth`, q ≥ 1,
  **∫_{∂𝔹}|K_αf| dσ ≤ C∫_𝔹 (1−|z|²)^{−1/2}|f| dm**  (= C∫(1−|z|²)^{1/2}|f|dV).

**Proposition 6.4′.** Let 1 ≤ q ≤ n and θ a `PQSmooth` (q,q)-form.
 (6.8′) For ℓ > 0 and α > ℓ+1/2 (q = 1), α > ℓ+1 (q ≥ 2):  **∫(1−|z|²)^ℓ|M_αθ|dV ≤ C∫(1−|z|²)^{ℓ+1}|θ|dV**.
 (6.9′) For α > 1/2 (q = 1), α > 1 (q ≥ 2):  **∫_{∂𝔹}|M_αθ|dσ ≤ C∫_𝔹|θ| dm**  (= C∫(1−|z|²)|θ|dV).
θ need not be closed. If dθ = 0, `theorem63_c2` gives i∂∂̄M_αθ = θ, hence for q = 1 the Henkin–Skoda estimate.

### (a.3) "α sufficiently large (depending on ℓ)"
It becomes the explicit ranges above. In (6.7), (6.9) there is no ℓ, and the thresholds 1/2 and 1 do not depend on n.
Sharpness (heuristic plus numerics (b), not a claimed theorem): for f concentrated at ζ → ∂𝔹, K_αf at a fixed distance from ζ is ~ r^{α−1}|f|_e.
For f tangential, |f| ~ |f|_e and (6.6′) fails if α < ℓ+1/2 (n ≥ 2, q ≤ n−1); for f = dζ₁∧(tangential), |f| ~ √r|f|_e and it fails if α < ℓ+1.
For p = 0 and n = 1, or q = n, or f normal, the numerics show the better range α > ℓ (ℓ = 1: growth exponents .216/.216/.212 at α = .8, .020/.016/.013 at α = 1.2 for n = 2 normal, n = 2 top degree, n = 1); not needed and not claimed.

### (a.4) Differences from the print
| Print | Here | Reason |
|---|---|---|
| (6.6) right side (1−\|z\|²)^{ℓ−1/2} | ℓ+1/2, same measure on both sides | with ℓ−1/2 it is true but weaker by a factor 1−\|z\|², and two steps give ℓ−1, not the ℓ+1 of (6.8). It is not a matter of reading dV: the exponent *difference* is the same for dV = Ωⁿ/n! and dm. (The printed exponent is right only with dV on the left and dm on the right, as N-108 notes) |
| (6.7) dV on ∂𝔹, dσ on 𝔹 | interchanged; the measure in 𝔹 is dm | (1.4); scaling (b) |
| (6.8) | as printed. True with dV = Ωⁿ/n! for ℓ > 0, and with dV read as dm for ℓ > −1, α > ℓ+3/2 (q = 1), ℓ+2 (q ≥ 2) | replace ℓ by ℓ+1 |
| (6.9) dV | dm. With dV = Ωⁿ/n! it is a corollary (1 ≤ 1/r), weaker by a factor 1−\|z\|² | scaling |
| commutator ∂\|z\|²∧K_αf − K_α(∂\|ζ\|²∧f) | the *sum* is O(\|ζ−z\|)·kernel | K_α lowers the degree by one: the terms are (−1)^{\|J\|−1}z̄_k and (−1)^{\|J\|}ζ̄_k times the same. The proof below does not need it: the lemma (c.4) plays its role |
| "Proposition 6.5 follows from (6.6) and (6.7)" | Prop. 6.4, from (6.6′) and (6.7′) for (p,q)-forms | needs the (p,q) version with its larger α |
| q unrestricted | q ≥ 1 | M_α is not defined on functions |
| θ not specified | θ smooth up to ∂𝔹 | M_α is defined on 𝓔_{q,q} (pp. 267–268), and 𝓔 is the space of forms smooth up to the boundary (p. 252) |

The printed (6.9) and (6.6) are recorded as corollaries (`proposition64_boundary_printed`, `estimate66_printed`). Their right sides may diverge even for smooth forms (∫|θ|dV if θ is tangential at ∂𝔹; (6.6) for ℓ ≤ 1/2), so with Bochner integrals they need the hypothesis that the right side is integrable.

### (a.5) Euclidean norm
Since |v|_e ≤ s^{−1/2}|v|_z and |f|_ζ ≤ |f|_e for (0,q)-forms, (6.6′) with ℓ+1/2 in place of ℓ gives ∫s^ℓ|K_αf|_e dm ≤ C∫r^ℓ|f|_e dm (ℓ > −1/2, α > ℓ+1).
So the printed (6.6) is not the natural estimate for the Euclidean norm either.

### (a.6) Not claimed
* Sharpness of the α-ranges as a theorem; for M_α with q ≥ 2 I do not know whether ℓ+1 can be replaced by ℓ+1/2.
* (6.8′) for θ that is not `PQSmooth`. (Version K of (6.6′) applied twice would give it for the iterated kernel integral, but needs measurability of z ↦ `opKInt α f J z`.)
* (6.7′), (6.9′) for forms that are not smooth up to ∂𝔹: the boundary value then needs a definition the paper does not give. See (c.9) for what follows for smooth θ in the open ball.

## (b) Tests
Scripts in `scratch/E13/` (gitignored): `lib.py`, `t1_identities.py` (4 s), `t2_thresholds.py` (40 s), `t3_M.py` (45 s), `t4_series.py` (35 s).

**(b.1) Scaling by hand.** Take f supported in {d(·,ζ) < ½}, r = r(ζ). There s ~ |A| ~ r, volume (dm) ~ r^{n+1}, and the kernel, as an operator from |·|_ζ to |·|_z, is
~ r^{α−1}·r^{1/2−n−α}d^{1−2n}. Hence |K_αf| ~ r^{−n−1/2}‖f‖_{L¹(dm)} on a set of measure r^{n+1}, and ∫s^{ℓ−1}|K_αf|dm ~ r^{ℓ−1}r^{1/2}‖f‖: gain 1/2, i.e. ℓ−1 → ℓ−1/2.
On ∂𝔹 a cap of measure rⁿ instead of r^{n+1}: ∫|K_αf|dσ ~ r^{−1/2}‖f‖. Two steps: ℓ−1 → ℓ for M_α, and (6.9): −1/2+1/2 = 0, i.e. ∫|θ|dm.

**(b.2) (6.6′), (6.7′).** For p,q fixed the best constant is the supremum over point masses f = f₀δ_ζ. Ratio left/right for 1−|ζ|² = 10^{−2},…,10^{−6}, multiscale importance sampling
(relative error ≤ 1%); "growth" is the exponent of 1/r between the last two values, "predicted" is (threshold−α)₊.

| case (n = 2) | α | growth | predicted |
|---|---|---|---|
| (0,1), f₀ = dz̄₂, ℓ = 1, threshold 3/2 | 1.0 / 1.2 / 1.4 / 1.7 / 2 / 3 | .498 / .296 / .145 / .015 / .003 / −.003 | .5 / .3 / .1 / 0 / 0 / 0 |
| same, ℓ = 1/2, threshold 1 | .7 / .9 / 1.2 / 2 | .306 / .145 / .019 / −.001 | .3 / .1 / 0 / 0 |
| (1,1), dz₁∧dz̄₂, ℓ = 1, threshold 2 | 1.2 / 1.6 / 1.8 / 2.2 / 3 | .800 / .412 / .213 / .021 / .002 | .8 / .4 / .2 / 0 / 0 |
| (6.7′), dz̄₂, threshold 1/2 | .2 / .35 / .7 / 1.2 / 2 | .307 / .182 / .022 / .001 / −.001 | .3 / .15 / 0 / 0 / 0 |
| (6.7′), dz₁∧dz̄₂, threshold 1 | .4 / .8 / 1.2 / 2 | .603 / .224 / .023 / .001 | .6 / .2 / 0 / 0 |

(near a threshold the convergence is slow, as expected.) With α = 2, ℓ = 1, n = 3 the ratios for J = {2}, {2,3}, {1} are bounded (7.8, 5.2, 4.6). With the printed exponent ℓ−1/2 the ratio would tend to 0 like r.
The first script `t66.py` used a sampler that does not see the region far from ζ; its rows near a threshold are noise and are superseded by `t2_thresholds.py`.

**(b.3) (6.8′), (6.9′), n = 1**, θ a point mass: the kernel of M_α is iRe∫k_α(w,z)·conj k_{α+1}(ζ,w)dm(w). For r = 10^{−1},…,10^{−5}, (α,ℓ) = (1,¼), (2,1), (3,1), (.8,¼):
∫_{∂𝔹}|Mθ|dσ/∫|θ|dm = 1.9–2.3 in all cases, and ∫s^{ℓ−1}|Mθ|dm/∫r^ℓ|θ|dm stays in 3.9–4.6, .89–.97, .49–.78, 3.9–4.6 (Monte Carlo noise, no trend).
For n = 2 the referee computed M_αθ by composition on polynomial forms (`reviews/rv4_M13.md`, C3): (6.8′), (6.9′) hold with ratios between .28 and 1.95. These are single forms, not the supremum.

**(b.4) Lemmas of (c)**, n = 1,2,3, 40000 pairs with r, s down to 10^{−6}, near and far from the diagonal: the identities (c.1) hold to 10^{−15};
sup |h|²/(d²|A|) = 2; sup |ξ∧g|_e/(d|g|_z) = 1; sup |g|_z/((|A|/r)^{1/2}|g|_ζ) = 1.4; the kernel constant of (c.3) is finite (between .06 and 4.7 for α = .3, 1, 2.5).
Integral lemma (c.5), deterministic from the series (`t4_series.py`), r = 10^{−1},…,10^{−4}: r^cI(r) increases to C₀ and stays below it; at 10^{−4} it is 10.35/10.43, 40.70/40.71, 67.8/79.3, 52.61/52.64
for (n,ℓ,c) = (1,1,½), (2,½,1), (2,1,.2), (3,1,1). (The Monte Carlo version in `t1_identities.py` agrees only to a few percent; its error was not estimated and one value, 54.9, lies above C₀ = 52.6 by noise.)

## (c) Proofs
Let q = #J be the degree of the *output*, 0 ≤ q ≤ n−1, M = n−q−1. By `conj_kernelInt`, for ζ ≠ z, `opKInt α f J z` = ∫_𝔹 w_α(ζ) B_ζ(f(ζ), k(e_J)) dm(ζ), w_α = `ballW` ~ r^{α−1}, where for a covector g of degree q
  k(g) = c_I d^{−2n} Ā^{−(α+M)}A^{−(q+1)} [P₁ z∧g − P₂Ā^{−1} ζ∧Vg],  Vg = s g + z∧(z̄⌟g),  P₁ = P_M^{(α−1,−n)}(1−2t), P₂ = P_M^{(α,−n)}(1−2t).
The scalar factor has modulus c_I d^{−2n}|A|^{−(n+α)}. All covectors are arbitrary elements of ℂ^{Finset (Fin n)}; k(g) is linear in g, and forms of mixed degree are sums of at most n+1 pieces, orthogonal for all norms.

**(c.1) Collapse of the bracket.** Put Gg = s g + z̄⌟(z∧g). From z∧(z̄⌟g)+z̄⌟(z∧g) = |z|²g and (z∧)² = (z̄⌟)² = 0:
 (i) B_z(u,g) = ⟨u, Gg⟩_e; (ii) z∧Gg = z∧g [z∧z̄⌟(z∧g) = |z|² z∧g, and s+|z|² = 1]; (iii) V(Gg) = s g
 [V(Gg) = s²g + s(z̄⌟z∧g) + s z∧z̄⌟g + 0 = s(s+|z|²)g]. Hence
  bracket(Gg) = b := P₁ z∧g − (s/Ā)P₂ ζ∧g.

**(c.2) Geometry.** By `norm_sq_sub` and its version with ζ, z exchanged: d²|A|² = s|h|²+|h̄·z|² = r|h|²+|h̄·ζ|². Also |h|² ≤ 2|A|, r ≤ 2|A|, s ≤ 2|A| (`nsq_sub_le`, `one_sub_nsq_le`).
 (i) |h|² ≤ 4d²|A|. If d² ≥ ½: |h|² ≤ 2|A|. If d² < ½: rs = (1−d²)|A|² ≥ |A|²/2, so max(r,s) ≥ |A|/√2 and max(r,s)|h|² ≤ d²|A|².
 (ii) ξ := z−(s/Ā)ζ satisfies Āξ = (Ā−s)z − s h = −(h·z̄)z − s h, because Ā−s = |z|²−ζ·z̄. So
   |ξ∧g|_e ≤ |A|^{−1}(|h·z̄||z∧g|_e + s|h||g|_e) ≤ d|z∧g|_e + d√s|g|_e ≤ √2 d|g|_z.

**(c.3) Kernel bound.** |k(Gg)|_ζ ≤ C|A|^{1/2−n−α}d^{1−2n}|g|_z for ζ ≠ z in 𝔹, C = C(n,α).
 P₁, P₂ are polynomials in t ∈ [0,1] with P₁ = P₂ − (1−t)E(t), E a polynomial (`Kernel.jacobiAt_prev`), so |P_i| ≤ C, |P₁−P₂| ≤ C(1−t) = Cd² ≤ Cd.
 b = (P₁−P₂)z∧g + P₂ ξ∧g, so |b|_e ≤ Cd|g|_z by (c.2)(ii), and √r|b|_e ≤ C d|A|^{1/2}|g|_z.
 ζ∧b = P₁ ζ∧z∧g = P₁ h∧z∧g, so |ζ∧b|_e ≤ C|h||z∧g|_e ≤ C d|A|^{1/2}|g|_z by (c.2)(i). Add the squares and multiply by the scalar factor. ∎
 (Exchanging the sum over J with the integral needs each component integrable; G is invertible for |z| < 1, so this holds when the majorant in (1) is finite. If it is infinite there is nothing to prove. In Lean the duality is used pointwise in ζ, before integration, and Minkowski's inequality for the norm at z replaces this remark: `exists_nrm_kVec_le`, `ofReal_sqrt_pqNrmSq_integral_le`.)
 (The bound is for the sum of the three terms of (5.3); the terms with z∧ and ζ∧ alone exceed it by a factor 1/d. For J = univ, `opKInt` is 0 by definition; q ≤ n−1 is used.)
 By duality: if u(z) = ∫w_αB_ζ(F(ζ),k(e_J))dm, then |u(z)|_z² = ⟨u,Gu⟩_e = ∫w_αB_ζ(F, k(Gu(z)))dm, and Cauchy–Schwarz for B_ζ gives
  **|u(z)|_z ≤ C∫_𝔹 r^{α−1}|A|^{1/2−n−α}d^{1−2n}|F(ζ)|_ζ dm(ζ).**  (1)

**(c.4) Transport of the dz_I-part** (instead of the paper's "commutator"). For a covector g: |g|_z ≤ (6|A|/r)^{1/2}|g|_ζ.
 |z∧g|_e² ≤ 2|ζ∧g|_e²+2|h|²|g|_e², so |g|_z² ≤ (s+2|h|²)|g|_e²+2|ζ∧g|_e² ≤ (6|A|/r)·r|g|_e² + 2|ζ∧g|_e², and 2 ≤ 4|A|/r.
 For a (p,q)-form f, u = K_αf (coefficientwise in I): with E_zf the family (√s f_I)_I together with ((∂|z|²∧f)_I)_I (the coefficients of ∂|z|² taken at the *output* point),
 |u(z)|_z² is the sum over the at most 2·2ⁿ members v of E_zu(z) of |v|_z², and each member is the integral (1) for the corresponding member of E_zf(ζ), since E_z acts on I only with constants independent of ζ.
 The norm of each member at ζ is at most the tensor norm with the I-part at z and the J-part at ζ, which by the transport (applied in I for each vector of the J-part) is ≤ (6|A|/r)^{1/2}|f(ζ)|_ζ. So
  **|K_αf(z)|_z ≤ C∫_𝔹 r^{α−1−κ}|A|^{1/2+κ−n−α}d^{1−2n}|f(ζ)|_ζ dm(ζ),  κ = 0 if p = 0, κ = 1/2 if p ≥ 1.**  (2)

**(c.5) Integral lemma.** For n ≥ 1, ℓ > 0, c > 0, b := (n+ℓ+c)/2 and ζ ∈ 𝔹,
  I := ∫_𝔹 s^{ℓ−1}|A|^{−(n+ℓ+c)}d^{1−2n}dm(z) ≤ C₀ r^{−c},  C₀ = πⁿ Σ_{k≥0} ((n−½)_k/k!)·Γ(k+ℓ)Γ(k+c)/Γ(k+b)² < ∞.
 No splitting into near and far part and no change of variables:
 1. d^{1−2n} = (1−t)^{−(n−1/2)} = Σ_k ((n−½)_k/k!) t^k, positive terms, t < 1 off z = ζ; t^k = r^ks^k|A|^{−2k}. By Tonelli I = Σ_k ((n−½)_k/k!) r^k I_k, I_k = ∫s^{k+ℓ−1}|A|^{−2(k+b)}dm.
 2. `integral_ball_norm_rpow` with α := k+ℓ, a := k+b: I_k = πⁿΓ(k+ℓ)/Γ(γ) · ₂F₁(a,a;γ;x), γ = n+k+ℓ, x = |ζ|².
 3. ₂F₁(a,a;γ;x) ≤ Γ(γ)Γ(κ')/Γ(a)² (1−x)^{−κ'}, κ' := 2a−γ = k+c > 0. Termwise: the coefficient of x^j/j! on the left is Γ(a+j)²Γ(γ)/(Γ(a)²Γ(γ+j)), on the right Γ(γ)Γ(κ'+j)/Γ(a)², and
   Γ(a+j)² ≤ Γ(γ+j)Γ(κ'+j) by log-convexity (γ+κ' = 2a, `Real.convexOn_log_Gamma`). This replaces Euler's transformation and works for every c > 0.
 4. r^kI_k ≤ πⁿΓ(k+ℓ)Γ(k+c)/Γ(k+b)² · r^{−c}.
 5. Summability: with L = ℓ+c, Γ(k+ℓ)Γ(k+c) ≤ Γ(k)Γ(k+L) for k ≥ 1 (log-convexity again), and Γ(k+a')/(Γ(k)k^{a'}) → 1, so the k-th term is O(k^{(n−3/2)+L−2b}) = O(k^{−3/2}).
 *Uniformity:* for fixed L, C₀ ≤ C(n,L)(1+Γ(ℓ)Γ(c)); so ℓC₀ stays bounded as ℓ → 0.  (3)

**(c.6) (6.6′), version K.** Multiply (2) by s^{ℓ−1}, integrate in z, Tonelli. The inner integral is I with n+ℓ+c = n+α−1/2−κ, i.e. c = α−ℓ−1/2−κ > 0: exactly the stated range. The result is
 r^{α−1−κ}·r^{−(α−ℓ−1/2−κ)} = r^{ℓ−1/2}. ∎ (For a.e. z the integral (1) converges absolutely if the right side is finite; otherwise nothing is claimed.)
 *Version S.* α > 1/2 may be ≤ 1, where `canonical_eq_opKInt` (α > 1) does not apply. Use instead `theorem51_interior` (α > 0): for f_I masked (`mask`, degree 0 removed) and smooth up to ∂𝔹, `opKInt α (mask f_I)` is canonical;
 `isCanonical_opK` says the same of `opK α f I`; `IsCanonical.ae_eq` gives equality a.e., which is all an integral inequality needs. For q ≥ 1 masking does not increase the norm.

**(c.7) (6.7′).** Let u = `opK α f`, smooth on the closed ball (`pqSmooth_opK`). Apply (6.6″) with a fixed δ, multiplied by 2, and let ℓ → 0:
 left: 2ℓ∫(1−|z|²)^{ℓ−1}F dm → ∫_{∂𝔹}F dσ for F continuous on the closed ball (polar coordinates: 2ℓ∫₀¹(1−ρ²)^{ℓ−1}ρ^{2n−1}dρ → 1, the mass concentrating at ρ = 1); F(z) = |u(z)|_z is continuous and on ∂𝔹 it is the norm of (a.1);
 right: by (3) the constants ℓC stay bounded (c → α−1/2−κ > 0, L fixed), and ∫r^{ℓ−1/2}|f|dm ≤ ∫r^{−1/2}|f|dm. ∎
 So neither (5.2), `wedge_boundary_eq`, nor a Forelli–Rudin estimate on the sphere is needed.

**(c.8) Proposition 6.4′.** M_α = (i/2)(K̄_αK_{α+1} − K_αK̄_{α+1}) (`opMdd`), and |`pqConj` f| = |f|, so by K̄f = conj K(f̄) it suffices to treat K̄_αK_{α+1}; the other term is the same for θ̄.
 g = K_{α+1}θ is a `PQSmooth` (q,q−1)-form; ḡ is a (q−1,q)-form, so for the outer operator p = q−1: κ = 0 if q = 1, κ = 1/2 if q ≥ 2. For the inner one p = q ≥ 1, κ = 1/2.
 (6.8′): ∫s^{ℓ−1}|K̄_αg|dm ≤ C∫s^{ℓ−1/2}|g|dm [α > ℓ+1/2+κ] ≤ C∫s^ℓ|θ|dm [(6.6′) for α+1 at ℓ+1/2: α+1 > ℓ+1/2+1]. The second condition is implied by the first.
 (6.9′): ∫_{∂𝔹}|K̄_αg|dσ ≤ C∫s^{−1/2}|g|dm [(6.7′): α > 1/2+κ] ≤ C∫|θ|dm [(6.6′) for α+1 at ℓ = 1/2: α+1 > 3/2]. ∎

**(c.9) Regularity of the solution.** For θ `PQSmooth`, `pqSmooth_opK` gives K_{α+1}θ and M_αθ smooth up to ∂𝔹; the composition, the boundary values and i∂∂̄M_αθ = θ (dθ = 0, q ≥ 1, `theorem63_c2`) are literal. **No regularization is used.**
 For θ closed, smooth only in the open ball, ∫|θ|dm < ∞, let θ_ρ be the pull-back of θ under z ↦ ρz, ρ < 1. It is `PQSmooth`, closed, and ∫|θ_ρ|dm ≤ ρ^{−2n}∫|θ|dm (coefficients ρ^{2q}θ_{IJ}(ρz); 1−|z|² ≤ 1−|ρz|²,
 z∧ = ρ^{−1}(ρz)∧, so |θ(ρz)|_z ≤ ρ^{−2}|θ(ρz)|_{ρz}). Hence ∫_{∂𝔹}|M_αθ_ρ|dσ ≤ C∫|θ|dm uniformly in ρ → 1, with i∂∂̄M_αθ_ρ = θ_ρ. To pass to a single solution on 𝔹 one still needs the limit ρ → 1
 (composing version K of (6.6′) twice gives convergence in weighted L¹ for α large) and a definition of the boundary norm of the limit. This is an optional corollary, not part of Prop. 6.4, which is an a-priori estimate for the operator.

## (d) Lean: scaffold and tasks

The scaffold is in `CanonicalHomotopy/Estimates/`; it builds, with `sorry` where the table says so. `Defs.lean` (imports `CanonicalHomotopy.Defs` only) has the definitions of the main statements, `Basic.lean` the auxiliary ones. Neither may be changed by T1–T6, nor may any statement: if one is wrong or inconvenient, report it. Private helpers are free.
| Task | File | Uses the statements of | `sorry` | Lines (guess) | Model |
|---|---|---|---|---|---|
| T1 | `Norm.lean` | — | 21 | 450 | cheap; H2 and Minkowski need care |
| T2 | `Kernel.lean` | T1 | 9 | 500 | strong for `exists_nrm_brk_le`, `exists_nrm_kVec_le`; rest cheap |
| T3 | `Integral.lean` | — | 9 | 400 | medium |
| T4 | `Sphere.lean` | — | 11 | 350 | medium |
| T5 | `Main.lean` | T1–T4 | 9 | 300 | medium |
| T6a | `Bidegree.lean` | — | 4 | 100 | cheap |
| T6b | `DDbar.lean` | T1, T4, T5, T6a | 3 | 90 | cheap |
All lemmas exist as stubs, so **all tasks can start at once**; each edits its own files only. T5 and T6 are finished (no `sorryAx`) only when T1–T4 are.
All library names below were checked with `#check` or by grep, except where the text says "-type". Build: `scripts/lbuild CanonicalHomotopy.Estimates.<File>`.

### Definitions
```lean
def pqNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) : ℝ :=
  (-rhoBall n z) ^ 2 * ∑ I, ∑ J, ‖F I J‖ ^ 2 +
  -rhoBall n z * (∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (F · J) I‖ ^ 2 +
    ∑ I, ∑ J, ‖wedge z (F I) J‖ ^ 2) +
  ∑ I, ∑ J, ‖wedge (fun j ↦ conj (z j)) (fun I' ↦ wedge z (F I') J) I‖ ^ 2

def pqNrm (f : PQForm n) (z : Fin n → ℂ) : ℝ := √(pqNrmSq z fun I J ↦ f I J z)

def omegaVolume (n : ℕ) : Measure (Fin n → ℂ) :=
  (volume.restrict (dom (rhoBall n))).withDensity fun z ↦ ENNReal.ofReal (2 ^ n / -rhoBall n z)

def sphereMeasure (n : ℕ) : Measure (Fin n → ℂ) :=
  (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map
    fun z ↦ ((√(∑ j, ‖z j‖ ^ 2))⁻¹ : ℝ) • z
```
```lean
def nrmSq (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ :=
  (1 - nsq z) * ∑ J, ‖v J‖ ^ 2 + ∑ J, ‖wedge z v J‖ ^ 2

def nrm (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) : ℝ := √(nrmSq z v)

def mixNrmSq (z ζ : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) : ℝ :=
  (1 - nsq z) * ∑ I, nrmSq ζ (F I) +
    ∑ I, nrmSq ζ fun J ↦ wedge (fun j ↦ conj (z j)) (F · J) I

def kMaj (n : ℕ) (α κ : ℝ) (ζ z : Fin n → ℂ) : ℝ :=
  (1 - nsq ζ) ^ (α - 1 - κ) * ‖1 - bdot ζ z‖ ^ (1 / 2 + κ - n - α) *
    (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)

def kVec (α : ℝ) (f : Form n) (z ζ : Fin n → ℂ) (J : Finset (Fin n)) : ℂ :=
  if J = Finset.univ then 0 else iInt α f z J ζ

def opG (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  ((1 - nsq z : ℝ) : ℂ) • g + contract (fun j ↦ conj (z j)) (wedge z g)
```
`pqNrmSq` is (a.1); `mixNrmSq z ζ` is the tensor norm with the dz_I-part at z and the dz̄_J-part at ζ; `kMaj` is the majorant in (2). The sign of ∂|z|²∧F is fixed as `wedge zb` in I without (−1)^{#J}; norms do not see it.
On ζ = z, `kMaj` is 0 (real `rpow`), harmless because {ζ = z} is a null set for n ≥ 1; hence 0 < n in (2).
### T1. `Norm.lean`
Namespace `CH.Kernel`; `nsq` is `CH.Kernel.nsq` there (`CH.nsq` has the same body; do not mix them). The algebra is in `CH`: `wedge_add`, `wedge_smul`, `smul_wedge`, `add_wedge`,
`contract_add`, `contract_smul`, `contract_wedge`, `contract_self`, `wedge_self`, `wedge_wedge`. In `CH.Kernel`, names like `contract_wedge` also exist: write `CH.contract_wedge` explicitly.
Write s = 1−nsq z, zb = fun j ↦ conj (z j), Fs = Finset (Fin n).
**Two private helpers carry the file.** (H1) `nrmVec z v : EuclideanSpace ℂ (Fs ⊕ Fs)` with entries √s·v J and wedge z v J. For nsq z ≤ 1: ‖nrmVec z v‖² = nrmSq z v (`EuclideanSpace.norm_eq`, `Fintype.sum_sum_type`, `Real.sq_sqrt`), nrmVec is linear in v
(`CH.wedge_add`, `CH.wedge_smul`), and `inner ℂ (nrmVec z w) (nrmVec z v)` = ballInner z v w (`PiLp.inner_apply`; the inner product is conjugate linear in the first argument, hence the exchange).
(H2) `pqVec z : (Fs → Fs → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 4 × Fs × Fs)`, from a linear map by `LinearMap.toContinuousLinearMap`, with entries at (i,I,J): s·F I J; √s·wedge zb (F · J) I; √s·wedge z (F I) J; wedge zb (fun I' ↦ wedge z (F I') J) I.
For nsq z ≤ 1, ‖pqVec z F‖ = √(pqNrmSq z F).
#### `nrmSq_nonneg`
```lean
theorem nrmSq_nonneg (hz : nsq z ≤ 1) (v : Finset (Fin n) → ℂ) : 0 ≤ nrmSq z v
```
Sum of products of nonnegative numbers.
#### `ofReal_nrmSq`
```lean
theorem ofReal_nrmSq (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = ballInner z v v
```
Unfold `ballInner`, `nrmSq`; termwise x·conj x = ‖x‖² (`Complex.mul_conj'`), `push_cast`.
#### `nrmSq_eq_formInner`
```lean
theorem nrmSq_eq_formInner (hz : z ∈ dom (rhoBall n)) (v : Finset (Fin n) → ℂ) :
    (nrmSq z v : ℂ) = formInner (omegaMatrix (rhoBall n) z)⁻¹ v v
```
`ofReal_nrmSq`, then exactly the rewriting in the proof of `density_rhoBall`: `lemma21_inner (isDefining_rhoBall n) hz v v`, then `bigB_rhoBall`, `betaMatrix_rhoBall`, `dbarRho_rhoBall`, `inv_one`, `formInner_one`; the denominator is 1 and −ρ = 1−nsq z (`neg_rhoBall`).
#### `norm_ballInner_le_nrm`
```lean
theorem norm_ballInner_le_nrm (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    ‖ballInner z v w‖ ≤ nrm z v * nrm z w
```
(H1) and `norm_inner_le_norm`.
#### `nrm_add_le`
```lean
theorem nrm_add_le (hz : nsq z ≤ 1) (v w : Finset (Fin n) → ℂ) :
    nrm z (v + w) ≤ nrm z v + nrm z w
```
(H1) and `norm_add_le`.
#### `nrm_smul`
```lean
theorem nrm_smul (c : ℂ) (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    nrm z (c • v) = ‖c‖ * nrm z v
```
`CH.wedge_smul`, `norm_mul`, `mul_pow`, `Finset.mul_sum`: nrmSq z (c•v) = ‖c‖² nrmSq z v. Then `Real.sqrt_mul (sq_nonneg _)`, `Real.sqrt_sq`. No hypothesis on z is needed.
#### `sum_norm_wedge_sq_le`
```lean
theorem sum_norm_wedge_sq_le (a : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge a v J‖ ^ 2 ≤ nsq a * ∑ J, ‖v J‖ ^ 2
```
(`CH.sum_norm_wedge_sq_le` in PolyForms has an additional factor n; it is another lemma.) Σ‖a∧v‖² = Σ (a∧v)_J conj (a∧v)_J = Σ v_J conj((ā⌟(a∧v))_J) by `sum_wedge_mul_conj`. By `CH.contract_wedge`, ā⌟(a∧v) = |a|²v − a∧(ā⌟v), and by `sum_wedge_mul_conj` again (conjugated) Σ v conj(a∧(ā⌟v)) = Σ‖ā⌟v‖². So Σ‖a∧v‖² = nsq a Σ‖v‖² − Σ‖ā⌟v‖².
#### `ballInner_eq_sum_opG`
```lean
theorem ballInner_eq_sum_opG (z : Fin n → ℂ) (u g : Finset (Fin n) → ℂ) :
    ballInner z u g = ∑ J, u J * conj (opG z g J)
```
Second sum of `ballInner`: `sum_wedge_mul_conj z u (wedge z g)` gives Σ u_J conj((z̄⌟(z∧g))_J). The factor s is real, so conj passes. `Finset.mul_sum`, `Finset.sum_add_distrib`.
#### `wedge_opG`
```lean
theorem wedge_opG (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) : wedge z (opG z g) = wedge z g
```
z∧(z̄⌟(z∧g)) = |z|² z∧g: apply `CH.contract_wedge zb z (wedge z g)`, whose left side is 0 by `wedge_self`. Then s+|z|² = 1. The scalar Σ conj z_j·z_j is `bdot_self`.
#### `smul_opG_add_wedge`
```lean
theorem smul_opG_add_wedge (z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    ((1 - nsq z : ℝ) : ℂ) • opG z g + wedge z (contract (fun j ↦ conj (z j)) (opG z g)) =
      ((1 - nsq z : ℝ) : ℂ) • g
```
z̄⌟(Gg) = s z̄⌟g by `contract_self`. So the left side is s²g + s z̄⌟(z∧g) + s z∧(z̄⌟g) = s²g + s|z|²g by `CH.contract_wedge zb z g`, and s²+s|z|² = s.
#### `opG_eq_zero_of_card`
```lean
theorem opG_eq_zero_of_card {q : ℕ} (hg : ∀ J, #J ≠ q → g J = 0) {J : Finset (Fin n)}
    (hJ : #J ≠ q) : opG z g J = 0
```
`Kernel.wedge_eq_zero_of_card` (degree q+1), then `Kernel.contract_eq_zero_of_card` with q+1.
#### `pqNrmSq_eq_mixNrmSq`
```lean
theorem pqNrmSq_eq_mixNrmSq (z : Fin n → ℂ) (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    pqNrmSq z F = mixNrmSq z z F
```
Unfold; −ρ = s. s·Σ_I(sΣ_J‖F_IJ‖²+Σ_J‖(z∧F_I)_J‖²) gives the first and third terms. In Σ_I nrmSq z (J ↦ (∂∧F)_{IJ}) the first part is the second term; the last needs, for each I, J, wedge z (J' ↦ wedge zb (F · J') I) J = wedge zb (I' ↦ wedge z (F I') J) I: unfold both (`wedge`), `Finset.mul_sum`, `Finset.sum_comm`, `ring`.
#### `mixNrmSq_nonneg`
```lean
theorem mixNrmSq_nonneg (hz : nsq z ≤ 1) (hζ : nsq ζ ≤ 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) : 0 ≤ mixNrmSq z ζ F
```
`nrmSq_nonneg`, `Finset.sum_nonneg`.
#### `mixNrmSq_of_eq_zero`
```lean
theorem mixNrmSq_of_eq_zero (hF : ∀ I, I ≠ ∅ → F I = 0) (z ζ : Fin n → ℂ) :
    mixNrmSq z ζ F = nrmSq ζ (F ∅)
```
Σ_I nrmSq ζ (F I) = nrmSq ζ (F ∅) (`Finset.sum_eq_single`; nrmSq ζ 0 = 0). (∂∧F)_{IJ} = Σ_{j∈I} sgn j I·conj z_j·F(I∖j,J) is 0 unless I = {j}, and then conj z_j·F ∅ J (`sgn j {j} = 1`). nrmSq ζ (c•v) = ‖c‖²nrmSq ζ v. The second sum is Σ_j‖z_j‖²·nrmSq ζ (F ∅) (`Finset.sum_subset` to the image of j ↦ {j}, or `Finset.sum_nbij`), and s+nsq z = 1.
#### `pqNrm_pqConj`
```lean
theorem pqNrm_pqConj (f : PQForm n) (z : Fin n → ℂ) : pqNrm (pqConj f) z = pqNrm f z
```
With G I J = (−1)^{#I#J} conj(F J I): wedge zb (G · J) I = (−1)^{(#I−1)#J} conj(wedge z (F J) I), because all I∖j, j ∈ I, have the same cardinality (for I = ∅ both sides are 0); so norms of term 2 and 3 are exchanged, by `Finset.sum_comm`. The same for term 4 with sign (−1)^{(#I−1)(#J−1)} and the exchange of the two wedges proved in `pqNrmSq_eq_mixNrmSq` (make it a lemma). Term 1: `Complex.norm_conj`.
#### `pqNrm_nonneg`
```lean
theorem pqNrm_nonneg (f : PQForm n) (z : Fin n → ℂ) : 0 ≤ pqNrm f z := Real.sqrt_nonneg _
```
Done in the scaffold.
#### `pqNrm_smul`
```lean
theorem pqNrm_smul (c : ℂ) (f : PQForm n) (z : Fin n → ℂ) :
    pqNrm (c • f) z = ‖c‖ * pqNrm f z
```
As `nrm_smul`: `pqNrmSq` is homogeneous of degree 2, for all z.
#### `pqNrm_sub_le`
```lean
theorem pqNrm_sub_le (hz : nsq z ≤ 1) (f f' : PQForm n) :
    pqNrm (f - f') z ≤ pqNrm f z + pqNrm f' z
```
(H2), `map_sub`, `norm_sub_le`.
#### `continuousOn_pqNrm`
```lean
theorem continuousOn_pqNrm (hf : PQSmooth f) : ContinuousOn (pqNrm f) {z | nsq z ≤ 1}
```
`Real.continuous_sqrt.comp_continuousOn`; finite sums and products of z ↦ z j, conj, `rhoBall` and of the f I J, continuous on the set because `(hf I J).continuousOn` and `mem_closure_dom_iff`. After unfolding `wedge`, `fun_prop` with the hypothesis `∀ I J, ContinuousOn (f I J) {z | nsq z ≤ 1}`.
#### `aemeasurable_pqNrm`
```lean
theorem aemeasurable_pqNrm
    (hf : ∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) :
    AEMeasurable (pqNrm f) (volume.restrict (dom (rhoBall n)))
```
Same expression, `AEMeasurable`; use (hf I J).aemeasurable, `Finset.aemeasurable_fun_sum`, `fun_prop`.
#### `integrableOn_rpow_mul_pqNrm`
```lean
theorem integrableOn_rpow_mul_pqNrm {a : ℝ} (ha : -1 < a) (hf : PQSmooth f) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ a * pqNrm f z) (dom (rhoBall n))
```
`integrableOn_ballW_mul (α := a+1)` with F = ofReal ∘ pqNrm f, continuous by the above; take real parts (`Integrable.re`), divide by the constant of `ballW` (positive: `ballC_pos`); (1−nsq z)^{a+1−1} = (−ρ)^a.
#### `ofReal_sqrt_pqNrmSq_integral_le`
```lean
theorem ofReal_sqrt_pqNrmSq_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hz : nsq z < 1) {W : X → Finset (Fin n) → Finset (Fin n) → ℂ}
    (hW : ∀ I J, AEStronglyMeasurable (fun x ↦ W x I J) μ) :
    ENNReal.ofReal √(pqNrmSq z fun I J ↦ ∫ x, W x I J ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal √(pqNrmSq z (W x)) ∂μ
```
If the right side is ∞, `le_top`. Otherwise: s > 0, and ‖W x I J‖ ≤ s^{-1}√(pqNrmSq z (W x)) (first term), so each W · I J is integrable (`hW`, finite `lintegral`: `HasFiniteIntegral`; or `Integrable.mono'` after showing that x ↦ √(pqNrmSq z (W x)) = ‖pqVec z (W x)‖ is a.e. strongly measurable and has finite integral). `Integrable.of_eval` twice; `eval_integral` twice identifies ∫W with the family of integrals. Then `ContinuousLinearMap.integral_comp_comm (pqVec z)`, `eNorm_integral_le_lintegral_eNorm`, `ofReal_norm`.
### T2. `Kernel.lean`
Uses the statements of T1. Throughout nsq ζ, nsq z < 1; A = 1−bdot ζ z ≠ 0 (`re_pos`), r = 1−nsq ζ, s = 1−nsq z, h = ζ−z, d² = 1−absASq ζ z ∈ [0,1].
Private helper: d²|A|² = |A|²−rs = s·nsq h+‖bdot h z‖² (`one_sub_absASq`, `norm_sq_sub`), hence s·nsq h ≤ d²|A|², ‖bdot h z‖ ≤ d|A|; exchanging ζ and z (`norm_one_sub_comm`) r·nsq h ≤ d²|A|².
#### `nsq_sub_le_mul`
```lean
theorem nsq_sub_le_mul (hζ : nsq ζ < 1) (hz : nsq z < 1) :
    nsq (ζ - z) ≤ 4 * (1 - absASq ζ z) * ‖1 - bdot ζ z‖
```
(c.2)(i). Case d² ≥ 1/2: nsq h ≤ 2|A| (`nsq_sub_le`). Case d² < 1/2: rs ≥ |A|²/2, so one of r, s is ≥ |A|/2 (otherwise rs < |A|²/4), and then (|A|/2)nsq h ≤ d²|A|², i.e. nsq h ≤ 2d²|A|.
#### `sum_norm_xi_wedge_sq_le`
```lean
theorem sum_norm_xi_wedge_sq_le (hζ : nsq ζ < 1) (hz : nsq z < 1) (g : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge (z - (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹) • ζ) g J‖ ^ 2 ≤
      2 * (1 - absASq ζ z) * nrmSq z g
```
(c.2)(ii). With Ā = 1−bdot z ζ and ξ the vector in the statement, Āξ = −(bdot z h)•z − s•h: indeed Ā−s = nsq z − bdot z ζ = −bdot z h (`bdot_self`), ζ = z+h. So ξ∧g = −Ā^{-1}(bdot z h • z∧g + s • h∧g) and, by (x+y)² ≤ 2x²+2y², Σ‖ξ∧g‖² ≤ 2|A|^{-2}(‖bdot z h‖²Σ‖z∧g‖² + s² nsq h Σ‖g‖²) (`sum_norm_wedge_sq_le`) ≤ 2d²(Σ‖z∧g‖² + sΣ‖g‖²).
#### `brk`
```lean
noncomputable def brk (α : ℝ) (q : ℕ) (ζ z : Fin n → ℂ) (g : Finset (Fin n) → ℂ) :
    Finset (Fin n) → ℂ :=
  (jacobiAt (n - q - 1) (α - 1) (-n) (absASq ζ z) : ℂ) • wedge z g -
    ((jacobiAt (n - q - 1) α (-n) (absASq ζ z) : ℂ) *
      (((1 - nsq z : ℝ) : ℂ) * (1 - bdot z ζ)⁻¹)) • wedge ζ g
```
Done in the scaffold.
#### `sum_opG_mul_conj_kernelInt`
```lean
theorem sum_opG_mul_conj_kernelInt (hζ : nsq ζ < 1) (hz : nsq z < 1) {q : ℕ}
    {g : Finset (Fin n) → ℂ} (hg : ∀ J, #J ≠ q → g J = 0) (I : Finset (Fin n)) :
    ∑ J, opG z g J * conj (kernelInt α J ζ z I) =
      cInt n α q * (((1 - absASq ζ z) ^ n)⁻¹ : ℝ) * scalarG (expM n α q) (q + 1) z ζ *
        brk α q ζ z g I
```
For J with opG z g J ≠ 0, #J = q (`opG_eq_zero_of_card`); insert `conj_kernelInt α hz hζ.le J I` and take out the factor depending on q only. By linearity ΣJ c_J wedge z (basisForm J) = wedge z c and Σ_J c_J topV z J = s•c + z∧(z̄⌟c) for c = opG z g (`sum_wedge_contract_single`-type: c = Σ_J c_J • basisForm J; `CH.contract_sum`, `wedge_add`, `wedge_smul`). Conclude by `wedge_opG` and `smul_opG_add_wedge`. The identity holds also for ζ = z and for q ≥ n. **The three terms of (5.3) must not be estimated separately**: the first two exceed the bound by a factor 1/d.
#### `exists_abs_jacobi_sub_le`
```lean
theorem exists_abs_jacobi_sub_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ 1 →
    |jacobiAt (n - q - 1) (α - 1) (-n) t| ≤ C ∧ |jacobiAt (n - q - 1) α (-n) t| ≤ C ∧
      |jacobiAt (n - q - 1) (α - 1) (-n) t - jacobiAt (n - q - 1) α (-n) t| ≤ C * (1 - t)
```
`jacobiAt_eq_sum`: a polynomial in t, |·| ≤ Σ_k|jc| on [0,1]. `jacobiAt_prev M α (−n) t`: P₁ = P₂ − (1−t)E(t) with E a polynomial; |E| ≤ Σ|jc| on [0,1]. Take the sum of the three constants.
#### `exists_nrm_brk_le`
```lean
theorem exists_nrm_brk_le (n q : ℕ) (α : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (ζ z : Fin n → ℂ)
    (g : Finset (Fin n) → ℂ), nsq ζ < 1 → nsq z < 1 →
      nrm ζ (brk α q ζ z g) ≤ C * √(1 - absASq ζ z) * √‖1 - bdot ζ z‖ * nrm z g
```
(c.3). brk = (P₁−P₂) z∧g + P₂ ξ∧g with ξ as above. Let a = |A|. Euclidean norm (`norm_add_le` in `EuclideanSpace` or squares with factor 2): Σ‖brk‖² ≤ 2C²d⁴Σ‖z∧g‖² + 2C²·2d²nrmSq z g ≤ 6C²d² nrmSq z g. ζ∧brk = P₁ ζ∧z∧g = P₁ h∧(z∧g) (`wedge_self` twice), Σ‖·‖² ≤ C²·nsq h·Σ‖z∧g‖² ≤ 4C²d²a nrmSq z g. With r ≤ 2a (`one_sub_nsq_le`): nrmSq ζ brk ≤ 16C²d²a nrmSq z g. Constant 4C.
#### `exists_nrm_kVec_le`
```lean
theorem exists_nrm_kVec_le (n : ℕ) (hα : 0 < α) : ∃ C, 0 ≤ C ∧ ∀ (f : Form n)
    (ζ z : Fin n → ℂ), nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
      nrm z (kVec α f z ζ) ≤ C * kMaj n α 0 ζ z * nrm ζ (f · ζ)
```
For q < n let U_q J = kVec α f z ζ J if #J = q, else 0. kVec = Σ_{q<n}U_q (J = univ is the only J with #J = n), so by `nrm_add_le` it is enough to bound each U = U_q. Put g = U, v = (f·ζ). By `ballInner_eq_sum_opG` and `ofReal_nrmSq`, nrmSq z U = ΣJ U_J conj(opG z U J) = `ballW n α ζ`·ballInner ζ v (I ↦ Σ_J opG z U J·conj(kernelInt α J ζ z I)) (`iInt` is conjugate linear in the kernel; only #J = q counts). By `sum_opG_mul_conj_kernelInt`, `norm_ballInner_le_nrm`, `nrm_smul`, `norm_scalarG` (exponent −(expM n α q+(q+1)) = −(n+α)) and `exists_nrm_brk_le`: nrm z U² ≤ c r^{α−1} (d²)^{−n} a^{−(n+α)}·C d a^{1/2}·nrm z U·nrm ζ v. Divide by nrm z U (if it is 0 there is nothing to prove). (d²)^{−n}·d = (d²)^{1/2−n}, d² > 0 because ζ ≠ z (`absASq_lt_one`); a^{−(n+α)+1/2} = a^{1/2+0−n−α}: this is `kMaj n α 0`. The constant is the sum over q < n of Γ(n+α)/(πⁿΓ(α))·|cInt n α q|·4C_q.
#### `mixNrmSq_le`
```lean
theorem mixNrmSq_le (hζ : nsq ζ < 1) (hz : nsq z < 1)
    (F : Finset (Fin n) → Finset (Fin n) → ℂ) :
    mixNrmSq z ζ F ≤ 6 * (‖1 - bdot ζ z‖ / (1 - nsq ζ)) * pqNrmSq ζ F
```
(c.4). With x = |A|/r ≥ 1/2 (`one_sub_nsq_le`). For each J, wedge zb (F·J) I = wedge ζb (F·J) I − wedge (ζb−zb) (F·J) I. The map F ↦ F'_{IJ} commutes with ζ∧ in J, so Σ_I nrmSq ζ((z̄∧F)_I) ≤ 2Σ_I nrmSq ζ((ζ̄∧F)_I) + 2 nsq h Σ_I nrmSq ζ (F I) [apply `sum_norm_wedge_sq_le` in I to each of the vectors F·J and (ζ∧F)·J, exchange the sums]. Hence mix ≤ (s+2nsq h)Σ_I nrmSq ζ(F I) + 2Σ_I nrmSq ζ((ζ̄∧F)_I) with s+2nsq h ≤ 6|A| = 6x·r and 2 ≤ 6x·1 since 6x ≥ 3. By `pqNrmSq_eq_mixNrmSq` the total is ≤ 6x·pqNrmSq ζ F.
#### `exists_sqrt_pqNrmSq_kVec_le`
```lean
theorem exists_sqrt_pqNrmSq_kVec_le (n : ℕ) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) → ∀ ζ z : Fin n → ℂ,
      nsq ζ < 1 → nsq z < 1 → ζ ≠ z →
        √(pqNrmSq z fun I ↦ kVec α (f I) z ζ) ≤ C * kMaj n α κ ζ z * pqNrm f ζ
```
C₀ from `exists_nrm_kVec_le`. The map f ↦ kVec α f z ζ is linear in the value v = f·ζ (`ballInner_add_left`, `ballInner_smul_left`). So with K I = kVec α (f I) z ζ, wedge zb (K · J) I = kVec α (Σ_{j∈I} sgn·conj z_j•f(I∖j)) z ζ J, z fixed. By `pqNrmSq_eq_mixNrmSq`, pqNrmSq z K = sΣ_I nrm z(K I)² + Σ_I nrm z(...)² ≤ (C₀ kMaj₀)²·mixNrmSq z ζ (f··ζ). Case κ = 0: `mixNrmSq_of_eq_zero` twice (at (z,ζ) and (ζ,ζ)) gives mix = pqNrmSq ζ. Case κ = 1/2: `mixNrmSq_le`, and kMaj₀·(|A|/r)^{1/2} = kMaj_{1/2} (`Real.rpow_add`, `Real.sqrt_eq_rpow`). C = 3C₀ (√6 ≤ 3).
#### `aestronglyMeasurable_kVec`
```lean
theorem aestronglyMeasurable_kVec {f : Form n}
    (hf : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n))))
    (hz : nsq z < 1) (J : Finset (Fin n)) :
    AEStronglyMeasurable (fun ζ ↦ kVec α f z ζ J) (volume.restrict (dom (rhoBall n)))
```
J = univ: constant 0. Otherwise `iInt` = ballW·ballInner; `ballW` is continuous×rpow, measurable. On the ball replace conj(kernelInt α J ζ z I) by the right side of `conj_kernelInt` (a.e. equality, `ae_restrict_mem measurableSet_dom`), which is measurable in ζ: `measurable_absASq`, `measurable_bdot_left/right`, `jacobiAt` polynomial, `wedge ζ c` with c fixed a finite sum; `scalarG` is a product of a complex power (`Measurable.pow_const`) and an inverse. Then `aestronglyMeasurable_ballInner hf`.
#### `opKInt_eq_integral_kVec`
```lean
theorem opKInt_eq_integral_kVec (α : ℝ) (f : Form n) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    opKInt α f J z = ∫ ζ in dom (rhoBall n), kVec α f z ζ J
```
Done in the scaffold.
#### `exists_pqNrm_opKInt_le`
```lean
theorem exists_pqNrm_opKInt_le (hn : 0 < n) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ f : PQForm n, (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∀ z, nsq z < 1 → ENNReal.ofReal (pqNrm (fun I ↦ opKInt α (f I)) z) ≤
        ∫⁻ ζ in dom (rhoBall n), ENNReal.ofReal (C * kMaj n α κ ζ z * pqNrm f ζ)
```
Done in the scaffold.
### T3. `Integral.lean`
Depends on nothing in M13 except `Basic`. r = 1−nsq ζ. The library integrates over the conjugated variable; here z is the variable of integration, so rewrite ‖1−bdot ζ z‖ = ‖1−bdot z ζ‖ (`norm_one_sub_comm`) first.
#### `Gamma_sq_le`
```lean
theorem Gamma_sq_le {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y = 2 * a) :
    Real.Gamma a ^ 2 ≤ Real.Gamma x * Real.Gamma y
```
`Real.convexOn_log_Gamma.2 hx hy` with weights 1/2, 1/2 at (x+y)/2 = a: 2 log Γ(a) ≤ log Γ(x)+log Γ(y). Exponentiate (`Real.Gamma_pos_of_pos`, `Real.log_mul`, `Real.log_le_log_iff`).
#### `Gamma_add_mul_Gamma_add_le`
```lean
theorem Gamma_add_mul_Gamma_add_le {x ℓ c : ℝ} (hx : 0 < x) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) :
    Real.Gamma (x + ℓ) * Real.Gamma (x + c) ≤ Real.Gamma x * Real.Gamma (x + (ℓ + c))
```
If ℓ+c = 0, equality. Otherwise, with θ = c/(ℓ+c), x+ℓ = θx+(1−θ)(x+ℓ+c) and x+c = (1−θ)x+θ(x+ℓ+c). Add the two convexity inequalities for log Γ and exponentiate.
#### `tendsto_Gamma_ratio`
```lean
theorem tendsto_Gamma_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ Real.Gamma (k + a) / (Real.Gamma k * (k : ℝ) ^ a)) atTop (𝓝 1)
```
`Real.GammaSeq a m` = m^a m!/∏_{j≤m}(a+j) and Γ(a+(m+1)) = (∏_{j≤m}(a+j))Γ(a) (`Gamma_add_nat`, ascPochhammer as a product), so Γ(m+1+a)/(m! m^a) = Γ(a)/GammaSeq a m → 1 (`Real.GammaSeq_tendsto_Gamma`, Γ(a) ≠ 0). Put k = m+1 (`Filter.tendsto_add_atTop_iff_nat 1`): Γ(k) = m! (`Real.Gamma_nat_eq_factorial`) and (m/(m+1))^a → 1.
#### `summable_gamma_series`
```lean
theorem summable_gamma_series (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    Summable fun k : ℕ ↦ (ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) / k.factorial *
      (Real.Gamma k * Real.Gamma (k + L) / Real.Gamma (k + (n + L) / 2) ^ 2)
```
k! = Γ(k+1), (n−½)_k = Γ(k+n−½)/Γ(n−½) (`Gamma_add_nat`, n ≥ 1). By `tendsto_Gamma_ratio` with a = n−½, 1, L, (n+L)/2 the term divided by k^{(n−1/2)−1+L−(n+L)} = k^{−3/2} tends to 1/Γ(n−½). So it is O(k^{−3/2}) (`Filter.Tendsto.isBigO_one` times k^{−3/2}); `summable_of_isBigO_nat`, `Real.summable_nat_rpow`.
#### `hyp_le`
```lean
theorem hyp_le {a γ x : ℝ} (hγ : 0 < γ) (h : γ < 2 * a) (hx : 0 ≤ x) (hx1 : x < 1) :
    (ordinaryHypergeometric (a : ℂ) a γ (x : ℂ)).re ≤
      Real.Gamma γ * Real.Gamma (2 * a - γ) / Real.Gamma a ^ 2 * (1 - x) ^ (γ - 2 * a)
```
a > γ/2 > 0. Real parts of `TauCeti.hasSum_ordinaryHypergeometric (a:ℂ) a γ` at x (`Complex.hasSum_re`); the coefficient is the real number (a)_j²/((γ)_j j!) (`ofReal_ascPochhammer`, `push_cast`). On the right `hasSum_one_sub_rpow` with exponent 2a−γ > 0, multiplied by the constant. Termwise (`hasSum_le`): (a)_j²/(γ)_j ≤ Γ(γ)Γ(2a−γ)/Γ(a)²·(2a−γ)_j is Γ(a+j)² ≤ Γ(γ+j)Γ(2a−γ+j) by `Gamma_add_nat`, i.e. `Gamma_sq_le`.
#### `lintegral_rpow_mul_norm_rpow_le`
```lean
theorem lintegral_rpow_mul_norm_rpow_le {β b : ℝ} (hβ : 0 < β) (h : n + β < 2 * b)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (β - 1) * ‖1 - bdot ζ z‖ ^ (-(2 * b))) ≤
      ENNReal.ofReal (Real.pi ^ n * (Real.Gamma β * Real.Gamma (2 * b - (n + β)) /
        Real.Gamma b ^ 2) * (1 - nsq ζ) ^ (n + β - 2 * b))
```
ballW n β z = Γ(n+β)/(πⁿΓ(β))·(1−nsq z)^{β−1}. `integral_ball_norm_rpow hβ hζ b` (variables exchanged) and `hyp_le` with a = b, γ = n+β: ∫ = πⁿΓ(β)/Γ(n+β)·₂F₁ ≤ right side. To pass to `lintegral`, `ofReal_integral_eq_lintegral_ofReal` needs integrability: `integrableOn_ballW_mul` with the function ‖1−bdot ζ z‖^{−2b}, continuous on nsq z ≤ 1 because 1−bdot ζ z ≠ 0 there (`re_pos'`).
#### `hasSum_one_sub_rpow`
```lean
theorem hasSum_one_sub_rpow {a t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval a / k.factorial * t ^ k) ((1 - t) ^ (-a))
```
Real part of `hasSum_binCoeff (a:ℂ)` at (t:ℂ): `binCoeff` is (a)_k/k! by definition (check with `unfold`), and (1−t:ℂ)^{−a} = ofReal((1−t)^{−a}) (`Complex.ofReal_cpow`, 0 ≤ 1−t).
#### `lintegral_ball_le_tsum`
```lean
theorem lintegral_ball_le_tsum (hn : 0 < n) {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c)
    (hζ : nsq ζ < 1) :
    ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + (ℓ + c))) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.pi ^ n * ((ascPochhammer ℝ k).eval (n - 1 / 2 : ℝ) /
        k.factorial * (Real.Gamma (k + ℓ) * Real.Gamma (k + c) /
          Real.Gamma (k + (n + (ℓ + c)) / 2) ^ 2)) * (1 - nsq ζ) ^ (-c))
```
For z in the ball with z ≠ ζ, t = absASq ζ z ∈ [0,1): (1−t)^{1/2−n} = Σ_k c_k t^k, c_k = (n−½)_k/k! ≥ 0 (`hasSum_one_sub_rpow` with a = n−½ > 0). For z = ζ the left side is 0 (`Real.zero_rpow`), so no null set is needed. t^k = r^k s^k ‖A‖^{−2k}. Hence integrand ≤ Σ' ofReal(c_k r^k · s^{k+ℓ−1}‖A‖^{−2(k+b)}), b = (n+ℓ+c)/2 (`ENNReal.ofReal_tsum_of_nonneg`). `lintegral_tsum` (measurable terms), `lintegral_const_mul'`, and `lintegral_rpow_mul_norm_rpow_le` with β = k+ℓ, b := k+b: 2(k+b)−(n+k+ℓ) = k+c > 0, and r^k·r^{−(k+c)} = r^{−c}.
#### `exists_mul_lintegral_ball_le`
```lean
theorem exists_mul_lintegral_ball_le (hn : 0 < n) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ c : ℝ, 0 < ℓ → δ ≤ c → ℓ + c = L → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n), ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) *
        ‖1 - bdot ζ z‖ ^ (-(n + L)) * (1 - absASq ζ z) ^ (1 / 2 - n : ℝ)) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (-c))
```
If L ≤ 0 there are no such ℓ, c: C = 0. Let L > 0, t_k the terms of `summable_gamma_series`. For k ≥ 1, Γ(k+ℓ)Γ(k+c) ≤ Γ(k)Γ(k+L) (`Gamma_add_mul_Gamma_add_le`), so the k-th term of `lintegral_ball_le_tsum` is ≤ πⁿt_k r^{−c}, and ℓ ≤ L. For k = 0: ℓΓ(ℓ)Γ(c) = Γ(1+ℓ)Γ(c) ≤ M, where M bounds (x,y) ↦ Γ(1+x)Γ(y) on [0,L]×[δ,L] (compact, continuous: `Real.differentiableAt_Gamma` away from 0,−1,…). C = πⁿ(M/Γ((n+L)/2)² + LΣ'_k t_k); all terms ≥ 0. Split the `tsum` by `tsum_eq_zero_add'` (`ENNReal`) or bound termwise by M'·δ_{k0}+Lt_k.
### T4. `Sphere.lean`
Depends on nothing in M13 except `Basic`. The norm of `Fin n → ℂ` is the sup norm; |z| = √(nsq z) is the Euclidean length, ‖z‖ ≤ |z| (`norm_sq_le_nsq`). finrank ℝ (Fin n → ℂ) = 2n: `simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]`.
Helper (H): for ℓ > 0, ∫_{dom}(1−nsq z)^{ℓ−1} = πⁿΓ(ℓ)/Γ(n+ℓ): `integral_ball_monomial hℓ 0 0` gives ∫ballW n ℓ = 1.
#### `proj`
```lean
noncomputable def proj (z : Fin n → ℂ) : Fin n → ℂ := ((√(nsq z))⁻¹ : ℝ) • z
```
Done in the scaffold.
#### `sphereMeasure_eq`
```lean
theorem sphereMeasure_eq (n : ℕ) : sphereMeasure n =
    (2 * n : ℝ≥0∞) • (volume.restrict (dom (rhoBall n))).map proj
```
Done in the scaffold.
#### `measurable_proj`
```lean
theorem measurable_proj : Measurable (proj (n := n))
```
`continuous_nsq.measurable`, `Measurable.sqrt`, `.inv`, `.smul measurable_id`.
#### `nsq_proj`
```lean
theorem nsq_proj {z : Fin n → ℂ} (hz : z ≠ 0) : nsq (proj z) = 1
```
`nsq_smul` with c = (√nsq z)^{-1} (cast), `nsq_pos hz`, `Real.sq_sqrt`.
#### `proj_smul`
```lean
theorem proj_smul {t : ℝ} (ht : 0 < t) (z : Fin n → ℂ) : proj (t • z) = proj z
```
nsq (t•z) = t²nsq z, √ = t√(nsq z), `smul_smul`.
#### `volume_real_ball`
```lean
theorem volume_real_ball (n : ℕ) :
    volume.real (dom (rhoBall n)) = Real.pi ^ n / n.factorial
```
(H) with ℓ = 1: the integrand is 1 on dom (`Real.rpow_zero`), Γ(1) = 1, Γ(n+1) = n!; `setIntegral_const`.
#### `ae_sphereMeasure`
```lean
theorem ae_sphereMeasure (hn : 0 < n) : ∀ᵐ z ∂sphereMeasure n, nsq z = 1
```
`Measure.ae_smul_measure`, `ae_map_iff measurable_proj.aemeasurable` (the set {nsq z = 1} is closed); `nsq_proj` for z ≠ 0, and {0} is null since n > 0 (`Measure.ae_ne volume 0`, instance `Nonempty (Fin n)` as in `exists_pqNrm_opKInt_le`).
#### `integral_sphereMeasure`
```lean
theorem integral_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    ∫ z, F z ∂sphereMeasure n = 2 * n * ∫ z in dom (rhoBall n), F (proj z)
```
proj maps everything into S = {nsq ≤ 1}. Replace F by S.indicator F, which is measurable (`ContinuousOn.measurable_piecewise`, S closed) and agrees with F a.e. for the image measure. `sphereMeasure_eq`, `integral_smul_measure`, `integral_map`. True also for n = 0 (both sides 0).
#### `integrable_sphereMeasure`
```lean
theorem integrable_sphereMeasure {F : (Fin n → ℂ) → ℝ} (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Integrable F (sphereMeasure n)
```
F is bounded on S (`isCompact_closedBall.exists_bound_of_continuousOn`), the measure is finite (volume of dom is finite: `integrableOn_ballW` with α = 1, or `volume_real_ball`), measurability as above: `Integrable.of_bound`.
#### `integral_radial_mul`
```lean
theorem integral_radial_mul (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F (proj z) =
      n.factorial * Real.Gamma ℓ / Real.Gamma (n + ℓ) * ∫ z in dom (rhoBall n), F (proj z)
```
First F ≥ 0 on S. Let F₀ = F∘proj. For t > 0, {nsq < t} = √t•dom and F₀(√t•z) = F₀(z) (`proj_smul`), so ∫_{nsq<t}F₀ = t^n∫_{dom}F₀ (`Measure.setIntegral_comp_smul_of_pos`). Consider on ℝ the finite measures μ = map nsq ((volume.restrict dom).withDensity (ofReal∘F₀)) and ν = c•map nsq (volume.restrict dom), c = ofReal(∫_{dom}F₀·n!/πⁿ). They agree on every Iio t: both are 0 for t ≤ 0, t^n∫_{dom}F₀ for 0 < t ≤ 1, ∫_{dom}F₀ for t ≥ 1 (the second by the case F = 1 and `volume_real_ball`). Hence on Iic a = ⋂ Iio (a+1/k), or on Ici a = complement, and μ = ν (`Measure.ext_of_Iic` or its `Ici` form). Integrate (1−x)^{ℓ−1}: `integral_map`, `integral_withDensity_eq_integral_toReal_smul`, and (H). For general F apply this to F+M and to M, M a bound of |F| on S, and subtract (integrable: F₀ bounded times (H)).
#### `tendsto_integral_radial_sub`
```lean
theorem tendsto_integral_radial_sub (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n),
      (1 - nsq z) ^ (ℓ - 1) * (F z - F (proj z))) (𝓝[>] 0) (𝓝 0)
```
M ≥ 1 a bound of |F| on S. Given ε > 0, uniform continuity on S (`isCompact_closedBall.uniformContinuousOn_of_continuous`) gives δ ∈ (0,1]. ‖z−proj z‖ ≤ |z−proj z| = 1−|z| ≤ 1−nsq z for z ≠ 0. So if 1−nsq z < δ, |F z−F(proj z)| ≤ ε. If 1−nsq z ≥ δ and 0 < ℓ ≤ 1, (1−nsq z)^{ℓ−1} ≤ δ^{-1}. In all cases (z ≠ 0) |integrand| ≤ ε(1−nsq z)^{ℓ−1}+2M/δ. By (H) and `volume_real_ball`, |2ℓ∫| ≤ 2ε πⁿΓ(1+ℓ)/Γ(n+ℓ)+4ℓMπⁿ/(δ n!). As ℓ → 0 the first term tends to 2επⁿ/(n−1)! and the second to 0.
#### `tendsto_integral_sphereMeasure`
```lean
theorem tendsto_integral_sphereMeasure (hn : 0 < n) {F : (Fin n → ℂ) → ℝ}
    (hF : ContinuousOn F {z | nsq z ≤ 1}) :
    Tendsto (fun ℓ : ℝ ↦ 2 * ℓ * ∫ z in dom (rhoBall n), (1 - nsq z) ^ (ℓ - 1) * F z)
      (𝓝[>] 0) (𝓝 (∫ z, F z ∂sphereMeasure n))
```
Write F = F∘proj+(F−F∘proj). By `integral_radial_mul` the first part is 2ℓ n!Γ(ℓ)/Γ(n+ℓ)·∫_{dom}F∘proj = 2n!Γ(1+ℓ)/Γ(n+ℓ)·∫ → 2n!/(n−1)!·∫ = 2n∫_{dom}F∘proj = ∫F dσ (`integral_sphereMeasure`; continuity of Γ at 1 and n). Second part: `tendsto_integral_radial_sub`. `integral_add` needs integrability of both parts for ℓ > 0: bounded measurable times the integrable weight.
#### `sphereMeasure_univ`
```lean
theorem sphereMeasure_univ {n : ℕ} (hn : 0 < n) :
    sphereMeasure n Set.univ = ENNReal.ofReal (2 * Real.pi ^ n / (n - 1).factorial)
```
`sphereMeasure_eq`, `Measure.map_apply measurable_proj MeasurableSet.univ`, `volume_real_ball`: 2n·πⁿ/n! = 2πⁿ/(n−1)! (n ≥ 1, `Nat.mul_factorial_pred`); finiteness of the volume from `integrableOn_ballW`. In `namespace CH`.
### T5. `Main.lean`
Uses the statements of T1–T4. `estimate67`, `exists_mul_lintegral_kMaj_le` are proved: they checked that the interfaces fit. In `namespace CH` write `Kernel.nsq`, `Kernel.measurableSet_dom` in full.
#### `exists_mul_lintegral_kMaj_le`
```lean
theorem exists_mul_lintegral_kMaj_le (hn : 0 < n) (hδ : 0 < δ) (α κ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ ζ : Fin n → ℂ, nsq ζ < 1 →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * kMaj n α κ ζ z) ≤
      ENNReal.ofReal (C * (1 - nsq ζ) ^ (ℓ - 1 / 2))
```
Done in the scaffold.
#### `estimate66_kernel_uniform`
```lean
theorem estimate66_kernel_uniform (hn : 0 < n) (hα : 0 < α) (hκ : κ = 0 ∨ κ = 1 / 2)
    (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + κ + δ ≤ α → ∀ f : PQForm n,
      (κ = 0 → ∀ I, I ≠ ∅ → f I = 0) →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ENNReal.ofReal ℓ * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1) * pqNrm (fun I ↦ opKInt α (f I)) z) ≤
      ENNReal.ofReal C * ∫⁻ z in dom (rhoBall n),
        ENNReal.ofReal ((1 - nsq z) ^ (ℓ - 1 / 2) * pqNrm f z)
```
C₁ from `exists_pqNrm_opKInt_le`, C₂ from `exists_mul_lintegral_kMaj_le`; C = C₁C₂. For z in the ball, ofReal(s^{ℓ−1}·pqNrm(…) z) ≤ ∫⁻_ζ ofReal(s^{ℓ−1})·ofReal(C₁kMaj(ζ,z)pqNrm f ζ) (`lintegral_const_mul'`, `setLIntegral_mono'`; no measurability of the left side is needed). `lintegral_lintegral_swap`: the integrand is a.e. measurable on the product, since (z,ζ) ↦ kMaj n α κ ζ z is measurable (unfold; `bdot`, `nsq` are continuous in both variables, `Measurable.pow_const`) and pqNrm f is a.e. measurable (`aemeasurable_pqNrm`, `.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd`). For ζ in the ball, ofReal ℓ·∫⁻_z ofReal(s^{ℓ−1}kMaj)·ofReal(C₁pqNrm f ζ) ≤ ofReal(C₂r^{ℓ−1/2})·ofReal(C₁pqNrm f ζ). Regroup with `ENNReal.ofReal_mul`.
#### `opK_ae_eq_opKInt`
```lean
theorem opK_ae_eq_opKInt (hα : 0 < α) (hf : PQSmooth f) (I J : Finset (Fin n)) :
    opK α f I J =ᵐ[volume.restrict (dom (rhoBall n))] opKInt α (mask (f I)) J
```
mask (f I) is `SmoothUpTo` (0 at ∅, f I J otherwise, as in the proof of `isCanonical_opK`) and `mask_empty`. `theorem51_interior hα` gives IsCanonical … (mask (f I)) (opKInt α (mask (f I))); `isCanonical_opK hα hf.pqBall I` gives it for opK α f I. `IsCanonical.ae_eq (isDefining_rhoBall n) hα`.
#### `estimate66_uniform`
```lean
theorem estimate66_uniform (hn : 0 < n) (hα : 0 < α) (hδ : 0 < δ) (p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ℓ, 0 < ℓ → ℓ + 1 / 2 + δ ≤ α → (p = 0 ∨ ℓ + 1 + δ ≤ α) →
      ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ℓ * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z
```
κ = 0 if p = 0, else 1/2; C from `estimate66_kernel_uniform`. Given f, put f' I = mask (f I). f' I = 0 for I ≠ ∅ when p = 0. Its coefficients are continuous on the ball, so a.e. strongly measurable (`ContinuousOn.aestronglyMeasurable`). If q = 0 then f' = 0, otherwise f' = f (`mask_eq`), so pqNrm f' ≤ pqNrm f. By `opK_ae_eq_opKInt` (finitely many I, J: `ae_all_iff`) pqNrm (opK α f) = pqNrm (fun I ↦ opKInt α (f' I)) a.e. Convert: `ofReal_integral_eq_lintegral_ofReal` with `integrableOn_rpow_mul_pqNrm` for a = ℓ−1 (f := opK α f, `pqSmooth_opK`) and a = ℓ−1/2, `ENNReal.ofReal_mul`, `ENNReal.ofReal_le_ofReal_iff`; `neg_rhoBall`.
#### `estimate66_volume`
```lean
theorem estimate66_volume (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opK α f) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z
```
Choose δ > 0 with ℓ+1/2+δ ≤ α and (p = 0 ∨ ℓ+1+δ ≤ α) as in the proof of `estimate67`; divide `estimate66_uniform` by ℓ: constant C/ℓ.
#### `integral_omegaVolume`
```lean
theorem integral_omegaVolume (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    ∫ z, (-rhoBall n z) ^ a * g z ∂omegaVolume n =
      2 ^ n * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (a - 1) * g z
```
`integral_withDensity_eq_integral_toReal_smul` (density measurable and finite). On dom, −ρ > 0, (2ⁿ/(−ρ))·(−ρ)^a = 2ⁿ(−ρ)^{a−1} (`Real.rpow_sub_one`); `setIntegral_congr_fun`, `integral_const_mul`. No integrability is needed.
#### `integrable_omegaVolume_iff`
```lean
theorem integrable_omegaVolume_iff (g : (Fin n → ℂ) → ℝ) (a : ℝ) :
    Integrable (fun z ↦ (-rhoBall n z) ^ a * g z) (omegaVolume n) ↔
      IntegrableOn (fun z ↦ (-rhoBall n z) ^ (a - 1) * g z) (dom (rhoBall n))
```
`integrable_withDensity_iff_integrable_smul'` and the same identity; the constant 2ⁿ ≠ 0 by `integrable_const_mul_iff`.
#### `estimate66_kernel`
```lean
theorem estimate66_kernel (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), IsBidegree p q f →
      (∀ I J, AEStronglyMeasurable (f I J) (volume.restrict (dom (rhoBall n)))) →
      ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ ℓ * pqNrm (fun I ↦ opKInt α (f I)) z)
          ∂omegaVolume n ≤
        ENNReal.ofReal C *
          ∫⁻ z, ENNReal.ofReal ((-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z) ∂omegaVolume n
```
δ as above, κ by cases on p. `lintegral_withDensity_eq_lintegral_mul_non_measurable` turns both sides into integrals over dom with factor ofReal(2ⁿ/(−ρ)); (−ρ)^{ℓ−1}, (−ρ)^{ℓ−1/2}, common factor ofReal 2ⁿ. Then `estimate66_kernel_uniform` at ℓ, multiplied by ofReal ℓ^{-1}: constant C/ℓ. The hypothesis for κ = 0 comes from `IsBidegree 0 q f`.
#### `estimate66`
```lean
theorem estimate66 (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α) (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ + 1 / 2) * pqNrm f z ∂omegaVolume n
```
`integral_omegaVolume` on both sides (a = ℓ; a = ℓ+1/2, ℓ+1/2−1 = ℓ−1/2) and `estimate66_volume`; the same constant.
#### `estimate66_printed`
```lean
theorem estimate66_printed (hn : 0 < n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hp : p = 0 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      Integrable (fun z ↦ (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z) (omegaVolume n) →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opK α f) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ - 1 / 2) * pqNrm f z ∂omegaVolume n
```
`estimate66`, then `integral_mono_ae`: on the ball 0 < −ρ ≤ 1 and (−ρ)^{ℓ+1/2} ≤ (−ρ)^{ℓ−1/2} (`Real.rpow_le_rpow_of_exponent_ge`). Integrability on the left: `integrable_omegaVolume_iff` with `integrableOn_rpow_mul_pqNrm`; on the right it is the hypothesis. The measure `omegaVolume` lives on dom (`withDensity_absolutelyContinuous`, `ae_restrict_mem`). **Without the hypothesis the statement is false** in Lean when the right side diverges (the Bochner integral is 0).
#### `estimate67`
```lean
theorem estimate67 (hn : 0 < n) (hα : 1 / 2 < α) (hp : p = 0 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ (q : ℕ) (f : PQForm n), PQSmooth f → IsBidegree p q f →
      ∫ z, pqNrm (opK α f) z ∂sphereMeasure n ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (-(1 / 2) : ℝ) * pqNrm f z
```
Done in the scaffold.
### T6a. `Bidegree.lean`
Depends on the library only.
#### `kernelInt_eq_zero_of_card`
```lean
theorem kernelInt_eq_zero_of_card {I J : Finset (Fin n)} (h : #I ≠ #J + 1)
    (ζ z : Fin n → ℂ) : kernelInt α J ζ z I = 0
```
basisForm J is supported on degree #J. `Kernel.wedge_eq_zero_of_card` for the first two terms; contract z (basisForm J) has degree #J−1, two wedges give #J+1 (for J = ∅ the contraction is 0): `Kernel.wedge_contract_eq_zero_of_card` may be used after splitting, or argue directly.
#### `IsBidegree.opK`
```lean
theorem IsBidegree.opK (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree p (q + 1) f) :
    IsBidegree p q (opK α f)
```
Let #I ≠ p or #J ≠ q; show opK α f I J z = 0 for all z. Outside the closed ball it is 0 by definition (`simp [opK, hz]`). On the ball it is 0 a.e.: `opK_ae_eq_opKInt` is in T5, so repeat its proof as a private lemma (`theorem51_interior`, `isCanonical_opK`, `IsCanonical.ae_eq`). Case #I ≠ p: f I = 0, mask = 0 and opKInt α 0 = 0 (`ballInner` with 0). Case #J ≠ q: J = univ gives 0 by definition; otherwise `opKInt_eq` and iInt = 0: mask (f I) is supported on degree q+1 and the kernel on degree #J+1 ≠ q+1 (`kernelInt_eq_zero_of_card`), so all products in `ballInner` vanish, also after ζ∧ (degrees q+2 and #J+2). Then `Measure.eqOn_open_of_ae_eq` (`isOpen_dom_ball`) and `Set.EqOn.of_subset_closure` give 0 on the closed ball, opK being continuous there (`pqSmooth_opK`).
#### `IsBidegree.pqConj`
```lean
theorem IsBidegree.pqConj (h : IsBidegree p q f) : IsBidegree q p (pqConj f)
```
pqConj f I J z = ±conj(f J I z) and f J I = 0 if #J ≠ p or #I ≠ q.
#### `IsBidegree.opKbar`
```lean
theorem IsBidegree.opKbar (hα : 0 < α) (hf : PQSmooth f) (h : IsBidegree (p + 1) q f) :
    IsBidegree p q (opKbar α f)
```
opKbar α f = pqConj (opK α (pqConj f)); pqConj f is (q,p+1) and `hf.conjugate`; then (q,p), then (p,q).
### T6b. `DDbar.lean`
Uses the statements of T1, T5, T6a. `pqNrm_opMdd_le` and `estimate68_volume` are proved; `proposition64_boundary` has the same structure.
#### `pqNrm_opMdd_le`
```lean
theorem pqNrm_opMdd_le {z : Fin n → ℂ} (hz : nsq z ≤ 1) (α : ℝ) (θ : PQForm n) :
    pqNrm (opMdd α θ) z ≤ pqNrm (opK α (pqConj (opK (α + 1) θ))) z +
      pqNrm (opK α (opKbar (α + 1) θ)) z
```
Done in the scaffold.
#### `estimate68_volume`
```lean
theorem estimate68_volume (hq : 1 ≤ q) (hqn : q ≤ n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hq' : q = 1 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z in dom (rhoBall n), (-rhoBall n z) ^ (ℓ - 1) * pqNrm (opMdd α θ) z ≤
        C * ∫ z in dom (rhoBall n), (-rhoBall n z) ^ ℓ * pqNrm θ z
```
Done in the scaffold.
#### `proposition64_ball`
```lean
theorem proposition64_ball (hq : 1 ≤ q) (hqn : q ≤ n) (hℓ : 0 < ℓ) (hα : ℓ + 1 / 2 < α)
    (hq' : q = 1 ∨ ℓ + 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z, (-rhoBall n z) ^ ℓ * pqNrm (opMdd α θ) z ∂omegaVolume n ≤
        C * ∫ z, (-rhoBall n z) ^ (ℓ + 1) * pqNrm θ z ∂omegaVolume n
```
`integral_omegaVolume` on both sides (a = ℓ and a = ℓ+1, ℓ+1−1 = ℓ), `estimate68_volume`.
#### `proposition64_boundary`
```lean
theorem proposition64_boundary (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z in dom (rhoBall n), pqNrm θ z
```
Copy `estimate68_volume` with q = m+1: C₁ from `estimate67 (p := m)` (hp from hq'), C₂ from `estimate66_volume (p := m+1) (ℓ := 1/2) (α := α+1)`: 1/2+1/2 < α+1 and 1/2+1 < α+1. Exponents: −(1/2) = 1/2−1, and (−ρ)^{1/2−1/2} = 1 (`Real.rpow_zero`). The last step uses `integral_mono_ae` for `sphereMeasure`: `pqNrm_opMdd_le` holds a.e. by `ae_sphereMeasure`; integrability by `integrable_sphereMeasure (continuousOn_pqNrm _)`.
#### `proposition64_boundary_printed`
```lean
theorem proposition64_boundary_printed (hq : 1 ≤ q) (hqn : q ≤ n) (hα : 1 / 2 < α)
    (hq' : q = 1 ∨ 1 < α) :
    ∃ C, 0 ≤ C ∧ ∀ θ : PQForm n, PQSmooth θ → IsBidegree q q θ →
      Integrable (pqNrm θ) (omegaVolume n) →
      ∫ z, pqNrm (opMdd α θ) z ∂sphereMeasure n ≤ C * ∫ z, pqNrm θ z ∂omegaVolume n
```
`proposition64_boundary` and ∫_{dom}|θ| ≤ ∫|θ|dV: by `integral_omegaVolume` with a = 0 the right side is 2ⁿ∫_{dom}(−ρ)^{−1}|θ|, and 1 ≤ 2ⁿ(−ρ)^{−1} on dom. `setIntegral_mono_on`; integrability from `integrable_omegaVolume_iff` (a = 0) and `integrableOn_rpow_mul_pqNrm` (a = 0).

## Relation to the notebook
The exponent, measures and sign in (a.4) were derived from the scan before N-108–N-111 were read, but no written derivation was committed before that reading. They agree with N-108, N-109, N-110 and N-112.
Refinements: N-111 says "α > α₀(n)" for (6.7), (6.9); here α₀ = 1/2 or 1, independent of n. (6.8) needs no change. The proof does not use the operator of N-110.

## Review
All findings of `reviews/rv4_M13.md` are applied, three of them in another form.
F1: δ is a parameter instead of ℓ ≤ ½(α−½−κ); the constant depends on n, α, δ, and T3 exports the bound for ℓ·∫ directly.
F3: the lemmas are in a file of their own (T6a). F8: integrability for (c.5) comes from `integrableOn_ballW_mul`, not from `Integrable.of_integral_ne_zero`.
