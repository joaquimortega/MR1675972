# M13. Proposition 6.4 and the estimates (6.6)–(6.9) (printed pp. 269–270)

Phase 1: mathematics only, nothing stated in Lean. The paper gives no proof ("a straight forward estimation, see [4], [5]"; "for the details we refer to [6]",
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
There is no (p,q)-norm in the library; it has to be defined in the M13 module, not in `Defs.lean`. It is invariant under `pqConj`.

### (a.2) What is proved
n ≥ 1; C depends on n, α, ℓ only. Every estimate is given with dm; the dV form follows from dV = 2ⁿdm/r; the constants 2ⁿ are absorbed in C, and "=" between a dm and a dV integral below is up to 2ⁿ.

**(6.6′)** Let ℓ > 0 and α > ℓ+1/2 if p = 0, α > ℓ+1 if p ≥ 1. For (p,q)-forms f, q ≥ 1,
  ∫_𝔹 (1−|z|²)^{ℓ−1}|K_αf| dm ≤ C ∫_𝔹 (1−|z|²)^{ℓ−1/2}|f| dm,  that is  **∫(1−|z|²)^ℓ|K_αf|dV ≤ C∫(1−|z|²)^{ℓ+1/2}|f|dV**.
 Version K (kernel): f measurable, K_αf := `opKInt` on coefficients; no other hypothesis (in ℝ≥0∞; if the right side is finite the integral converges absolutely for a.e. z).
 Version S (smooth): f `PQSmooth`, K_αf := `opK α f`.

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

### (a.5) Euclidean norm
Since |v|_e ≤ s^{−1/2}|v|_z and |f|_ζ ≤ |f|_e for (0,q)-forms, (6.6′) with ℓ+1/2 in place of ℓ gives ∫s^ℓ|K_αf|_e dm ≤ C∫r^ℓ|f|_e dm (ℓ > −1/2, α > ℓ+1).
So the printed (6.6) is not the natural estimate for the Euclidean norm either.

### (a.6) Not claimed
* Sharpness of the α-ranges as a theorem; for M_α with q ≥ 2 I do not know whether ℓ+1 can be replaced by ℓ+1/2.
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
M_α for n ≥ 2 was not computed directly; there (6.8′), (6.9′) rest on the composition of the tested (6.6′), (6.7′).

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
 P₁, P₂ are polynomials in t ∈ [0,1] with P₁(1) = P₂(1) (`remark4_jacobi_neg_one`), so |P_i| ≤ C, |P₁−P₂| ≤ C(1−t) = Cd² ≤ Cd.
 b = (P₁−P₂)z∧g + P₂ ξ∧g, so |b|_e ≤ Cd|g|_z by (c.2)(ii), and √r|b|_e ≤ C d|A|^{1/2}|g|_z.
 ζ∧b = P₁ ζ∧z∧g = P₁ h∧z∧g, so |ζ∧b|_e ≤ C|h||z∧g|_e ≤ C d|A|^{1/2}|g|_z by (c.2)(i). Add the squares and multiply by the scalar factor. ∎
 (Exchanging the sum over J with the integral needs each component integrable; G is invertible for |z| < 1, so this holds when the majorant in (1) is finite. If it is infinite there is nothing to prove.)
 By duality: if u(z) = ∫w_αB_ζ(F(ζ),k(e_J))dm, then |u(z)|_z² = ⟨u,Gu⟩_e = ∫w_αB_ζ(F, k(Gu(z)))dm, and Cauchy–Schwarz for B_ζ gives
  **|u(z)|_z ≤ C∫_𝔹 r^{α−1}|A|^{1/2−n−α}d^{1−2n}|F(ζ)|_ζ dm(ζ).**  (1)

**(c.4) Transport of the dz_I-part** (instead of the paper's "commutator"). For a covector g: |g|_z ≤ (10|A|/r)^{1/2}|g|_ζ.
 |z∧g|_e² ≤ 2|ζ∧g|_e²+2|h|²|g|_e², so |g|_z² ≤ (s+2|h|²)|g|_e²+2|ζ∧g|_e² ≤ (6|A|/r)·r|g|_e² + 2|ζ∧g|_e², and 2 ≤ 4|A|/r.
 For a (p,q)-form f, u = K_αf (coefficientwise in I): with E_zf the family (√s f_I)_I together with ((∂|z|²∧f)_I)_I (the coefficients of ∂|z|² taken at the *output* point),
 |u(z)|_z² is the sum over the at most 2·2ⁿ members v of E_zu(z) of |v|_z², and each member is the integral (1) for the corresponding member of E_zf(ζ), since E_z acts on I only with constants independent of ζ.
 The norm of each member at ζ is at most the tensor norm with the I-part at z and the J-part at ζ, which by the transport (applied in I for each vector of the J-part) is ≤ (10|A|/r)^{1/2}|f(ζ)|_ζ. So
  **|K_αf(z)|_z ≤ C∫_𝔹 r^{α−1−κ}|A|^{1/2+κ−n−α}d^{1−2n}|f(ζ)|_ζ dm(ζ),  κ = 0 if p = 0, κ = 1/2 if p ≥ 1.**  (2)

**(c.5) Integral lemma.** For ℓ > 0, c > 0, b := (n+ℓ+c)/2 and ζ ∈ 𝔹,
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

**(c.7) (6.7′).** Let u = `opK α f`, smooth on the closed ball (`pqSmooth_opK`). Apply (6.6′) with 0 < ℓ < ½(α−1/2−κ), multiplied by 2ℓ, and let ℓ → 0:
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

## (d) Cost in Lean and split into tasks
Line counts are guesses (±50%). No existing file changes; new directory `CanonicalHomotopy/Estimates/`. "Difficulty": 1 routine, 3 needs care.

| Step | New lemmas | Library / Mathlib | Lines | Diff. |
|---|---|---|---|---|
| (a.1) norms | `nrm z v = √(B_z(v,v))`, `pqNrm`, `pqConj` invariance, continuity in z, Cauchy–Schwarz for `ballInner`, relation to `formInner` | `ballInner`, `const_mul_density`, `norm_ballInner_le` | 200 | 1 |
| (c.1) | `ballInner_eq_inner_G`, `wedge_G`, `V_G` | `contract_wedge`, `wedge_wedge_self`, `contract_contract_self`, `sum_wedge_mul_conj` | 120 | 1 |
| (c.2) | `nsq_sub_le_four`, `norm_xi_wedge_le`, ℓ²-bounds of wedge by the Euclidean length | `norm_sq_sub`, `one_sub_absASq`, `norm_one_sub_comm`, `nsq_sub_le`, `one_sub_nsq_le`, `sum_wedge_mul_conj` | 150 | 2 |
| (c.3) | uniform kernel bound; \|P₁−P₂\| ≤ C(1−t); duality (1) | `conj_kernelInt`, `remark4_jacobi_neg_one`, `norm_scalarG` | 250 | 3 |
| (c.4) | transport, inequality (2) for `PQForm` | — | 150 | 2 |
| (c.5) | integral lemma with `lintegral`, constant, bound (3) | `integral_ball_norm_rpow`, `hasSum_binCoeff`, `lintegral_tsum`, `Real.convexOn_log_Gamma`, `Real.GammaSeq_tendsto_Gamma` | 350 | 3 |
| (c.6) K | Tonelli in ℝ≥0∞ | `lintegral_lintegral_swap`; joint measurability of (ζ,z) ↦ majorant | 200 | 2 |
| (c.6) S | a.e. equality `opK` = `opKInt` | `theorem51_interior`, `isCanonical_opK`, `IsCanonical.ae_eq`, `mask` | 80 | 1 |
| (c.7) | 2ℓ∫(1−\|z\|²)^{ℓ−1}F → ∫_{∂𝔹}F dσ; limit of the inequality | `measurePreserving_homeomorphUnitSphereProd` | 250 | 3 |
| (c.8) | (6.8′), (6.9′) | `opMdd`, `pqSmooth_opK`, `pqSmooth_opKbar`, `pqConj_pqConj` | 120 | 1 |

`exists_norm_kInt_le`, `norm_ballInner_wedge_le`, `norm_numV_le`, `remark4_singularity` are *not* sufficient: the first two use the sup of |f|_e and lose r^{−1/2} against |f|_ζ, the last two are not uniform up to ∂𝔹.

**Point to decide before stating (6.7′), (6.9′) in Lean:** `Fin n → ℂ` carries the sup norm, so `Measure.toSphere` and `Metric.sphere` on it are the wrong objects. dσ must be defined through `EuclideanSpace ℂ (Fin n)`
(volume preserving map, real structure), or as F ↦ 2n∫_𝔹F(z/|z|)dm(z), |z|² = `nsq z`, which is ∫_{∂𝔹}F dσ by polar coordinates. The first is more readable in a statement, the second cheaper.

**Tasks (independent files)**; T0 first, by one author, then T1–T4 in parallel with the statements of T0 fixed; T5, T6 at the end.
* **T0** `Estimates/Defs.lean`: `nrm`, `pqNrm`, the measure dσ, and the statements of (2), (c.5), (6.6′), (6.7′), (6.8′), (6.9′) as stubs. To be reviewed by the coordinator.
* **T1** `Estimates/Norm.lean`: (a.1), (c.1). Suitable for a cheaper model.
* **T2** `Estimates/Kernel.lean`: (c.2)–(c.4), uses the statements of T1. Strong model for (c.3); (c.2) and (c.4) suitable for a cheaper one.
* **T3** `Estimates/Integral.lean`: (c.5). Depends on nothing in M13. Parts: Γ-inequalities; hypergeometric bound; series and Tonelli.
* **T4** `Estimates/Sphere.lean`: the limit 2ℓ∫(1−|z|²)^{ℓ−1}F → ∫F dσ. Depends only on the definition of dσ.
* **T5** `Estimates/Main.lean`: (6.6′) K and S, then (6.7′). Depends on T2–T4.
* **T6** `Estimates/DDbar.lean`: (6.8′), (6.9′). Only uses the statements of T5; suitable for a cheaper model.
Critical path T0 → T1 → T2 → T5 → T6. If T4 is too expensive, everything except (6.7′), (6.9′) is unaffected.

## Relation to the notebook
The exponent, measures and sign in (a.4) were derived from the scan before N-108–N-111 were read, but no written derivation was committed before that reading. They agree with N-108, N-109, N-110 and N-112.
Refinements: N-111 says "α > α₀(n)" for (6.7), (6.9); here α₀ = 1/2 or 1, independent of n. (6.8) needs no change. The proof does not use the operator of N-110.
