# M13. Proposition 6.4 and the estimates (6.6)–(6.9) (printed pp. 269–270)

Phase 1: mathematics only, nothing stated in Lean. The paper gives no proof ("a straight forward estimation, see [4], [5]"; "for the details we refer to [6]",
all unpublished). Everything below is proved from (5.3) and results already in the library. Nothing is missing for the statements (a);
what is *not* claimed is listed in (a.6).

**Notation.** r = 1−|ζ|², s = 1−|z|², A = 1−ζ̄·z, h = ζ−z, t = rs/|A|² (`absASq`), d = √(1−t); dm Lebesgue measure on 𝔹, dσ surface measure on ∂𝔹, dV = Ωⁿ/n! = dm/r.
z∧ is the wedge with Σz_j dz̄_j (up to the library's conjugations), z̄⌟ its Euclidean adjoint, |·|_e the Euclidean norm of the coefficients (dz̄_j has norm 1).

## (a) Statements

### (a.1) The norm
|·| in (6.6)–(6.9) is the norm of Ω. For a (0,q)-form, |v|_z² = B_z(v,v) = s|v|_e² + |z∧v|_e² (`ballInner z v v`; this is `formInner` for Ω⁻¹).
For a (p,q)-form θ = Σθ_{IJ}:
  |θ|_z² = s²|θ|_e² + s(|∂|z|²∧θ|_e² + |∂̄|z|²∧θ|_e²) + |∂|z|²∧∂̄|z|²∧θ|_e²,
the tensor product of the two norms; its square root is equivalent to the display after (6.9). On ∂𝔹 only the last term survives (for p = 0: |z∧v|_e).
There is no (p,q)-norm in the library; it has to be defined in the M13 module, not in `Defs.lean`. It is invariant under `pqConj`.

### (a.2) What is proved
n ≥ 1; C depends on n, α, ℓ only. Every estimate is given with dm; the dV form follows from dV = dm/r.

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
For p = 0 and n = 1, or q = n, or f normal, the numerics show the better range α > ℓ; not needed and not claimed.

### (a.4) Differences from the print
| Print | Here | Reason |
|---|---|---|
| (6.6) right side (1−|z|²)^{ℓ−1/2} | ℓ+1/2, same measure on both sides | with ℓ−1/2 it is true but weaker by a factor 1−|z|², and two steps give ℓ−1, not the ℓ+1 of (6.8). It is not a matter of reading dV: the exponent *difference* is the same for dV = Ωⁿ/n! and dm |
| (6.7) dV on ∂𝔹, dσ on 𝔹 | interchanged; the measure in 𝔹 is dm | (1.4); scaling (b) |
| (6.8) | as printed. True with dV = Ωⁿ/n! for ℓ > 0, and with dV read as dm for ℓ > −1, α > ℓ+3/2 (q = 1), ℓ+2 (q ≥ 2) | replace ℓ by ℓ+1 |
| (6.9) dV | dm. With dV = Ωⁿ/n! it is a corollary (1 ≤ 1/r), weaker by a factor 1−|z|² | scaling |
| commutator ∂|z|²∧K_αf − K_α(∂|ζ|²∧f) | the *sum* is O(|ζ−z|)·kernel | K_α lowers the degree by one: the terms are (−1)^{|J|−1}z̄_k and (−1)^{|J|}ζ̄_k times the same. The proof below does not need it: the lemma (c.4) plays its role |
| "Proposition 6.5 follows from (6.6) and (6.7)" | Prop. 6.4, from (6.6′) and (6.7′) for (p,q)-forms | needs the (p,q) version with its larger α |
| q unrestricted | q ≥ 1 | M_α is not defined on functions |

### (a.5) Euclidean norm
Since |v|_e ≤ s^{−1/2}|v|_z and |f|_ζ ≤ |f|_e for (0,q)-forms, (6.6′) with ℓ+1/2 in place of ℓ gives ∫s^ℓ|K_αf|_e dm ≤ C∫r^ℓ|f|_e dm (ℓ > −1/2, α > ℓ+1).
So the printed (6.6) is not the natural estimate for the Euclidean norm either.

### (a.6) Not claimed
* Sharpness of the α-ranges as a theorem; for M_α with q ≥ 2 I do not know whether ℓ+1 can be replaced by ℓ+1/2.
* (6.7′), (6.9′) for forms that are not smooth up to ∂𝔹: the boundary value then needs a definition the paper does not give. See (c.9) for what follows for smooth θ in the open ball.
