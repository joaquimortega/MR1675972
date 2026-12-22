# rv3: independent check of the errata list (NOTEBOOK.md)

Status: complete. "Quote ok" = the printed formula was read on the scan (page image) and the entry quotes it correctly.
"H" = rederived by hand by this reviewer; "C" = own script in `scratch/rv3/`.

## Verdicts

- **N-10** confirmed. Quote ok (p. 250). H: t^α⟨f,g⟩dV = t^{α−1}⟨f,g⟩Bβⁿ/n!, βⁿ/n! = dt dσ, Γ(n+α)/(αΓ(α)) → (n−1)!, and B⟨f,g⟩ = ⟨∂̄ρ∧f,∂̄ρ∧g⟩_β at ∂D. Test n = 1, ρ = c(|z|²−1) redone: B = c, ∫dσ = 2π, ‖1‖²_α = c^{α+1}.
  TeX: `(f,g)_b=\frac{(n-1)!}{2^n\pi^n}\int_{\partial D}\langle f,g\rangle B\,d\sigma=\frac{(n-1)!}{2^n\pi^n}\int_{\partial D}\langle\bar\partial\rho\wedge f,\bar\partial\rho\wedge g\rangle_\beta\,d\sigma`
- **N-22** confirmed. Quote ok: print has (1/b)i∑(−ρ)(e_j∧ē_j)¬; 1/b = −ρ already. H.
  TeX: `\omega\neg_\omega=(1/a)\,i(e_1\wedge\bar e_1)\neg+(1/b)\,i\sum_{j=2}^n(e_j\wedge\bar e_j)\neg=(-\rho)(\beta-(1/B)\gamma)\neg`
- **N-26** confirmed. Quote ok. H: norm of f, 𝒫f = 0, both Cauchy–Schwarz exponents (2c−1−α > −1, α−2c > −1) redone.
- **N-29, N-48, N-49, N-71, N-75** confirmed, quotes ok (p. 262 read at 300 dpi; preprint labels kek1 = α>1, kek2 = α=1).
- **N-51** confirmed. Quote ok. H: norm of δ̄ is 1 on ∂𝔹, reproduction of h̄δ̄.
  TeX: `s_b(\zeta,z)=\overline{\delta(z)}\wedge\delta(\zeta)(1-\zeta\cdot\bar z)^{-n}`, "where δ is the (n−1,0)-form".
- **N-53** confirmed. Quote ok. H: c_q = (−1)^{q(q+1)/2}i^q; degree count.
  Replacement text: together with N-55, see "Remark 3, one text" there (the two changes must not be made separately).
- **N-69, N-77, N-81, N-82** quotes ok, confirmed by hand (series); see scripts below.
- **N-20, N-21** confirmed, quotes ok. C(`t_adj.py`, exact, ball, α = 7/3, random forms r²·polynomial, Ω-metric by minors): printed formula fails for (n,p,q) = (1,1,1),(2,1,1),(2,1,2),(2,2,1),(3,1,1),
  is right for p = 0; with the extra term −(i/(−ρ))∂ρ∧(β−γ/B)¬ all tests pass. Prop. 3.2 with the true adjoint: right for p = 0 and on (1,1) for n = 1, false on (1,1),(1,2) for n = 2.
  Minimal change: in Prop. 3.1 "when acting on a $(0,q)$-form", with $\frac{\alpha+n-q}{B}$; in Prop. 3.2 "If … acts as a Lie derivative on $(0,q)$-forms". No later use needs p ≥ 1 (Section 6 works coefficientwise).
- **N-100, N-101, N-102, N-104, N-105, N-106** confirmed, quotes ok. C(`kop.py`, exact, n = 1, 2, 3, α = 2/5, 5/3, 3/4, all q ≤ n) and H.
  (6.4) with the printed Π_α fails for q = 0 and holds with P+P̄−PP̄; the first equality of (6.5) fails for q = 0 (the second, D_{α+1}θ = θ−R_{α+1}dθ, holds for q = 0 too); ∂∂̄K̄_αK_βθ = −θ; the second display holds only with the corrected signs.
  TeX N-100: `\Pi_\alpha=\bar\partial K_\alpha+\partial\bar K_\alpha-D_\alpha\ (q\ge1),\qquad \Pi_\alpha=P_\alpha+\bar P_\alpha-P_\alpha\bar P_\alpha\ (q=0)`.
  TeX N-101: after (6.5): "(for $q\ge1$)". TeX N-102: "any operator $-\bar K_\alpha K_\beta$ solves the ∂∂̄-equation … $\partial u=f$, which means that $\bar\partial\partial u=\theta$, i.e. $\partial\bar\partial(-u)=\theta$".
  TeX N-105: `\bar K_\alpha K_{\alpha+1}\partial\bar\partial=-\bar K_\alpha\partial K_\alpha\bar\partial=-(I-\partial\bar K_\alpha)(I-\bar\partial K_\alpha)=-I+\partial\bar K_\alpha+\bar\partial K_\alpha-\partial\bar K_\alpha\bar\partial K_\alpha`
- **N-108** fact confirmed, wording: the printed (6.6) is not false (its right side is larger than with ℓ+1/2); it is too weak and does not give (6.8). The entry says so; "erratum" should be read in that sense.
  H: scaling redone; for n = 1 the estimate with ℓ+1/2 is the Hardy inequality ∫r^{ℓ−1}|u|dm ≤ C∫r^ℓ|∂̄u|dm. The threshold ℓ > 0 shows that dV = Ωⁿ/n! is meant.
  TeX: `\int_{\mathbb B}(1-|z|^2)^{\ell}|K_\alpha f|\,dV\le C\int_{\mathbb B}(1-|z|^2)^{\ell+1/2}|f|\,dV` (equivalently: keep ℓ−1/2 and write dm on the right).
- **N-109, (6.7)** confirmed misprint, the measures are interchanged (H, consistent with (1.4)). TeX: `\int_{\partial\mathbb B}|K_\alpha f|\,d\sigma\le C\int_{\mathbb B}(1-|z|^2)^{-1/2}|f|\,dm`, dm Lebesgue measure.
- **N-109, (6.9)** as printed weaker, not false. Reason to change: the next sentence says that (6.9) gives the Henkin–Skoda estimate, which has Lebesgue measure. TeX: `\int_{\partial\mathbb B}|M\theta|\,d\sigma\le C\int_{\mathbb B}|\theta|\,dm`.
- **N-110** confirmed (H, both parities of |J|). TeX: `f\mapsto\partial|z|^2\wedge K_\alpha f+K_\alpha(\partial|\zeta|^2\wedge f)`, "the anticommutator" (or "the operator") instead of "the commutator".
- **N-14** confirmed (nothing in the text proves Theorem 2.2; n = 1 is a Hardy inequality). No formula change; insert "where $C$ is independent of $f$", 0 ≤ q ≤ n−1.
- **N-15** confirmed (H). Insert "if $n\ge2$" after the homotopy relation.
- **N-31** confirmed (H; for n = 1, φ = t^{−α}h̄dz̄ with ∫t^{−α}|h|² < ∞ = ∫t^{α'−1−2α}|h|² gives the failure for α < α' < α+1). Optional: "for α < α′ < α+1".
- **N-45** confirmed gap (the proof treats n = 1, the disc only). No formula change; a note naming Whitney's theorem on even functions with parameters suffices.
- **N-58** confirmed. Give the Jacobi display on p. 260 the number (5.4); p. 264: "the Jacobi polynomials (5.4)"; "If we replace $F$ by its expression in terms of Jacobi polynomials above and plug it into the last formula for $k^q_\alpha$ (p. 263), we obtain the stated formula (5.3)".
- **N-104** TeX: "To see (6.5), note that …", "From this, (6.5) follows", "which implies (6.4)".
- **N-106** TeX: the first display "for $q\ge1$"; delete "if $q\ge2$" there; after the second display: "on $(q-1,q-1)$-forms if $q\ge2$. For $q=1$, replace $\bar\partial K_\alpha$ and $\partial\bar K_\alpha$ by $P_\alpha$ and $\bar P_\alpha$".
- **N-111** confirmed (sketch only). No formula change except N-108, N-109; "α large enough (depending on ℓ)" for (6.6), (6.8), "α large enough" for (6.7), (6.9).
- **N-61** right but understated. Quote ok. C(`t_poles.py`, symbolic α, all monomials of bidegree ≤ (3,3), n ≤ 2, and ≤ (2,1), n = 3): the boundary values of K_αf have a first pole at α = −1 not only for (0,n)-forms. For n = 2 it already occurs on (0,1)-forms:
  f = z₁z̄₂dz̄₁, K_αf = ½|z₁|²z̄₂ − z̄₂/(2(1+α)). For n = 3: pole −2 on (0,1)-forms, −1 on (0,2) and (0,3). So for n ≥ 2 the printed "Re α > −n" fails in the lower degrees as well. No pole with Re α > −1 was found in any degree.
  Settled: "Re α > −n" is false for n ≥ 2. **Not settled**: the right half-plane; Re α > −1 is supported by these computations only. Safe change: delete the sentence "Another possibility is to confirm, following [7], …" (nothing depends on it), or put −1 for −n only with a proof. Entry text: "false on (0,n)-forms if n ≥ 2" → "false if n ≥ 2, already on (0,1)-forms for n = 2".
- **(5.3), (5.2), R-08** the print is right (up to the sign convention of N-55). C(`t_kernel.py`): 3-dimensional quadrature of (5.3), n = 2, q = 0 and 1, α = 1/2, 1, 3/2, 2, at z = (0.3,0), (0.7,0), six test forms, against exact K_αf from `kop.py`:
  agreement to 6 digits everywhere, including the third term and α < 1.
- **N-55** confirmed as a fact, but **the remedy must be chosen with care: the entry is incomplete**. Quotes ok. H + C: (5.2), (5.3) give K_αf if dz̄_J is taken out without sign (dz̄ and dζ commuting). But with that same rule two other displays of the paper are wrong by (−1)^q:
  the term (1−|z|²)(dz̄·dζ)^q∧∂|ζ|² in the 2nd and 3rd displays for k^q_α on p. 263 (in (5.3) it is ζ̄·dζ∧(dz̄·dζ)^q; equal only if dz̄ and dζ anticommute), and h^q_α(z,ζ) = (−1)^q\overline{h^q_α(ζ,z)} on p. 265 (with commuting forms there is no (−1)^q).
  So a corrected paper must not simply declare "dz̄_j and dζ_k commute". Safe minimal change: keep every display, let all 1-forms anticommute, and state the sign in Remark 3.
  **Remark 3, one text** (replaces its last sentence; also covers N-53):
  "All one-forms, in $z$ and in $\zeta$, anticommute. If $t=\sum'_{|J|=q}d\bar z_J\wedge t_J$ is of bidegree $(q+1,0)$ in $\zeta$ and $f$ is a $(0,q+1)$-form, then
  $\int f\wedge T=\sum'_Jd\bar z_J\,(f,\overline{t_J})_\alpha$ if
  $T(\zeta,z)=\frac{\Gamma(n+\alpha)}{2^n\pi^n\Gamma(\alpha)}\,c_{q+1}(-\rho(\zeta))^\alpha\,t(\zeta,z)\wedge\Omega_{n-q-1}(\zeta)$, where $\Omega_m=\Omega^m/m!$.
  The operator defined by the component $k^q$ of a kernel $k_\alpha$ in (1.5), (5.2), (5.3) is $(-1)^{q(q+1)/2}\sum'_Jd\bar z_J\,(f,\overline{k_J})_\alpha$, and the one defined by $h^q$ (a $(q,0)$-form in $\zeta$) is
  $(-1)^{q(q-1)/2}\sum'_Jd\bar z_J\,(f,\overline{h_J})_\alpha$."
  So K_αf = (−1)^{q(q+1)/2}∫f∧T with t = k^q; without this sign one would get −K_αf for q ≡ 1, 2 mod 4 (n = 2, q = 1, f = dζ̄₁∧dζ̄₂ by hand: −½(z̄₁dz̄₂−z̄₂dz̄₁)).
  C(`t_signs.py`, q ≤ 5): both exponents, no cost for moving dz̄_J past f, the order on p. 263. The quadrature covers q ≤ 1 only. The kernel s_b of N-51 is to be read without extra sign.
  (1.5) stands before Remark 3: add there "(for the sign convention, see Remark 3)".
- **N-57** confirmed. Quote ok. C(`t_series.py`, printed Rodrigues formula). The drop also occurs for P^{α,−n}, e.g. n = 3, α = 1, q = 1. TeX: "polynomials in $|a|^2$ of degree at most $n-1-q$". Same slip on p. 264, see NEW-1.
- **N-69** confirmed. H: ∂_ζ(−log(1−ζ·z̄)) = z̄·dζ/(1−ζ·z̄). TeX: "where $1/(q\,x^q)$ means $-\log x$ for $q=0$".
- **N-77** confirmed. Quote ok. H (expansion, dw∧dw = 0; then M gives exactly the 2nd display, signs included).
  TeX: `\tilde k^{b,q}_{\alpha-1}=A\{\bar z\cdot d\zeta\wedge(d\bar z\cdot d\zeta)^q+(\bar z_{n+1}(d\bar z\cdot d\zeta)^q+q\,\bar z\cdot d\zeta\wedge(d\bar z\cdot d\zeta)^{q-1}\wedge d\bar z_{n+1})\wedge dw\}`
- **N-81** confirmed. Quote ok. H and C(`t_series.py`): n = 2, α = 2.3: −2.10628 (print +2.74455); n = 3, α = 1.7: −3.68305 (print +4.67846).
  TeX: `\Phi'(|a|^2)=-\frac{\alpha+n-1}{\pi}\int_{|\tau|<1}\frac{(1-|\tau|^2)^{\alpha-1}dm(\tau)}{(1-\bar\tau a)^{\alpha+n}(1-\tau\bar a)}`
- **N-82** confirmed. Quote ok. H and C. TeX: `\partial m_{\alpha,j,k}=\frac{jk}{\alpha+2}m_{\alpha+1,j+1,k+1}\partial|a|^2`.
- **N-26, replacement** (with N-27, whose argument (a), (b) was rechecked): "LEMMA 3.5. Suppose that $\alpha\ge1$. If $f$ and $\bar\partial f$ are in $L^2_\alpha$, then there are smooth forms $f_j$ with compact support in $D$ such that $f_j\to f$ and $\bar\partial f_j\to\bar\partial f$ in $L^2_\alpha$."
  Prop. 3.4 then follows at once from the definition of the formal adjoint ("an immediate consequence of the following approximation lemma"; Prop. 3.3 is not needed). In the sketch add a last step: "and finally multiplies by a logarithmic cut-off function". "In general the lemma fails if α < 1" stays true.
- **N-29** TeX: `(\bar\partial^*_{\alpha'}\phi,g)_{\alpha'}=(\phi,\bar\partial g)_{\alpha'}`. **N-48** TeX: `\tilde K_{\alpha-1}\tilde f`. **N-71** TeX: `(P_\alpha f)^\sim=\tilde P_{\alpha-1}\tilde f`.
  **N-75** TeX: "$\bar\partial K'_\alpha$ is the orthogonal projection onto $\mathcal K_\alpha$".
  **N-49** TeX: "By (4.3) and repeated use of (4.2) one can …"; "However, using (4.2) and the boundary values of $\tilde K_{\alpha-1}$ we can obtain the same results for all $\alpha$".
- **N-10**, wording: "For non-constant B the printed definition makes Prop. 4.1 (i) … fail": (i) at α = 1 already fails for a constant B ≠ 1 (factor c in the test of the entry).

Not rechecked, because settled by Lean according to the task: N-37, N-54, N-62, N-63, N-65, N-66, N-79, N-85, N-86, N-107, N-117, N-118, N-120–N-125.
Typo entries N-05, 06, 07, 28, 34, 35, 36, 40, 44, 50, 52, 60, 64, 68, 72, 78, 88, 103, 112, 116: read on the scan, quotes ok.

Further entries looked at and found right (H, short): N-01, N-02 (u reproduced by `kop.py`, average of |z₁|² is 1/3), N-04, N-08, N-11, N-12, N-13, N-23, N-27, N-32, N-35, N-38, N-39, N-41, N-47, N-56, N-80, N-83, N-87, N-115.
**Not independently checked** (outside the required set; silence is not a confirmation): N-03, N-09, N-16, N-24, N-25, N-30, N-33, N-42, N-43, N-46, N-59, N-67, N-70, N-73, N-74, N-76, N-84, N-90, N-91, N-92, N-113, N-114, N-119.

## Rejected candidates

- R-01, R-02, R-03 (p = 0 and corrected p ≥ 1), R-04, R-05, R-07, R-09, R-10, R-11, R-13, R-14, R-16, R-19: rechecked (H, or C as above), no error found. R-08: see above, independent numerical confirmation.
- **R-12** is right only in the anticommuting convention; under the rule that N-55 declares right for (5.2), (5.3), the factor (−1)^q must go. Add a cross reference to N-55.
- R-06, R-15, R-17, R-18, R-20: read, no error seen.

## Errata not in the list

- **NEW-1** p. 264, erratum (small, same as N-57): "If m is a non-positive integer then actually F(m,b,c,z) is polynomial in z of degree −m" → "of degree at most −m" (F(−1,0,1,z) ≡ 1; it occurs with b = α−q−1 = 0).
- **NEW-2** pp. 263, 265, sign convention: see N-55 (one text for Remark 3). The displays of p. 263 and the symmetry on p. 265 need anticommuting forms, (5.2) and (5.3) as operators need the sign (−1)^{q(q+1)/2} then.
- **NEW-3** p. 260, typo: "the operator in B̃" → $\tilde{\mathbb B}$.
- **NEW-4** pp. 245–246, French typos: "des formes tangentielle complexes" → "tangentielles"; "dans les cas des fonctions" → "dans le cas des fonctions"; "pour les ∂̄ canoniques" → "pour le ∂̄, canoniques".
- **NEW-5** p. 271 [10] "matématicas" → "matemáticas". The pages "3–13" of [19] look doubtful to this reviewer, from memory only (DAN notes are about 4 pages; I recall 224 (1975), 771–774). Must be checked against a library source before any change.

## Not settled

- N-61: that Re α > −1 suffices for all smooth forms (only monomials tested).
- N-108, N-109, N-111: the estimates (6.6)–(6.9) themselves are not proved here; the exponents and measures were fixed by scaling and by consistency with (1.4) and (6.8).
- N-59, N-67, N-114 (page numbers and spellings in the literature): not checked against the cited sources.
