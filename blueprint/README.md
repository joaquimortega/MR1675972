# Blueprint: canonical homotopy operators for ∂̄ (MR1675972)

Binding design. Paper: `literature/BSMF_1998__126_2_245_0.pdf` (authoritative; a scan: PDF page N = journal page 243+N,
pages 2–28). TeX preprint `literature/mats2.tex` differs from the print (section 6 of the print is `ddbar`).

## 1. Scope
| Paper | Status here |
|---|---|
| Lemma 2.1; Props 3.1, 3.2, 3.4, 3.6 (contains 3.3), 3.7, (3.6); Prop 4.1 (α>1); Thm 4.3 (α>1); Prop 5.4 | general strictly pseudoconvex D = {ρ<0} |
| Thm 2.2 | cited in the paper. **Proved** (M14) for general D and all α>0 with the estimate (2.3), for f with ‖f‖_{α+1} < ∞ (`theorem22`; weak form `solvable`), and as stated in the paper, for every closed f ∈ L²_loc (`theorem22_loc`, M16). Ball: `solvable_ball`, by a different proof; it gives `‖K_α‖² ≤ 1/α` (`IsCanonical.norm_le`) |
| Lemma 3.5 | false as printed (N-26): counterexample `lemma35_printed_false`; corrected version for ∂̄ `lemma35` (M16). Prop 3.4 is proved without it |
| Remark 1 with (2.4); Lemma 5.3; Remark 6 | M16, Remark 6 with corrected constants (N-81, N-82) and Jacobi polynomials for 1 ≤ q ≤ n−1 (N-132) |
| (1.4) | quoted in the paper. Ball, f smooth up to the boundary: `estimate14_ball` (M16). General D: not formalized; the known proofs use the integral formulas of Henkin and Ramirez; estimate: more than 6,000 lines |
| Remark 5 | not formalized: the paper prints the sections S, but neither the kernels nor the construction with weights |
| Thm 5.1, 5.2, 6.1, Prop 6.2, Thm 6.3 | ball, all α>0, **unconditional**: the paper's "well-known" input (5.5) is not used |
| boundary complex: (f,g)_b as the limit of (f,g)_α, ∂̄_b, P_b, S_b, K_b, homotopy relation (p. 250–251); Prop 4.1 and Thm 4.3 for α = 1; Prop 4.2 | general D (M12). Existence of K_b and the homotopy relation use the solvability of ∂̄_b, which the paper quotes from [13] and which is **proved** (M15, `solvableB`). Prop 4.2 is proved for every D and n; the paper treats the disc |
| Prop 6.4, (6.6)–(6.9) | only sketched in the paper. Proved (M13) for forms smooth up to the boundary, with explicit ranges of α and corrected exponents and measures (N-108, N-109) |
| ∂̄*_b as Prop 3.1 at α = 0 (p. 251); boundary analogues of Props 3.3, 3.4, 3.7, (3.6) (p. 254); K_α → K_b (p. 248); the remark on invariant (0,n)-forms (p. 258) | not formalized |
| Henkin–Skoda estimate for closed forms or currents that are not smooth up to the boundary (p. 270) | not formalized; `proposition64_boundary` gives it for smooth forms |
| Remarks 2, 4 | explicit claims, M11, in corrected form (NOTEBOOK N-37: the guess (3.7) is false for 0<α<1; N-66: the kernel for n = 1) |
| last sentence of Thm 4.3, density and surjectivity of ∂̄ for α ≥ 1 (Remark 2) | not formalized; not needed here |
| (5.5)–(5.7), (5.9), kernels p_b, s_b | not stated; not needed for the proofs here (N-91) |
| pp. 267–268: orthogonality of Π_α, M_α for real forms, other operators K̄_αK_β | not stated |
α = 0 in Thms 5.1, 5.2 is not meaningful as printed (Γ(α), pole at q = n-1): stated for α > 0.
§§2–5: (0,q)-forms, all degrees together (`Form n`); (p,q)-forms only in §6, `K_α` acting on coefficients of dζ^I.
Definitions: `Defs.lean` (frozen); for M16 also `Omitted/Defs.lean`, and `kahlerMatrix` in `Adjoint/Divergence.lean`. Main statements: the list in `comparator/challenge.json`; `CHChallenge.lean` is generated from the modules. Namespace `CH`.

## 2. Route
This section is the plan made before the implementation. The proofs in Lean differ from it in these points; the module documents M01–M16 describe the proofs as they are.
* Prop 3.4 (M02): the pair (u, ∂̄u) is shifted inward and mollified, then weak convergence and a plain cutoff are enough; no logarithmic cutoff.
* M04: adjointness on polynomials comes from Prop 3.6, not from moments; the spectral gap is α.
* M06: only the diagonal fields z_j∂_j − z̄_j∂̄_j are used in (R2); (R3) is not needed; Hardy only for s ≥ 2; the limit in (R5) is taken in the identities f = □_αv + h.
* M08: the continuation to 0 < α ≤ 1 uses the affine family ∂̄*_βv, □_βv for smooth f, not polynomials.

Notation: r = 1-|z|², E = Σ z_k∂_k, ε_j = dz̄_j∧, ι_j its contraction, ι = Σ z̄_j ι_j, q = degree.

**General D** (M01–M03). Ω = β + ∂ρ⊗∂̄ρ/(-ρ) is a rank-one update of β; Lemma 2.1 is Sherman–Morrison plus the matrix determinant
lemma, on frames (diagonalize β and ∂ρ simultaneously). Prop 3.1 by direct integration by parts of test forms (check against
det(β)β⁻¹ being divergence free, i.e. the Kähler identity, in coordinates). Props 3.3/3.6 **without analytic continuation**: cut off by χ(-ρ/ε);
with t = -ρ, Lemma 2.1 and ∂ρ⌟∂ρ⌟φ = 0 give |⟨∂̄χ_ε∧g, φ⟩_Ω| t^α dV ≤ C t^{α-1}|∂̄ρ∧g|_β dm on {ε<t<2ε}, and by Cauchy–Schwarz
 ∫ t^{α-1}|∂̄ρ∧g| ≤ (∫_{ε<t<2ε} t^{α-1})^{1/2}(∫ t^{α-1}|∂̄ρ∧g|²)^{1/2} → 0 for every α>0 (the integrand is not bounded for general g ∈ L²_α; NOTEBOOK N-25).
Prop 3.4 **without Lemma 3.5** for a general operator P; two steps, in this order (t = -ρ, ‖g‖²_α ≈ ∫ t^{α-1}(t|g|²+|∂̄ρ∧g|²) dm):
 (a) forms smooth up to the boundary are dense in the graph norm of ∂̄ for α ≥ 1: partition of unity, inward shift g(·-εν) (dilation on the ball)
     and mollification at a scale ≪ ε; they commute with ∂̄. The anisotropy costs |∂̄ρ(z)-∂̄ρ(z-εν)|²|g(z-εν)|² ≤ Cε²|g|² ≤ C'ε t(z-εν)|g(z-εν)|²,
     because t(z-εν) ≥ t(z)+cε, and t(z)^{α-1} ≤ t(z-εν)^{α-1} because α ≥ 1 (this is where α ≥ 1 is needed);
 (b) for g *smooth up to the boundary* cut off by η_ε(t), |η_ε'(t)| ≤ 2/(t log(1/ε)), supported in ε² < t < ε: |∂̄ρ|²_Ω = t|∂̄ρ|²_β/B, so
     ‖∂̄η_ε∧g‖²_α ≤ C∫ |η_ε'|² t^α dm ≤ C/log(1/ε) → 0 for α ≥ 1. (For a general g ∈ L²_α step (b) fails: do (a) first.)
Prop 3.7 and (3.6): abstract Hilbert complex.

**Ball: polynomial Hodge theory** (M04, M05). On forms with polynomial coefficients in (z, z̄):
 (H1) ∂̄*_α = -Σ ∂_jι_j + (E+α+n-q)ι on (0,q)-forms (Prop 3.1, B = 1), preserves polynomials; adjoint of ∂̄; ∂̄*² = 0;
 (H2) ∂_j∂̄*_α = ∂̄*_{α+1}∂_j, ∂_j∂̄ = ∂̄∂_j;
 (H3) □_α = ∂̄∂̄*+∂̄*∂̄ maps bidegree (a,b) to (a,b)+(a-1,b-1); its diagonal part D satisfies (D-(b+q)(a+α+n-q))(D-(b+q)(a+α+n-q-1)) = 0,
      with only the first factor for q = n and only the second for q = 0.
      All verified in exact arithmetic for n ≤ 3 (`hodge_check.py`).
 Hence on the finite-dimensional space V_{a,b} (bidegrees ≤ (a,b)) □_α is symmetric for (,)_α with eigenvalues in that list; for q ≥ 1 the least is
 ≥ δ(α,n) > 0 and for q = 0 the kernel is the holomorphic polynomials (b=0) and the rest ≥ min over b≥1. So on polynomials N_α = □_α⁻¹
 (off the kernel), K_α = N∂̄* = ∂̄*N, K*_α = N∂̄ = ∂̄N, P_α preserve polynomials, ‖N‖ ≤ 1/δ, ‖K‖²,‖K*‖² ≤ 1/δ. By (H2) and □:
 ∂_jN_α = N_{α+1}∂_j, ∂_jK_α = K_{α+1}∂_j, ∂_jK*_α = K*_{α+1}∂_j, ∂_jP_α = P_{α+1}∂_j **on polynomials, for all α>0**.
 Density of polynomials in L²_α + Prop 3.6 (polynomials are in Dom ∂̄*) give: a closed f ∈ L²_α is the limit of closed polynomials, so
 `solvable_ball`; the bounded extension of the polynomial K_α is the canonical operator.

**Regularity, Thm 5.2** (M06), from L² theory only. For T ∈ {K, K*, N, projections} and polynomial f, u = T_αf:
 (R1) ∂^βu = T_{α+|β|}∂^βf, so ‖∂^βu‖ in L²(r^{α-1+|β|}·) is ≤ C‖f‖_{C^{|β|}} (forms: ⟨,⟩_Ω ≥ r⟨,⟩_β loses one more power, harmless);
 (R2) L_jk = z_j∂_k - z̄_k∂̄_j + (its action on dz̄: the Lie derivative) commutes with ∂̄, ∂̄*_α, hence with T_α; so z̄_k∂̄_ju is controlled
      like ∂_ku: all derivatives of order M on |z| ≥ 1/4 lie in L²(r^{α+M}) with bounds by ‖f‖_{C^M};
 (R3) near 0: ‖∂̄^γ∂^β(χu)‖₂ = ‖∂^{γ+β}(χu)‖₂ for χu ∈ C_c^∞ (integrate by parts), induction on the order;
 (R4) Hardy: ∫ r^{s-2}|v|² ≤ C_s∫ r^s(|∇v|²+|v|²), s>1: two powers gained for one derivative. From order M+k go down to order M:
      weight α+M+k-2k → ≤ 0 for k large. So all derivatives of u are in L²(dm), with bounds by ‖f‖_{C^{m}}.
 (R5) f ∈ 𝓔 is approximated by polynomials in C^m(closed ball) for every m (dilate, cut off, convolve with the Landau kernel
      c_k(1-|x|²/R²)^k, a polynomial on the ball). Pass to the limit; `Convex.exists_contDiffOn_closure_ae_eq_of_forall_wkp` (Tau Ceti) gives
      a representative smooth on the closed ball.

**Boundary kernel (5.2)** (M07). For |z|<1, t_1,…,t_q ⊥ z (that is ∑ t_{i,j} z̄_j = 0), m = α+n-q-1, A = 1-ζ̄·z, the contracted conjugate kernel is
 κ = c q! (z·dζ̄)∧(t_1·dζ̄)∧…∧(t_q·dζ̄) / (Ā^m A^{q+1}), c = Γ(m)/Γ(n+α), smooth for ζ in the closed ball, and
 ∂̄_ζκ = 0 exactly (Ā is holomorphic in ζ, ∂̄_ζA = -z·dζ̄ and (z·dζ̄)∧(z·dζ̄) = 0), hence (∂̄*v, κ) = (v, ∂̄κ) = 0, and
 ∂̄*_ακ = c m q! Ā^{-m-1}[ (1-|z|²)A^{-q-1}T - A^{-q}T - A^{-q-1}Σ_i ±(ζ̄·t_i) z∧T_î ],  T = t_1∧…∧t_q,
 and the last two terms are -(1/q)·(alternated z-derivative along t_i of the numerator of κ^{q-1}); for q = 0:
 ∂̄*κ = (1-|z|²)/(Ā^{n+α}A) - Ā^{-(n+α)}, which also proves the kernel (5.1).
 e_z = Γ(m+1)/Γ(n+α) q!(1-|z|²)Ā^{-m-1}A^{-q-1}T is an approximate identity as z → ω ∈ ∂B (mass from the reproducing property, tails from
 |A| ≥ c|ζ-ω|², Forelli–Rudin). For polynomial φ = ∂̄u + ∂̄*v (u = Kφ coexact): (∂̄*v,κ_z) = 0, (u,κ^{q-1}_z) = 0 for all |z|<1, so
 (φ,κ_z) = (u,e_z) → tangential part of u(ω). No homotopy formula (5.5), no Stokes formula on ∂B.

**Interior kernel (5.3)** (M08). On polynomials (K_αf)~ = K̃_{α-1}f̃ for α>1 (algebra: ~ intertwines ∂̄ and ∂̄*). Take the boundary point
 (z,√r) ∈ ∂B̃ and the tangential part determines K_αf(z); integrate the ξ-fibre (Prop 5.4) to get m_{γ,j,k} = ₂F₁(j,k;γ+2;|a|²), then Euler's
 transformation (`ordinaryHypergeometric_euler`) and Jacobi. For 0<α≤1 with f polynomial and z fixed both sides are real-analytic in α>0
 (left: rational, finite-dimensional linear algebra; right: |kernel·weight| ≤ C_z r(ζ)^{α-1}|ζ-z|^{1-2n}, from 1-|a|² ≥ c_z|ζ-z|²): identity theorem.
 Extension to f ∈ 𝓔: for z fixed the kernel functional is bounded on C(closed ball); K_α is bounded on L²_α.

**Section 6** (M09, M10): Thm 6.1 on 𝓔 from polynomials by density, or directly: IsCanonical is preserved because of Prop 3.2, Prop 3.6.
 Prop 6.2 and Thm 6.3 are then algebra of the relations ∂̄K+K∂̄ = I-P, ∂K_α = -K_{α+1}∂.

Numerics (`scratch/numerics`, local): (5.2), (5.3) as in `Defs.lean` agree with the true canonical operator for n = 2, q = 0, 1,
α ∈ {0.3, 0.5, 1, 1.7, 2.5} (1e-14 for α ≥ 1; quadrature-limited for α < 1).  The also checked: n = 3, q = 0, 1, 2, exactly as written in `Defs.lean`
(`n3_check.py`, `n3_orth.py`); Lemma 2.1 and `dbarStar` for a non-constant, non-diagonal β, n = 2 (`general_rho.py`, exact).

**Thm 6.1 in degree 0**: Props 3.2, 3.6 say nothing about orthogonality to A²_{α+1} (gap of the paper too). Either (∂_jf,h)_{α+1} = (n+α)(f,z_jh)_α for
 holomorphic *polynomials* h and density, or pass to the limit in the polynomial identity (preferred).

**Spikes** (prove in Lean first, everything else rests on them): C: (H3) and the spectral gap. D: (R2) and (R4). A: the change of frame in
 `formInner` is Cauchy–Binet for minors: search Mathlib/Tau Ceti first; if missing it is its own file. D also owns a named transfer lemma from
 `Fin n → ℂ` (sup norm, complex values) to `EuclideanSpace ℝ` and real values for the Tau Ceti theorem used in (R5).

## 3. Modules
| Module | File | Content | Depends | Author |
|---|---|---|---|---|
| M01 | Fibre | wedge/contract algebra, `formInner` (positivity, adjointness, frames, tensor in dimension), `lemma21_*`, (4.1), (5.9) | – | A |
| M02 | Adjoint | `ip`/`MemL2` API (sesquilinear, Cauchy–Schwarz, completeness via a trivialization into `Lp`), `prop31`, `prop32`, `prop36`, `prop34` | M01 | A |
| M03 | HilbertComplex | closedness, projections, `exists_isCanonical`, `IsCanonical.ae_eq`, `homotopy`, `prop37`, (3.6) | M02, M14 | B |
| M04 | PolyForms | polynomial forms, moments, (H1)–(H3), spectral gap, N, K, K*, P on polynomials, commutations | M01 | C |
| M05 | BallL2 | density of polynomials, `solvable_ball`, bounded extensions = canonical operator | M02–M04 | C |
| M06 | Regularity | (R1)–(R5), `theorem52_*` | M04, M05 | D |
| M07 | BoundaryKernel | `bergman_ball`, approximate identity, `theorem51_boundary` | M04, M05 (M06 only for non-polynomial f) | E |
| M08 | InteriorKernel | fibre integrals, hypergeometric/Jacobi, continuation, `theorem51_interior` | M05, M07, M09 | E |
| M09 | UpDown | `IsDefining.rhoUp`, `prop41_*`, `theorem43_*`, Prop 5.4 | M01–M03 | B |
| M10 | DDbar | `theorem61_*`, (p,q)-forms, `prop62_*`, `homotopy_pq`, `theorem63_*` | M02, M05, M06 | F |
| M11 | Remarks | Remark 2 (disc counterexample, non-surjectivity), Remark 4 | M05, M08 | F |
| M12 | Boundary | the boundary complex, α = 1, Prop 4.2 | M01–M03, M09; M15 for `exists_isCanonicalB`, `homotopyB` | B |
| M13 | Estimates | (6.6)–(6.9), Prop 6.4 | M08, M10, M11 | E |
| M14 | Solvability | Theorem 2.2 with (2.3) on a general domain (added later) | M01, M02 | |
| M15 | SolvabilityB | solvability of ∂̄_b, `solvableB`, on a general domain (added later): `M15_Twisted.md` (the estimate in D), `M15_SolvabilityB.md` (the passage to ∂D) | M02, M12, M14 | |
| M16 | Omitted | results that no other proof uses (added later): Theorem 2.2 for L²_loc, Lemma 3.5, Remarks 1 and 6, Lemma 5.3, (1.4) in the ball | M02, M07–M09, M12–M14 | |

### Interface contract (names other modules may use)
M02: `ip_add_left`, `ip_smul_left`, `ip_conj_symm`, `norm_ip_le`, `MemL2.add/.sub/.const_smul`, `MemL2.of_smoothUpTo` (α>0),
 `IsWeakDbar.of_contDiffOn` (∂̄ classical = weak), `ae_eq_zero_of_ip_self`, and an actual Hilbert space `L2 ρ α` (a.e. classes, isometric to an `Lp`; `prop37` needs K_α bounded,
 by the closed graph theorem) with `MemL2.toL2`, `inner_toL2`, `exists_rep`.
M04: `PolyForm`-free formulation preferred: predicate `IsPoly (f : Form n)`; `IsPoly.dbar`, `IsPoly.dbarStarBall`, `IsPoly.lieDz`;
 `polyK α f`, `polyKstar α f`, `polyN α f`, `polyProj α f` with `IsPoly`, their defining equations, bounds and commutation lemmas.
M05: `isCanonical_polyK`, `isProj_polyProj`, `exists_poly_approx` (L²_α), `IsCanonical.norm_le` (∃ C(α,n)).
M06: `exists_poly_approx_smooth` (C^m on the closed ball).

## 4. Conventions
Lean v4.37.0-rc2, Mathlib a7bad5ae, Tau Ceti b1f62893 (`.lake/packages/TauCeti`, Apache-2.0; import single modules, search it first:
`delBarCoeff`, `wirtingerDeriv`, `leviForm`, `Polynomial.jacobi`, `ordinaryHypergeometric_euler`, Sobolev `Wkp`, mollification).
Every file is a `module` with `public import`s, header and docstring as in `Defs.lean`, ≤ 1500 lines, lines ≤ 100, declarations ≤ 100 lines.
No axiom, native_decide, linter suppression. Large module = folder `CanonicalHomotopy/<File>/`.
