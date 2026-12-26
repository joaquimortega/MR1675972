# Formalization of Andersson–Boo–Ortega-Cerdà, *Canonical homotopy operators for the ∂̄ complex in strictly pseudoconvex domains* (1998)

A Lean 4 / Mathlib formalization of

> M. Andersson, J. Boo, J. Ortega-Cerdà, *Canonical homotopy operators for the ∂̄ complex in strictly pseudoconvex domains*, Bull. Soc. Math. France **126** (1998), 245–271 (MR1675972).

Page references ("p. 251") are to the journal. The scan used as the reference is not included in the repository.

## What the paper does

Let `D = {ρ < 0}` be strictly pseudoconvex, with the metric form `Ω = (−ρ) i∂∂̄ log(1/(−ρ))` and the spaces `L²_α` of `(0,q)`-forms with weight `(−ρ)^α`, `α > 0`. The *canonical homotopy operator* `K_α` sends a closed form `f` to the solution of `∂̄u = f` of minimal norm, and vanishes on the orthogonal complement of the closed forms. It satisfies `∂̄K_α + K_α∂̄ = I − P_α`, where `P_α` is the Bergman projection.

- For general `D`, the paper computes the adjoint of `∂̄` and relates `L²_α(D)` to `L²_{α−1}` of the domain `D̃ = {ρ(z) + |w|² < 0}` in one more dimension, and, for `α = 1`, to the boundary complex on `∂D̃`.
- For the unit ball, it gives explicit kernels for `K_α`, first on the boundary (5.2) and then in the interior (5.3), and shows that the operators preserve smoothness up to the boundary.
- It applies this to the `∂∂̄`-equation in the ball: a homotopy formula with an operator `M_α`, and `L¹` estimates for `M_α`.

## Main results

All 102 main results are proved without `sorry`, use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and are accepted by comparator against the self-contained file `CHChallenge.lean`.

| Paper | Lean (namespace `CH`) |
|---|---|
| Lemma 2.1 | `lemma21_inner`, `lemma21_volume`, `lemma21_bigB` |
| Theorem 2.2 with the estimate (2.3), all `α > 0`; solvability in `L²_α` | `theorem22_loc` (every closed `f ∈ L²_loc`, as in the paper), `theorem22` (for `‖f‖_{α+1} < ∞`), `solvable`; for the ball also `solvable_ball`, by a different proof, and `IsCanonical.norm_le` (`‖K_α‖² ≤ 1/α`) |
| Existence and uniqueness of `P_α`, `K_α` | `exists_isProj`, `exists_isCanonical`, `exists_isCanonical_ball`, `IsProj.ae_eq`, `IsCanonical.ae_eq` |
| (1.3), Proposition 3.7, (3.6) | `homotopy`, `prop37`, `exists_isGreen`, `IsGreen.box_eq`, `IsGreen.of_box` |
| Propositions 3.1–3.4, 3.6 | `prop31`, `prop32`, `prop34`, `prop34_iff`, `prop36` |
| The boundary complex, pp. 250–251 | `exists_isLevelMeasure`, `tendsto_ip_ipB`, `isWeakDbarB_dbar`, `exists_isProjB`, `exists_isSzegoB`, `solvableB`, `exists_isCanonicalB`, `homotopyB` |
| Proposition 4.1 and Theorem 4.3, `α > 1` | `prop41_i` … `prop41_iv`, `theorem43_canonical`, `theorem43_proj` |
| The same for `α = 1` | `prop41_i_one` … `prop41_iv_one`, `theorem43_canonical_one`, `theorem43_proj_one` |
| Proposition 4.2, every `D` | `prop42`, `prop42_smooth` |
| Proposition 5.4 | `prop54` |
| (5.1), Theorem 5.1: the kernels (5.2), (5.3) | `bergman_ball`, `theorem51_boundary`, `theorem51_interior`, `theorem51_interior_eqOn` |
| Theorem 5.2 | `theorem52_canonical`, `theorem52_proj`, `theorem52_adjoint`, `theorem52_box` |
| Theorem 6.1, Proposition 6.2, Theorem 6.3 | `theorem61_*`, `prop62_*`, `homotopy_pq`, `theorem63_a` … `theorem63_c2` |
| (6.6), (6.7), Proposition 6.4 | `estimate66`, `estimate66_kernel`, `estimate67`, `proposition64_ball`, `proposition64_boundary` |
| Remarks 2 and 4, corrected | `remark2_*`, `remark4_*` |
| Lemma 3.5, corrected (for `∂̄`), and a counterexample to the printed one | `lemma35`, `lemma35_printed_false` |
| Remark 1 with (2.4): the metric `ω = i∂∂̄ log(1/(−ρ))` | `pqDensity_ofForm`, `remark1_density`, `remark1_norm`, `remark1_estimate` |
| Lemma 5.3: `H'_α` is symmetric and preserves smoothness | `lemma53_symm`, `lemma53_smooth`, `opHBdry_lift`, `isSmoothB_opHBdry`, `integrableOn_kernelH` |
| Remark 6, with corrected constants; `k_α = ∂_ζ h_α` | `remark6_first`, `remark6_phi`, `remark6_dm`, `remark6_jacobi`, `remark6_kernel` |
| (1.4) in the ball, for forms smooth up to the boundary | `estimate14_ball` |

### Hypotheses and limits

- **Theorem 2.2** is quoted in the paper. Here it is proved on every domain, with the estimate (2.3), by the method of Donnelly and Fefferman that the paper mentions. `theorem22_loc` is the statement of the paper: every closed `f ∈ L²_loc` has a solution in `L²_loc`, with (2.3) if `‖f‖_{α+1} < ∞`.
- **Solvability of `∂̄_b`** on `∂D`, which the paper quotes from Folland–Kohn, is proved for every domain and every `n` (`solvableB`), by a different method: a form on `∂D` is extended to a closed form in `L²(D)`, the equation is solved in `D` with an estimate near `∂D`, and the solution is restricted to `∂D`. No main result has a quoted theorem as a hypothesis.
- **Section 5 and Section 6** (the ball): the boundary homotopy formula (5.5), which the paper quotes, is not used.
- **The estimates (6.6)–(6.9)** are proved for forms that are smooth up to the boundary, with explicit ranges of `α`.
- **The kernel of `H'_α`** (Lemma 5.3) is not printed with its constants. It is computed here (`opH`), and `opHBdry_lift` proves that it is the operator that the paper defines through the sphere of `ℂⁿ⁺¹`.
- **(1.4)**, the estimate of Henkin and Skoda, which the paper quotes for every `D`, is proved only in the ball and for `f` smooth up to the boundary.
- **Not formalized:** (1.4) for general `D` (the known proofs use integral formulas, which we did not find in any Lean library), Remark 5 (it compares kernels that the paper does not write), and some remarks in the text. The complete list is in [`blueprint/README.md`](blueprint/README.md).

### Corrections to the paper

`NOTEBOOK.md` lists the misprints, gaps and simplifications found during the work. The most important corrections are:

- the factor `1/B` in the definition of `(f,g)_b` on p. 250 must be removed (N-10; `tendsto_ip_ipB`);
- Lemma 3.5 is false as printed (N-26), and so is the guess (3.7) for `0 < α < 1` (N-37);
- (6.6) needs the exponent `ℓ + 1/2`, and the two measures in (6.7) are interchanged (N-108, N-109).

A corrected version of the paper is in [`fixed/canonical_homotopy_fixed.pdf`](fixed/canonical_homotopy_fixed.pdf).

## Layout

| Path | Content |
|---|---|
| `CanonicalHomotopy/` | The library. `Defs.lean` contains the definitions used in the main statements; those of the results of M16 are in `Omitted/Defs.lean` (and `kahlerMatrix` in `Adjoint/Divergence.lean`). |
| `PaperLib/` | Part of a library of the Formal Papers Authors (Google DeepMind): the weighted `L²` estimate for `∂̄`. See [`VENDORED.md`](VENDORED.md). |
| `blueprint/` | One document per module (M01–M16) with detailed proofs, Lean statements and dependencies. Start with `blueprint/README.md`. |
| `NOTEBOOK.md` | Mistakes, clarifications and simplifications found in the paper. |
| `reviews/` | Reports of the independent referees (Claude agents). |
| `fixed/` | The corrected paper. |
| `CHChallenge.lean`, `CHSolution.lean`, `comparator/` | Files for [comparator](https://github.com/leanprover/comparator). `CHChallenge.lean` is self-contained: definitions and main statements, importing only Mathlib. |
| `formalization.yaml` | Metadata in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format. |
| `scripts/` | Generation of the challenge file, comparison of statements between versions, build helper. |

## Building

```sh
lake exe cache get
lake build                       # the library
lake build CHChallenge CHSolution
lake comparator --config comparator/config.json
```

Comparator accepts the results only if it prints `Your solution is okay!`; its exit code is 0 even when it rejects them.

Lean v4.37.0-rc2, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`.

## Quality checks

- **Linters.** The build gives no warnings. The Mathlib style linters are on in `lakefile.toml` for the library `CanonicalHomotopy`, and the Batteries environment linters report nothing there. No linter is switched off anywhere: there is no `set_option`, `nolint` or `native_decide`. The vendored files of `PaperLib/` keep the style of their source: these linters are not applied to them.
- **Tau Ceti filters.** The last pass applied the review checks of [Tau Ceti](https://github.com/TauCetiProject/TauCeti): duplicates of Mathlib, duplicates inside the project, unnecessary hypotheses, unused section variables, and proofs over 50 lines.

What the last pass did not do:

- 65 declarations of `CanonicalHomotopy/` are still longer than 50 lines, counted with their statements (`scripts/long_proofs.py 50`); the longest has 91. They are mostly in `Boundary/`, `Solvability/`, `SolvabilityB/` and `Adjoint/`. They were not split further.
- Unnecessary hypotheses were removed where they were noticed or where a linter showed them. There was no systematic test of every hypothesis of every lemma.
- Some small duplicates remain. Among them: `nsq`, `norm_sq_le_nsq` and `wedge_eq_zero_of_card` exist in two namespaces, `measurable_bdot_left` and `measurable_bdot_right` are wrappers, and `Gamma_add_nat` and `hasSum_binCoeff` are close to library lemmas stated in another form. `SolvabilityB/Shell.lean` repeats for general weights four lemmas of `Solvability/ThreeWeight.lean`, and `MemL2Loc` is a case of `TauCeti.MemLpLoc`.

## License

Apache License 2.0 (see `LICENSE`).
