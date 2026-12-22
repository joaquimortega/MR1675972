# rv1 — Referee report: definitions, Sections 2–4, (1.3), Prop. 3.7, (3.6), Prop. 5.4

Reviewed: `CHChallenge.lean` at 8674faa (unchanged at a9cfae2) against the scan (journal pp. 245–258, 263). Statements only, not proofs.
NOTEBOOK.md was printed only after the statement-by-statement reading; blueprint/README.md was read somewhat earlier.
Scripts: `scratch/rv1/gram.py`, `scratch/rv1/adjoint2.py`, `scratch/rv1/T.lean` (`adjoint.py`, a first symbolic version, timed out and gave nothing; superseded by `adjoint2.py`).

**Result: no blocker, one major (M1, (3.6)), 9 minor.**

## 1. Definitions

| Definition | Paper | Verdict |
|---|---|---|
| `Form`, `IsDegree`, `dz`, `dzbar`, `sgn`, `wedge`, `contract`, `dbar` | (0,q)-forms, ∂̄ | Correct, all degrees together. `contract` is the adjoint of `wedge` for the Euclidean metric. For non-differentiable coefficients `fderiv` is 0; `dbar` is only used on C¹ or test forms, elsewhere ∂̄ is `IsWeakDbar`. |
| `betaMatrix`, `omegaMatrix` | β = i∂∂̄ρ, Ω of (1.2) | Correct, H_jk = ∂²/∂z_j∂z̄_k. Ω is used only where ρ < 0, so the log is genuine there. |
| `formInner` with Ω⁻¹ | ⟨f,g⟩, p. 246 | Correct (section 2.4 below). |
| `bigB`, `gradVec` | B, ∂ρ⌟ | Correct; `contract gradVec` is the β-adjoint of ∂̄ρ∧ (numerically checked). |
| `IsDefining` | p. 246 | Paper's standing hypothesis (cf. N-03). Differences: connectedness is not required (more general); ρ is C^∞ on all of ℂⁿ, not only near D̄ (no loss: extend). Satisfiable: `isDefining_rhoBall`, also for n = 0. |
| `density`, `ip`, `MemL2` | (1.1) | Correct: weight, constant Γ(n+α)/(2ⁿπⁿΓ(α)), dV = 2ⁿ det Ω dm. `ip` is linear in the first argument. On D the base −ρ is positive and Ω is positive definite, so no junk from `rpow` or the inverse. `ip` of L² forms is an integral of an integrable function. |
| `IsTest`, `IsWeakDbar` | distributions | Correct sign. The definition does not ask for local integrability, but in every statement both forms are in some L²_α, hence in L²_loc. |
| `IsClosedL2`, `IsCoclosedL2`, `IsProj` | 𝒦_α, 𝒦_α^⊥ | Correct. 𝒦_α is graded and different degrees are orthogonal, so mixed degree is harmless. On the degree-0 part `IsProj` is the Bergman projection. |
| `IsCanonical` | K_α, p. 247 | Correct (section 2.2). |
| `IsAdjointDbar` | Dom ∂̄*_α, p. 252 | Correct (section 2.3). |
| `SmoothUpTo` | 𝓔_* | Correct (`ContDiffOn ℝ ∞` on the closure of a smooth domain). |
| `Solvable` | after Thm 2.2 | Correct (section 2.1). |
| `dbarStar` | Prop. 3.1, p = 0 | Correct; numerically it is the formal adjoint for a non-diagonal, non-constant β (section 2.4). `#J + 1` is the degree q of the argument. |
| `dbarStarBall` | Prop. 3.1 in the ball | Correct (β = 1, B = 1, `gradVec` = z̄), but not tied to `dbarStar` in the challenge file: finding m1. |
| `rhoUp`, `lift` | ρ̃, f̃ | Correct. |
| `opM` | Prop. 5.4 | Correct: b_I = (−1)^{#I} g_{I∪{last}}, since dz̄_I∧dξ̄ = (−1)^{#I}dξ̄∧dz̄_I; factor −τ̄/√(−ρ), constant (α−1)/π, point (ζ,√(−ρ)τ) as printed. |

## 2. The points to settle

**2.1 `Solvable`: implied by Theorem 2.2, not stronger.** Let f be a closed (0,q+1)-form in L²_α. Since −ρ is bounded on D, ‖f‖²_{α+1} ≤ C‖f‖²_α < ∞, and (2.3) gives u with
∂̄u = f and ‖u‖_α < ∞. Its degree-q component also solves the equation. For q+1 > n, f = 0. The range of q (from 0) and α > 0 are the paper's; if D is not connected, Theorem 2.2 is applied to its finitely
many components. It is an explicit hypothesis exactly where the paper uses the existence of K_α (`exists_isCanonical`, `prop37`, `eq36`), and is proved for the ball. It does not contain the gain α+1 → α of (2.3).

**2.2 `IsCanonical`: the paper's K_α, also for non-closed f.** The paper prescribes K_α on 𝒦_α (minimal solution) and on 𝒦_α^⊥ (zero). By linearity K_αf = K_α(Πf), Π the projection on 𝒦_α, and this is
the Lean relation: ∂̄u = Πf, u ⊥ 𝒦_α. For closed f, Πf = f a.e.; for f ⊥ 𝒦_α, Πf = 0 and u ∈ 𝒦_α∩𝒦_α^⊥ = 0. A component of u in a wrong degree (including top degree) is closed and orthogonal to 𝒦_α, so 0.
The relation is functional a.e. on D, for every α > 0 and without `Solvable` (`IsCanonical.ae_eq`), and total on L²_α forms with f_∅ = 0 under `Solvable` (`exists_isCanonical`), so statements that take it as a hypothesis are not vacuous.
Only defect: `f ∅ = 0` is asked at every point of ℂⁿ, not a.e. on D (m9).

**2.3 `IsAdjointDbar`: the von Neumann adjoint, usual domain.** The condition is (u,g)_α = (∂̄u,f)_α for all u ∈ L²_α with weak ∂̄u ∈ L²_α, the conjugate of the paper's (g,u)_α = (f,∂̄u)_α on p. 252. Test forms are in Dom ∂̄, so
g is unique a.e. No boundary condition is hidden and none is missing. In degree 0 it gives ∂̄*f = 0.

**2.4 `formInner`: Ω⁻¹ is the right Gram matrix, not its transpose or conjugate.** If Ω = i∑H_jk dz_j∧dz̄_k = i∑e_a∧ē_a, e = A dz, then H = AᵀĀ and ⟨dz̄_j,dz̄_k⟩ = (H⁻¹)_jk.
`gram.py` computes the reference inner product independently, by expanding in a random orthonormal coframe (random Hermitian, non-diagonal H, 40 samples for each n). Largest absolute errors:

| n | with Ω⁻¹ | with (Ω⁻¹)ᵀ | volume 2ⁿdet | (2.1) first | (2.1) second | ∂ρ⌟ |
|---|---|---|---|---|---|---|
| 1 | 2e-15 | 2e-15 | 2e-15 | 5e-16 | 2e-15 | 4e-15 |
| 2 | 8e-12 | **79** | 2e-13 | 1e-14 | 1e-13 | 3e-12 |
| 3 | 3e-13 | **36** | 3e-12 | 8e-15 | 6e-13 | 1e-12 |

The constant of Prop. 4.1 (i) (factor 2π/(α−1)) is also confirmed (1e-15). i dz∧dz̄ = 2dx∧dy gives the volume 2ⁿ·Lebesgue.
`adjoint2.py`: n = 2, α = 3/2, ρ non-quadratic with G₀₁ = −0.148−0.157i at the test point; Lean's `dbarStar` against integration by parts of the weighted density: agreement to 6e-24 in every component.

**2.5 Range of α in Section 4.** Paper: Prop. 4.1 (i), (iv), (v) and Theorem 4.3 for α ≥ 1, where α = 1 is the statement for the boundary complex ∂̄_b; (ii) has no α, plus the equivalence with ∂̄_b f̃|_b = g̃|_b;
(iii) α > 1 for smooth f, plus α = 1 with ∂̄*_b. Lean: (i), (iv), (v), Theorem 4.3 for **α > 1**; (ii), (iii) for every real α, without the boundary parts. The missing case α = 1 is listed in blueprint/README §1, and N-10 explains
correctly why the printed (,)_b makes it wrong for non-constant B.

**2.6 Numbered items of Sections 1–4 missing from the challenge.**

| Item | Listed as missing in blueprint/README? |
|---|---|
| Boundary complex, Prop. 4.1 / Thm 4.3 at α = 1, Prop. 4.2 | yes |
| Prop. 3.1, 3.2 for p ≥ 1 | yes ("(0,q)-forms"); false as printed, N-20, N-21 |
| (3.6), second line, and the operator E_α | **no**; README §2 claims (3.6). Only M03 line 15 says "not pinned" → M1 |
| Estimate (2.3) | only implicitly ("its weak form"); N-122 is explicit → m3 |
| Lemma 3.5 | **no**: the scope row "Props 3.1–3.7" suggests it is covered; it is false as printed, N-26 → m4 |
| Remark 1, (2.4) | **no** → m5 |
| (1.4) Henkin–Skoda estimate | **no** (quoted from the literature in the paper) → m5 |
| (4.1) | not a separate statement; it is inside `prop41_i` → m5 |
| Last sentence of Thm 4.3 (K_αf smooth iff its boundary values are) | **no**; depends on Prop. 4.2 → m5 |
| (1.1), (1.2), (1.3); (1.5) | present; (1.5) is (5.2). (2.2), (3.1)–(3.4) are proof steps. (3.7) is a guess, refuted by `remark2_sharp` |

## 3. Statements

| Paper | Lean | Differences and tests | Verdict |
|---|---|---|---|
| Lemma 2.1, (2.1), p. 249 | `lemma21_inner`, `lemma21_volume` | Any forms, mixed degree allowed, every z ∈ D (critical points of ρ included). 2ⁿ·Lebesgue cancelled on both sides of the second. | faithful |
| B smooth, nonvanishing | `lemma21_bigB` | B > 0 on D̄: slightly more. | faithful |
| Theorem 2.2, p. 250, α > 0 | `Solvable`; `solvable_ball` | General D: hypothesis. Ball: weak form without (2.3). | weaker, as the paper says suffices; m3 |
| Prop. 3.1, p. 251, (p,q) | `prop31` | p = 0. f only C¹ in D, g a test form (paper: both compactly supported): stronger. No condition on α; for α ∈ {0,−1,…} both sides are 0 as Γ is 0 in Lean, harmless. | faithful for p = 0 |
| Prop. 3.2, p. 252 | `prop32` | Any open U, f ∈ C², all α. States it for `dbarStarBall`. | faithful for p = 0; m1 |
| Prop. 3.3, p. 252, α > 0 | through `prop36` | Follows, since smooth forms and their ∂̄ are in L²_α and weak = classical; not stated. | implied; m2 |
| Prop. 3.4, p. 253, α ≥ 1 | `prop34` | Hypothesis "∂̄*_αf = g ∈ L²_α weakly", tested on all test forms: the right reading. α = 1 included. Only the non-trivial direction. The corollary "f ⊥ 𝒦_α iff ∂̄*_αf = 0, q ≥ 1" is not stated. | faithful; m2 |
| Prop. 3.6, p. 253, α > 0 | `prop36` | g in the full Dom ∂̄. | faithful |
| K_α, P_α defined, p. 247 | `exists_isProj`, `IsProj.ae_eq`, `exists_isCanonical`, `IsCanonical.ae_eq`, `exists_isCanonical_ball` | a.e. uniqueness, correct. | faithful |
| — | `IsCanonical.norm_le` | Not in the paper; for all f, α > 0; n = 0 trivial. | addition |
| (1.3), p. 247 | `homotopy` | f, ∂̄f ∈ L²_α, that is f ∈ Dom ∂̄. K_α on positive degree, P_α on degree 0 (convention N-04). Conclusion weak ∂̄w = f−p−v; its ∅-component gives K_α∂̄f = f−P_αf on functions. No `Solvable`, since K_α values are hypotheses. | faithful |
| Prop. 3.7, (3.5), p. 253 | `prop37` | v = K*_αf (adjoint tested on the whole graph of K_α), ∂̄*v = f−Πf. (3.5) follows with ∂̄K_αf = Πf₊, which is in the definition of `IsCanonical`; f₊ is the positive-degree part. Any f ∈ L²_α, functions included. | faithful |
| (3.6), p. 254 | `eq36` | See **M1**. | **incomplete** |
| Remark 2, pp. 254–255 | `remark2_sharp`, `remark2_kernel_disc`, `remark2_not_surjective` | The first refutes the paper's guess (3.7) for 0 < α < 1, all 1 ≤ q ≤ n (N-37). The second holds for all α > 0; ∫(1−\|z\|²)^{−α}\|h\|² < ∞ is contained in f ∈ L²_α. Third: 0 < α ≤ 1, u with finite ∫(1−\|z\|²)^{α−2}\|u\|², as printed. | faithful, first one corrected. Not covered: the remarks that the image of ∂̄ in the norms ‖·‖_{ℓ,ω} is dense in 𝒦_α for α ≥ 1 and equal to it for α > 1 (m5) |
| ρ̃ is defining, p. 255 | `IsDefining.rhoUp` | – | faithful |
| Prop. 4.1 (i) | `prop41_i`, `prop41_i_mem` | α > 1. The identity is claimed for all f, g, also non-integrable; then both integrals are 0. The membership is separate, so nothing is hidden. | faithful for α > 1 |
| 4.1 (ii) | `prop41_ii` | Extra hypothesis f, g ∈ L²_α. | m6 |
| 4.1 (iii) | `prop41_iii` | Every f, α, z ∈ D̃: stronger. For non-differentiable f both sides use the same junk value. | faithful |
| 4.1 (iv), (v) | `prop41_iv`, `theorem43_proj` | α > 1; (v) with f₁ = u, f₂ = f−u. | faithful for α > 1 |
| Theorem 4.3, p. 258 | `theorem43_canonical`, `theorem43_proj` | α > 1. An equivalence of relations; with existence and uniqueness it gives (K_αf)~ = K̃_{α−1}f̃ a.e. `theorem43_proj` covers all degrees, so P_α too. | faithful for α > 1 |
| Prop. 5.4, p. 263 | `prop54` | α > 1 (implicit in the paper); every f ∈ L²_α(D), g ∈ L²_{α−1}(D̃), Mg ∈ L²_α included. | faithful |

Degenerate cases: for n = 0, D is a point, every form is closed and all statements are true and trivial. For n = 1 all are meaningful. Mixed degree is harmless everywhere (graded relations). Boundary values of `fderiv` play no role: all statements are inside D or a.e. on D.

## 4. Findings

**M1 (major) — (3.6) is only partly stated.** Paper: □_αE_αf = f−P_αf for f ∈ L²_α **and** E_α□_αf = f−P_αf for f ∈ Dom □_α, with E_α = K_αK*_α+K*_αK_α. `eq36` says only that some e in Dom □_α satisfies □_αe = f−P_αf.
The docstring says "`e` is `E_αf`", but nothing in the statement says so (e + h, h ∈ A²_α, also satisfies it), and the second identity is absent. The statement is true and not vacuous, but it is solvability of □_α, not (3.6). NOTEBOOK N-33 treats the proof of both lines and
does not record that only a weaker form is pinned.
*Fix* (everything is already proved in `HilbertComplex/Canonical.lean`): move `IsCanonicalAdj` and `IsGreen` to `Defs.lean` and replace `eq36` in the list of statements by
```lean
theorem exists_isGreen (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) : ∃ e, IsGreen ρ α f e
theorem IsGreen.box_eq (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {e f₀ p : Form n}
    (h : IsGreen ρ α f e) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0) (hp : IsProj ρ α f₀ p) :
    ∃ a b c d, IsAdjointDbar ρ α e a ∧ IsWeakDbar (dom ρ) e b ∧ IsWeakDbar (dom ρ) a c ∧
      IsAdjointDbar ρ α b d ∧ MemL2 ρ α c ∧ f - p = c + d
theorem IsGreen.of_box (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    {a b c d e f₀ p : Form n} (ha : IsAdjointDbar ρ α f a) (hb : IsWeakDbar (dom ρ) f b)
    (hc : IsWeakDbar (dom ρ) a c) (hd : IsAdjointDbar ρ α b d) (hc' : MemL2 ρ α c)
    (he : IsGreen ρ α (c + d) e) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0)
    (hp : IsProj ρ α f₀ p) (J : Finset (Fin n)) : e J =ᵐ[volume.restrict (dom ρ)] (f - p) J
```
`IsCanonicalAdj` and `IsGreen` become statement-level definitions, so CHChallenge.lean must be regenerated.
I checked these three statements: they are the two lines of (3.6) and the totality of E_α. If they are not added, the docstring of `eq36` must drop "`e` is `E_αf`" and the README must list the second line as missing.

**m1 (minor) — `dbarStarBall` is not linked to `dbarStar` in the challenge.** `prop32` and `theorem52_box` speak of ∂̄*_α through a second definition, so a reader must verify by hand that it is the adjoint.
*Fix*: add the library theorem `dbarStar_rhoBall (α : ℝ) (f : Form n) : dbarStar (rhoBall n) α f = dbarStarBall α f`. Not in the NOTEBOOK.

**m2 (minor) — forms of Props. 3.3 and 3.4 not stated.** Prop. 3.3 is only named in the docstring of `prop36`; `prop34` has one direction of the "if and only if"; "f ∈ 𝒦_α^⊥ iff ∂̄*_αf = 0" (p. 253) is absent. All are short consequences.
*Fix*: state `prop34` as an equivalence (`IsAdjointDbar ρ α f g ↔ ∀ φ, …`), or say in the docstrings that the converse is the definition applied to test forms.

**m3 (minor) — the estimate (2.3) is not formalized, not even in the ball.** `norm_le` has ‖f‖_α, not ‖f‖_{α+1}. N-122 records it correctly. *Fix*: say it in README §1, row Thm 2.2.

**m4 (minor) — README §1, row "Props 3.1–3.7", hides that Lemma 3.5 is not formalized.** *Fix*: add "Lemma 3.5: false as printed (N-26), not formalized; Prop. 3.4 is proved without it".

**m5 (minor) — items not formalized and not listed.** (1.4); Remark 1, (2.4); (4.1) as a separate statement; the last sentence of Theorem 4.3; the claims of Remark 2 on the image of ∂̄ for α ≥ 1 (dense) and α > 1 (all of 𝒦_α); ∂̄Mg = M∂̄g (p. 257; I found only the closed case, `isClosedL2_opM`). *Fix*: list them in README §1.

**m6 (minor) — `prop41_ii` assumes f, g ∈ L²_α**; the paper has no such hypothesis, and local integrability is what is needed. Harmless for all uses in the paper. *Fix*: weaken to local integrability of the coefficients on D, or mention it in the docstring.

**m7 (minor) — docstring of `prop31`** does not say that the paper's statement is for (p,q)-forms and false for p ≥ 1 (N-20). *Fix*: "on (0,q)-forms; for p ≥ 1 see N-20".

**m8 (minor) — docstrings of `prop41_*` and `theorem43_*`** do not say α > 1 only (the section title does). *Fix*: add "for α > 1; the case α = 1 is about ∂̄_b and is not formalized".

**m9 (minor) — `IsCanonical` asks `f ∅ = 0` on all of ℂⁿ.** An a.e. or on-D condition would be invariant. The effect is only that `homotopy` and `theorem43_canonical` need the normalized representative of ∂̄f in degree 0. *Fix*: none necessary; mention in the docstring.

## 5. NOTEBOOK entries for Sections 1–4

Reworked by hand and correct: N-10 (limit of the weight, and the test n = 1, ρ = c(|z|²−1), B = c), N-15, N-20 (only its test n = 1, bidegree (1,1)), N-22, N-26 (𝒫f = 0; 2c < α+1 for f ∈ L²_α; 2c > α for the Cauchy–Schwarz factor), N-31, N-32, N-33 (first formula). Compared with the scan and correct: N-04, N-29, N-48.
N-37 agrees with `remark2_sharp`; I did not recompute the hypergeometric argument. The other entries of Sections 1–4 were read and I saw no conflict with the scan or the Lean file, but I did not recheck them. N-20 and N-21 for n = 2 rest on the scripts named there.
Every place where Lean deviates because the paper is wrong (p = 0, (3.7), Lemma 3.5) is recorded. The differences without an entry are formalization choices: M1, m1, m6, m9.
