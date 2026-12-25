# rv19, part A: review of `blueprint/M15_Twisted.md` and the statements of `SolvabilityB/{Twist,CutoffEstimate,TwistedThreeWeight,Shell}.lean`

## Verdict
**Accept after small repairs. No false statement, no missing hypothesis, no gap in the mathematics.** All 67 statements are true as written; they chain; the constants are right; the final theorem is the pinned one.
**Blockers: none. Majors: one (A1, a missing import, one line).** Minors: A2–A8. After A1–A3 the statements can be frozen.

Independent referee, 25 December 2026. I did not look at part B. No file of the author was changed.

## 1. Findings

**A1 (major, one line). `TwistedThreeWeight.lean` cannot see `CH.ThreeWeight`.** Its imports are `CutoffEstimate` and `Twist`; `Hormander.lean` imports `ThreeWeight.lean` privately, so nothing of it arrives. Tested in a `module` with the imports of the file: even the public theorem
`CH.ThreeWeight.exists_weak_dbar_three_weight` is unknown (`scratch/rv19a/names_TwistedThreeWeight.lean`). The proofs of `exists_isCutoffWeights` (`exists_cutoff_seq`, `exists_ramps`, `Ramps`) and `weightedDelBarAdj_properties` (`tsupport_theta_subset`) are impossible without it, also after
§0.6 is applied. The author's test did not show this, because `scratch/m15a/names.lean` is not a `module` and imports `ThreeWeight` itself.
*Repair*, in the header of `TwistedThreeWeight.lean`, after the two public imports (no statement mentions a name of that file, so a private import is enough; `Shell.lean` has the same line already; a copy of the file with this line compiles, `scratch/rv19a/TwistedThreeWeight_import.lean`):
```
import CanonicalHomotopy.Solvability.ThreeWeight
```

**A2 (minor; gap in a proof text). `twisted_cutoff_estimate`, step 3**, uses `integral_finsetSum` and `integral_mono_of_nonneg` for `∑_K F₁`, so it needs the integrability of every `F₁ = η²(∑_j ‖(s_K)_j‖²)ω`. This is proved only inside `twisted_integral_slice`, and no statement gives it.
*Repair*: a new lemma in `TwistedThreeWeight.lean`, before `twisted_integral_slice`, used by both (proof checked in `scratch/rv19a/steps.lean`, 15 lines: `integrable_finsetSum`, `memL2Loc_slice`, `integrable_mul_sq` with `w = η²ω`):
```
/-- The left side of the twisted estimate with a cut-off is integrable. -/
theorem integrable_cutoff_sum_slice {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) (m : ℕ) :
    Integrable (fun z ↦ η m z ^ 2 * (∑ j, ‖signedFormSlice g K z j‖ ^ 2) *
      Real.exp (-(χ z + ψ z))) (piMeasure n) := by
  sorry
```

**A3 (minor). `integral_gradSq_le`: the hypothesis `hU : IsOpen U` is not needed**, and with the proof of the document it is unused (the pointwise inequality holds at every `z`, and `setIntegral_eq_integral_of_forall_compl_eq_zero` asks no measurability). The linter for unused variables would report it in a frozen statement.
*Repair*: delete `(hU : IsOpen U)` from the statement; in `twisted_apriori` the call is `integral_gradSq_le hW (integrableOn_degSq …) m`. Checked in `scratch/rv19a/steps.lean`. In all other statements every hypothesis is used by the proof of the document.

**A4 (minor). §0.6 and §7: the rebuild is larger than the text suggests**: 64 of the 114 modules lie behind `Hormander.lean`. The change itself does no harm (section 4).
The step must end with a build of `CanonicalHomotopy` and of `CanonicalHomotopy.SolvabilityB.Shell` *before* the four workers start: `lbuild --file` reads the compiled files, and without this build the names of §0.6 stay invisible to them.

**A5 (minor). `twist_scalar` is sharp**: at `T = 0`, `x = 0` both sides are `1/ε`. So a blind `nlinarith` will fail; the text of the document (bracket `≤ X/(4ε)` first) is the right way. Add to the text: `mul_le_mul` needs `0 ≤ bracket`, which is `positivity` with `twE_pos`, `twA_pos`, `hε.trans_le (le_twTau hε hx)`.

**A6 (minor). Nonnegative only on `U`.** `normSum (u z)·(τ+A)⁻¹` may be negative outside `U`. In `exists_isWeakDbar_shell` step 4, `setIntegral_mono_set hui` needs `0 ≤ᵐ[volume.restrict U]`: use `(ae_restrict_iff' hU.isOpen.measurableSet).2 (.of_forall fun z hz ↦ …)`. Add this to the text.

**A7 (minor). Two small facts are repeated in several proofs**; as public lemmas of `CutoffEstimate.lean` they save the workers about 40 lines (both statements compile):
```
theorem insert_mem_powersetCard {K : Finset (Fin n)}
    (hK : K ∈ powersetCard q (univ : Finset (Fin n))) {j : Fin n} (hj : j ∉ K) :
    insert j K ∈ powersetCard (q + 1) (univ : Finset (Fin n))

theorem re_leviForm_slice_mul (Φ η : (Fin n → ℂ) → ℝ) (g : Finset (Fin n) → (Fin n → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin n → ℂ) :
    (leviForm Φ z (signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z)
      (signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z)).re =
      η z ^ 2 * (leviForm Φ z (signedFormSlice g K z) (signedFormSlice g K z)).re
```
The first is used in `memL2Loc_slice`, `norm_div_sq_le`, `memL2Loc_twTheta`, `weightedDelBarAdj_properties`; the second is step 4 of `cutoff_estimate` (`hslice_sm`, `hlevi_sm`).

**A8 (minor, wording).** `MemL2Loc.of_weighted`: the letter `h` is used for the pair and for its second part. `h` (the pair) is `(memLp_two_expWeightMeasure_iff _).1 hf`; `hm := h.1.mono_measure …`; the integrability on `U` is `(integrableOn_exp_neg_iff_indicator_open hU).2 h.2`.

## 2. The weights and the cut-offs (question 2)
All fields of `IsCutoffWeights` hold at the same time. This is not only an argument by hand: the construction of the document was run in Lean from the exact statements of `exists_ramps` and `exists_cutoff_seq` (`import all`, `scratch/rv19a/chain2.lean`, no `sorry`; it uses the stated `exp_neg_mul_le_inv` and `gradSq_eq_zero…`).
- `levi_ge`: `R.grad` with `b = 2M` is `2·(2M)·∑‖∂_jψ‖² ≤ r'(Ψ)`, so the factor is 4M; then `r'(Ψ)|w|² ≤ r'(Ψ)L(Ψ)(w) ≤ L(r∘Ψ)(w)`, with `r' ≥ 0`, `r'' ≥ 0`. `le`: `R.le`, at every real `t`.
- `cutoff_grad` for all `m`, all `z`: with the shift `η m = η₀ (k+m+2)` the gradient is `0` off `tsupport` (this contains `z ∉ U`) and where `Ψ z ≤ k+m+2`; elsewhere `γ_ge` with `j = m` applies, its hypothesis is `k+m+2 ≤ Ψ z`, and its index `k+m+2` is that of `η₀` and `S`. Without the shift the field would fail for small `m`.
- `χ = ψ = 0` on `{Ψ ≤ k}`: `r = 0` on `t ≤ k`, `γ = 0` on `t ≤ k+1`.
- The case `M = 0`, `U = ∅`, `n = 0`: nothing special; only `0 ≤ M` is used.

## 3. Statements and proofs (questions 1, 3, 4, 6)

### 3.1 The chain, tested in Lean
The composite statements were derived in Lean from the *stated* (`sorry`) lemmas that the document cites, by the route of the document, each in the environment of its file. The files `scratch/rv19a/chain1–5.lean` compile. They were meant as tests of the chain, but where nothing was left open ("complete" in the table, 15 statements) the test is in fact a proof from the stated lemmas, except that chain2, chain4, chain5 use `import all` in place of the public names. The coordinator decides whether the workers may use them.
| Statement | Test | Result |
|---|---|---|
| `cutoff_estimate` | chain1 | chains with `cutoff_compound_hormander_estimate` on `V`, `sum_integral_curl_le`, `sum_integral_div_le` (shapes agree, also `β = 0`); constant `(1+e⁻¹)2^(n+1)n` right; open: continuity and vanishing of the factor `η²e^{-Φ}` |
| `exists_isCutoffWeights`, `hasWeakDelBarAdjOn_twTheta`, `twisted_pointwise` | chain2 | complete |
| `twisted_integral_slice`, `twisted_apriori` | chain3 | complete |
| `twisted_cutoff_estimate` | chain3 | complete except A2 |
| `weightedDelBarAdj_properties`, `exists_adjMap`, `exists_representative`, `exists_hasWeakDelBarFormOn_of_norm_le`, `norm_pairing_data_le`, `exists_solution_level` | chain4 | complete (with the private `theta`, `theta_properties` for the first two) |
| `isWeakDbar_degPart`, `exists_isWeakDbar_level`, `exists_isWeakDbar_twisted`, `exists_isWeakDbar_shell` | chain5 | complete; the factor between `piMeasure` and `volume` cancels in the bound and in the equation |

### 3.2 The other statements, by hand, one by one
- *Integrals without hypothesis.* In every inequality between integrals the right side is integrable by a hypothesis or by a lemma that is stated, and where the left side may be non-integrable its integrand is `≥ 0` (`integral_mono_of_nonneg`): `sum_integral_curl_le`, `sum_integral_div_le`, `integral_gradSq_le`, step 4 of the shell.
 `cutoff_estimate` has a signed left side; its integrability is inside the library theorem, and it is not needed for the inequality.
- *Degenerate cases.* `U = ∅` (only `isTwist_shell` needs `0 ≤ T`, and it is a hypothesis; the last theorem uses `max T 0`), `n = 0`, `q + 1 > n` (empty index sets, both sides `0`; for `q + 1 = n` the term with `∂̄η∧g` is an empty sum). `M`, `B ≥ 0` are fields. `c` has no sign in `twist_scalar_ineq`, and none is needed.
 `twTau_add_twA_le_shell` has no hypothesis `x ≤ 0`; it is true for all `x ≥ -ε`.
- *Conventions.* `L(φ)(w) = (D²φ(w,w) + D²φ(iw,iw))/4` (`re_leviForm_apply`), `∂_j = ½(D(e_j) - iD(ie_j))`. The sign in `twTheta` is the one of `hasWeakDelBarAdjOn_add_weight` (`+∂ψ⌟g`), and that statement is `twTheta` by definition (chain2). `leviForm` is conjugate linear in the first place; on the diagonal it does not matter.
- *`e`, constants.* `(1+e)·3/2 ≤ 2`, `(1+e)·3 ≤ 4` for `e ≤ 1/3`; the coefficients of `|x|²` are equal on both sides; `4(t+a)|y|² ≤ t·4MPS`. `twist_scalar`: `4·(5/36 + 4/36) = 1`.
- *Limit.* `m → ∞`: the error is `C·B·(m+1)⁻¹·∫_U|g|²e^{-χ}`, finite by the hypothesis on `g`. `k → ∞`: the weight `log(τ+A)` is only continuous, which is all that `exists_isWeakDbar_of_forall_nat` asks.
- *Duality.* `(φ-φ₁)+φ₁ = φ` and `2(φ-φ₁)+φ₁ = 2φ-φ₁`; with `φ = χ`, `φ₁ = χ-ψ+log(τ+A)` the weight is `(τ+A)e^{-(χ+ψ)}`. `φ` must be `C²` (test form `e^φ η̄`), `φ₁` only continuous.

### 3.3 Exact and numerical check
`scratch/rv19a/leaf.py` (22 s, from the Lean definitions, not the author's scripts): `sum_wderivC_mul`, `deriv_twTau`, `re_leviForm_comp`, `re_leviForm_twWeight`, `twTheta_eq` (all `K`, `n = 2`) with symbolic derivatives at 12 points; `le_twTau`, `twTau_le`, `twTau_add_twA_le_mul`, `twE_le`, the shell bound (also `x > 0`) and `twist_scalar` in 60000 cases with 50 digits,
largest ratio 1.0 (A5); `twist_scalar_ineq` in 60000 cases in rational arithmetic with near-extremal `x`, `c` of any sign: no violation, largest ratio 0.9986.

### 3.4 The cited names
Every name cited in sections 1–4 of the document was checked with `#check` in a `module` with the imports and `open` lines of the file that uses it (`names_*.lean`, `.log`). All exist with the hypotheses as used, except A1 and the private ones of §0.6. (`HasCompactSupport.of_isClosed_subset` is not a constant, but dot notation finds `IsCompact.of_isClosed_subset`.)
`CutoffEstimate.lean` imports only `PaperLib`, not Mathlib; the lemmas and the tactics that it needs are visible (tested).

### 3.5 The pinned statement
`exists_isWeakDbar_shell` in `Shell.lean`, in `Stub.lean` and in `M15_RULES.md` are the same (types equal by `rfl`, chain5, last lines; the texts differ in line breaks).

## 4. Section 0.6 of the document (question 5)
- The list of 18 names is complete for the proofs of the document. The other private lemmas that are mentioned (`insert_mem_powersetCard`, `theta_properties`, `levi_truncation`, `exists_bound_wderiv_sq`, `monotone_deriv_of_ramp`, `ThreeWeight.exists_pairing_map`, `…exists_representative`, `…memLp_data`, `betaMatrix_eq_leviForm`) are only models to copy.
- Together with the public import in `Hormander.lean` the missing import A1 is the only other change.
- *Bodies.* `Hormander.lean`, `Solvability.lean`, `Curvature.lean`, `Defs.lean`, `Adjoint/Compare.lean` and the PaperLib files used here are `@[expose] public section`, so `oneForm`, `slice`, `levi`, `degPart`, `normSum`, `weightedDelBarAdj`, `c2CompactFormsOn`, `HasWeakDelBar…On`, `dbarC`, `wderivC` unfold. `ThreeWeight.lean` is not exposed; the list contains
 no definition with a body from it (`Ramps` is a structure, its fields are visible). `leviForm`, `wirtingerDeriv` (TauCeti) are not exposed, but the document uses only their lemmas.
- *Names.* None of the 18 names is declared a second time in the project (a private declaration in a later file with the same full name would be an error).
- *Effect of the public import.* The 47 files of more than 40 lines behind `Hormander.lean` (without `SolvabilityB`) were elaborated as copies with the additional line `public import …CompoundBridge`: no error (`scratch/rv19a/vis/`). This tests the visibility of the names; it is not a rebuild with the changed files.
- *Optional.* If `theta` (as `@[expose] def`), its index type `Idx` and `theta_properties` also became public, `exists_adjMap` would be `⟨theta (fun z ↦ φ z - φ₁ z) φ, fun _ _ _ ↦ rfl⟩`, and `weightedDelBarAdj_properties` and `memLp_exp_mul_adj` about 5 lines each (first two tested in chain4). About 45 lines less; not necessary.

## 5. For cheaper models (question 7)
No declaration has to be split because of the limit of 100 lines; the numbers of lines in the document are realistic (in the tests: `cutoff_estimate` 42, `exists_isCutoffWeights` 43, `twisted_integral_slice` 60, `twisted_cutoff_estimate` 42 and the helper of A2, `exists_representative` 50, `exists_isWeakDbar_level` 48, without the statements). Recommended splits:
1. `twisted_integral_slice`: A2, and the other three integrabilities as a second helper (statement compiled in `steps.lean`, its proof is `hF2`–`hF4` of chain3):
```
theorem integrable_cutoff_twTheta (hU : IsOpen U) (hT : IsTwist U τ A c e M B)
    {η : ℕ → (Fin n → ℂ) → ℝ} (hW : IsCutoffWeights U M χ ψ η)
    (hg : ∀ I ∈ powersetCard (q + 1) (univ : Finset (Fin n)), MemL2Loc U (g I))
    (hh : ∀ K ∈ powersetCard q (univ : Finset (Fin n)), ContinuousOn (h K) U)
    {K : Finset (Fin n)} (hK : K ∈ powersetCard q (univ : Finset (Fin n))) (m : ℕ) :
    Integrable (fun z ↦ η m z ^ 2 * ‖twTheta ψ τ h g K z‖ ^ 2 * Real.exp (-twWeight χ ψ τ z))
        (piMeasure n) ∧
      Integrable (fun z ↦ η m z ^ 2 *
        (leviForm (twWeight χ ψ τ) z (signedFormSlice g K z) (signedFormSlice g K z)).re *
          Real.exp (-twWeight χ ψ τ z)) (piMeasure n) ∧
      Integrable (fun z ↦ η m z ^ 2 * ((τ z + A z) * ‖h K z‖ ^ 2 * Real.exp (-(χ z + ψ z))))
        (piMeasure n)
```
2. `exists_isWeakDbar_level`: steps 1, 2 and 4 as a helper (statement compiled in `split.lean`); what remains is steps 3, 5, 6:
```
theorem exists_solution_level_volume (hU : IsPshExhaustion U Ψ) (hT : IsTwist U τ A c e M B)
    (hfq : IsDegree (q + 1) f) (hf : ∀ J, MemLp (f J) 2 (volume.restrict U))
    (hfc : IsWeakDbar U f 0) (k : ℕ) :
    ∃ (φ₁ : (Fin n → ℂ) → ℝ) (v : Form n),
      (∀ z ∈ U, Ψ z ≤ k → φ₁ z = Real.log (τ z + A z)) ∧
      HasWeakDelBarFormOn (piMeasure n) U q v f ∧
      (∀ K ∈ powersetCard q (univ : Finset (Fin n)),
        IntegrableOn (fun z ↦ ‖v K z‖ ^ 2 * Real.exp (-φ₁ z)) U) ∧
      ∑ K ∈ powersetCard q (univ : Finset (Fin n)), ∫ z in U, ‖v K z‖ ^ 2 * Real.exp (-φ₁ z) ≤
        2 / c * ∫ z in U, normSum (f · z)
```
3. A7. No text is too vague. The most delicate for a cheaper model are the reorderings of factors under the integral (`Integrable.congr (.of_forall fun z ↦ by ring)`; do not use `simp only [mul_assoc]` on both sides of an estimate, it also changes the terms that are abbreviated).

Practical point: the four files import each other. If a worker rebuilds `Twist.lean` or `CutoffEstimate.lean` while another one works on `Shell.lean`, the compiled files change under him. Use `lbuild --file` during the work, and one build at the join.

## 6. What was not checked
- The proofs of the lemmas that stay `sorry` in the chain tests were read and checked by hand (and, where they are formulas, by the script), not in Lean: 15 in `Twist.lean`, 17 in `CutoffEstimate.lean`, and the small lemmas on integrability, supports and pointwise algebra in the other two files.
- No build with the 18 names really public; I used `import all` instead. The author's three copies were compared with the originals (only the announced lines differ), not compiled again.
- The estimates of the number of lines in §0.3 on `CompoundApriori.lean`, and the numerical claims of §0.5 (`expo.py`); I used my own script.
- Theorem T for its own sake (already refereed twice); I found nothing against it.
- Part B, `STATE.md`, and the use of E(q) there.
