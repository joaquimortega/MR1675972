# Review 20, part 2: `SolvableB` is proved (module M15), final state

Independent referee, 25 December 2026. Object: the working tree against `scratch/part1_closed/` and against HEAD (e630310). No file was changed except this report and `scratch/rv20/`.
The statements of the authors about their work were not used.

## Verdict

**Accept after corrections.** The Lean is right: `CH.solvableB` proves the unchanged definition `SolvableB ρ` for every `IsDefining ρ` and every `n`, with the three standard axioms; `exists_isCanonicalB` and
`homotopyB` lost exactly the hypothesis `SolvableB ρ`; no other main statement and no definition changed. **No blocker. One major, a text:** the two blueprint documents of M15 are still the plan of the work and
contain false sentences. All other findings are minor; none concerns the mathematics or a statement in Lean.

## Findings

### Blockers

None.

### Major

**1. `blueprint/M15_SolvabilityB.md`, `blueprint/M15_Twisted.md`: they are the plan, not a description of the proofs, and some sentences are false.** `blueprint/README.md` line 26 says that "the module documents
M01–M15 describe the proofs as they are". False now: "no proof of this part has been written in Lean" (`M15_Twisted` line 56), "nothing here has been proved in Lean except …" (line 344), a file `Stub` with `sorry`
(`M15_SolvabilityB` lines 36, 37, 350), lemmas that are "private, to be made public" (they are public), "Checked: Lean (when finished)" (line 359). There are also requests to the coordinator, work orders ("copy",
"delete"), and many references to `scratch/`, which is not in the repository. The same was corrected for M14 after rv16 (finding 7).

`M15_SolvabilityB.md`:
* Line 9 → "* Reviews: `reviews/rv17_M15_paper.md` (the proof on paper; the labels B1–B3, F1, F6–F10 are from there) and `reviews/rv19_partB.md`."
* Line 36: delete the row `Stub`. Line 37, imports → "`Solvability`, (not public) `Shell`". Line 39: add "(not public) `Boundary.Existence`, Tau Ceti (Cauchy–Schwarz)". Line 42: "(**new, at the end**)" → "(new)".
* Line 47: "Differences from `scratch/M15_paper_proof.md`" → "Differences from the proof on paper that rv17 examined".
* Line 56: "(now private in `Boundary/Limit.lean`, to be made public)" → "(`Boundary/Limit.lean`)".
* Line 99: "use the private lemmas" → "with the lemmas"; delete "(to be made public)".
* Lines 174, 195 (twice), 208, 289, 308, 316: delete "private", "private in …", "to be made public"; keep the file names.
* Lines 165, 245, 300: the names of the scripts → "(checked by computer algebra)".
* Line 180, the proof is another one → "`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` for `‖a‖`, `‖b‖`."
* Lines 238–239, the proof of `exists_integral_normSum_tang_le` is another one → "`exists_re_ipB_equiv` (`Boundary/Hilbert.lean`) bounds `∫‖tang ρ f x‖²dσ` by `A (ipB ρ f f).re`, where `‖·‖` is the maximum of the
  coefficients; and `normSum v ≤ 2ⁿ‖v‖²` (`sum_le_card_nsmul`)."
* Section 6 (lines 321–350): replace by "## 6. `exists_isCanonicalB` and `homotopyB` (`Boundary/Homotopy.lean`). `SolvabilityB` uses `Boundary/Space.lean` and `Boundary/Hilbert.lean`; so the two theorems that use
  `solvableB` are in a file after both. The proofs are in M12, sections 5 and 6." In the table (lines 340–348) a replacement of names has destroyed the second column ("`norm_toLp_sq` [`norm_toLp_sq`]"), and
  `IsAdjointDbarB.sub_zero` does not exist.
* Delete sections 7–10. Keep two things, at the end of section 0: the paragraph "Uniformity, in one place" (line 356) and point 3 of section 9 (line 366, why E(q) is used with `3ε_k`).

`M15_Twisted.md`:
* Section 0.3: keep the table; replace lines 50–56 by "The estimate is proved again, from `cutoff_compound_hormander_estimate` and `hasWeakDelBarAdjOn_add_weight`: the absorption is pointwise, before integrating, and
  the left side is `c|g|²`, which is integrable on `U`. The theorem of PaperLib does not follow from this one (its left side is `Q`), nor this one from it."
* Line 61: see finding 9, or "The proof gives `50/c`; the statement has `70/c`."
* Section 0.5: delete "(`scratch/m15a/`, about 15 s each)" and `expo.py`. Delete section 0.6.
* Section 3.4, lines 229–238: name the two lemmas that exist, `integrable_cutoff_sum_slice` (`F₁`) and `integrable_cutoff_twTheta` (`F₂`, `F₃`, `F₄`), and delete line 238.
* Line 267, "Do not open `CH.ThreeWeight`": delete.
* Delete sections 5–9. (Section 8 also names the paper as "of Andersson and Ortega-Cerdà", without Boo.)

### Minor

**2. `blueprint/M12_Boundary.md` was changed only in part.**
* Line 3: add `Homotopy` to the list of files. Line 5: "Depends on: … M15 (only in `Homotopy`)".
* Line 27, "Only `Limit` uses `Existence`" is false now → "Only `Limit` and, through M15, `Homotopy` use `Existence`."
* Titles of sections 5 and 6: add "`homotopyB` is in `Homotopy.lean`", "`exists_isCanonicalB` is in `Homotopy.lean`".
* Section 15 says that it contains the public statements, copied by a script and grouped by file. `homotopyB` is still under `Space.lean` (line 886) and `exists_isCanonicalB` under `Hilbert.lean` (line 918), and the
  nine lemmas that became public are missing: `contDiff_dbar`; `isAdjointDbarB_sub`, `ipB_degPart_zero`, `isAdjointDbarB_degPart`; `re_ipB_self`, `exists_re_ipB_equiv`, `norm_toLp_sq`; `tendsto_integral_mul_cutoff`,
  `IsWeakDbar.integral_mul_cutoff`. Fix: run the script again for `Limit`, `Space`, `Hilbert`, `Weak`, `Homotopy`.

**3. `SolvabilityB/Shell.lean`, `SolvabilityB/TwistedThreeWeight.lean`: the header has no notice of the adapted code.** The module docstrings name the source correctly. `ThreeWeight.lean` has the notice also in the header
(rv16, finding 1). Fix: after the line `Authors:` of both files, the same two lines:
```
Adapted in part from PaperLib, by The Formal Papers Authors (Google DeepMind), Apache 2.0 license;
see the module docstring and VENDORED.md.
```
**4. `VENDORED.md`, last sentence: `CutoffEstimate.lean` and one source are missing.** `re_leviForm_slice_mul` (`CutoffEstimate.lean`) and a step of `twTheta_eq` (`TwistedThreeWeight.lean`) are the steps `hslice_sm`, `hlevi_sm`,
`hsum_sl` of `CompoundApriori.lean`. Fix: "Some proofs in `CanonicalHomotopy/SolvabilityB/TwistedThreeWeight.lean` and `Shell.lean` follow those of `ThreeWeight.lean`, for other weights; some short steps there and in `CutoffEstimate.lean` are
from `CompoundApriori.lean`."

**5. `formalization.yaml`, `acknowledgements`: "The weighted L² estimate behind Theorem 2.2 comes from PaperLib".** It is now also behind `solvableB`. Fix: "behind Theorem 2.2 and the solvability of ∂̄_b".

**6. The twisted estimate has no reference to the literature.** rv17 calls it "of Ohsawa–Takegoshi type"; no text of the library says so, and a reader can think that the method is new. Fix, in the docstring of `Twist.lean` and in
`M15_Twisted.md` after line 4: "Twisted estimates of this type are due to T. Ohsawa and K. Takegoshi (*On the extension of L² holomorphic functions*, Math. Z. 195 (1987), 197–204)."

**7. `SolvabilityB/Extension.lean` lines 145–154: `sq_norm_pairTop_le` is public and not used.** Fix: delete it. All other public lemmas of the new files are used.

**8. Duplicates.** README line 93 says "Some small duplicates remain"; two of the new ones are not small.
* (a) `dbar_moll_indicator` (`Trace.lean`, 50 lines) repeats the proof of the private `dbar_moll_eq_of_mem` (`Adjoint/WeakAdjoint.lean` line 146). One lemma gives both in a few lines, for a set `S` and a bump with any centre. It is
  compiled in `scratch/rv20/Moll.lean` with the two deductions (`rv20_dbar_moll_indicator`, `rv20_old1`, `rv20_old2`); its place is `Adjoint/Mollify.lean`.
* (b) `Shell.lean` and `TwistedThreeWeight.lean` repeat, for general weights, four private lemmas of `ThreeWeight.lean`: `exists_pairing_map`, `exists_representative`, `theta_properties`, `memLp_data`; and `insert_mem_powersetCard`
  is in both. The old ones are the case `φ = W + r∘Ψ`, `φ₁ = φ - γ∘Ψ` of the new ones (by hand, not compiled).
* (c) `MemL2Loc U f` is `TauCeti.MemLpLoc 2 U f (piMeasure n)`; `.zero`, `.add`, `.sum`, `.of_continuousOn` are in Tau Ceti (compiled: `scratch/rv20/Loc.lean`).
* Fix: at least (a). For what is not done, README line 93, add: "`Shell.lean` repeats for general weights four lemmas of `ThreeWeight.lean`, and `MemL2Loc` is a case of `TauCeti.MemLpLoc`."

**9. `exists_isWeakDbar_shell`: the constant `70/c`, where the proof gives `50/c`.** The number has no meaning in the final state; it was kept so that two parallel parts agreed. With `50/c` the last eight lines of the proof become
one: `exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans huB) (by positivity))).trans_eq (by ring)` (compiled: `scratch/rv20/Fifty.lean`). Then `70 → 50` in `Shell.lean` (lines 19, 480), `Neighbourhood.lean` (325, 350), `140 → 100`
in `Extension.lean` (459, 523), and both documents of M15. Optional.

**10. Docstrings.**
* `Extension.lean`, `dbar_ite_eq`: "The form `φ dz̄_J`." → "`∂̄(φ dz̄_J) = ∂̄φ ∧ dz̄_J`."
* No docstring on three lemmas that the text of the files relies on: `HasTrace.isWeakDbar` ("A form with boundary values is `∂̄`-closed in `D`."), `pairTop_wedge` ("`(a ∧ x, y) = (x, a ∧ y)`."), `isWeakDbarB_sum`
  ("The equation `∂̄_b u = f` for finite sums.").
* `Defs.lean`, `SolvableB` (optional; the challenge file copies it): the docstring says that the range *is* `(Ker ∂̄*_b)^⊥`, and the definition has only `⊇`. Add: "Only the inclusions that are not immediate are stated."

**11. `NOTEBOOK.md`.** Last paragraph: delete "16, " from "Not checked independently": the new text of N-16 was checked here, and its main claim is a theorem in Lean. N-16, first sentence: "the subelliptic estimate on
(0,1)-forms" → "the subelliptic estimate on (0,1)-forms, which needs n ≥ 3".

Reminder, not a finding: `comparator/last_run.log` is the run with 83 theorems; the run after this review must replace it.

## 1. Meaning

Page 250 was read in the scan (PDF page 7). The paper: "∂̄_b has closed range, and therefore ∂̄_bu = f is solvable in L²_b for a (0,q)-form f, 1 ≤ q ≤ n−1, if and only if f is orthogonal to Ker ∂̄*_b. For q ≤ n−2 this is equivalent
to that ∂̄_bf = 0."

* **First half of `SolvableB`**: `f ∈ L²_b`, `f ⊥ Ker ∂̄*_b` ⇒ `∂̄_bu = f` with `u ∈ L²_b`. This is the "if", for forms of all degrees together. In degree 0 it is empty (every function is in `Ker ∂̄*_b`, so `f = 0` on `∂D`), and a form of degree
  `n` is `0` on `∂D`; so it is not more than the paper says. The "only if" is immediate from the definition of the adjoint. "Closed range" is the same as the two together.
* **Second half**: `1 ≤ q ≤ n−2`, `∂̄_bf = 0` ⇒ solvable. This is the second sentence; the other direction is `IsWeakDbarB.isWeakDbarB_zero`.
* `u` is not required to have degree `q−1`. Nothing is lost: the component of `u` of degree `q−1` is a solution (compiled: `rv20_degree`).

| n | first half | second half |
|---|---|---|
| 1 | only `f = 0` on `∂D`; true and trivial, as in the paper (no q) | empty |
| 2 | q = 1 = n−1: closed range, the case that does not follow from subelliptic estimates | empty |
| 3 | q = 1, 2 | q = 1 |

* **Definition unchanged.** Only the docstring differs, against part 1 and against HEAD. The value in the compiled library has the same hash as the one of the challenge file of part 1.
* **Not true for a trivial reason** (compiled in `scratch/rv20/Checks.lean`, standard axioms):
  - `bdryMeasure ρ ≠ 0` for every defining `ρ` and `n ≥ 1` (`rv20_bdryMeasure_ne_zero`; divergence theorem with the field `z̄_j`, whose integral is `vol(D)`).
  - In the ball of `ℂ²` the form `z̄_0 dz̄_1 − z̄_1 dz̄_0` is `∂̄_b`-closed, of degree `1 = n−1`, and `∂̄_bu = f` has no solution (`rv20_closed`, `rv20_not_solvable`). So the weak equation is a real condition, the orthogonality in the first half is
    needed, and the bound `q + 2 ≤ n` cannot be weakened.
  - `∂̄u|_b`, `u` smooth, satisfies the hypotheses of the second half (`rv20_nonempty`).
  - The integrals in `IsWeakDbarB`, `ipB` converge for forms in `L²_b` (`integrable_tang`, `integrable_wedge_dzbar_tang`, `MemL2B.integrable`); no conclusion comes from the value `0` of a divergent integral.
* The sign of `IsWeakDbarB` and the matrix `β⁻¹` in `densityB` were derived again by hand: right.
* **`exists_isCanonicalB`** says: for every `D` and every `f ∈ L²_b` there is `u ⊥ 𝒦_b` with `∂̄_bu = f − s`, `s ∈ Ker ∂̄*_b`. So `K_b` is defined on all of `L²_b`, also for `n = 1` (where it is `0`).
* **`homotopyB`** says: for every `D`, `n ≥ 2`, `f ∈ L²_b` with `∂̄_bf = g ∈ L²_b`: `∂̄_bK_bf = f − P_bf_0 − S_bf_{n−1} − K_bg`. This is the relation of p. 251, now without any hypothesis from the literature.

## 2. Nothing hidden

* `#print axioms` for `CH.solvableB`, `CH.exists_isCanonicalB`, `CH.homotopyB`: `propext`, `Classical.choice`, `Quot.sound` (`scratch/rv20/Ax.lean`). The same for all 84 main results, and for all 303 constants of the ten new modules, none of which is
  an axiom, `opaque` or unsafe; no axiom is declared in `CanonicalHomotopy` or `PaperLib` (`AxAll.lean`).
* Text search in `CanonicalHomotopy/`, `PaperLib/`, `CHSolution.lean`: no `sorry`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option`, `nolint`, `import all`, macro or local notation. `run_cmd` is only in the generated challenge
  file. `lakefile.toml` and `PaperLib/` are those of part 1.
* `lake build --no-build` (through `lbuild`): everything is up to date with the sources, and the only warnings are the 84 `sorry` of the challenge file.
* Environment linters on the whole library (`#lint+`, 14 linters, 2762 declarations): no error.

## 3. Old statements

* `scratch/rv20/cmp.py` compares name and statement (for definitions also the body) of the public declarations. Part 1 → now: 2140 → 2337, none missing, two changed: `exists_isCanonicalB` and `homotopyB`, without `(hs : SolvableB ρ)` and nothing else.
* The elaborated types and the values of the definitions of the 207 constants of the challenge file of part 1 were compared by hash with the present library: only the types of these two theorems differ.
* HEAD → now: besides these two, only the changes of part 1 (`Solvable ρ α` dropped; `IsWeakDbar.smooth_mul` replaced by the more general `contDiffOn_mul`, seen in rv16).
* The proofs that moved to `Boundary/Homotopy.lean` are the old ones with `(solvableB hρ)` in place of the hypothesis. In the other old files only `private` was removed, nine private lemmas were renamed, docstrings were added, one import became public.
* The statements of M15 are those of `scratch/frozen_M15/`, all of them; six helpers are new (five private).

## 4. Texts

* Right: `README.md` (84 results; 65 declarations over 50 lines, the longest 91: counted again; the paragraph on `∂̄_b`), `formalization.yaml` except finding 5, `NOTEBOOK.md` N-14, N-16, N-131 except the words in finding 11, `blueprint/README.md` except line 26 (finding 1).
* "No main result has a quoted theorem as a hypothesis" is right: the hypotheses of the 84 theorems were listed; `Solvable` and `SolvableB` occur only as conclusions.
* The yaml has 84 main results, the same names in the same order as `config.json`; every `file` contains its theorem; `literature_dependencies` is empty everywhere.
* No text outside `reviews/` still calls `SolvableB` a hypothesis, except as history (`M12` line 25, `M15_SolvabilityB` line 5, yaml line 607), which is right.
* Blueprint against Lean: the names used in the M15 documents exist, except those in finding 1; the definitions `HasTrace`, `KillsClosed`, `IsCollar`, `IsTwist`, `IsCutoffWeights`, the constants and the order of the quantifiers agree with the code.

## 5. Quality

The ten new files were read completely, with the proofs. The module docstrings describe what the files do, the argument can be followed, and the English is simple. Findings 3, 6–10.

## 6. Comparator files

`config.json`, `challenge.json` and the yaml have the same 84 names, with `CH.solvableB`. The 86 definitions of `CHChallenge.lean` are textually those of `Defs.lean` (`opMB` is not needed and is left out). All 208 constants of the namespace `CH` in the compiled
challenge file have the same type, and the definitions the same value, as in the library (hashes, `HashLib.lean`, `HashCh.lean`). Each of the 84 theorems occurs once.

## What was not checked

* The comparator was not run, and no second kernel was used. The project was not rebuilt.
* The book of Folland and Kohn [13] was not consulted; "quoted from [13]" is taken from the paper.
* Finding 8 (b) was not compiled. The merged lemma of 8 (a), the use of Tau Ceti in 8 (c) and the constant of finding 9 were compiled in separate files, not in the library.
* `PaperLib/` and part 1 were not reviewed again.

Files: `scratch/rv20/` (`Ax`, `AxAll`, `Checks`, `Moll`, `Loc`, `Fifty`, `Lint`, `HashLib`, `HashCh`, `OldCh` `.lean`; `cmp.py`, `unused.py`, `docnames.py`).
