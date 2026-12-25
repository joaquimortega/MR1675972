# rv19: review of part B of module M15 (`blueprint/M15_SolvabilityB.md`, `SolvabilityB/{Neighbourhood,Trace,Restrict,Extension}.lean`, `SolvabilityB.lean`)

## Verdict
**Accept, after one small change of two statements (m1).** All statements are true as written, and they chain; the proofs in the document are complete and right; the constants are uniform in s, ε, w and b where this is needed.
**Blockers: none. Majors: none.** Seven minor findings. Only m1 changes a statement, so it must be done before the freeze.
E(q) (`exists_isWeakDbar_shell`) was taken as given; `solvableB` has today the axiom `sorryAx` (all proofs of the module are `sorry`), as expected.

Independent referee, 25 December 2026. No file of the author was changed. Tests and scripts: `scratch/rv19b/`.

## 1. Findings

**m1 (minor, but it changes frozen statements). `Restrict.lean`, `sq_norm_integral_shell_le` and `exists_tendsto_shell_hyperfilter`: the hypothesis `hχ : ContDiff ℝ ∞ χ` is not used.**
The proof bounds the norm of the integral by the integral of an integrable bound (`norm_integral_le_of_norm_le`), and this needs no measurability of `deriv χ`. I compiled a proof of the first one with `hχ` (`scratch/rv19b/unused.lean`):
Lean gives the warning "Variable name `hχ` is not explicitly referenced". With frozen statements the implementer cannot remove it. *Repair:* delete `(hχ : ContDiff ℝ ∞ χ)` in both:
```lean
theorem sq_norm_integral_shell_le (hρ : IsDefining ρ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {a ψ : (Fin n → ℂ) → ℂ}
    (ha : MemLp a 2 (volume.restrict (dom ρ))) (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) : -- conclusion unchanged

theorem exists_tendsto_shell_hyperfilter (hρ : IsDefining ρ) {C : ℝ}
    (hC : ∀ s, |deriv χ s| ≤ C) (h2 : ∀ s, 2 < s → deriv χ s = 0) {ε : ℕ → ℝ} -- the rest unchanged
```
`exists_linearMap_tendsto_shell` and `exists_memLp_tendsto_shell` keep `hχ`: the sum of two integrals needs integrability (`hχ.continuous_deriv (by simp)`). The second lemma was compiled without `hχ`, from the first one without `hχ` (`scratch/rv19b/unused2.lean`): so both corrected statements are proved. The two scratch files may be used by the implementer.

**m2 (minor, §6, list of files to change at the end is not complete).** After the join these texts are false:
* `Defs.lean`, docstring of `SolvableB`: "It is a hypothesis where it is used." → "It holds for every defining function: `solvableB`." (`CHChallenge.lean` copies it: regenerate.)
* `Boundary/Hilbert.lean`: docstring "`K_b` is defined on `L²_b`, if the range of `∂̄_b` is …" (goes with `exists_isCanonicalB`: drop the condition) and the title "Existence of `P_b`, `S_b` and `K_b`". `Boundary/Space.lean`: "uniqueness, and the homotopy relation" in the header.
* `README.md` line 42 (and `solvableB` in the table, line 28); `formalization.yaml` lines 52, 66, 308, 316, 618; `blueprint/README.md` line 13; `blueprint/M12_Boundary.md` (section 5, and the copies of the two statements at 886 and 917); NOTEBOOK N-16 and N-131.
* `comparator/config.json`, `challenge.json`: add `CH.solvableB`. Without it no main theorem mentions `SolvableB`, and the generator, which copies the definitions that the main theorems use, would drop the definition and the result would not be certified.

**m3 (minor, `Extension.lean`, `isDegree_dbar`).** The theorem exists: `CH.IsDegree.dbar_succ` (`PolyForms/Operators.lean:530`), which part B does not import. It is used only inside `Extension.lean`. *Repair:* make it `private theorem isDegree_dbar`, so that the library has one public copy; the 8-line proof is right.

**m4 (minor, simplification, `Restrict.lean`, `sq_integral_norm_mul_le`).** It is in Tau Ceti (compiled, same scratch file; the module is in the shared store):
`import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz`, proof `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha.norm hb.norm`. The statement can stay.

**m5 (minor, simplification, `Extension.lean`, `exists_integral_normSum_tang_le`).** `hilbert_equiv` (private, `Boundary/Hilbert.lean:45`) has the bound `∫‖tang ρ h x‖² ≤ A (ipB h h).re` for the sup norm. With `normSum v ≤ 2ⁿ‖v‖²` (`norm_le_pi_norm`, `sum_le_card_nsmul`) this lemma
takes about 10 lines instead of 25. Then `hilbert_re_ipB` need not become public, but `hilbert_equiv` must.

**m6 (minor, table of private lemmas in §6).** Two private lemmas of `Solvability/DonnellyFefferman.lean` are missing in the table, and are needed several times: `integrableOn_normSum` (normSum of a form of L²(U) is integrable: §3 `HasTrace.exists_isWeakDbarB` step 2, §4.3 step 3) and
`locallyIntegrableOn_of_memLp_two` (the hypotheses `LocallyIntegrableOn` of `HasTrace.isWeakDbar`, `integral_wedge_mul_cutoff`, `IsWeakDbar.sub`). Make them public, otherwise each implementer proves them again.

**m7 (minor, names).** The names cited in the document were extracted (506 tokens) and checked in Lean (`names.log`); what does not resolve (`bad.txt`) is a file name, a local term such as `h.c_pos`, a suffix, a new name, or a private lemma. No cited library lemma is missing. Two are deprecated and give warnings: `MemLp.mul'` → `MemLp.fun_mul` (`memL2B_of_memLp`);
`setIntegral_eq_of_subset_of_forall_diff_eq_zero` → `setIntegral_eq_of_subset_of_forall_sdiff_eq_zero` (`exists_measureReal_closedBall_le`, `sq_norm_integral_shell_le`).
In `integral_wedge_mul_cutoff` the text does not say why `deriv χ` is smooth: `(contDiff_infty_iff_deriv.1 hχ).2`.

## 2. The statements, one by one

**Neighbourhood.** All true. `IsCollar` has the right fields: `isCompact` is asked for all `s < s₀`, also negative, and holds there (closed part of the compact `closure N`). `exists_isPshExhaustion` and `exists_isWeakDbar` hold for all `s < s₀`, also `s ≤ 0`, where `U_s` may be empty.
`exists_isWeakDbar`: with `r = ρ + (-s)` the constant is the `70/c` of the stub, and `T` does not enter it; `hrT` has no sign condition, so `U_s = ∅` is harmless. `exists_isWeakDbar_dom_shell`: the order is `∃ C, ∀ q f ε, ∃ u`, as needed for a sequence `ε_k`.
`mem_closure_dom_of_fderiv_ne_zero` needs only differentiability at `z`: right (one-sided slope). `volume_frontier_dom`: the translates by `(k+1)⁻¹v` are disjoint by the theorem of Rolle on a segment inside the ball; right.
**Trace.** All true, with sup-norm balls: `ContDiffBump` on `Fin n → ℂ` uses the distance of the space. `S` need not be measurable: `setIntegral_eq_integral_of_forall_compl_eq_zero` has no such hypothesis, and `volume.restrict S` is s-finite. `dbar_moll_indicator` needs no integrability of `v`:
both sides are the same integral `∫_U v_J ψ`, junk or not. `exists_norm_moll_indicator_sub_le`: `δ` does not depend on `b`, `U`, `x`. `δ ≤ 1` in `exists_measureReal_closedBall_le` is used (for `K' ≤ K'/δ`) and is available (`κs₀ ≤ 1`).
**Restrict.** All true. `HasTrace` with `φ` smooth on ℂⁿ without compact support is harmless (`D` bounded, `σ` finite). `exists_isWeakDbarB` needs no measurability of `f`: `f` enters only through the equation `HasTrace`. **3ε shells:** in `D \ S` one has `-ρ/ε ≥ 3 > 2`, so `χ' = 0`;
the shells of `sq_norm_integral_shell_le`, of `hB` and of E(q) with `ε := 3ε_k` are the same set `{-(3ε_k) < ρ < 0}`, also as terms; `P_k → 3∫|ψ|²dσ`, constant `3C²B`. `B ≥ 0` follows from `hB 0`. The integrands of `integral_wedge_mul_cutoff`, `exists_memLp_tendsto_shell` and
`integral_wedge_tang_eq_sum` agree as terms with `ψ = θ_k ∂̄_jφ`.
**Extension.** All true, for forms of mixed degree where the statement allows them. **`KillsClosed`:** both cases give it for all bumps with balls in `U_s`; the estimate uses it for `g = w - v`, which has degree `m`. In the second case the degree is `m+1`, and E(m) with `ε = 1` gives the primitive.
**Quantifiers of `exists_sq_norm_integral_moll_le`:** `C = a_f C_t 140/(κc)`; `a_f` depends on `f`, `C_t` on `ρ`, and `s` cancels between `1/δ = 1/(κs)` and `(140/c)s`. So `∃ C, ∀ w s b` is right. `exists_sq_norm_integral_le`: the limits `s_k → 0` are justified (uniform convergence on `∂D`; `|∂D| = 0`).
`exists_projB` gives exactly the `p`, `e` of repair F6; its hypothesis `hcl` is `integral_pairTop_eq_zero_of_tendsto` term by term.
**SolvabilityB.** All true. `hpn : p ≤ n` in `exists_isWeakDbarB_of_orthogonal` is used in the case distinction.
**Special cases.** n = 0: `D = ℂ⁰`, `∂D = ∅`, `σ = 0`, `s₀ = 1`; nothing fails. n = 1: `θ∧(∂̄u) = 0`, both sides of all identities of §4 vanish; `p = 0` and `p = 1 = n` are the trivial cases. n = 2: `p = 1`, `m = 0`, first half only, E(0). Degree n-1 is excluded from the second half by `m + 1`, as it must be
(θ∧f = dz̄₁∧…∧dz̄ₙ is closed and pairs with K = 1).

## 3. `solvableB`
It proves `SolvableB` of `Defs.lean`, both halves; `#check` gives `IsDefining ρ → SolvableB ρ` and nothing else. The definition is not changed in the worktree (`git diff`). No axiom, `opaque` or `native_decide` in the new files.

## 4. The import solution
It is right. `scratch/rv19b/graph.py` builds the import graph of the project with the changes of §6 (new `Boundary/Homotopy.lean`, `Stub` deleted, `Shell` imported by `Neighbourhood`): no cycle, no missing file, all files reached from the root. `Boundary.lean` is imported only by the root.
The closure of `SolvabilityB` contains `Boundary/{Level,Existence,Limit,Space,Hilbert,Fibre,Weak}` and no file that uses `homotopyB` or `exists_isCanonicalB`; nothing else in the project uses them (grep; the other hits are the texts of m2). A `diff` of `HomotopyTest.lean` with lines 666–856 of `Space.lean` and
454–464 of `Hilbert.lean` shows only the dropped hypothesis and the calls; the test compiles today. The 164 new names (with namespaces) do not clash with the 2,678 names of the project and PaperLib, except the intended `exists_isWeakDbar_shell` in `Stub` and `Shell`, whose statements are equal as text.
Of the proposed better names only `norm_toLp_sq` is near an existing one (`SchwartzMap.norm_toLp_sq` in Tau Ceti, other namespace): no clash.

## 5. What was checked, and how
* By hand: every statement and every proof of the document, all constants, all signs, integrability of all sums that are exchanged with integrals. Hypotheses of the cited lemmas read in Lean output (`names.log`) or in the source.
* Precedence and implicit arguments: the 20 statements with integrals, sums and indicators printed with `pp.parens` (`pp.lean`): they say what is meant.
* Chain test in Lean (`chain.lean`, compiles without `sorry` of its own): `exists_isWeakDbar_dom_shell` from the collar; `exists_memLp_tendsto_shell` from its two lemmas; `KillsClosed` → bound → `F` → `HasTrace` → `u`; the bumps `⟨κs/2, κs⟩` with `exists_radius` satisfy the hypotheses of the estimate; the second-case identity
  with `u = f`, `v = 0`; and `SolvableB ρ` (both halves) from the lemmas of §5 and `space_adj_degPart`.
* Signs (`exact.py`, exact rational arithmetic, written independently of `signs_b.py`, on the ellipsoid `∑ j|z_j|² < 1` and not on the ball, n = 1, 2, 3, mixed degrees): `topSign_insert_mul_sgn`, `pairTop_wedge`, `IsWeakDbarB u (∂̄u)`, `HasTrace F F`, `integral_wedge_mul_cutoff` (with χ(t) = t, t²),
  `sum_sgn_mul_wedge_dzbar_dzbar`, both identities of `hasTrace_of_integral_pairTop`, `dbar_ite_eq`, `integral_wedge_tang_eq_sum`, `IsWeakDbarB.integral_pairTop`, `∫_D(F,∂̄w) = ∫(θ∧F,w)`, the divergence theorem of `Trace`. All hold; for n = 2, 3 each identity has cases with non-zero sides (between 2 and 160).
* The bound of §4.3 for m = 0 on the ball (`ball_m0.py`, exact): for w harmonic of bidegree (p,q), `∫_D|∂̄w|² = q∫|w|²dσ₀`; the harmonic extension is the minimizer, so the best constant is `sup 1/q = 1`, for the norm of the scalar function θ∧f in `L²(σ₀)`. Consistent with the lemma, and it shows that orthogonality to q = 0 (holomorphic functions) is necessary.

**Not checked:** E(q) (refereed in rv18). The numbers of lines. The proofs were not compiled, except the glue above and the two lemmas of m1. No numerical test of the bound of §4.3 for m ≥ 1 or on domains other than the ball.

## 6. Length
Nothing in the plan is much longer than necessary. The library has no trace theorem, no bound of σ on balls, no `|∂D| = 0` for a level set (looked for in Mathlib and Tau Ceti), and no weak compactness on `L²(σ)` in a shorter form. Only m4 and m5 save lines (about 30 in all).
