# M15. Solvability of ∂̄_b on ∂D: overview, and part B

Paper: p. 250, the theorem quoted from [13] (Folland–Kohn, *The Neumann problem for the Cauchy–Riemann complex*, 1972): the range of `∂̄_b` in `L²_b(∂D)` is
`(Ker ∂̄*_b)^⊥` (so it is closed), and in the degrees `1, …, n-2` it is `Ker ∂̄_b`. This is the definition `SolvableB ρ` of `Defs.lean`. The module proves
`theorem solvableB (hρ : IsDefining ρ) : SolvableB ρ` for every `n`. Then the hypothesis `SolvableB ρ` disappears from `exists_isCanonicalB` and `homotopyB`.

* Part A, `blueprint/M15_Twisted.md`: the estimate E(q), `exists_isWeakDbar_shell`.
* Part B, this document: from E(q) to `solvableB`.
* Reviews: `reviews/rv17_M15_paper.md` (the proof on paper; the labels B1–B3, F1, F6–F10 are from there) and `reviews/rv19_partB.md` (this document and the Lean statements).
* The numbers in parentheses after the names of the lemmas are the lengths, in lines, that were planned for the proofs.

## 0. Overview of the module

Notation: `D = {ρ < 0}`, `t = -ρ`, `θ = ∂̄ρ` (`dbarRho`), `σ = bdryMeasure ρ` (the measure `σ₀` with `dm = dσ₀ dt`), `T f = θ∧f` (`tang ρ f`), `|v|² = ∑_J|v_J|²` (`normSum`),
`θ_j = ∂ρ/∂z̄_j`, `e_J = dz̄_J`. The norm of `ℂⁿ = Fin n → ℂ` is the sup norm; all balls are balls for it. `D` is bounded, so `vol(D) < ∞`, and `σ` is finite and carried by `∂D`.

**E(q)** (part A). `U` has a strictly plurisubharmonic exhaustion, `r < 0` on `U`, `levi r ≥ c`. For `f ∈ L²(U)` closed of degree `q+1 ≥ 1` and `ε > 0` there is `u ∈ L²(U)` of degree `q`,
`∂̄u = f`, `∫_{-ε<r}|u|² ≤ (50/c) ε ∫_U|f|²`. The constant depends only on `c`. This is the only analytic input. For `q ≥ 1` it is a form of the basic estimate of the `∂̄`-Neumann problem; for `q = 0` it
replaces the estimate for the canonical solution on functions, which for `n = 2` cannot be obtained from the subelliptic estimates of [13] on `∂D`.

**Route of part B.**
1. (`Neighbourhood.lean`) `U_s = {z ∈ N | ρ < s}`, `0 ≤ s < s₀`, with a fixed bounded open `N ⊃ closure D` and one constant `c` for all `s`. `U_0 = D`. E(q) holds on `U_s` with the constant `50/c`.
2. (`Trace.lean`) Regularization `moll b V` with a bump `b` of radius `δ`: `∫_{∂D}|moll b V|²dσ ≤ (C/δ)∫_S|V|²dm`, `S ⊃` the `δ`-neighbourhood of `∂D`.
3. (`Restrict.lean`, **B1**) `HasTrace ρ F f`: `∫_D ∂̄φ∧F dm = ∫_{∂D}(θ∧f)φ dσ` for all smooth `φ` (Stokes: `F` is closed, with the boundary values `f`). If moreover `F ∈ L²(D)` has degree `q+1`, then `f = ∂̄_b u`,
   `u ∈ L²_b`: `u` is a weak limit of `ε_k⁻¹1_{t<ε_k}u_k`, where `∂̄u_k = F` in `D` is given by E(q) with `ε = 3ε_k`.
4. (`Extension.lean`, **B2**) `f ∈ L²_b` of degree `p`, `m = n-p-1 ≥ 0`. If `f ⊥ Ker ∂̄*_b`, or if `∂̄_bf = 0` and `m ≥ 1`, there is a closed `F ∈ L²(D)` of degree `p` with `HasTrace ρ F f`. By Riesz this is the bound
   `|∫_{∂D}(θ∧f, w)dσ| ≤ C‖∂̄w‖_{L²(D)}` for the smooth `w` of degree `m`. On `U_s`: `w = v + (w-v)`, `∂̄v = ∂̄w`, `v` from E(m) with `ε = 2s`. Regularize with `δ = κs`. The closed form `w-v` gives `0`;
   `v` gives `≤ C‖f‖(δ⁻¹∫_{|ρ|<s}|v|²)^{1/2} ≤ C'‖f‖‖∂̄w‖_{L²(U_s)}`, `C'` independent of `s`. Then `s → 0`.
5. (`SolvabilityB.lean`, **B3**) degrees: `p = 0` and `p = n` are trivial, `1 ≤ p ≤ n-1` is 4 + 3.

Where the hypothesis on the degree enters: only in 4, second case. A closed form `g` of degree `m ≥ 1` is `∂̄` of something; for `m = 0` (`p = n-1`) it is a holomorphic function, and the conclusion is false (`θ∧f = dz̄_1∧…∧dz̄_n` pairs with
`K = 1`), as it must be.

| File | Contents | Imports (project) |
|---|---|---|
| `SolvabilityB/Twist`, `CutoffEstimate`, `TwistedThreeWeight`, `Shell` | part A; `Shell` has E(q) | `Solvability`, PaperLib |
| `SolvabilityB/Neighbourhood` | §1 | `Solvability`, (not public) `Shell` |
| `SolvabilityB/Trace` | §2 | `Boundary.Existence` |
| `SolvabilityB/Restrict` | §3 | `Boundary.Hilbert`, `Boundary.Weak`, `Neighbourhood`, (not public) `Boundary.Existence`, `Solvability.ThreeWeight`, Tau Ceti (Cauchy–Schwarz) |
| `SolvabilityB/Extension` | §4 | `Boundary.Limit`, `Restrict`, `Trace`, (not public) `Solvability.ThreeWeight` |
| `SolvabilityB.lean` | §5 `solvableB` | `Extension` |
| `Boundary/Homotopy.lean` (new) | §6 `exists_isCanonicalB`, `homotopyB` | `Boundary.Hilbert`, `SolvabilityB` |

**Differences from the paper.** The paper quotes the result. The proof here does not use the `∂̄`-Neumann problem, subelliptic estimates, or regularity on `∂D`; it uses that `∂D` bounds the Stein domain `D` in `ℂⁿ`. It works for all `n`, in particular for `n = 2`,
where the quotation needs a comment (NOTEBOOK N-16): closed range of `∂̄_b` on functions does not follow from estimates on `∂D` and is false for abstract CR manifolds of dimension 3.

**Differences from the proof on paper that rv17 examined** (simplifications, besides the repairs of rv17):
* Signs. The pairing is `(a,b) = ∑_J (-1)^{∑_{j∈J}j} a_J b_{J^c}`. For it `(c∧a, b) = (a, c∧b)` **without sign and for mixed degrees** (`pairTop_wedge`). It is `± (a∧b)_{top}` with a sign that depends on the degree of `a` only. All parity counts disappear.
* F6. No Riesz representative `s` of the functional `g ↦ ∫(θ∧g, K)dσ` is needed. `f` is projected on the kernel `P` of the functional (`exists_projB`); the difference `f - p` is orthogonal to the range of `∂̄_b`, so it is in `Ker ∂̄*_b`, so it is `0`.
* F8. The bound `σ(B(w,δ)) ≤ (C/δ)|B(w,δ)|` is a consequence of the divergence theorem for the field `ζ·conj θ` with a cutoff `ζ` of the ball. Then the trace bound is Jensen and Fubini. No gradient of `v_s * χ` and no Young inequality.
* F1. The two open conditions (curvature, `ρ > 0` outside `closure D`) need no covering argument: the sets on which they hold are written down and are open.
* Weak limits along the ultrafilter `hyperfilter ℕ`: one filter for all coefficients, no subsequences, no Banach–Alaoglu.

**Uniformity, in one place.** `c, N, s₀, κ` depend on `ρ`; `C_t` on `ρ`; `a_f` on `f`. In `exists_sq_norm_integral_moll_le` the order is `∃ C, ∀ w, ∀ s, ∀ b`. In `exists_isWeakDbar_dom_shell`: `∃ C, ∀ q f ε, ∃ u`. In `exists_memLp_tendsto_shell` the constant `B` does not depend on `k`.

**Why E(q) is used with `3ε_k`.** The cut-off `χ(t/ε)` of `IsWeakDbar.integral_mul_cutoff` has its support in `t ≥ ε`, and its derivative in the shell `ε ≤ t ≤ 2ε`, which is contained in `{t < 3ε}`.

## Conventions for the proofs
`Eventually.of_forall`, `filter_upwards` etc. as in the other files. Repeated facts:
* (C1) `ContDiff ℝ ∞ φ` gives `ContDiff ℝ ∞ (dzbar j φ)` by `contDiff_dzbar (m := ∞) hφ (by simp)`; `(contDiff_dbarRho hρ.contDiff j)` for `θ_j`. `dbar w J` is smooth by `contDiff_dbar` (`Boundary/Limit.lean`).
* (C2) a.e. for `σ` we are on `∂D`: `ae_mem_frontier ρ`; `frontier_subset_closure`; `isCompact_closure_dom hρ`; `rho_nonpos hρ`.
* (C3) continuous functions are integrable for `σ`: `integrable_bdryMeasure_of_continuous hρ`; in `L^∞(σ)`: `memLp_top_bdryMeasure hρ h.continuousOn`. An integrable function times a continuous one: `Integrable.mul_of_top_left` (see `space_integrable_mul` in `Boundary/Space.lean`).
* (C4) `f ∈ L²_b` means `tang ρ f · K ∈ L²(σ)` for all `K`: `memL2B_iff_memLp_tang hρ`, `MemL2B.memLp_tang hρ`, `MemL2B.integrable_tang hρ`.
* (C5) `μ` finite and `f ∈ L²(μ)`: integrable by `MemLp.integrable one_le_two`. `MemLp f 2 μ ↔ Integrable (‖f‖²) μ`: `memLp_two_iff_integrable_sq_norm`.
* (C6) `wedge a v J = ∑ j ∈ J, sgn j J * a j * v (J.erase j)` is the definition; `wedge_eq_sum`, `wedge_single`, `wedge_smul`, `wedge_sum`, `wedge_zero` are in `Fibre/Algebra.lean`.

## 1. Neighbourhoods of `closure D` (`Neighbourhood.lean`; repair F1)

`IsDefining ρ` says nothing about `ρ` outside `closure D` (it may tend to `0`, or be `0`, or not be plurisubharmonic there). `IsCollar ρ N c s₀` collects what is needed: `N` open, bounded, `closure D ⊂ N`; `ρ > 0` on `N \ closure D`; `levi ρ ≥ c` on `N`; the sets
`{z ∈ N | ρ z ≤ s}`, `s < s₀`, are compact. `collar ρ N s = {z ∈ N | ρ z < s} = U_s`. All later constants depend on `ρ`, `N`, `c`, `s₀` only.

**`rho_eq_zero_of_mem_frontier`** (5 lines). `(isOpen_dom hρ).frontier_eq` : `z ∈ closure D`, `z ∉ D`. So `ρ z ≤ 0` (`rho_nonpos hρ`) and `¬ρ z < 0`.

**`exists_isOpen_le_levi`** (45). Let `c₀` be the constant of `exists_le_re_betaMatrix hρ`; `c = c₀/2`. Put `δ(z,p) = ∑_j∑_k ‖betaMatrix ρ z j k - betaMatrix ρ p j k‖` and `N = ⋃ p ∈ closure D, {z | δ(z,p) < c₀/2}`.
* Open: `isOpen_biUnion`, and each set by `isOpen_lt (by fun_prop-like continuity) continuous_const` with `(contDiff_betaMatrix hρ.contDiff j k).continuous`. `closure D ⊂ N`: `δ(p,p) = 0`.
* Bound for `w : Fin n → ℂ`, `z ∈ N` with its `p`: `Re ∑ β_{jk}(z)w_j conj w_k = Re ∑ β_{jk}(p)w_j conj w_k + Re ∑(β_{jk}(z)-β_{jk}(p))w_j conj w_k`. The first is `≥ c₀∑|w_i|²`. For the second, `‖w_j‖‖w_k‖ ≤ ∑_i‖w_i‖²`
  (from `2ab ≤ a²+b²` and `Finset.single_le_sum`), so its modulus is `≤ δ(z,p)∑|w_i|² ≤ (c₀/2)∑|w_i|²` (`norm_sum_le`, `Complex.abs_re_le_norm`).
* Forms: as in the proof of `exists_le_levi` (`Solvability/Curvature.lean`): `rw [← sum_normSq_slice, mul_sum, levi, Complex.re_sum]`, then `sum_le_sum` with `w = slice v K`.

**`mem_closure_dom_of_fderiv_ne_zero`** (30). There is `v` with `L v < 0`, `L = fderiv ℝ ρ z`: take `v₀` with `L v₀ ≠ 0` (`ContinuousLinearMap.ext`, by contradiction) and `v = v₀` or `-v₀`. `g(t) = ρ(z + t•v)` has the derivative `L v` at `0`
(`HasFDerivAt.comp_hasDerivAt`). `HasDerivAt.tendsto_slope_zero_right` : `t⁻¹•(g(0+t) - g 0) → L v < 0` in `𝓝[>] 0`, so eventually `g(t) < g(0) = ρ z ≤ 0` (`Tendsto.eventually_lt_const`, `self_mem_nhdsWithin`), that is `z + t•v ∈ D`. And `z + t•v → z`. `mem_closure_of_tendsto`.

**`exists_isOpen_pos`** (20). `N = {z | ρ z < 0} ∪ {z | fderiv ℝ ρ z ≠ 0}`. Open: `isOpen_lt`, and `isOpen_ne_fun (hρ.contDiff.continuous_fderiv (by simp)) continuous_const`. If `z ∈ closure D` and not `ρ z < 0`, then `z ∈ frontier D` and `hρ.fderiv_ne_zero z` applies (`dom ρ` unfolds to `{z | ρ z < 0}`).
If `z ∈ N`, `z ∉ closure D`: `ρ z < 0` is false (`subset_closure`), so `fderiv ℝ ρ z ≠ 0`; if `ρ z ≤ 0`, then `z ∈ closure D` by the previous lemma: contradiction. So `0 < ρ z`.

**`exists_isCollar`** (50). `c, N₁` from `exists_isOpen_le_levi`, `N₂` from `exists_isOpen_pos`, `O = N₁ ∩ N₂`. `exists_open_between_and_isCompact_closure (isCompact_closure_dom hρ) hO hKO` gives `N` open with `closure D ⊂ N`, `closure N ⊂ O`, `closure N` compact. Bounded: `hN.isBounded.subset subset_closure`.
* `s₀`. On `frontier N`: `z ∈ closure N ⊂ O` and `z ∉ N` (`IsOpen.frontier_eq`), so `z ∉ closure D` and `ρ z > 0`. `frontier N` is compact (`IsCompact.of_isClosed_subset _ isClosed_frontier frontier_subset_closure`). If it is empty, `s₀ = 1`. Otherwise `s₀ = ρ(z₀)` at a minimum (`IsCompact.exists_isMinOn`).
  In both cases `0 < s₀` and `∀ z ∈ frontier N, s₀ ≤ ρ z`: state this as an `obtain`, then argue once.
* Compactness: for `s < s₀`, `{z ∈ N | ρ z ≤ s} = closure N ∩ {z | ρ z ≤ s}`: a point of the right side that is not in `N` is in `frontier N`, where `ρ z ≥ s₀ > s`. Then `IsCompact.inter_right _ (isClosed_le hρ.contDiff.continuous continuous_const)`.
* `n = 0`: `D = N = univ`, all is trivially true with the same proof.

**`IsCollar.collar_zero`** (6). `ext z`; `⟸`: `h.closure_subset (subset_closure hz)`. **`IsCollar.isOpen_collar`** (2): `h.isOpen.inter (isOpen_lt hρ.contDiff.continuous continuous_const)`. **`IsCollar.closure_dom_subset_collar`** (2): `h.closure_subset`, `(rho_nonpos hρ hz).trans_lt hs`.
**`IsCollar.volume_collar_lt_top`** (2): `(h.isBounded.subset fun _ hz ↦ hz.1).measure_lt_top`.

**`IsCollar.memLp_of_continuous`** (12). `K = closure N` is compact (`h.isBounded.isCompact_closure`). `a` is bounded on `K` (`IsCompact.exists_bound_of_continuousOn`). `MemLp.of_bound` for `volume.restrict K` (finite measure: `isFiniteMeasure_restrict`, `IsCompact.measure_lt_top`; the bound a.e. by `ae_restrict_mem isClosed_closure.measurableSet`),
then `MemLp.mono_measure (Measure.restrict_mono (…) le_rfl)`. **`memLp_dom_of_continuous`** (8): the same with `K = closure D`.

**`IsCollar.exists_radius`** (45). `κ > 0`, `κs₀ ≤ 1`, and for `0 < s < s₀`, `x ∈ closure D`, `y ∈ closedBall x (κs)`: `y ∈ N`, `|ρ y - ρ x| < s`.
`δ > 0` with `cthickening δ (closure D) ⊂ N` (`IsCompact.exists_cthickening_subset_open`). `R` with `cthickening δ (closure D) ⊂ closedBall 0 R =: B` (`h.isBounded`, `Bornology.IsBounded.subset_closedBall`). `L ≥ 0` with `‖fderiv ℝ ρ z‖ ≤ L` on `B` (compact, `continuous_fderiv`; replace `L` by `max L 0`).
`κ = min (δ/s₀) (min (1/s₀) (1/(L+1)))`. Then `κs ≤ (δ/s₀)s ≤ δ`, so `y ∈ cthickening δ (closure D)` (`Metric.closedBall_subset_cthickening hx δ`); `x ∈ B` too; `B` is convex (`convex_closedBall`), and
`Convex.norm_image_sub_le_of_norm_fderiv_le` gives `|ρ y - ρ x| ≤ L‖y-x‖ ≤ Lκs ≤ (L/(L+1))s < s`.

**`IsCollar.exists_isPshExhaustion`** (60). As `exists_isPshExhaustion_sublevel` and `exists_le_levi_sublevel` in `Solvability.lean`; with the lemmas `contDiffOn_logWeight`, `oneForm`, `slice_oneForm_empty`, `slice_oneForm_of_ne`, `levi_oneForm` of that file.
`r = fun z ↦ ρ z + (-s)`; write `-s` so that `betaMatrix_add_const` applies: `betaMatrix r z = betaMatrix ρ z`, `levi r = levi ρ`. `T > 0` with `-(ρ z + -s) ≤ T` on `N`: `ρ` is bounded on the compact `closure N`. `A = T/c`, `Ψ = logWeight r A`.
* `isOpen`: `isOpen_collar`. `contDiffOn`: `contDiffOn_logWeight (hρ.contDiff.add contDiff_const) A`, as `r < 0` on `U_s`.
* `le_levi`: for `z ∈ U_s`, `w`: `h.c_pos`, `h.le_levi z hz.1 (oneForm w)` and `∑_J #J|oneForm w J|² = ∑_K∑_j|slice (oneForm w) K j|² = ∑_j|w_j|²` (`sum_normSq_slice`, only `K = ∅` counts) give `c∑|w_j|² ≤ levi ρ z (oneForm w)`. Then the `calc` of `exists_le_levi_sublevel` word for word, with `-(ρ z + -s)` in place of `-(ρ z + t)`.
* `isCompact`: `{z ∈ U_s | Ψ z ≤ a} = {z ∈ N | ρ z ≤ s - exp(-a/A)}` (`key` of `exists_isPshExhaustion_sublevel`), and `h.isCompact _ (by linarith [Real.exp_pos _])`.

**`IsCollar.exists_isWeakDbar`** (30). `exists_isWeakDbar_shell` with `U = U_s`, `Ψ` of the previous lemma, `r = fun z ↦ ρ z + (-s)`, `c`, and `T` with `-(ρ z + -s) ≤ T` on `N`. `hcr`: `levi r z v = levi ρ z v` (`simp only [levi, betaMatrix_add_const]`) and `h.le_levi z hz.1`. `hr0`: `ρ z < s`. The set `{z ∈ U_s | -ε < ρ z + -s}` is
`{z ∈ U_s | s - ε < ρ z}` (`ext`, `constructor`, `linarith`).

**`exists_isWeakDbar_dom_shell`** (20). `N, c, s₀` from `exists_isCollar hρ`; `C = 50/c`. The previous lemma with `s = 0 < s₀`; rewrite `h.collar_zero` everywhere. `{z ∈ dom ρ | 0 - ε < ρ z} = {z | -ε < ρ z ∧ ρ z < 0}`.

**`volume_frontier_dom`** (50). `measure_null_of_locally_null (frontier D)`: for `p ∈ frontier D` find `u ∈ 𝓝[frontier D] p` with `volume u = 0`.
* `v` with `fderiv ℝ ρ p v < 0` (as in `mem_closure_dom_of_fderiv_ne_zero`; the choice of `v` is the private lemma `exists_apply_neg`, used twice). `z ↦ fderiv ℝ ρ z v` is continuous, so it is `< 0` on some `ball p r`. `u = frontier D ∩ ball p r` (`inter_mem_nhdsWithin _ (ball_mem_nhds p hr)`).
* (✱) If `a, a' ∈ u` and `τ > 0`, then `a ≠ a' + τ•v`. Otherwise `g(x) = ρ(a' + x•v)` has `g 0 = ρ a' = 0 = ρ a = g τ`. `exists_deriv_eq_zero` : `deriv g x = 0` for some `x ∈ (0,τ)`. But `a' + x•v` is on the segment from `a'` to `a`, so in `ball p r` (`convex_ball`), and `deriv g x = fderiv ℝ ρ (a'+x•v) v < 0`.
* `Measure.addHaar_eq_zero_of_disjoint_translates volume (fun k : ℕ ↦ ((k:ℝ)+1)⁻¹ • v)`. Bounded: norms `≤ ‖v‖`. Pairwise disjoint: `t_i•v + a = t_j•v + a'`, `i ≠ j`, gives `a = a' + (t_j-t_i)•v` and `a' = a + (t_i-t_j)•v`; one of the two contradicts (✱). Measurable: `isClosed_frontier.measurableSet.inter measurableSet_ball`.

**`IsCollar.tendsto_integral_collar`** (45). `U_s` and `closure D` are measurable; `∫_{U_s}g = ∫ U_s.indicator g` (`integral_indicator`). `tendsto_integral_filter_of_dominated_convergence` for the filter `𝓝[>] 0`, `volume`, the bound `N.indicator |g|`, integrable since `g` is continuous on the compact `closure N`
(`ContinuousOn.integrableOn_compact`, `.mono_set subset_closure`, `integrable_indicator_iff`). Pointwise limit `(closure D).indicator g z`:
if `z ∈ closure D`, then `z ∈ U_s` for all `s > 0`; if `z ∈ N \ closure D`, then `0 < ρ z` and `z ∉ U_s` for `0 < s < ρ z` (`Ioo_mem_nhdsGT`); if `z ∉ N`, never in `U_s`. All are eventually constant: `tendsto_nhds_of_eventually_eq`.
At the end `∫_{closure D}g = ∫_D g`: `setIntegral_congr_set (closure_ae_eq_of_null_frontier (volume_frontier_dom hρ))`.

## 2. Regularization near `∂D` (`Trace.lean`; repairs F7, F8)

`moll b V z = ∫ V(w) b.normed(z-w) dw` (`Adjoint/Mollify.lean`), here always with a bump `b : ContDiffBump (0 : Fin n → ℂ)`, `δ = b.rOut`, `δ ≤ 2 b.rIn`. `d = Module.finrank ℝ (Fin n → ℂ)` (its value is not needed).

**`exists_cutoff_closedBall`** (45). Fix `B : ContDiffBump (0 : Fin n → ℂ) := ⟨1, 2, one_pos, one_lt_two⟩` and `ζ z = B (δ⁻¹ • (z - w))`.
* `0 ≤ ζ ≤ 1`: `B.nonneg`, `B.le_one`. `z ∈ closedBall w δ`: `δ⁻¹•(z-w) ∈ closedBall 0 1`, `B.one_of_mem_closedBall`. `z ∉ closedBall w (2δ)`: `B.zero_of_le_dist`. Smooth: `B.contDiff.comp`.
* `G_j = dzbar j (fun y ↦ (B y : ℂ))` is continuous with compact support (`contDiff_dzbar`, `tsupport_dzbar_subset`, `B.hasCompactSupport`), so `‖G_j‖ ≤ M_j` (`HasCompactSupport.exists_bound_of_continuous`); `M = ∑_j |M_j|`.
* Chain rule: `dzbar j (fun y ↦ (ζ y : ℂ)) z = (δ⁻¹ : ℂ) * G_j (δ⁻¹•(z-w))`. The map `A y = δ⁻¹•(y-w)` has the derivative `δ⁻¹ • ContinuousLinearMap.id`, so `fderiv ℝ (g∘A) z v = δ⁻¹ • fderiv ℝ g (A z) v`; insert in the definition of `dzbar`. Hence the bound `M/δ`.
* Outside `closedBall w (2δ)` (its complement is open) `ζ = 0` near `z`: `dzbar_congr`, `dzbar_const`.

**`integral_bdryMeasure_mul_normSq_dbarRho`** (30). `integral_bdryMeasure_mul_dbarRho hρ` with `ψ_j z = (ζ z : ℂ) * conj (dbarRho ρ z j)`, smooth by `Complex.ofRealCLM.contDiff.comp hζ` and `Complex.conjCLE.contDiff.comp (contDiff_dbarRho …)`.
Left: `∑_j ψ_j θ_j = ((ζ x * ∑_j ‖θ_j‖² : ℝ) : ℂ)` (`Complex.conj_mul'`, `push_cast`, `mul_sum`), then `integral_complex_ofReal`. Right: `dzbar_mul`, both factors differentiable.

**`exists_measureReal_closedBall_le`** (60): `σ(B(w,δ)) ≤ (C/δ)|B(w,δ)|`, `0 < δ ≤ 1`.
Constants: `c' > 0` with `c' ≤ ∑_j‖θ_j‖² + (-ρ)` on `closure D` (`exists_le_normSq_dbarRho hρ`), so `c' ≤ ∑‖θ_j‖²` on `∂D`; `K ≥ 0` with `‖θ_j‖ ≤ K` on `closure D` (`exists_norm_dbarRho_le hρ`); `K' ≥ 0` with
`∑_j‖dzbar j (fun y ↦ conj (dbarRho ρ y j)) z‖ ≤ K'` on `closure D` (continuous on a compact set); `M` of `exists_cutoff_closedBall n`. `C = (nMK + K')2^d/c'`.
1. `ζ` for `w, δ`. Lower bound: a.e. for `σ`, `(closedBall w δ).indicator (fun _ ↦ c') x ≤ ζ x * ∑_j‖θ_j x‖²` (`ζ = 1` on the ball; elsewhere the right side is `≥ 0`). `integral_mono_ae` (both integrable: C3, `(integrable_const c').indicator`) and `integral_indicator_const`: `c' σ.real(closedBall w δ) ≤ ∫ζ∑‖θ_j‖²dσ`.
2. Upper bound: by the previous lemma `∫ζ∑‖θ_j‖²dσ = ‖∫_D G‖`, `G z = ∑_j(…)`. For `z ∈ D`, `‖G z‖ ≤ n(M/δ)K + K' ≤ (nMK+K')/δ` (`δ ≤ 1`), and `G z = 0` for `z ∉ closedBall w (2δ)`. So `∫_D G = ∫_{D ∩ closedBall w (2δ)}G`
   (`setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_dom hρ) inter_subset_left`), and `norm_setIntegral_le_of_norm_le_const` with `measureReal_mono` gives `≤ ((nMK+K')/δ) volume.real (closedBall w (2δ))`.
3. `Measure.addHaar_real_closedBall` twice: `volume.real (closedBall w (2δ)) = 2^d volume.real (closedBall w δ)`.
(`n = 0`: `∂D = ∅`, `σ = 0`; the proof is the same.)

**`exists_integral_normed_le`** (35). `C = 2^d C₁`, `C₁` of the previous lemma; `δ = b.rOut ≤ 1`. `b.normed volume (x-w) ≤ (closedBall w δ).indicator (fun _ ↦ 2^d / volume.real (closedBall 0 δ)) x`: on the ball `ContDiffBump.normed_le_div_measure_closedBall_rOut b volume 2 h`; outside, `x - w ∉ closedBall 0 δ` and
`bump_eq_zero b` (a statement in `ℂ`: `exact_mod_cast`). Integrate (`integral_mono`, C3, `integral_indicator_const`): `≤ 2^d/volume.real(closedBall 0 δ) · σ.real(closedBall w δ) ≤ 2^d/v·(C₁/δ)v`, where `v = volume.real(closedBall w δ) = volume.real(closedBall 0 δ) > 0` (`addHaar_real_closedBall`; positive by `Metric.measure_closedBall_pos` and `measure_closedBall_lt_top`, `ENNReal.toReal_pos`).

**`sq_norm_moll_le`** (30). `Φ w = b.normed volume (x-w)`: `Φ ≥ 0`, bounded, continuous, `∫Φ = 1` (as in `norm_density_moll_le`: `integral_sub_left_eq_self`, `b.integral_normed`). `moll b V x = ∫ w, Φ w • V w` (`Complex.real_smul`, `mul_comm`). `norm_integral_smul_sq_le (fun w ↦ b.nonneg_normed _) h1 hX2`, where
`hX2 : Integrable (Φ·‖V‖²)` is `((memLp_two_iff_integrable_sq_norm hV.1).1 hV).bdd_mul`. For `w ∉ S`: `w ∉ closedBall x δ`, so `x - w ∉ closedBall 0 δ` (`dist_comm`, `mem_closedBall_zero_iff`, `dist_eq_norm`) and `Φ w = 0`; `setIntegral_eq_integral_of_forall_compl_eq_zero`. (`S` need not be measurable.)

**`exists_integral_sq_moll_le`** (55). `C` of `exists_integral_normed_le`. Put `H(x,w) = b.normed volume (x-w) * ‖V w‖²` and `ν = volume.restrict S`.
* `H` is integrable on `σ.prod ν`: `(x,w) ↦ ‖V w‖²` is (`Integrable.comp_snd`, `σ` finite, `‖V‖²` integrable on `S`), and `b.normed volume (x-w)` is continuous and bounded (`Integrable.bdd_mul`).
* `∫‖moll b V‖²dσ ≤ ∫_x∫_{w∈S}H dw dσ`: `integral_mono_ae`; a.e. `x ∈ ∂D` and `sq_norm_moll_le hV b (h x hx)`; the left side is integrable by C3 (`contDiff_moll b (hV.locallyIntegrable one_le_two)`), the right side by `Integrable.integral_prod_left`.
* `integral_integral_swap`, and for each `w`: `∫_x H(x,w)dσ = (∫b.normed(x-w)dσ)‖V w‖² ≤ (C/δ)‖V w‖²` (`integral_mul_const`). `integral_mono` on `ν` (`Integrable.integral_prod_right`) and `integral_const_mul`.

**`moll_sub`** (12). `integral_sub`; `w ↦ V w * b.normed(z-w)` is integrable for locally integrable `V`: `(hasCompactSupport_bump b).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hV (contDiff_bump b).continuous z` (as in `dzbar_moll`).

**`dbar_moll_indicator`** (5). It is `dbar_moll_indicator_of_mem` (`Adjoint/Mollify.lean`) with `S = U`: `z - w ∈ closedBall 0 b.rOut` means `w ∈ closedBall z b.rOut ⊂ U`, and `U.indicator (u K)` is integrable (`integrable_indicator_iff`).
**`dbar_moll_indicator_of_mem`** (45), for a set `S` and the points `z` with `w ∈ U ∩ S` if `z - w` is in the ball of the bump. `ψ w = b.normed(z-w)` is a test function on `U`: its support is in a closed ball contained in `U`. Then
`(∂̄ moll)_J(z) = ∑_{j∈J}sgn ∫_U u_{J\j}(w)(∂̄_jb)(z-w)dw = -∑_{j∈J}sgn∫_U u_{J\j}∂̄_jψ = ∫_U v_Jψ`. The lemma `dbar_moll_eq` of `Adjoint/WeakAdjoint.lean` uses it for `U = D` and `S = {ε ≤ -Cρ}`.

**`exists_norm_moll_indicator_sub_le`** (40). `K₁ = cthickening 1 K` is compact (`IsCompact.cthickening`); `g` is uniformly continuous on it (`IsCompact.uniformContinuousOn_of_continuous`, `Metric.uniformContinuousOn_iff_le`): `δ₁` for `η`. `δ = min 1 δ₁`. Let `b.rOut ≤ δ`, `x ∈ K`, `closedBall x b.rOut ⊂ U`.
1. `moll b (U.indicator g) x = ∫ w, g w * (b.normed(x-w) : ℂ)`: pointwise, if `w ∉ U` then `x-w ∉ closedBall 0 b.rOut` and the bump is `0`. By `integral_sub_left_eq_self (fun y ↦ (b.normed y : ℂ) * g (x-y)) volume x` (with `sub_sub_cancel`, `mul_comm`) it is `∫ y, (b.normed y : ℂ) * g(x-y)`.
2. `mean_sub_const b (hg.comp (continuous_const.sub continuous_id)) (g x)` and `norm_mean_le b (S := η)`: for `‖y‖ ≤ b.rOut`, `x` and `x-y` are in `K₁` at distance `≤ δ₁`.

## 3. From `D` to `∂D` (`Restrict.lean`; B1 with repair F9)

`HasTrace ρ F f : ∀ φ smooth on ℂⁿ, ∀ J, ∫_D (∂̄φ∧F)_J dm = ∫ (θ∧f)_J φ dσ`. Sign: for `F` smooth and closed, `∂̄(φF) = ∂̄φ∧F`, and `∫_D(∂̄V)_J dm = ∫(θ∧V)_J dσ` (`integral_bdryMeasure_mul_dbarRho`): sign `+` (checked by computer algebra).
It implies `IsWeakDbar (dom ρ) F 0`, so closedness is not a separate field.

**`HasTrace.isWeakDbar`** (20). `φ` a test function in `D`. The left side of `IsWeakDbar` is `0`. `0 = ∫(θ∧f)_Jφ dσ`, since `φ = 0` on `∂D` (C2, `IsTest.eq_zero`: `x ∈ ∂D` is not in the open set `D`). By `h φ hφ.1 J`: `∫_D wedge(∂̄φ)(F)J = 0`; expand the sum with `integral_finsetSum` and `integral_const_mul`; integrable:
`integrableOn_mul_isTest (isOpen_dom hρ) (hF _) (hφ.dzbar j)`. The order of the factors: `F_{J\j} * ∂̄_jφ` against `sgn * ∂̄_jφ * F_{J\j}` (`ring`).

**`sum_sgn_mul_wedge_dzbar_dzbar`** (25). `sum_wedge_wedge_eq_zero` (`Boundary/Level.lean`) for `V j k = dzbar k (dzbar j φ) z • v`, symmetric by `dzbar_dzbar_comm`. For fixed `j`: `∑_k wedge e_k (V j k) = wedge (fun k ↦ dzbar k (dzbar j φ) z) v` (`wedge_smul`, `wedge_eq_sum`), so with `wedge_sum`
`∑_j wedge e_j (wedge (…) v) = 0`; evaluate at `J` with `wedge_single` and `sum_ite_mem`.

**`integral_wedge_mul_cutoff`** (60). Write `χe z = ((χ(-ρ z/ε) : ℝ) : ℂ)`, `η z = ((deriv χ(-ρ z/ε)/ε : ℝ) : ℂ)`. For `j ∈ J` apply `IsWeakDbar.integral_mul_cutoff hρ h hu (Φ := dzbar j φ) (…contDiffOn) (J.erase j) hχ h0 hε` (`Boundary/Weak.lean`):
`∫F_{J\j}∂̄_jφ χe = -∫(∂̄(∂̄_jφ)∧u)_{J\j}χe + ∫η(θ∧u)_{J\j}∂̄_jφ`. Multiply by `sgn j J` and add over `j ∈ J`.
* Left: `∫(∂̄φ∧F)_Jχe` (`integral_finsetSum`; integrable: `F_{J\j}·(∂̄_jφ χe)`, where `∂̄_jφ·χe` is a test function: `isTest_comp_rho hρ`, `IsTest.mul_contDiffOn`, as `hψ'` in the proof of `IsWeakDbar.integral_mul_cutoff`; `integrableOn_mul_isTest`).
* First sum on the right: `∫χe·∑_j sgn j J (∂̄(∂̄_jφ)∧u)_{J\j} = 0` by the previous lemma (same integrability with `∂̄_k∂̄_jφ`).
* Second sum: `(θ∧u)_{J\j}∂̄_jφ = ∑_{k∈J\j}sgn k (J\j) u_{J\j\k}θ_k∂̄_jφ`; exchange with the integral. Integrable: `η·θ_k∂̄_jφ` is a test function (`isTest_comp_rho hρ` for `h t = deriv χ (t/ε)/ε`, `m = ∞`, with `δ = ε/2`: `deriv χ s = 0` for `s < 1`, since `χ = 0` near `s`).

**`sq_integral_norm_mul_le`** (1). `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` for `‖a‖`, `‖b‖`.

**`sq_norm_integral_shell_le`** (45). `S = {z | -(3ε) < ρ z ∧ ρ z < 0} ⊂ D`. If `z ∈ D \ S`, then `-ρ z/ε ≥ 3 > 2` and the integrand is `0`: `∫_D = ∫_S` (`setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`). `‖integrand‖ ≤ (C/ε)‖a‖‖ψ‖` (`0 ≤ C` from `hC 0`), so `‖∫_S…‖ ≤ (C/ε)∫_S‖a‖‖ψ‖` (`norm_integral_le_of_norm_le`,
integrable: `MemLp.integrable_mul` for the norms). Square, and `sq_integral_norm_mul_le` on `volume.restrict S` (`ha.mono_measure`, `(memLp_dom_of_continuous hρ hψ).mono_measure`, `Measure.restrict_mono`). `(C/ε)²AB = C²(ε⁻¹A)(ε⁻¹B)`.

**`exists_tendsto_shell_hyperfilter`** (55). `t_k` the integral, `A_k = (ε_k)⁻¹∫_{S_k}‖a_k‖² ≤ B`, `P_k = (ε_k)⁻¹∫_{S_k}‖ψ‖²`, `P = ∫‖ψ‖²dσ`.
* `P_k → 3P`: `(isLevelMeasure_bdryMeasure hρ).tendsto _ (hψ.norm.pow 2)` composed with `k ↦ 3ε_k → 0` in `𝓝[>] 0` (`tendsto_nhdsWithin_iff`), times `3`: `(ε_k)⁻¹ = 3(3ε_k)⁻¹`.
* `‖t_k‖² ≤ C²A_kP_k ≤ C²BP_k` (`P_k ≥ 0`). `P_k` is bounded (`Tendsto.bddAbove_range`), so `t_k ∈ closedBall 0 R` for a fixed `R` (`abs_le_of_sq_le_sq'` or `Real.le_sqrt`).
* `IsCompact.ultrafilter_le_nhds (isCompact_closedBall 0 R) ((hyperfilter ℕ).map t)`: a limit `l`; the hypothesis `≤ 𝓟 _` is `Filter.Eventually.of_forall`; `Ultrafilter.coe_map`.
* `‖l‖² ≤ 3C²BP`: `le_of_tendsto_of_tendsto'` along `hyperfilter ℕ` for `‖t_k‖² → ‖l‖²` and `C²BP_k → C²B·3P` (`Tendsto.mono_left _ Nat.hyperfilter_le_atTop`).

**`exists_linearMap_tendsto_shell`** (45). For `ψ ∈ C(ℂⁿ, ℂ)` let `Λψ` be the limit `l` of the previous lemma for `ψ.continuous` (`choose`). `map_add'`, `map_smul'`: `t_k(ψ+ψ') = t_k(ψ)+t_k(ψ')`, `t_k(cψ) = c t_k(ψ)` and `tendsto_nhds_unique` along `hyperfilter ℕ`.
Integrable: `a_k ∈ L²(D) ⊂ L¹(D)` (`isFiniteMeasure_restrict_dom hρ`), and `z ↦ (deriv χ(-ρ z/ε_k)/ε_k)ψ z` is continuous (`hχ.continuous_deriv (by simp)`) and bounded on `closure D` (`Integrable.mul_bdd`).

**`exists_memLp_of_linearMap`** (45). `T : C(ℂⁿ, ℂ) →ₗ[ℂ] Lp ℂ 2 σ`, `Tψ = (hψ).toLp ψ`, `hψ : MemLp ψ 2 σ` from `(memLp_top_bdryMeasure hρ ψ.continuous.continuousOn).mono_exponent le_top`; `map_add'`, `map_smul'` by `MemLp.toLp_add`, `MemLp.toLp_const_smul` (`rfl` after unfolding, see the proof of `exists_riesz_pi`).
`‖Tψ‖² = ∫‖ψ‖²dσ` (`norm_toLp_sq` in `Boundary/Hilbert.lean`), so `‖Λψ‖ ≤ √A‖Tψ‖` (`Real.sqrt_mul hA`, `Real.sqrt_sq`, `Real.le_sqrt`). `ThreeWeight.exists_riesz T Λ (Real.sqrt_nonneg _)` (`Solvability/ThreeWeight.lean`) gives `x` with
`⟪x, Tψ⟫ = Λψ`. `w = fun y ↦ conj (x y)`: `MemLp w 2 σ` by `(Lp.memLp x).star`. `∫wψ dσ = ⟪x,Tψ⟫`: `L2.inner_def`, `RCLike.inner_apply : ⟪a,b⟫ = b * conj a`, `MemLp.coeFn_toLp`, `integral_congr_ae`.

**`exists_memLp_tendsto_shell`** (12). The two lemmas together, with `A = 3C²B` (`B ≥ 0`: `hB 0` and the left side is `≥ 0`), for `⟨ψ, hψ⟩ : C(ℂⁿ, ℂ)`.

**`memL2B_of_memLp`** (15). C4: `tang ρ u x K = ∑_{j∈K}sgn·θ_j·u_{K\j}`; `memLp_finsetSum`; each term is `MemLp.fun_mul` (`HolderTriple ⊤ 2 2`) of `memLp_top_bdryMeasure hρ` (for `θ_j`, constants included) and `hu _`.

**`integral_wedge_tang_eq_sum`** (25). Expand both wedges (C6): `(∂̄φ∧(θ∧u))_J = ∑_{j∈J}∑_{k∈J\j}sgn j J sgn k (J\j) u_{J\j\k}(θ_k∂̄_jφ)` (`mul_sum`, `ring`), `integral_finsetSum` twice, `integral_const_mul`. Integrable: `u_I ∈ L²(σ) ⊂ L¹(σ)` times a continuous function (C3).

**`HasTrace.exists_isWeakDbarB`** (60).
1. `C₀` of `exists_isWeakDbar_dom_shell hρ`; `I = ∫_D normSum F`; `ε_k = 1/(k+1)`. `F` is closed (`h.isWeakDbar hρ`; `F_J` is integrable on `D`). `choose u_k` of degree `q`, `∂̄u_k = F` in `D`, `∫_{S_k}normSum u_k ≤ C₀·3ε_k·I`, `S_k = {-(3ε_k) < ρ < 0}`.
2. For each `J`: `(ε_k)⁻¹∫_{S_k}‖u_{k,J}‖² ≤ 3C₀I =: B` (`sq_norm_le_normSum`, `setIntegral_mono`; `u_{k,J} ∈ L²(D)`, `S_k ⊂ D`).
3. `χ` from `exists_step` (`χ = 0` on `(-∞,1]`, `1` on `[2,∞)`, `0 ≤ χ ≤ 1`, `deriv χ = 0` on `(2,∞)`, `|deriv χ| ≤ C`). `exists_memLp_tendsto_shell` for `a_k = u_{k,J}`: `w_J ∈ L²(σ)`; `choose w`; the form `w` is the solution. `memL2B_of_memLp`.
4. Let `φ` be smooth, `J` a set. `integral_wedge_mul_cutoff` for `u_k`, `ε_k`: `L_k = R_k`. `L_k → ∫_D(∂̄φ∧F)_J` (`tendsto_integral_mul_cutoff` in `Boundary/Weak.lean`, composed with `ε_k → 0⁺`; the function is integrable on `D`) `= ∫(θ∧f)_Jφ dσ` by `h`.
   `R_k → ∑∑ sgn sgn ∫w_{J\j\k}θ_k∂̄_jφ dσ` along `hyperfilter ℕ` (`tendsto_finsetSum`, `Tendsto.const_mul`, step 3 with `ψ = θ_k∂̄_jφ`) `= ∫(∂̄φ∧(θ∧w))_Jdσ` (`integral_wedge_tang_eq_sum`). `tendsto_nhds_unique` along `hyperfilter ℕ` (`Nat.hyperfilter_le_atTop`). This is `IsWeakDbarB ρ w f`.

## 4. From `∂D` to `D` (`Extension.lean`; B2 with repairs F6, F7)

### 4.1 The pairing
`topSign J = ∏_{j∈J}(-1)^j`, `pairTop a b = ∑_J topSign J a_J b_{J^c}`. Relation with the wedge product (only a comment, not used): the coefficient of `dz̄_1∧…∧dz̄_n` in `a∧b` is `∑_J(-1)^{inv(J,J^c)}a_Jb_{J^c}`, and `inv(J,J^c) = ∑_{j∈J}j - |J|(|J|-1)/2` (indices `0,…,n-1`).

**`topSign_mul_self`** (5): `Finset.prod_mul_distrib`, `(-1)^j(-1)^j = 1`.

**`topSign_insert_mul_sgn`** (25). `topSign (insert j J) = (-1)^j topSign J` (`Finset.prod_insert`), `sgn j (insert j J) = sgn j J` (`sgn_insert_self`). It remains `(-1)^j sgn j J = sgn j J^c`. Now `sgn j J * sgn j J^c = (-1)^(#{i∈J|i<j} + #{i∈J^c|i<j}) = (-1)^{#(Iio j)} = (-1)^j`: the two filters are
disjoint with union `Finset.Iio j` (`Finset.filter_union_filter_not_eq` or `card_union_of_disjoint`), `Fin.card_Iio`. Multiply by `sgn j J` (`sgn_mul_self`).

**`sum_topSign_mul_sgn`** (12). `sum_sum_compl_insert` (`Fibre/Algebra.lean`: `∑_J∑_{k∈J^c}F k J (insert k J) = ∑_J∑_{k∈J}F k (J\k) J`) for `F k I J = topSign J * sgn k J * G k I J^c`. Its right side is the left side of the lemma. On its left side, for `k ∉ J`: `(insert k J)^c = J^c.erase k` (`Finset.compl_insert`) and `topSign_insert_mul_sgn`.

**`pairTop_wedge`** (10). `sum_topSign_mul_sgn` with `G j I L = a j * x I * y L` (`Finset.mul_sum`, `Finset.sum_mul`, `ring`).

**Linearity** (`pairTop_add_left`, `pairTop_smul_left`, `pairTop_sub_left`, `pairTop_add_right`, `pairTop_smul_right`, `pairTop_sub_right`; 4 lines each): `simp only [pairTop, …]`, `← sum_add_distrib` / `mul_sum`, `ring`.

**`pairTop_single_right`** (8). Only the term `J' = J` counts: `Pi.single J^c a J'^c ≠ 0` iff `J'^c = J^c` iff `J' = J` (`compl_inj_iff`). `Finset.sum_eq_single J`.

**`integrable_pairTop`** (8). `integrable_finsetSum`; `MemLp.integrable_mul (hX J) (hY J^c)` times a constant.

**`sq_norm_integral_pairTop_le`** (35). `‖∫pairTop‖ ≤ ∫∑_J‖X_J‖‖Y_{J^c}‖ = ∑_J∫‖X_J‖‖Y_{J^c}‖ ≤ ∑_J√a_J√b_J`, `a_J = ∫‖X_J‖²`, `b_J = ∫‖Y_{J^c}‖²` (`sq_integral_norm_mul_le`, `Real.le_sqrt`, `Real.sqrt_mul`). `(∑√a_J√b_J)² ≤ ∑a_J∑b_J` (`sum_mul_sq_le_sq_mul_sq`, `Real.sq_sqrt`).
`∑a_J = ∫normSum X` (`integral_finsetSum`), and `∑b_J = ∫normSum Y` with the reindexing `J ↦ J^c`.

**`memLp_bdryMeasure_of_continuous`** (2): `(memLp_top_bdryMeasure hρ ha.continuousOn).mono_exponent le_top`.

**`exists_integral_normSum_tang_le`** (10). `exists_re_ipB_equiv` (`Boundary/Hilbert.lean`) bounds `∫‖tang ρ f x‖²dσ` by `A (ipB ρ f f).re`, where `‖·‖` is the maximum of the coefficients; and `normSum v ≤ 2ⁿ‖v‖²` (`sum_le_card_nsmul`).

### 4.2 The pairing with closed forms

**`IsWeakDbarB.integral_pairTop`** (50). For each `J` test `h` with `φ = K_{J^c}`: `∫(θ∧v)_JK_{J^c}dσ = ∫(∂̄K_{J^c}∧(θ∧u))_Jdσ`. Multiply by `topSign J` and add. The sums go under the integrals (`integral_finsetSum`; integrable: C3 with `hv.integrable_tang`, and `integrable_wedge_dzbar_tang hρ hu`).
Left: `∫pairTop (Tv) K`. Right, pointwise with `X = tang ρ u x`: `∑_J topSign J ∑_{j∈J}sgn j J ∂̄_jK_{J^c}X_{J\j} = ∑_I topSign I ∑_{j∈I^c}sgn j I^c ∂̄_jK_{I^c\j}X_I = pairTop X (dbar K · x)`: `sum_topSign_mul_sgn` with `G j I L = dzbar j (K L) x * X I`; the last step is the definition of `dbar`.
Checked by computer algebra (forms of mixed degree, n = 1, 2, 3).

**`integral_pairTop_eq_zero_of_tendsto`** (30). `X_k = F_k - f ∈ L²_b`. By `tang_sub`, `pairTop_sub_left`, `integral_sub` and `h0 k`: `∫pairTop(T f)K = -∫pairTop(T X_k)K` for all `k`. By `sq_norm_integral_pairTop_le` and `exists_integral_normSum_tang_le`: `‖∫pairTop(T f)K‖² ≤ A (ipB X_k X_k).re ∫normSum K dσ → 0`.
`ge_of_tendsto'`, `norm_le_zero_iff`, `pow_eq_zero_iff`.

**`tendsto_integral_pairTop`** (30). `∫pairTop(T f)F_k - ∫pairTop(T f)K = ∫pairTop(T f)(F_k-K)`, and its norm squared is `≤ a·∫normSum(F_k-K)dσ ≤ a·2ⁿη²·σ.real univ` for large `k` (C2), `a = ∫normSum(T f)`. Given `ε > 0`, choose `η` with `a2ⁿσ.real(univ)η² < ε²`. (Or: `squeeze_zero` after `Metric.tendsto_atTop`.)

**`integral_pairTop_eq_zero_of_orthogonal`** (55; repair F6). `Λ g = ∫pairTop (tang ρ g x) (K · x) dσ`; `P g := MemL2B ρ g ∧ Λ g = 0`.
1. `exists_projB hρ (P := P)`: `P 0` (`MemL2B.zero`, `tang_zero`, `pairTop 0 _ = 0`), `hadd`, `hsmul` (`MemL2B.add`, `.const_smul`, `tang_add`, `tang_smul`, `pairTop_add_left`, `pairTop_smul_left`, `integral_add`, `integrable_pairTop`), `hcl` is `integral_pairTop_eq_zero_of_tendsto`.
   So `f = p + e`, `P p`, `ipB ρ e g = 0` for all `g` with `P g` (`e = f - p`).
2. The range of `∂̄_b` is in `P`: if `IsWeakDbarB ρ u v`, `u, v ∈ L²_b`, then `Λ v = ∫pairTop(T u)(∂̄K)dσ = 0`, since `∂̄K = 0` on `∂D` (C2, `h0`).
3. `e ∈ Ker ∂̄*_b`: `(isAdjointDbarB_zero_iff hρ).2 ⟨_, fun u v … ↦ …⟩`: `ipB v e = conj (ipB e v) = 0` (`ipB_conj_symm`). So `ipB f e = 0` by `h`.
4. `ipB p e = conj(ipB e p) = 0` as `P p`. `ipB e e = ipB f e - ipB p e = 0` (`ipB_sub_left`). `tangEq_zero_of_ipB_self`: `T e = 0` a.e. So `T f = T p` a.e. and `Λ f = Λ p = 0` (`integral_congr_ae`).
No degree is used, and `f` may have mixed degree.

**`KillsClosed ρ N s₀ m f`** (definition). For all `0 < s < s₀`, all closed `g ∈ L²(U_s)` of degree `m`, and all bumps `b` whose balls with centre on `∂D` are in `U_s`: `∫pairTop (T f)(moll b (1_{U_s}g)) dσ = 0`. It is the only property of `f` that the estimate uses, and it holds in the two cases:

**`killsClosed_of_orthogonal`** (20). `K_J = moll b (1_Ug_J)` is smooth on `ℂⁿ`: `contDiff_moll b`, `1_Ug_J` integrable (`g_J ∈ L²(U)`, `|U| < ∞`: `h.volume_collar_lt_top`, C5; `integrable_indicator_iff`). On `∂D`: `∂̄K_J(x) = moll b (1_U·0)(x) = 0` by `dbar_moll_indicator` with `v = 0` (`indicator_zero'`, `moll`, `integral_zero`). The previous lemma.

**`killsClosed_of_isClosedB`** (40; repair F7). `g` closed of degree `m+1` in `L²(U)`. `hN.exists_isWeakDbar hρ hs hgq hg hgc one_pos` gives `w₀ ∈ L²(U)` of degree `m` with `∂̄w₀ = g` (the estimate is not used). `W_J = moll b (1_Uw₀_J)`, smooth. On `∂D`: `∂̄W = moll b (1_Ug)` (`dbar_moll_indicator`). So the integral is `∫pairTop(T f)(∂̄W)dσ`
`= ∫pairTop(T 0)W dσ = 0` by `IsWeakDbarB.integral_pairTop` with `u = f`, `v = 0`, `hf.2`, `MemL2B.zero`; `tang_zero`.

### 4.3 The estimate

**`isDegree_dbar`** (8). If `#J ≠ m+1`, every term of `dbar w J z` has `#(J.erase j) = #J - 1 ≠ m`, so `w (J.erase j) = 0` and `dzbar j 0 z = 0` (`dzbar_const`).

**`exists_isWeakDbar_sub_closed`** (45). `U = U_s`. `w_J`, `(∂̄w)_J ∈ L²(U)` (`hN.memLp_of_continuous`, C1); `IsWeakDbar U w (∂̄w)` (`IsWeakDbar.of_contDiffOn`), so `∂̄w` is closed (`IsWeakDbar.isWeakDbar_zero`), of degree `m+1`. `hN.exists_isWeakDbar hρ hs` with `ε = 2s`: `v ∈ L²(U)` of degree `m`, `∂̄v = ∂̄w`,
`∫_{s-2s<ρ}normSum v ≤ (50/c)(2s)∫_U normSum(∂̄w)`; `s - 2s = -s`. `IsWeakDbar U (w-v)(∂̄w-∂̄w)` by `IsWeakDbar.sub` (all coefficients are integrable on `U`: C5, `IntegrableOn.locallyIntegrableOn`), and `sub_self`.

**`KillsClosed.exists_sq_norm_integral_moll_le`** (60). Constants: `a_f = ∫normSum(T f)dσ`; `C_t` of `exists_integral_sq_moll_le hρ`; `C = a_f·C_t·100/(κc)`. They do not depend on `w`, `s`, `b`. Fix `w`, `s`, `b`; `U = U_s`, `δ = b.rOut = κs ≤ κs₀ ≤ 1`; `v` of the previous lemma; `S = {z ∈ U | -s < ρ z}`.
1. The balls: `x ∈ ∂D`, `y ∈ closedBall x δ`: `y ∈ N`, `|ρ y| < s` (`hr`, `rho_eq_zero_of_mem_frontier`), so `y ∈ S ⊂ U`.
2. `g = w - v` is closed, of degree `m`, in `L²(U)`. By `h`: `∫pairTop(T f)(moll b(1_Ug))dσ = 0`. As `moll b(1_Ug_J) = moll b(1_Uw_J) - moll b(1_Uv_J)` (`Set.indicator_sub`, `moll_sub`), `∫pairTop(T f)(moll b(1_Uw))dσ = ∫pairTop(T f)(moll b(1_Uv))dσ`
   (`pairTop_sub_right`, `integral_sub`, `integrable_pairTop`; the regularizations are continuous: `memLp_bdryMeasure_of_continuous`).
3. `sq_norm_integral_pairTop_le`: the square is `≤ a_f∑_J∫‖moll b(1_Uv_J)‖²dσ ≤ a_f∑_J(C_t/δ)∫_S‖1_Uv_J‖²` (`exists_integral_sq_moll_le` with `V = 1_Uv_J ∈ L²(ℂⁿ)`: `memLp_indicator_iff_restrict`) `= a_f(C_t/δ)∫_S normSum v ≤ a_f(C_t/(κs))(100s/c)∫_U normSum(∂̄w)`, and `s` cancels (`field_simp`).

**`KillsClosed.exists_sq_norm_integral_le`** (55). `κ` from `hN.exists_radius hρ`; `C` from the previous lemma. Fix `w`. `s_k = s₀/(k+2) ∈ (0,s₀)`, `s_k → 0`; `b_k : ContDiffBump 0 := ⟨κs_k/2, κs_k, _, _⟩`. So `‖L_k‖² ≤ C R_k`, `L_k = ∫pairTop(T f)(moll b_k(1_{U_{s_k}}w))dσ`, `R_k = ∫_{U_{s_k}}normSum(∂̄w)`.
* `L_k → ∫pairTop(T f)w dσ`: `tendsto_integral_pairTop`; for `η > 0` and each `J` take `δ_J` of `exists_norm_moll_indicator_sub_le` for `w_J` and `K = closure D`; for large `k`, `κs_k ≤ δ_J` for all `J` (`Filter.eventually_all`), and the balls are in `U_{s_k}` by `exists_radius`.
* `R_k → ∫_D normSum(∂̄w)`: `hN.tendsto_integral_collar hρ` composed with `s_k → 0⁺`.
* `le_of_tendsto_of_tendsto'` (`Tendsto.norm`, `.pow`, `.const_mul`).

### 4.4 The form `F`

**`exists_sum_integral_conj_mul_dbar_eq`** (60). `E : Submodule ℂ (Form n)`, the `w` of degree `m` with smooth coefficients. `Θ : E →ₗ[ℂ] (Finset (Fin n) → (Fin n → ℂ) → ℂ)`, `Θ w J z = dbar w J z` (additive by `dzbar_add`, homogeneous by `dzbar_const_mul`). `L : E →ₗ[ℂ] ℂ`, `L w = ∫pairTop(T f)w dσ` (`pairTop_add_right`,
`pairTop_smul_right`, `integral_add`, `integral_const_mul`; `integrable_pairTop`). `hΘ : MemLp (Θ w J) 2 (volume.restrict (dom ρ))` by `memLp_dom_of_continuous`. `∑_J‖(hΘ).toLp‖² = ∫_D normSum(∂̄w)` (`norm_toLp_sq`, `integral_finsetSum`), so `‖L w‖ ≤ √C√(∑…)` (`Real.sqrt_mul hC`, `Real.le_sqrt`).
`ThreeWeight.exists_riesz_pi` (`Solvability/ThreeWeight.lean`) with `ι = Finset (Fin n)`: `x_J ∈ L²(D)`, `∑_J⟪x_J, (∂̄w)_J⟫ = L w`. `g_J = x_J` as a function (`Lp.memLp`), and `⟪x_J, (∂̄w)_J⟫ = ∫_D conj(x_J)(∂̄w)_J` (`L2.inner_def`, `RCLike.inner_apply`, `MemLp.coeFn_toLp`).

**`exists_integral_pairTop_dbar_eq`** (40). `g` of the previous lemma, `F_J = if #J = p then fun z ↦ topSign J * conj (g_{J^c} z) else 0`. `F_J ∈ L²(D)`: `MemLp.star`, `MemLp.const_mul`. `pairTop (F z)(∂̄w z) = ∑_{#J=p}(topSign J)²conj(g_{J^c})(∂̄w)_{J^c}` `= ∑_I conj(g_I)(∂̄w)_I` (`topSign_mul_self`; reindex by `I = J^c`,
`Equiv.sum_comp (compl_involutive.toPerm)`, `#I = n - #J` by `Finset.card_compl`; the terms with `#I ≠ m+1` are `0` by `isDegree_dbar`). `integral_finsetSum` (integrable: `MemLp.integrable_mul`).

**`dbar_ite_eq`** (12). `funext K`. Term `j ∈ K`: `(fun y ↦ if K.erase j = J then φ y else 0)` is `φ` or `0`; `split_ifs`, `dzbar_const`; and `Pi.single J 1 (K.erase j) = if K.erase j = J then 1 else 0` (`Pi.single_apply`).

**`hasTrace_of_integral_pairTop`** (40). Let `φ` be smooth, `J` a set.
* `#J = p+1`: `w = fun I y ↦ if I = J^c then φ y else 0`, smooth, of degree `n-(p+1) = m`. `(w · x) = Pi.single J^c (φ x)`, so `pairTop (T f x)(w · x) = topSign J (T f x)_J φ x` (`pairTop_single_right`). `(∂̄w · z) = wedge (∂̄φ z)(Pi.single J^c 1)`, so by `pairTop_wedge` (read from right to left)
  `pairTop(F z)(∂̄w z) = pairTop(∂̄φ∧F)(Pi.single J^c 1) = topSign J (∂̄φ∧F)_J`. The identity `h w` and `integral_const_mul`; cancel `topSign J ≠ 0` (`topSign_mul_self`).
* `#J ≠ p+1`: both sides are `0`, by `wedge_eq_zero_of_card` (`Adjoint/Divergence.lean`) for `F` and for `f` (`tang ρ f x J = wedge (dbarRho ρ x)(f · x) J`).
Checked exactly: `signs_b.py` P4, P7, P8.

**`KillsClosed.exists_hasTrace`** (10). The three lemmas together.

## 5. `solvableB` (`SolvabilityB.lean`; repair F10)

**`KillsClosed.exists_isWeakDbarB`** (8). `p = q+1`; `h.exists_hasTrace` and `HasTrace.exists_isWeakDbarB`.

**`tangEq_zero_of_isDegree_zero`** (15). `f = degPart 0 f` (`degPart_eq_self`). `f ∈ Ker ∂̄*_b`: `(isAdjointDbarB_zero_iff hρ).2`, and `ipB v (degPart 0 f) = 0` for `v` in the range (`ipB_degPart_zero` in `Boundary/Space.lean`: the range has no component of degree `0`). So `ipB f f = 0` by `h`, and `tangEq_zero_of_ipB_self`.

**`tangEq_zero_of_isDegree_top`** (6). `wedge_eq_zero_of_card` with `q = n`: `#K ≤ n < n+1` (`card_le_univ`, `Fintype.card_fin`); `tang_zero`.

**`exists_isWeakDbarB_of_orthogonal`** (25). `p = 0` or `p = n`: `u = 0`, `TangEq.isWeakDbarB` applied to `isWeakDbarB_zero_zero` with `TangEq ρ 0 f`. Otherwise `1 ≤ p ≤ n-1`, `m = n-p-1`: `exists_isCollar hρ`, `killsClosed_of_orthogonal hρ hN hf h m`, and the first lemma.

**`isWeakDbarB_sum`** (20). Induction on `s` (as `space_ipB_sum_left`); the sum of two equations: `IsWeakDbarB.sub` and `IsWeakDbarB.smul (-1)`, as in the proof of `exists_isProjB`.

**`solvableB`** (30). *First half.* For `p ≤ n` let `f_p = degPart p f`: in `L²_b` (`MemL2B.degPart`), of degree `p`, and orthogonal to `Ker ∂̄*_b`: `ipB f_p s = ipB f (degPart p s) = 0` (`ipB_degPart_left`; `degPart p s ∈ Ker ∂̄*_b` by `isAdjointDbarB_degPart` in `Boundary/Space.lean`). `choose u_p`, `u = ∑_{p∈range(n+1)}u_p`,
`isWeakDbarB_sum`, `sum_degPart f`. *Second half.* `1 ≤ q`, `q+2 ≤ n`: `m = n-q-2`, `killsClosed_of_isClosedB hρ hN hf m : KillsClosed ρ N s₀ (m+1) f`, and the first lemma with `q + (m+1) + 1 = n`.

*Cases.* `n = 0`: `∂D = ∅`, `σ = 0`; the first half has only `p = 0`, the second is empty. `n = 1`: `p = 0` and `p = 1 = n`, both trivial: the first half says that only `T f = 0` is orthogonal to `Ker ∂̄*_b`; the second is empty. `n = 2`: `p = 1 = n-1` with `m = 0`, so E(0), and only the first half. `f` of mixed degree occurs only in the first half.

## 6. `exists_isCanonicalB` and `homotopyB` (`Boundary/Homotopy.lean`)
`SolvabilityB` uses `Boundary/Space.lean` and `Boundary/Hilbert.lean`; so the two theorems that use `solvableB` are in a file after both. The proofs are in `M12_Boundary.md`, sections 5 and 6.
