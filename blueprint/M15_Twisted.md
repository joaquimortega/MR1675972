# M15, part A. The twisted Morrey–Kohn estimate and the estimate on a shell

Part A of the proof of `SolvableB ρ`. It proves Theorem T of `reviews/rv17_M15_paper.md` (section 2) and from it the estimate E(q),
`CH.exists_isWeakDbar_shell`, which is the only statement that part B (`M15_SolvabilityB.md`) uses. Twisted estimates of this type are due to T. Ohsawa and K. Takegoshi
(*On the extension of L² holomorphic functions*, Math. Z. 195 (1987), 197–204). Reviews: `reviews/rv17_M15_paper.md`, `reviews/rv18_twisted.md` (the mathematics), `reviews/rv19_partA.md` (this document and the Lean statements).
The numbers in parentheses after the names of the lemmas are the lengths, in lines, that were planned for the proofs.

**E(q).** `U` open with a strictly plurisubharmonic exhaustion, `r < 0` smooth on `U`, `-r ≤ T`, `∂∂̄r ≥ c > 0`. For every `ε > 0`, `q ≥ 0` and closed
`f ∈ L²(U)` of degree `q + 1` there is `u ∈ L²(U)` of degree `q` with `∂̄u = f` and `∫_{-ε < r} |u|² ≤ (50/c) ε ∫_U |f|²`.

| File (`CanonicalHomotopy/SolvabilityB/`) | Contents | Section |
|---|---|---|
| `Twist.lean` | `IsTwist`; the choice of `τ`, `A` and its pointwise properties | 1 |
| `CutoffEstimate.lean` | Morrey–Kohn with a cut-off, for one weight `Φ`; `L²_loc` lemmas | 2 |
| `TwistedThreeWeight.lean` | the two weights `χ`, `ψ`; the pointwise inequality; the a priori estimate `twisted_apriori` | 3 |
| `Shell.lean` | duality, one level `k`, `k → ∞`, E(q) | 4 |

Depends on: M14 (`Solvability.lean` and its folder), PaperLib. Provides: `exists_isWeakDbar_shell` (and `exists_isWeakDbar_twisted`, Theorem T for an abstract twist).

## 0. Overview

### 0.1 Notation
PaperLib notation in sections 2, 3 and in 4.1, 4.2: `P p = powersetCard p univ`, the multi-indices of length `p`; `μ = piMeasure n` (a Haar measure); `L(φ)(w) = (leviForm φ z w w).re`;
`∂_jφ = wderivC (fun y ↦ (φ y : ℂ)) j z`; for a form `g` and a multi-index `K` the vector `s_K = signedFormSlice g K z ∈ ℂⁿ`, `(s_K)_j = ± g_{K∪j}` for `j ∉ K` and `0` for `j ∈ K`;
`ϑ_φ = weightedDelBarAdj φ`. For a vector `w`, `|w|² = ∑_j ‖w j‖²` (NOT the norm of `Fin n → ℂ`, which is the sup norm). `degSq p g z = ∑_{I ∈ P p} ‖g I z‖²`, `gradSq η z = ∑_j (|∂̄_jη|² + |∂_jη|²)`.

### 0.2 The proof in one page
Let `χ`, `ψ` be weights with `0 ≤ ψ ≤ χ`, `L(ψ) ≥ 0`, `L(χ)(w) ≥ 4M|∂ψ|²|w|²`, and `τ, A > 0` with
(b) `τ + A ≤ Mτ` and (a) `c|w|² + ((1+e)/A + e/τ)|∑_j ∂_jτ w_j|² ≤ -L(τ)(w)` for all `w ∈ ℂⁿ`, where `0 < e ≤ 1/3`.
1. `g` closed, `ϑ_χ g = h` (`g` is the projection of a test form `α` on the closed forms of `L²(e^{-χ})`, `h = ϑ_χ α`).
2. For the weight `Φ = χ + ψ - log τ`: `ϑ_Φ g = θ := h + Y - X/τ`, `Y_K = ∑_j ∂_jψ (s_K)_j`, `X_K = ∑_j ∂_jτ (s_K)_j`.
3. *One pointwise inequality*, for each `K`: `c|s_K|² + (1+e) τ|θ_K|² ≤ τ L(Φ)(s_K) + 2(τ+A)|h_K|²` (`twisted_pointwise`).
4. Morrey–Kohn for `Φ` with a cut-off `η`, `e^{-Φ} = τe^{-(χ+ψ)}`: `∑_K ∫ η² L(Φ)(s_K) e^{-Φ} ≤ (1+e) ∑_K ∫ η²|θ_K|² e^{-Φ} + C_e ∫ |∇η|²|g|² e^{-Φ}`.
5. 3 and 4 give `c ∫ η²|g|² e^{-(χ+ψ)} ≤ 2 ∑_K ∫_U (τ+A)|h_K|² e^{-(χ+ψ)} + C_e B ∫ |∇η|²|g|² e^{-(χ+ψ)}`. The last term tends to `0`, because `e^{-ψ}|∇η_m|² ≤ 1/(m+1)`.
6. Duality: `u` with `∂̄u = f` and `∫ |u|² (τ+A)^{-1} e^{-(χ-ψ)} ≤ (2/c) ∫ |f|²`. For the level `k`: `χ = ψ = 0` on `{Ψ ≤ k}`. Then `k → ∞`.
The method works for `q = 0`, because the curvature is evaluated on `g`, of degree `q + 1 ≥ 1`.

### 0.3 How the a priori estimate is obtained
`compound_three_weight_curvature_est_of_nonneg` (`CompoundApriori.lean`) has a proof of 998 lines (103–1100). Where they go:

| Lines | Purpose | Here |
|---|---|---|
| 104–153 | set-up of the three weights and sets | replaced by the structure `IsCutoffWeights` |
| 154–176, 202–257 | `g`, `θ₃ ∈ L²` of the sets `{Ψ < m+2}` | lemmas on `MemL2Loc`, 2–18 lines each |
| 258–314 | `e^{-ψ}‖∇η_m‖² ≤ 1/(m+1)` | in `exists_isCutoffWeights` (same argument) |
| 315–466 | the term `∂̄η∧g`, with measurability and integrability of the left side | `norm_curl_sq_le`, `sum_integral_curl_le`: `integral_mono_of_nonneg` needs no measurability of the left side |
| 467–521 | integrability of the absorbed term `r'(Ψ)‖g‖²` | not needed: the absorption is pointwise, before integrating |
| 522–841 | the term `ηθ₃ - ∂η⌟g`, mixed with the absorption | `norm_div_sq_le`, `sum_integral_div_le` (no absorption in it) |
| 842–1021 | lower bound of the left side | `twisted_integral_slice` |
| 1031–1100 | monotone convergence in `m`, because `Q` is not known to be integrable | not needed: here the left side is `c‖g‖²`, integrable on `U`; dominated convergence, 20 lines |

The estimate is proved again, from `cutoff_compound_hormander_estimate` and `hasWeakDelBarAdjOn_add_weight`: the absorption is pointwise, before integrating, and the left side is `c|g|²`, which is integrable on `U`.
The theorem of PaperLib does not follow from this one (its left side is `Q`), nor this one from it.

### 0.4 Differences from rv17, section 2
- **No limit `e → 0`** (proposal of rv18, checked here): with `|h+Y|² ≤ (3/2)|h|² + 3|Y|²` and `e ≤ 1/3` the constants are `(1+e)(3/2) ≤ 2` and `(1+e)·3 ≤ 4`. So the constant is `2/c` with a fixed `e`.
- **The twist is exponential** (rv18): `τ = -r + ε(2 - e^{r/ε})`, `A = 8εe^{-r/ε}`, `e = e^{-T/ε}/9`, `M = 1 + 8e^{T/ε}`. It is smooth for all real `r`, so its derivatives need no condition on the domain. On the shell `τ + A ≤ 25ε`,
  which gives `50/c`. Nothing outside `Twist.lean` and the last theorem depends on the choice.
- (a) is stated for one vector `w ∈ ℂⁿ`, not for forms: all sums over `K` are trivial.
- The absorption, the twist and the adjoint term are one inequality for complex numbers (`twist_scalar_ineq`).

### 0.5 Numerical checks
The facts of section 1 for the exponential twist (60 digits, 20000 cases, no violation; the ratio in `twist_scalar` reaches 0.9995, and the proof gives exactly 1), its derivatives, the shell constant 24.378 ≤ 25; `twist_scalar_ineq` in exact
rational arithmetic with the worst vector `v`, 20000 cases, no violation. The controls (smaller curvature of `χ`, `e` up to 3, constant 1 instead of 2) are violated, as they should be.
The identity of step 2 and 4 was checked by rv17 and rv18 on polynomial forms, not here.

## 1. The twist (`Twist.lean`)

**`IsTwist U τ A c e M B`** (structure). `0 < c`, `0 < e ≤ 1/3`, `0 ≤ M`, `0 ≤ B`; `τ` is `C²` and `A` continuous on `U`; on `U`: `0 < τ ≤ B`, `0 < A`, (b) `τ + A ≤ Mτ`, and (a), `curvature`:
`c|w|² + ((1+e)/A + e/τ) ‖∑_j ∂_jτ w_j‖² ≤ -L(τ)(w)` for all `w`. (`0 ≤ M`, `0 ≤ B` follow from the rest only when `U ≠ ∅`.)

In this section `x` stands for `r z`, `X = exp(x/ε) ∈ (0,1]` for `x ≤ 0`, `ε > 0`. `twTau ε x = -x + ε(2 - X)`, `twA ε x = 8ε exp(-x/ε)`, `twE ε T = exp(-T/ε)/9`, `twM ε T = 1 + 8exp(T/ε)`.

**`le_twTau`** (5 lines). `X ≤ 1` (`Real.exp_le_one_iff`, `div_nonpos_of_nonpos_of_nonneg`), so `ε(2 - X) ≥ ε`, and `-x ≥ 0`. `nlinarith` or `mul_le_mul_of_nonneg_left`.
**`twTau_le`** (3). `εX ≥ 0`.
**`twA_pos`** (2), **`twE_pos`** (2). `positivity` after `unfold`.
**`twE_le`** (4). `-T/ε ≤ 0`, so `exp ≤ 1`.
**`twTau_add_twA_le_mul`** (10). `-x/ε ≤ T/ε` (`div_le_div_of_nonneg_right`), so `twA ε x ≤ 8ε exp(T/ε) = 8exp(T/ε)·ε ≤ 8exp(T/ε)·twTau ε x` by `le_twTau`. Add `twTau ε x`.
**`twTau_add_twA_le_shell`** (10). `twTau ≤ -x + 2ε ≤ 3ε`. `-x/ε ≤ 1` (`div_le_one hε`), so `twA ≤ 8ε·exp 1 ≤ 22ε`, with `Real.exp_one_lt_d9 : Real.exp 1 < 2.7182818286` (`2.75·8 = 22`).

**`twist_scalar`** (30). Put `e = twE ε T`. Three facts:
1. `(1 + X)² ≤ 4`, since `0 < X ≤ 1`.
2. `1/twA ε x = X/(8ε)`: `exp(-x/ε) = X⁻¹` (`neg_div`, `Real.exp_neg`). So `(1+e)/twA = (1+e)X/(8ε)`.
3. `e/twTau ≤ e/ε` (`div_le_div_of_nonneg_left`, `le_twTau`), and `e ≤ X/9`, since `-T/ε ≤ x/ε`; also `e ≤ 1/9`, because `X ≤ 1`.
So the left side is `≤ 4((1+e)X/(8ε) + e/ε) = (1+e)X/(2ε) + 4e/ε ≤ (10/9)X/(2ε) + 4X/(9ε) = (5/9 + 4/9)X/ε = X/ε`. In Lean: prove the bound of the bracket by `(5/36 + 1/9)·X/ε = (1/4)·X/ε` first
(`(1+e)/8 ≤ (10/9)/8 = 5/36`, `e/ε ≤ X/(9ε)`), then `mul_le_mul` with 1 and `4·(1/4) = 1`; it needs `0 ≤` bracket. The inequality is sharp at `T = 0`, `x = 0`.

**`contDiff_twTau`** (3). `unfold twTau; fun_prop` (`contDiff_neg`, `contDiff_const`, `ContDiff.exp`, `ContDiff.div_const`).

**`deriv_twTau`** (20). `h1 : ∀ x, HasDerivAt (twTau ε) (-(1 + exp(x/ε))) x`: from `(hasDerivAt_id x).neg` and `((hasDerivAt_const x 2).sub (((hasDerivAt_id x).div_const ε).exp)).const_mul ε`; the derivative is `-1 + ε(0 - exp(x/ε)·(1/ε))`, and
`field_simp` closes the equality (`HasDerivAt.congr_deriv` or `convert … using 1`). So `deriv (twTau ε) = fun x ↦ -(1 + exp(x/ε))` (`funext`, `HasDerivAt.deriv`). `iteratedDeriv 2 = deriv (deriv ·)` by `rw [iteratedDeriv_succ, iteratedDeriv_one]`
(as in `monotone_deriv_of_ramp` of `ThreeWeight.lean`). `HasDerivAt (fun x ↦ -(1 + exp(x/ε))) (-(exp(x/ε)/ε)) x` in the same way.

**`sum_wderivC_mul`** (8). `wirtingerDeriv f z` is a `ℂ`-linear map. `w = ∑_j w_j • Pi.single j 1` is proved in `leviForm_self_eq_sum` (`Hormander.lean`):
`conv_lhs => rw [← Finset.univ_sum_single w]` and `Pi.single_smul`, `smul_eq_mul`, `mul_one`. Then `map_sum`, `map_smul`, `wderivC_def`, `mul_comm`.

**`re_leviForm_comp`** (30). Let `a = fderiv ℝ Ψ z w`, `b = fderiv ℝ Ψ z (I • w)`, real numbers.
1. `(fun y ↦ κ (Ψ y)) = κ ∘ Ψ` by `rfl`. `TauCeti.re_leviForm_apply` (twice) and `TauCeti.fderiv_fderiv_scalar_comp_apply hκ hΨ` (twice), as in the proof of `Complex.re_leviForm_comp_real_ge`; `smul_eq_mul`. The left side is
 `(a²κ'' + D²Ψ(w,w)κ' + b²κ'' + D²Ψ(Iw,Iw)κ')/4`, that is, `κ' L(Ψ)(w) + κ''(a² + b²)/4`.
2. `‖∑_j ∂_jΨ w_j‖² = (a² + b²)/4`: by `sum_wderivC_mul` and `TauCeti.wirtingerDeriv_apply` the sum is `2⁻¹(a - I b)`, where `fderiv ℝ (fun y ↦ (Ψ y : ℂ)) z = ofRealCLM.comp (fderiv ℝ Ψ z)`
 (`h1` in the proof of `Complex.conj_dbarC_ofReal`: `Complex.ofRealCLM.hasFDerivAt.comp z hΨ'.hasFDerivAt`, with `hΨ' = hΨ.differentiableAt (by norm_num)`). Then `Complex.sq_norm`, `Complex.normSq_apply`, `simp`, `ring`.

**`le_re_leviForm_of_le_levi`** (15). Use `hcr` for `v = oneForm w`. `levi_oneForm` and `leviForm_self_eq_sum hr w` identify the right side with `L(r)(w)` (`congrArg Complex.re`). Left side: `rw [← sum_normSq_slice]`, then `Finset.sum_eq_single ∅`, with
`slice_oneForm_empty` for `K = ∅` and `slice_oneForm_of_ne` for the others (`simp`).

**`curvature_twTau`** (35). `κ = twTau ε`, `x = r z`. Put `ℓ = L(r)(w)`, `N = ‖∑_j ∂_jr w_j‖²`, `X = exp(x/ε)`.
1. `re_leviForm_comp (contDiff_twTau ε).contDiffAt… hr w` (lower the order with `.of_le`), with `deriv_twTau hε.ne' x`: `L(κ∘r)(w) = -(1+X)ℓ - (X/ε)N`.
2. `Complex.wderivC_ofReal_comp_real` (its `r` is our `κ`, its `Ψ` our `r`): `∂_j(κ∘r) = -(1+X)∂_jr`. So `∑_j ∂_j(κ∘r)w_j = -(1+X) ∑_j ∂_jr w_j` (`Finset.mul_sum`, `mul_assoc`), and the square of its norm is `(1+X)²N` (`norm_mul`, `Complex.norm_real`, `mul_pow`, `sq_abs`, `neg_sq`).
3. The claim is `c|w|² + [(1+e)/A + e/τ](1+X)²N ≤ (1+X)ℓ + (X/ε)N`. `twist_scalar` times `N ≥ 0`, and `c|w|² ≤ ℓ ≤ (1+X)ℓ`, because `0 ≤ c|w|² ≤ ℓ` and `X ≥ 0`.

**`isTwist_shell`** (35). Fields: `c_pos := hc`; `e_pos := twE_pos`; `e_le`: `twE_le hε hT` and `1/9 ≤ 1/3`; `M_nonneg`, `B_nonneg`: `positivity` after `unfold`; `contDiffOn := (contDiff_twTau ε).of_le _ |>.comp_contDiffOn (hr.of_le _)`
(the orders: `by exact WithTop.coe_le_coe.2 le_top` works in `Solvability.lean`); `continuousOn`: `continuousOn_const.mul ((hr.continuousOn.neg.div_const ε).rexp)`; `pos`: `hε.trans_le (le_twTau …)`; `pos_right := twA_pos hε`;
`le`: `twTau_le` and `-r z ≤ T`; `add_le := twTau_add_twA_le_mul`; `curvature := curvature_twTau` at the point, where `hr z` is `hr.contDiffAt (hU.mem_nhds hz)`, and the hypothesis on vectors is `le_re_leviForm_of_le_levi` with `hcr z hz`.

## 2. Morrey–Kohn with a cut-off (`CutoffEstimate.lean`)

### 2.1 `L²_loc`
**`MemL2Loc U f`**: `f ∈ L²(K, μ)` for every compact `K ⊆ U`. The point of the definition: it is stable under multiplication by functions that are only continuous on `U`, and a cut-off with support in `U` turns it into integrability. (`.zero` is proved.)

**`MemL2Loc.continuousOn_mul`** (10 lines). `K ⊆ U` compact. `hK.exists_bound_of_continuousOn (ha.mono hKU)` gives `C`. `MemLp.of_le_mul (c := C) (hf K hKU hK)`; measurability: `((ha.mono hKU).aestronglyMeasurable hK.measurableSet).mul (hf K hKU hK).aestronglyMeasurable`;
bound: `(ae_restrict_iff' hK.measurableSet).2 (.of_forall fun z hz ↦ …)` with `norm_mul`, `mul_le_mul_of_nonneg_right`.
**`MemL2Loc.of_continuousOn`** (8). The constant `1` is in `L²(K)`: `IsFiniteMeasure (μ.restrict K)` from `⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩`, then `memLp_const 1`. Apply `continuousOn_mul` with `a := f`; `simpa using`.
**`MemL2Loc.add`** (2): `(hf K hKU hK).add (hg K hKU hK)`. **`MemL2Loc.sum`** (2): `memLp_finsetSum s fun j hj ↦ hF j hj K hKU hK`.

**`MemL2Loc.of_weighted`** (18). `measurable_indicator_of_continuousOn_open hU hφ`, `(memLp_two_expWeightMeasure_iff _).1 hf` and `(integrableOn_exp_neg_iff_indicator_open hU).2` give: `f` is measurable on `U`, and `‖f‖² e^{-φ}` is integrable on `U`. For a compact `K ⊆ U`:
`IntegrableOn.continuousOn_mul (g := fun z ↦ exp (φ z)) (Real.continuous_exp.comp_continuousOn (hφ.mono hKU)) (h.mono_set hKU) hK` is the integrability of `e^φ(‖f‖² e^{-φ}) = ‖f‖²` on `K` (`Integrable.congr`, `← Real.exp_add`).
Conclude by `(memLp_two_iff_integrable_sq_norm hm).2`, `hm := h.1.mono_measure (Measure.restrict_mono hKU le_rfl)`.

**`continuousOn_wderivC`** (8). `hdf : ContinuousOn (fderiv ℝ (fun y ↦ (a y : ℂ))) U := (Complex.ofRealCLM.contDiff.comp_contDiffOn ha).continuousOn_fderiv_of_isOpen hU le_rfl`; then the lines `hw` in the proof of `exists_bound_wderiv_sq` (`ThreeWeight.lean`): `simp only [wderivC_def, wirtingerDeriv_apply]` and
`((hdf.clm_apply continuousOn_const).sub ((hdf.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹`.

**`MemL2Loc.integrable_mul_sq`** (12). `h : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) K₀ μ := (memLp_two_iff_integrable_sq_norm (hf K₀ hKU hK).aestronglyMeasurable).1 (hf K₀ hKU hK)`. `IntegrableOn.continuousOn_mul hw h hK`, then
`(integrableOn_iff_integrable_of_support_subset hs).1`, where `hs : Function.support _ ⊆ K₀` by contraposition from `hw0` (`by_contra`, `simp [hw0 z hz]`).
**All integrability with a cut-off below is this lemma**, with `K₀ = tsupport η` and `w` a product of `η²` or `gradSq η` (which vanish off `tsupport η`) and functions continuous on `U`.

**`memL2Loc_slice`** (12). If `j ∈ K` the function is `0` (`signedFormSlice_of_mem`, `funext`; `MemL2Loc.zero`). If not, `signedFormSlice_of_notMem`, and `insert j K ∈ P (q+1)` (`Finset.mem_powersetCard`, `Finset.card_insert_of_notMem`; as in `insert_mem_powersetCard` of `ThreeWeight.lean`);
use `continuousOn_mul` with the constant `a = (-1)^…`.
**`integrable_mul_leviForm`** (10). `integrableOn_re_leviForm_signedFormSlice hU hK hKU hΦ hw (fun I hI ↦ hg I hI K₀ hKU hK) hKq`, `mul_comm`, and the support argument above.

### 2.2 Pointwise bounds
**`continuous_gradSq`** (8). `Complex.ofRealCLM.contDiff.comp hη`, of order 1; `continuous_conjWirtingerDeriv_c1`, `continuous_wirtingerDeriv_c1` (`CompoundMollifier.lean`) for `v = Pi.single j 1`; `continuous_finsetSum`, `Continuous.norm`, `.pow 2`.
**`gradSq_eq_zero_of_eventuallyEq`** (8). `h' : (fun w ↦ (η w : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (b : ℂ)`. `h'.conjWirtingerDeriv_eq`, `h'.wirtingerDeriv_eq`, then `conjWirtingerDeriv_apply`, `wirtingerDeriv_apply`, `simp` (derivative of a constant). As in `hgrad_η_small` of `CompoundApriori.lean`. (`gradSq_eq_zero` is proved from it.)
**`norm_sum_sign_sq_le`** (10). `‖∑‖ ≤ ∑_j ‖a_j‖‖b_j‖` (`norm_sum_le`, `norm_mul`, `norm_pow`, `norm_neg`, `norm_one`, `one_pow`, `one_mul`); square (`pow_le_pow_left₀`); `Finset.sum_mul_sq_le_sq_mul_sq`.

**`norm_curl_sq_le`** (22). `norm_sum_sign_sq_le M _ (fun j ↦ ∂̄_jη) (fun j ↦ g (M.erase j) z)`. First factor `≤ gradSq η z`: `Finset.sum_le_univ_sum_of_nonneg`, then termwise `le_add_of_nonneg_right`. Second factor: every term is `≤ degSq (q+1) g z`
(`Finset.single_le_sum`; `M.erase j ∈ P (q+1)` by `Finset.card_erase_of_mem`), so the sum is `≤ #M • degSq` (`Finset.sum_le_card_nsmul`) `≤ n·degSq`, with `#M ≤ n` from `Finset.card_le_univ` and `Fintype.card_fin`. `mul_le_mul`, `gradSq_nonneg`, `degSq_nonneg`, `ring`.
**`norm_div_sq_le`** (22). The same with `s = univ \ K`, `b_j = g (insert j K) z`, and `le_add_of_nonneg_left` for the first factor.

**`integrable_gradSq_mul_degSq`** (15). `gradSq·degSq·e^{-Φ} = ∑_I (gradSq·e^{-Φ})‖g_I‖²` (`Finset.mul_sum`, `Finset.sum_mul`). `integrable_finsetSum`, and for each `I` `integrable_mul_sq` with `K₀ = tsupport η` (compact: `HasCompactSupport η` is `IsCompact (tsupport η)`),
`w = gradSq η·e^{-Φ}`, `hw0` from `gradSq_eq_zero`.

### 2.3 The estimate
**`sum_integral_curl_le`** (25). Put `I₀ = ∫ gradSq·degSq·e^{-Φ} ≥ 0` (`integral_nonneg`). For `M ∈ P (q+2)`: `integral_mono_of_nonneg (.of_forall …) (hint.const_mul n) (.of_forall …)`. **This lemma needs no integrability or measurability of the smaller function.** Pointwise: `Pi.zero_apply, mul_zero, zero_add`, then
`norm_curl_sq_le` times `e^{-Φ}`. So each term is `≤ n·I₀` (`integral_const_mul`). `Finset.sum_le_card_nsmul`; `#P(q+2) = n.choose (q+2) ≤ 2^n` (`Finset.card_powersetCard`, `Finset.card_univ`, `Fintype.card_fin`, `Nat.choose_le_two_pow`, `exact_mod_cast`).

**`sum_integral_div_le`** (45). For `K ∈ P q`, pointwise, by `norm_sub_sq_le_eps he` and `norm_div_sq_le`, with `‖(η z : ℂ) * θ K z‖² = η z ^ 2 * ‖θ K z‖²` (`norm_mul`, `mul_pow`, `Complex.norm_real`, `Real.norm_eq_abs`, `sq_abs`), times `e^{-Φ}`:
`‖ηθ_K - …‖² e^{-Φ} ≤ (1+e)(η²‖θ_K‖² e^{-Φ}) + (1+e⁻¹)(n·(gradSq·degSq·e^{-Φ}))`. The right side is integrable (`((hθ K hK).const_mul _).add ((hint.const_mul _).const_mul _)`). `integral_mono_of_nonneg`, `integral_add`, `integral_const_mul`. Sum over `K` (`Finset.sum_le_sum`, `Finset.sum_add_distrib`, `Finset.mul_sum`,
`Finset.sum_const`), and `#P q ≤ 2^n` with `(1+e⁻¹)·n·I₀ ≥ 0`.

**`cutoff_estimate`** (55).
1. `obtain ⟨V, hVo, hηV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hηc hU hηU`: `tsupport η ⊆ V`, `closure V ⊆ U` compact. Let `hVU' : V ⊆ U := subset_closure.trans hVU`.
2. `g_I`, `θ_K ∈ L²(V)`: `(hg I hI (closure V) hVU hVc).mono_measure (Measure.restrict_mono subset_closure le_rfl)`. **The weights are unbounded on `U`, and `g`, `θ` are in general not in `L²(U)`; so the library theorem is applied on `V`, not on `U`** (G4).
3. `have hcut := cutoff_compound_hormander_estimate (μ := piMeasure n) hVo (hΦ.mono hVU') q hgV (fun _ _ ↦ MemLp.zero) hθV (hcl.mono hVU') (hadj.mono hVU') hη hηc hηV; dsimp only at hcut`.
4. Left side: `signedFormSlice (fun I w ↦ (η w : ℂ) * g I w) K z = (η z : ℂ) • signedFormSlice g K z` and `L(φ)(c • w) = ‖c‖² L(φ)(w)`: copy `hslice_sm` and `hlevi_sm` (15 lines) from the proof of `hLHS_ge` in `CompoundApriori.lean`. So the left side of `hcut` is that of the claim
 (`Finset.sum_congr`, `integral_congr_ae (.of_forall _)`).
5. `hint := integrable_gradSq_mul_degSq hg hη hηc hηU hΦ.continuousOn`; `hθi K hK := (hθ K hK).integrable_mul_sq hηc hηU` with `w = η²e^{-Φ}` (then reorder the factors with `Integrable.congr`, `ring`).
6. `sum_integral_curl_le hint`, `sum_integral_div_le he hθi hint`. Sum of the errors: `2^n n I₀ + (1+e⁻¹)2^n n I₀ ≤ (1+e⁻¹)2^{n+1} n I₀`, since `1 ≤ 1 + e⁻¹` and `n I₀ ≥ 0` (`pow_succ`, `mul_le_mul_of_nonneg_right`).

## 3. The twisted a priori estimate (`TwistedThreeWeight.lean`)

### 3.1 The weights
**`IsCutoffWeights U M χ ψ η`** (structure). The weights are abstract: no `Ψ`, `γ`, `r`, `k` appear after `exists_isCutoffWeights`. `cutoff_grad`: `e^{-ψ}gradSq (η m) ≤ (m+1)⁻¹` at every `z`.

**`exp_neg_mul_le_inv`** (12). `D = (S+1)L > 0`. `Real.log D ≤ x` gives `D ≤ exp x` (`Real.log_le_iff_le_exp`), so `exp(-x) ≤ D⁻¹` (`Real.exp_neg`, `inv_anti₀`). `exp(-x)G ≤ exp(-x)(S+1) ≤ D⁻¹(S+1) = L⁻¹` (`mul_inv`, `field_simp`).

**`exists_isCutoffWeights`** (60; if longer, split off `levi_ge` and `cutoff_grad`). `ThreeWeight.exists_cutoff_seq hU hΨ.continuousOn hΨ_cpt` gives `η₀`, `S`; `ThreeWeight.exists_ramps hU hΨ hΨ_cpt S (b := 2 * M) (by positivity) k` gives `γ`, `r` and `R : Ramps U Ψ S (2 * M) k γ r`.
Take `χ = r ∘ Ψ`, `ψ = γ ∘ Ψ` (as `fun z ↦ r (Ψ z)`), and **`η m = η₀ (k + m + 2)`** (the shift makes `cutoff_grad` true for all `m`).
- `contDiffOn`: `(R.r_smooth.comp_contDiffOn hΨ).of_le (by simp)`; the same for `γ`. `nonneg`: `(R.γ_pos _).1`. `le`: `R.le`.
- `levi_nonneg`: `0 ≤ γ'(Ψ)|w|² ≤ γ'(Ψ)L(Ψ)(w) ≤ L(γ∘Ψ)(w)` by `hΨ_levi` and `re_leviForm_comp_real_ge` (see `hψ_nn` in `CompoundApriori.lean`).
- `levi_ge`: `R.grad z hz : 2 * (2 * M) * ∑_j ‖∂_j(γ∘Ψ)‖² ≤ r'(Ψ z)`. Times `|w|² ≥ 0`: `4M|∂ψ|²|w|² ≤ r'(Ψ)|w|² ≤ r'(Ψ)L(Ψ)(w) ≤ L(r∘Ψ)(w)` (see `hχ_low` there).
- `cutoff_tsupport`: `(hts _).trans fun _ h ↦ h.1`.
- `cutoff_tendsto`: `obtain ⟨N, hN⟩ := exists_nat_ge (Ψ z)`. For `m ≥ N`, `Ψ z ≤ k+m+2`, so `(hone _ z ⟨hz, _⟩).self_of_nhds : η m z = 1`. `tendsto_const_nhds.congr'` with `Filter.eventually_ge_atTop N`.
- `cutoff_grad`: put `m' = k+m+2`. If `z ∉ tsupport (η₀ m')`: `gradSq_eq_zero`. If `z` is in it and `Ψ z ≤ m'`: `η₀ m' = 1` near `z`, `gradSq_eq_zero_of_eventuallyEq (b := 1)`. If `m' < Ψ z`: `R.γ_ge m (Ψ z) _ : log((S (k+m+2) + 1)(((k+m+2 : ℕ) : ℝ) + 1)) ≤ γ(Ψ z)`, whose hypothesis `(k+1)+m+1 ≤ Ψ z`
 follows from `m' < Ψ z` (`push_cast; linarith`). `exp_neg_mul_le_inv (hS m' z) (hS0 m') …` gives `≤ (m'+1)⁻¹ ≤ (m+1)⁻¹` (`inv_anti₀`). In the first two cases use `mul_zero` and `positivity`.
- On `{Ψ ≤ k}`: `R.r_zero`, `R.γ_zero` (`Ψ z ≤ k ≤ k+1`).

### 3.2 The weight `Φ` and its adjoint
**`twWeight χ ψ τ = χ + (ψ - log τ)`**, **`twTheta ψ τ h g`** `= h_K + ∑_j ± ∂_j(ψ - log τ) g_{K∪j}`: exactly the form that `hasWeakDelBarAdjOn_add_weight` produces.

**`exp_neg_twWeight`** (6). `-(χ + (ψ - log τ)) = log τ + -(χ+ψ)`; `Real.exp_add`, `Real.exp_log hτ`.
**`contDiffOn_twWeight`** (3). `hχ.add (hψ.sub (hT.contDiffOn.log fun z hz ↦ (hT.pos z hz).ne'))`.
**`hasWeakDelBarAdjOn_twTheta`** (4). `hasWeakDelBarAdjOn_add_weight hU hχ.continuousOn (ψ := fun z ↦ ψ z - Real.log (τ z)) (hψ.sub (…log…)) hadj`; the statement is this one after unfolding `twWeight`, `twTheta`.

**`re_leviForm_twWeight`** (28). `twWeight χ ψ τ = χ + (ψ + -(fun y ↦ log (τ y)))` (`funext`, `sub_eq_add_neg`, `rfl`). `leviForm_add` twice (hypotheses `ContDiffAt ℝ 2`), `leviForm_neg`, then `LinearMap.add_apply`, `LinearMap.neg_apply`, `Complex.add_re`, `Complex.neg_re` (`simp`; see `hadd` in
`CompoundApriori.lean`). `re_leviForm_comp (κ := Real.log) (Real.contDiffAt_log.2 hτ0.ne') hτ w`, with `deriv log t = t⁻¹` and `iteratedDeriv 2 log t = -(t²)⁻¹` (`rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']`, `deriv_inv`; `Real.deriv_log' : deriv Real.log = Inv.inv`):
`L(log τ)(w) = τ⁻¹L(τ)(w) - (τ²)⁻¹|X|²`. `ring` after `div_eq_mul_inv`.

**`twTheta_eq`** (28).
1. `∂_j(ψ - log τ) = ∂_jψ - τ⁻¹∂_jτ`: the function `fun y ↦ ((ψ y - log (τ y) : ℝ) : ℂ)` is `(fun y ↦ (ψ y : ℂ)) - fun y ↦ (log (τ y) : ℂ)` (`funext`, `Complex.ofReal_sub`); `wderivC_def`, `TauCeti.wirtingerDeriv_sub` (differentiability: `Complex.ofRealCLM.differentiableAt.comp z hψ`, and `hτ.log hτ0.ne'`),
 `sub_apply`; and `wderivC_ofReal_comp_real (r := Real.log)`, `Real.deriv_log'`.
2. `∑_{j ∈ univ\K} ± a_j g_{K∪j} = ∑_j a_j (s_K)_j`: copy `hsum_sl` (9 lines) from `CompoundApriori.lean`.
3. `Finset.sum_sub_distrib`, `Finset.mul_sum`, `Finset.sum_div`, `Complex.ofReal_inv`, `ring`.

### 3.3 The pointwise inequality
**`twist_scalar_ineq`** (35). All numbers are real, except `x`, `y`, `v`. Put `u = v + y`.
1. `norm_sub_sq_le_eps (a := u) (b := x/t) (ε := a/t)`: `‖u - x/t‖² ≤ (1 + a/t)‖u‖² + (1 + (a/t)⁻¹)‖x/t‖²`. Times `t`: `t‖u - x/t‖² ≤ (t+a)‖u‖² + ‖x‖²/t + ‖x‖²/a` (`norm_div`, `Complex.norm_real`, `abs_of_pos`, `field_simp`).
2. `‖u‖² ≤ (3/2)‖v‖² + 3‖y‖²`: `norm_sub_sq_le_eps (a := v) (b := -y) (ε := 1/2)` (`sub_neg_eq_add`, `norm_neg`, `norm_num`).
3. `(1+e)(3/2) ≤ 2` and `(1+e)·3 ≤ 4`. So `(1+e)(t+a)‖u‖² ≤ 2(t+a)‖v‖² + 4(t+a)‖y‖²`, and `4(t+a)‖y‖² ≤ 4(Mt)(PS) = t(4MPS) ≤ t l₁` (`mul_le_mul`, `0 ≤ PS`, `0 ≤ t+a`).
4. The right side of the claim is `t l₁ + t l₂ - l₃ + ‖x‖²/t + 2(t+a)‖v‖²` (`field_simp`), and `-l₃ ≥ cS + ((1+e)/a + e/t)‖x‖²`, `t l₂ ≥ 0`. The coefficient of `‖x‖²` on the right is `(1+e)/a + e/t + 1/t = (1+e)(1/a + 1/t)`, exactly that of `(1+e)·`(1). `linarith`.
In Lean set `X1 = ‖x‖²/t`, `X2 = ‖x‖²/a` first, so that everything is linear in them.

**`twisted_pointwise`** (30). `s = signedFormSlice g K z`, `hnhds = hU.mem_nhds hz`. Rewrite with `re_leviForm_twWeight` (at `w = s`) and `twTheta_eq`. Apply `twist_scalar_ineq` with `t = τ z`, `a = A z`, `S = ∑_j ‖s j‖²`, `P = ∑_j ‖∂_jψ‖²`, `y = ∑_j ∂_jψ s_j`, `x = ∑_j ∂_jτ s_j`, `v = h K z`.
Hypotheses: `hT.pos`, `hT.pos_right`, `hT.e_pos`, `hT.e_le`, `Finset.sum_nonneg`, `hT.add_le`; `hy`: `norm_sum_sign_sq_le univ (fun _ ↦ 0)` (`pow_zero`, `one_mul`); `h₁ := hW.levi_ge z hz s`; `h₂ := hW.levi_nonneg z hz s`; `h₃ := hT.curvature z hz s`.

**`degSq_le_sum_slice`** (25). Let `v = fun J ↦ if #J = q+1 then g J z else 0`. `CH.sum_normSq_slice v`: `∑_K ∑_j ‖slice v K j‖² = ∑_J #J ‖v J‖²`. The right side is `(q+1)·degSq (q+1) g z ≥ degSq (q+1) g z`: `Finset.sum_subset_zero_on_sdiff` from `P (q+1)` to `univ`. The left side is the sum over `K ∈ P q` of
`∑_j ‖signedFormSlice g K z j‖²`: the proofs `h1`, `h0` in `levi_truncation` (`Hormander.lean`) show `slice v K = signedFormSlice g K z` for `#K = q` and `slice v K j = 0` for `#K ≠ q` (12 lines, copy them).

### 3.4 One cut-off
**`memL2Loc_twTheta`** (12). `(MemL2Loc.of_continuousOn (hh K hK)).add (MemL2Loc.sum fun j hj ↦ (hg (insert j K) _).continuousOn_mul (a := fun z ↦ (-1)^… * wderivC … j z) (continuousOn_const.mul (continuousOn_wderivC hU (_ : ContDiffOn ℝ 1 …) j)))`; the function `ψ - log τ` is `C²`, so `.of_le (by norm_num)`.

**`twisted_integral_slice`** (60). Write `ω = e^{-(χ+ψ)}`, `E = e^{-twWeight}`, `K₀ = tsupport (η m)`, `η = η m`.
1. Four functions on `ℂⁿ`: `F₁ = η²(∑_j‖(s_K)_j‖²)ω`, `F₂ = η²‖θ_K‖²E`, `F₃ = η²L(Φ)(s_K)E`, `F₄ = η²(τ+A)‖h_K‖²ω`. All are integrable, with `K₀` compact (`hW.cutoff_compact m`) and `K₀ ⊆ U` (`hW.cutoff_tsupport m`): `F₁` by `integrable_finsetSum`, `memL2Loc_slice` and `integrable_mul_sq` (`w = η²ω`);
 `F₂` by `memL2Loc_twTheta` and `integrable_mul_sq` (`w = η²E`); `F₃` by `integrable_mul_leviForm` (`w = η²E`); `F₄` by `MemL2Loc.of_continuousOn (hh K hK)` and `integrable_mul_sq` (`w = η²(τ+A)ω`). `w = 0` off `K₀`: `image_eq_zero_of_notMem_tsupport`. Reorder factors with `Integrable.congr (.of_forall fun z ↦ by ring)`.
2. `cF₁ + (1+e)F₂ ≤ F₃ + 2F₄` everywhere (the absorption is finished here, before any integral: G5). On `U`: `twisted_pointwise hU hT hW hz K` times `η²ω ≥ 0`, with `E = τω` (`exp_neg_twWeight (hT.pos z hz)`): `mul_le_mul_of_nonneg_left`, then a `calc` with `ring`. Off `U`: `η z = 0`, all are `0` (`simp`).
3. `integral_mono ((hF₁.const_mul c).add (hF₂.const_mul _)) (hF₃.add (hF₄.const_mul 2))`, `integral_add`, `integral_const_mul`.
4. `∫ F₄ ≤ ∫_U (τ+A)‖h_K‖²ω`: `← setIntegral_eq_integral_of_forall_compl_eq_zero` (off `U`, `η = 0`), then `setIntegral_mono_on hF₄.integrableOn hhi hU.measurableSet`, with `η² ≤ 1` (`pow_le_one₀`, `hW.cutoff_mem`) and `0 ≤ (τ+A)‖h_K‖²ω`.
Step 1 is in two lemmas: `integrable_cutoff_sum_slice` (`F₁`) and `integrable_cutoff_twTheta` (`F₂`, `F₃`, `F₄`).

**`twisted_cutoff_estimate`** (55). `Φ = twWeight χ ψ τ`, `θ = twTheta ψ τ h g`, `G₀ = ∫ gradSq·degSq·E`, `G = ∫ gradSq·degSq·ω`, `H = ∑_K ∫_U (τ+A)‖h_K‖²ω`, `C = (1+e⁻¹)(2^(n+1) n) ≥ 0`.
1. `cutoff_estimate hU (contDiffOn_twWeight …) hg (fun K hK ↦ memL2Loc_twTheta …) hcl (hasWeakDelBarAdjOn_twTheta …) (hW.cutoff_contDiff m) (hW.cutoff_compact m) (hW.cutoff_tsupport m) hT.e_pos`: `∑_K ∫F₃ ≤ (1+e)∑_K ∫F₂ + C·G₀`.
2. Sum of `twisted_integral_slice` over `K ∈ P q` (`Finset.sum_le_sum`, `Finset.sum_add_distrib`, `← Finset.mul_sum`): `c∑_K ∫F₁ + (1+e)∑_K ∫F₂ ≤ ∑_K ∫F₃ + 2H`. With 1: `c∑_K ∫F₁ ≤ 2H + C·G₀`. The integrals of `F₂` cancel; they are finite real numbers.
3. `∫ η²degSq ω ≤ ∑_K ∫F₁`: `← integral_finsetSum`, then `integral_mono_of_nonneg` (only the right function must be integrable) with `degSq_le_sum_slice` times `η²ω`.
4. `G₀ ≤ B·G`: `integral_mono_of_nonneg`, `integral_const_mul`; on `U`, `E = τω ≤ Bω` (`hT.le`); off `U`, `gradSq = 0`. Integrability of the right side: `integrable_gradSq_mul_degSq` for the weight `χ+ψ`.
5. `c > 0`, `C ≥ 0`: `linarith` with `mul_le_mul_of_nonneg_left`.

### 3.5 The limit
**`weightedDelBarAdj_properties`** (30). Continuity on `U`: `rw [funext (weightedDelBarAdj_def χ α.val K)]`, `(continuousOn_finsetSum _ fun j hj ↦ continuousOn_const.mul (contDiffOn_twistedWirtingerDeriv_of_isOpen hU (m := 0) hχ ((α.property _ _).1.contDiffOn.of_le (by norm_num)) (by norm_num) j).continuousOn).neg`.
Support: `S = ⋃_{j ∉ K} tsupport (α (insert j K))` is compact and `⊆ U` (`Finset.isCompact_biUnion`), and `tsupport ⊆ S` by `ThreeWeight.tsupport_theta_subset α.val K hS (fun _ ↦ 1) χ` (`simpa using`). Global continuity: the last six lines of `theta_properties` (`ThreeWeight.lean`), which this proof copies without the factor `e^{-ψ}`.
**`integrableOn_twist_adj`** (15). The function `(τ+A)‖h_K‖²ω` is continuous on `U` and vanishes off the compact `S' = tsupport h_K ⊆ U`. `(hcont.mono hS'U).integrableOn_compact hS'` (`ContinuousOn.integrableOn_compact`, used in `memLp_two_open_of_continuous_compact`), then `integrableOn_iff_integrable_of_support_subset`, and `Integrable.integrableOn`.

**`integrableOn_degSq`** (10). `degSq·e^{-χ} = ∑_I ‖g_I‖²e^{-χ}` (`Finset.sum_mul`); `integrable_finsetSum`; for each `I` `(integrableOn_exp_neg_iff_indicator_open hU).2 ((memLp_two_expWeightMeasure_iff (measurable_indicator_of_continuousOn_open hU hχ)).1 (hg I hI)).2`.
**`integrableOn_degSq_add`** (15). `degSq·e^{-(χ+ψ)} = (degSq·e^{-χ})·e^{-ψ}`, and `0 < e^{-ψ} ≤ 1` on `U`. `Integrable.mono'` with the bound `degSq·e^{-χ}`; measurability: `.aestronglyMeasurable.mul ((Real.continuous_exp.comp_continuousOn hψ.neg).aestronglyMeasurable hU.measurableSet)`, then `.congr`.

**`integral_gradSq_le`** (18). Off `U` the function is `0`, so the integral is over `U`. Everywhere `gradSq·degSq·e^{-(χ+ψ)} = (e^{-ψ}gradSq)·(degSq·e^{-χ}) ≤ (m+1)⁻¹(degSq·e^{-χ})` by `hW.cutoff_grad`. `integral_mono_of_nonneg`, `hg.const_mul _`, `integral_const_mul`.

**`tendsto_integral_cutoff`** (20). `∫ η_m²G = ∫_U η_m²G` (`setIntegral_eq_integral_of_forall_compl_eq_zero`). `tendsto_integral_of_dominated_convergence (fun z ↦ ‖G z‖)`: measurable; `hG.norm`; `‖η_m²G‖ ≤ ‖G‖` since `0 ≤ η_m² ≤ 1`; for `z ∈ U` (`ae_restrict_mem hU.measurableSet`) `((hW.cutoff_tendsto z hz).pow 2).mul_const (G z)`, limit `1²·G z` (`one_pow`, `one_mul`).

**`twisted_apriori`** (45). `h K = weightedDelBarAdj χ α.val K`. Hypotheses of `twisted_cutoff_estimate`: `hg'` by `MemL2Loc.of_weighted hU hW.contDiffOn.continuousOn`; `hh` by `(weightedDelBarAdj_properties …).1.continuousOn`; `hhi` by `integrableOn_twist_adj`. With `integral_gradSq_le` (its hypothesis is `integrableOn_degSq`), and `C, B ≥ 0`, for every `m`:
`c ∫ η_m²(degSq·ω) ≤ 2H + C·(B·((m+1)⁻¹·I₁))`, `I₁ = ∫_U degSq·e^{-χ}`. The left side tends to `c ∫_U degSq·ω` (`tendsto_integral_cutoff` with `G = degSq·ω`, integrable by `integrableOn_degSq_add`; `mul_assoc`; `.const_mul c`), the right side to `2H` (`tendsto_one_div_add_atTop_nhds_zero_nat`, `one_div`,
`.mul_const`, `.const_mul`, `mul_zero`, `add_zero`). `le_of_tendsto_of_tendsto'`.

## 4. From the estimate to a solution (`Shell.lean`)

### 4.1 Duality with two arbitrary weights
`exists_representative` of `ThreeWeight.lean` cannot be used: it takes `Data`, whose field `sq_le` would force the data to be `0` for `W = 0`, and its weights have no place for `τ + A` (G1). The proof does not use this; the statements are repeated for a `C²` weight `φ` and a continuous weight `φ₁`.
The names `exists_pairing_map`, `exists_representative` exist also in `CH.ThreeWeight` (private): here they are in `CH.Twisted`.

**`exists_pairing_map`** (25). Copy the proof of `ThreeWeight.exists_pairing_map`: `memLp_data D hφ hφ0` is replaced by `hv`; `hψ` (test forms are in the weighted `L²`) is `memLp_two_open_of_continuous_compact`; integrability of the products: `ThreeWeight.integrableOn_conj_mul hU hφ.continuousOn (hv I hI) (hψ ψ I hI)`.

**`exists_adjMap`** (12). `⟨{ toFun := fun α K z ↦ …, map_add' := …, map_smul' := … }, fun _ _ _ ↦ rfl⟩`; the two proofs are those of `ThreeWeight.theta` (`weightedDelBarAdj_add φ α₁ α₂ K.property`, `mul_add`; `weightedDelBarAdj_smul`, `ring`). No hypothesis on `φ`, `φ₁` is needed.

**`memLp_exp_mul_adj`** (15). `weightedDelBarAdj_properties hU hφ α hK` gives `h_K` continuous with compact support in `U`. The product `a = e^{-(φ-φ₁)}h_K` is continuous on `U`, and `0` near every point outside `tsupport h_K`; so it is continuous (`continuous_iff_continuousAt`, the last six lines of `theta_properties`), `tsupport a ⊆ tsupport h_K`
(`tsupport_mul_subset_right`), compact support by `HasCompactSupport.of_isClosed_subset`-type argument (`IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hts`). Then `memLp_two_open_of_continuous_compact hU hφ₁`.

**`exists_representative`** (60). The proof of `ThreeWeight.exists_representative` with these replacements.
1. `hm : Measurable (U.indicator φ₁) := measurable_indicator_of_continuousOn_open hU hφ₁`; `obtain ⟨L, hL⟩ := exists_pairing_map hU hφ hv`; `obtain ⟨Θ, hΘ⟩ := exists_adjMap (U := U) (q := q) φ φ₁`.
2. `hΘm α K : MemLp (Θ α K) 2 (expWeightMeasure (μ.restrict U) (U.indicator φ₁))`: `(funext (hΘ α K)) ▸ memLp_exp_mul_adj hU hφ hφ₁ α K.property`.
3. `hnorm α : ∑ K, ‖(hΘm α K).toLp (Θ α K)‖ ^ 2 = ∑ K ∈ P q, ∫_U ‖ϑ_φ α K‖² e^{-(2φ-φ₁)}`: `← Finset.sum_attach`, `norm_toLp_expWeightMeasure_sq hm`, `setIntegral_congr_fun hU.measurableSet`, `Set.indicator_of_mem hz`, `hΘ`, and
 `‖e^{-(φ-φ₁)}h‖² e^{-φ₁} = ‖h‖² e^{-(2φ-φ₁)}` (`norm_mul`, `mul_pow`, `Complex.norm_real`, `Real.norm_of_nonneg`, `sq (exp _)`, `← Real.exp_add`, exponent by `ring`).
4. `ThreeWeight.exists_riesz_pi _ Θ hΘm L hC fun α ↦ by rw [hL, hnorm]; exact hbound α`. The rest (the form `u`, `hux`, `humem`, `hxu`, the bound, the identity of pairings) is unchanged; in the identity `e^{-(φ-φ₁)}e^{-φ₁} = e^{-φ}`.

**`exists_hasWeakDelBarFormOn_of_norm_le`** (18). `u` from `exists_representative`. Integrability of `‖u K‖² e^{-φ₁}`: `(integrableOn_exp_neg_iff_indicator_open hU).2 ((memLp_two_expWeightMeasure_iff hm).1 (humem K hK)).2`. The equation: `ThreeWeight.hasWeakDelBarFormOn_of_pairing hU hφ hul hvl hpair`, where `hul`, `hvl` (local integrability of `u`, `v`)
are `locallyIntegrableOn_of_weighted_l2_open` with the weights `φ₁` and `φ`. This is the step where `φ` must be `C²` (the test form is `e^φ η̄ dz̄_I`). It holds for `q = 0` too.

### 4.2 One level
**`memLp_weighted_of_nonneg`** (15). The proof of `ThreeWeight.memLp_data`, with `a` for `vt I`: `‖a‖² e^{-χ} ≤ ‖a‖²` on `U`.

**`norm_sum_pairing_le`** (45). `V = degSq p v`, `G = degSq p g`, `ω = e^{-(χ+ψ)}`.
1. `← integral_finsetSum`: the products are integrable, `ThreeWeight.integrableOn_conj_mul hU hχ (memLp_weighted_of_nonneg hU hχ (fun z hz ↦ (hψ0 z hz).trans (hψχ z hz)) (hv I hI)) (hg I hI)`.
2. `V` is integrable on `U` (`integrable_finsetSum`, `memLp_two_iff_integrable_sq_norm`), and so is `Gω` (`integrableOn_degSq_add`). `integral_sqrt_mul_sqrt_le (μ := μ.restrict U)` with `f = V`, `g = Gω`, both `≥ 0` everywhere.
3. On `U`: `‖∑_I conj v_I g_I e^{-χ}‖ ≤ √V √(Gω)`. `← Finset.sum_mul`, `norm_mul`, `← Real.sqrt_mul (degSq_nonneg …)`, `Real.le_sqrt_of_sq_le`: `‖∑_I conj v_I g_I‖² ≤ V G` (`norm_sum_le`, `RCLike.norm_conj`, `Finset.sum_mul_sq_le_sq_mul_sq`) and `(e^{-χ})² = e^{-2χ} ≤ ω`, because `ψ ≤ χ`.
4. `norm_integral_le_integral_norm`, `integral_mono_of_nonneg` (with `ae_restrict_iff'`), and 2.

**`norm_pairing_data_le`** (45). `hvw := memLp_weighted_of_nonneg …` (`0 ≤ ψ ≤ χ`). `obtain ⟨g, hg, hpair, hgcl, hgadj⟩ := exists_projected_closed_form hU hW.contDiffOn hvw hcl α`; `rw [hpair]`. With `V₀ = ∫_U degSq v`, `G₀ = ∫_U degSq g·ω`, `H₀ = ∑_K ∫_U (τ+A)‖h_K‖²ω`:
`norm_sum_pairing_le` gives `≤ √V₀ √G₀`; `twisted_apriori hU hT hW α hg hgcl hgadj` gives `cG₀ ≤ 2H₀`, so `G₀ ≤ (2/c)H₀` (`le_div_iff₀' hT.c_pos`, `div_mul_eq_mul_div`). `√V₀ √((2/c)H₀) = √((2/c)V₀) √H₀` (`Real.sqrt_mul`, `ring`).
Last, `e^{-(2χ - (χ - ψ + log(τ+A)))} = (τ+A)ω` on `U` (`Real.exp_add`, `Real.exp_log`, `τ+A > 0`): `Finset.sum_congr`, `setIntegral_congr_fun`.

**`exists_solution_level`** (40). Order of the choices (G6): `τ, A, e, M, B` are given by `hT`; then `k`; then the weights: `obtain ⟨χ, ψ, η, hW, h0⟩ := exists_isCutoffWeights hU.isOpen hU.contDiffOn hlevi (fun m ↦ hU.isCompact m) hT.M_nonneg k`, with
`hlevi z hz w := by rw [leviForm_self_eq_sum ((hU.contDiffOn.contDiffAt (hU.isOpen.mem_nhds hz)).of_le (by simp))]; exact hU.le_levi z hz w` (as in `exists_three_weight`).
`φ₁ = χ - ψ + log(τ+A)`, continuous on `U` (`ContinuousOn.log`, `add_pos`). `C = √((2/c)V₀)`, `C² = (2/c)V₀` (`Real.sq_sqrt`; `V₀ ≥ 0` by `setIntegral_nonneg`). `exists_hasWeakDelBarFormOn_of_norm_le hU.isOpen hW.contDiffOn hφ₁ hvw (Real.sqrt_nonneg _) (norm_pairing_data_le …)`. On `{Ψ ≤ k}`, `h0` gives `φ₁ = log(τ+A)`.

### 4.3 Translation
**`normSum_degPart`** (8). `normSum x = ∑_J ‖x J‖²`; `degPart p v J = if #J = p then v J else 0`. `Finset.sum_subset_zero_on_sdiff (subset_univ _)`, `Finset.mem_powersetCard`.

**`isWeakDbar_degPart`** (30). `obtain ⟨c', hc0, hc'⟩ := exists_piMeasure_eq_smul n`. `isWeakDbar_iff_integral.2 fun η h1 h2 h3 J ↦ _`. The last 14 lines of `exists_isWeakDbar_level` in `Hormander.lean`, with `U` for `{Ψ < k}`: for `#J = q+1` the equation of `h.2.2`, divided by `c'` (`integral_smul_nnreal_measure`, `smul_right_injective`); for the other `J` both sides are `0` by `hfq` and the degrees of `degPart q v`.

**`exists_isWeakDbar_level`** (60). Follow `exists_three_weight` and `exists_isWeakDbar_level` of `Hormander.lean`.
1. `c'`, `hc'` as above. `hmem J : MemLp (f J) 2 (μ.restrict U)`: `rw [hc', Measure.restrict_smul]; exact (hf J).smul_measure ENNReal.coe_ne_top`. `hcl : HasWeakDelBarFormOn μ U (q+1) f 0`: the five lines with `hasWeakDelBarFormOn_closed`.
2. `obtain ⟨φ₁, v, heq, hweak, hint, hsum⟩ := exists_solution_level hU hT (fun J _ ↦ hmem J) hcl k`. `u = degPart q v`.
3. `IsDegree q u`: by definition. Measurability: `(hweak.1 J hJ).aestronglyMeasurable`, from `μ` to `volume` with `Measure.absolutelyContinuous_smul` (four lines there), then `.mono_set`.
4. With `volume`: `hint'`, `hsum'` as there (`integrable_smul_measure`, `integral_smul_nnreal_measure`, `← smul_sum`, `mul_smul_comm`, `le_of_smul_le_smul_of_pos_left`): `∑_K ∫_U ‖v K‖² e^{-φ₁} ≤ (2/c) ∫_U degSq (q+1) f`, and `degSq (q+1) f z = normSum (f · z)` by `normSum_degPart` and `degPart (q+1) f = f` (`hfq`).
5. On `V = {z ∈ U | Ψ z < k}`: `normSum (u · z) e^{-log(τ+A)} = ∑_K ‖v K z‖² e^{-φ₁ z}` (`normSum_degPart`, `Finset.sum_mul`, `heq z hz.1 hz.2.le`). Integrability and bound on `V`: `mono_set`, `setIntegral_mono_set`, `integral_finsetSum`.
6. The equation: `(isWeakDbar_degPart hfq hweak).mono (fun z hz ↦ hz.1)`.
If it is over 60 lines, split off 4 (the bound with `volume`).

### 4.4 The theorems
**`exists_isWeakDbar_twisted`** (45; Theorem T). As `exists_isWeakDbar_of_levi` in `Hormander.lean`: `choose` the solutions of all levels; `V_k = {Ψ < k}` is open, increasing, with union `U` (copy `hVo`, `hVm`, `hVU`, `hfl`). `exists_isWeakDbar_of_forall_nat` with the weight `φ = log(τ+A)`, continuous on `U`, and the bound
`(2/c)∫_U |f|²`, independent of `k`. `u ∈ L²(U)`: `memLp_of_weighted_open (C := M * B) hU.isOpen`, since `log(τ+A) ≤ τ+A ≤ Mτ ≤ MB` (`Real.log_le_self`, `hT.add_le`, `hT.le`, `hT.M_nonneg`). Last, `e^{-log(τ+A)} = (τ+A)⁻¹` on `U` (`Real.exp_neg`, `Real.exp_log`; `IntegrableOn.congr_fun`, `setIntegral_congr_fun`).

**`exists_isWeakDbar_shell`** (50; E(q)).
1. `T' = max T 0` **before** `e` and `M` are defined (G3; for `U = ∅`, `T` may be negative). `hT := isTwist_shell hU.isOpen hr hc hcr hr0 (fun z hz ↦ (hrT z hz).trans (le_max_left _ _)) (le_max_right _ _) hε`.
2. `obtain ⟨u, huq, huL, hud, hui, huB⟩ := exists_isWeakDbar_twisted hU hT hfq hf hfc`.
3. `S = {z ∈ U | -ε < r z}` is open: `hr.continuousOn.isOpen_inter_preimage hU.isOpen isOpen_Ioi`. On `S`, with `σ = τ+A`: `0 < σ ≤ 25ε` (`twTau_add_twA_le_shell hε`), so `normSum u = σ·(normSum u·σ⁻¹) ≤ 25ε(normSum u·σ⁻¹)`.
4. `∫_S normSum u ≤ 25ε ∫_S normSum u·σ⁻¹ ≤ 25ε ∫_U normSum u·σ⁻¹ ≤ 25ε(2/c)∫_U normSum f`: `integral_mono_of_nonneg` (`ae_restrict_mem`), `(hui.mono_set _).const_mul _`, `setIntegral_mono_set hui` (`normSum u·σ⁻¹ ≥ 0` is known only on `U`: `ae_restrict_iff'`).
5. `25ε·(2/c) = (50/c)ε`.
The special cases (`U = ∅`, `n = 0`, `q + 1 > n`) need no separate argument.
