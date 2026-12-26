# M14. Theorem 2.2: the ∂̄-equation in L²_α

Paper: Theorem 2.2 (p. 250), with the estimate (2.3), `‖u‖²_α ≤ C‖f‖²_{α+1}`. The paper quotes it ("readily proved by integral formulas") and
says that it does not follow at once from the standard L² technique, but needs an extra argument due to Donnelly and Fefferman. This module
proves it by that second way, for every defining function `ρ`, all `α > 0` and all degrees `q + 1 ≥ 1`, and for `f` with `‖f‖_{α+1} < ∞` (see §5). It replaces the hypothesis
`Solvable ρ α` of the earlier version; `Solvable` is now a definition, and the theorem `solvable` proves it.

## 0. Overview

Notation: `t = -ρ > 0` on `D`; `θ = ∂̄ρ`, `θ_j = ∂ρ/∂z̄_j`; `|·|` is the Euclidean norm of the coefficients (`normSum v = |v|²`); `θ*⌟v` is
`contract (star θ) v`; `v_K` is the vector `slice v K`. For a real `C²` function `φ`,
`levi φ z v = Re ∑_K ∑_{jk} φ_{jk̄} v_{jK} conj(v_{kK})`, over all `K`.

Three choices are different from what one tries first.

* **The metric is the Euclidean one**, not `Ω`. `Ω` is not complete (the distance to `∂D` is `∫ dt/√t < ∞`) and not Kähler. The metric of
  the spaces `L²_α` appears by itself, because it is the curvature of the weight: `levi(-a log t) = a(levi ρ/t + |θ*⌟v|²/t²)`.
* **No boundary terms**: all is done on `D_s = {ρ < -s}`, where `log t` is bounded, with a smooth exhaustion of `D_s`; then `s → 0`.
* **The constant in Hörmander's theorem must be (almost) 1.** With `φ = -α log t`, `ψ = -log t` the argument of part 3 needs `C/(1+α) < 1`,
  where `C` is that constant. With `ψ = -b log t` the condition is `Cb² - 2b + 1 < α`; the best `b` is `1/C`, and it gives `α > 1 - 1/C`: only `α > 1/2` for
  `C = 2`, as in PaperLib. All `α > 0` needs `C → 1`.

The bound of `u` that comes out is `∫ t^{α-1}|u|² ≤ C ∫ t^{α-1}(t|θ∧f|² + t²|f|²)`. The right side is comparable to `‖f‖²_{α+1}`, and the left side
is larger than a multiple of `‖u‖²_α`.

| File | Contents |
|---|---|
| `PaperLib/…` | vendored (see `VENDORED.md`); in `CompoundApriori.lean` the constant 2 became a parameter `a` |
| `Solvability/Curvature.lean` | part 1: `slice`, `levi`, `logWeight` |
| `Solvability/ThreeWeight.lean` | part 2, steps 1–3: the solution for one level `k`, adapted from PaperLib |
| `Solvability/Hormander.lean` | part 2: Hörmander's theorem with the full curvature; weak limits |
| `Solvability/DonnellyFefferman.lean` | part 3 |
| `Solvability.lean` | part 4: `theorem22`, `solvable` |

Depends on M01 (Fibre) and M02 (Adjoint) only: `HilbertComplex` (M03) imports it.

## 1. Pointwise algebra (`Curvature.lean`)

**`contract_eq_sum_slice`** (`contract a v K = ∑_j a_j slice v K j`). By definition `contract a v K = ∑_{j ∈ Kᶜ} sgn j K a_j v(insert j K)`, and
`slice v K j = 0` for `j ∈ K`.

**`sum_normSq_slice`** `∑_K ∑_j |slice v K j|² = ∑_J #J |v_J|²`. The map `(K, j) ↦ insert j K`, `j ∉ K`, has over `J` the fibre `{(J \ j, j) : j ∈ J}`.
This is `sum_sum_compl_insert` of `Fibre/Algebra.lean`, applied after a cast to `ℂ` (it is for complex sums).

**`levi_logWeight`**. `omegaMatrix ρ z` is by definition `-ρ(z)·∂_j∂̄_k log(1/(-ρ))`, and `log(1/(-ρ)) = -log(-ρ)`. So near `z` (where `ρ < 0`)
`betaMatrix (logWeight ρ a) z = (a/t) • omegaMatrix ρ z`: the constant `a` passes through `∂̄` near `z` (`dzbar_const_mul`) and then through `∂` at `z`
(`dz_congr`, `dz_const_mul`); the differentiability comes from `ContDiffAt ℝ 2 ρ z` and `ρ z < 0`. By `omegaMatrix_eq`, `omegaMatrix ρ z j k = betaMatrix ρ z j k + t⁻¹ conj(θ_j) θ_k`. Hence
`∑_K ∑_{jk} t⁻¹ conj(θ_j)θ_k v_{jK} conj(v_{kK}) = t⁻¹ ∑_K |∑_j conj(θ_j) v_{jK}|² = t⁻¹ normSum(θ*⌟v)`. Total: `(a/t)(levi ρ + t⁻¹|θ*⌟v|²)`.

**`exists_le_re_betaMatrix`**, **`exists_le_levi`**. Put `Q(z,w) = Re ∑_{jk} β_{jk}(z) w_j conj(w_k)`. It is continuous (`contDiff_betaMatrix`) and
`Q(z, rw) = r² Q(z,w)` for real `r`. `closure D` is compact (`isCompact_closure_dom`), and so is the unit sphere of the sup norm of `ℂⁿ`; let `p` be a minimum
of `Q` on their product. `Q(p) > 0`, because `β` is positive definite there (`IsDefining.posDef`; note that `Q(z,w) = star x ⬝ᵥ β *ᵥ x` for `x_k = conj w_k`).
By homogeneity `Q(z,w) ≥ Q(p)‖w‖²`, and `∑|w_j|² ≤ n‖w‖²`, so `c = Q(p)/n` works. If the product is empty (`n = 0`) take `c = 1`.
For forms, sum over `K` with `w = slice v K` and use `sum_normSq_slice`. So `levi ρ ≥ 0` on `D` (`levi_nonneg`).

**`normSum_contract_logWeight_le`**. `∂̄_j(-log(-ρ)) = θ_j/t` (`dzbar_ofReal_comp`), so the left side is `t⁻²|θ*⌟v|²`. The right side is
`a⁻¹·a(levi ρ/t + t⁻²|θ*⌟v|²)` and `levi ρ ≥ 0` (`levi_nonneg`).

**`exists_sq_norm_pairing_le`**. Put `S(z) = ∑_j|θ_j|²`, `L = levi (logWeight ρ 1) z v = ℓ/t + m/t²`, `ℓ = levi ρ z v`, `m = |θ*⌟v|²`. As `f_∅ = 0`, the
number `⟨f,v⟩ = ∑_J f_J conj v_J` does not change if `v_∅` is replaced by `0`; let `v'` be the new form. `slice v K j` involves only
`v_{J}` with `J ≠ ∅`, so `ℓ` and `m` do not change, and `|v'|² ≤ ∑_J #J|v_J|² ≤ ℓ/c`.
1. *Identity*: `S⟨f,v'⟩ = ⟨θ∧f, θ∧v'⟩ + ⟨θ*⌟f, θ*⌟v'⟩`. It is `θ*⌟(θ∧f) + θ∧(θ*⌟f) = S f` (`contract_wedge`) and the adjointness of `θ∧` and `θ*⌟` for
   the Euclidean product (`formInner_wedge_left`, `formInner_wedge_right` with `G = 1`, `formInner_one`).
2. With `f = v'` in the identity: `|θ∧v'|² + |θ*⌟v'|² = S|v'|²`; the same for `f`.
3. So `S|⟨f,v'⟩| ≤ x + y`, `x = |⟨θ∧f, θ∧v'⟩|`, `y = |⟨θ*⌟f, θ*⌟v'⟩|`, with `x² ≤ |θ∧f|² S|v'|²` and `y² ≤ S|f|² m`. Put `P = |⟨f,v'⟩|`, `w = tP`;
   then `P² ≤ |f|²|v'|²`. `S + t ≥ c₀ > 0` on `closure D` (`exists_le_normSq_dbarRho`), so `c₀P ≤ x + y + w`. **This is where the critical points of
   `ρ` inside `D` are treated: there is no division by `S`.**
4. `c|v'|² ≤ tL` and `m ≤ t²L`. With `S ≤ Λ` and `t ≤ T` on `closure D` (compactness):
   `x² ≤ (Λ/c) L t|θ∧f|²`, `y² ≤ Λ L t²|f|²`, `w² ≤ (T/c) L t²|f|²`.
5. `(c₀P)² ≤ 3(x² + y² + w²)`, so `|⟨f,v⟩|² ≤ C L (t|θ∧f|² + t²|f|²)`, `C = 3c₀⁻²(Λ/c + Λ + T/c) + 1`, and `model ρ 2 z f = t(t|f|² + |θ∧f|²)`
   (`model`: exponent `α - 1 = 1`, `Real.rpow_one` after `2 - 1 = 1`).

## 2. Hörmander's theorem (`Hormander.lean`, `ThreeWeight.lean`)

`U` is open and `Ψ` is a smooth exhaustion of `U` with `i∂∂̄Ψ ≥ i∂∂̄|z|²` (`IsPshExhaustion`). The data are: a `C²` weight `φ` with `|φ| ≤ B` and
`levi φ ≥ 0` on `U`; a form `f ∈ L²(U)` of degree `q + 1`, closed; and `H ≥ 0`, integrable, with `|⟨f,v⟩|² ≤ H levi φ v` at every point.

**`exists_isWeakDbar_of_levi`**. For every `δ > 0` there is `u ∈ L²(U)` of degree `q` with `∂̄u = f` and `∫_U |u|² e^{-φ} ≤ (1+δ) ∫_U H e^{-φ}`.
The proof follows the theorems `exists_weak_dbar_three_weight_two_region` and `exists_weak_dbar_l2_of_two_region_weight` of PaperLib
(`DbarNeumannCompactness/WeightedDbarSolvability.lean`, commit da9b15a). `ThreeWeight.lean` is adapted from that file and names it. The weight used there is
`W = φ + B ≥ 0` (`levi W = levi φ`; both sides of the estimate are multiplied by `e^{-B}`).

**`exists_isWeakDbar_of_forall_nat`** (weak limits; used here and in part 4). Let `V_k` be open, increasing, with union `U`, `φ` continuous on `U`, `f`
locally integrable on `U`, and `u_k` of degree `q` with `∂̄u_k = f` on `V_k` and `∫_{V_k}|u_k|² e^{-φ} ≤ B`. Then there is `w` of degree `q` with `∂̄w = f`
on `U` and `∫_U |w|² e^{-φ} ≤ B`. *Proof.* Take a compact exhaustion `K_m` of `U` (`exists_compact_exhaustion_open`); `K_m ⊂ V_k` for `k ≥ N_m` by
compactness. On `K_m`, `φ ≤ C_m`, so `∫_{K_m}|u_{k,J}|² ≤ e^{C_m}B` (`B ≥ 0`, as the integrals are `≥ 0`). `exists_weak_l2_loc_subseq` with the index set
`{J // #J = q}` gives a subsequence and `w`; put `w_J = 0` for `#J ≠ q`. The equation: `hasWeakDelBarFormOn_of_weak_tendsto` for `#J = q + 1`; for the other
`J` both sides are `0` (take `k` with `supp η ⊂ V_k`). The bound: `sum_integral_norm_sq_exp_neg_le_of_weak_tendsto_weight` on each `K_m`, then
`integrableOn_and_integral_sum_norm_sq_exp_neg_le_of_compact_exhaustion`.

*Dictionary with PaperLib.* `slice` is `signedFormSlice`; `betaMatrix φ z j k = leviForm φ z (e_k) (e_j)`, that is
`leviForm φ z w w = ∑_{jk} φ_{jk̄} w_j conj w_k` (`TauCeti.leviForm` is conjugate linear in the first variable;
`wirtingerDeriv_conjWirtingerDeriv_eq_leviForm`); `dzbar j` is `conjWirtingerDeriv · · (Pi.single j 1)`. `IsWeakDbar U u f` is the equation of
`HasWeakDelBarFormOn` for the `J` with `#J = q + 1`; for the other `J` both sides of `IsWeakDbar` are `0` when `u` and `f` are of pure degree. The measure
`piMeasure n` is a Haar measure, so it is `c • volume` with `0 < c < ∞` (`Measure.isAddLeftInvariant_eq_smul`,
`Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`); all statements are homogeneous in the measure. In PaperLib the sum in the curvature term `Q` is over
`K` with `#K = q`, and `levi` is the sum over all `K`. For a form `g`, apply the pairing bound with `v = g(z)` put equal to `0` in the degrees other than
`q + 1` (`truncation`): then `levi φ z v = Q(z)`, and the pairing with `f` does not change.

*The solution for a level `k`* (`ThreeWeight.exists_weak_dbar_three_weight`). Weights `φ₁ = W + r∘Ψ - γ∘Ψ`, `φ₂ = W + r∘Ψ`, `φ₃ = W + r∘Ψ + γ∘Ψ`, with
convex ramps `0 ≤ γ ≤ r`, `r` vanishing for `Ψ ≤ k` and `γ` for `Ψ ≤ k + 1`; so `φ₁ ≥ W ≥ 0`, `φ₁ = W` on `{Ψ ≤ k}` and `φ₁ + φ₃ = 2φ₂`.
1. `compound_three_weight_curvature_est_of_nonneg` with `a = 1 + δ`, `b = 1 + δ⁻¹`: `|x+y|² ≤ a|x|² + b|y|²`. It needs `2b|∂(γ∘Ψ)|² ≤ r'(Ψ)`, and
   `r` is chosen to satisfy this (`exists_ramps`). It gives `∫_U Q e^{-φ₃} ≤ (1+δ) ∑_K ∫_U |e^{-γ∘Ψ} ϑ_{φ₂}ψ|² e^{-φ₁}` for the projection `g` of a test
   form `ψ` on the closed forms of `L²(e^{-φ₂})`. `Q ≥ 0` is `levi φ ≥ 0`.
2. Pointwise, `|⟨f,g⟩| e^{-φ₂} ≤ √(H e^{-φ₁}) √(Q e^{-φ₃})`, by the pairing bound and `2φ₂ = φ₁ + φ₃`; and `H e^{-φ₁} ≤ H e^{-W}`, integrable
   on `U`. So `|(f,ψ)_{φ₂}| ≤ √((1+δ)I₀) ‖e^{-γ∘Ψ}ϑψ‖_{φ₁}`, `I₀ = ∫_U H e^{-W}`.
3. The representation theorem of Riesz gives `u_k` with `∂̄u_k = f` and `∫_U |u_k|² e^{-φ₁} ≤ (1+δ)I₀`.

*The limit `k → ∞`* (`exists_isWeakDbar_level`, `exists_isWeakDbar_of_levi`). Put the components of `u_k` with `#J ≠ q` equal to `0`, and let
`V_k = {z ∈ U | Ψ z < k}`. There `φ₁ = W`, and for each `k` the factor `e^B` is removed first: `∫_{V_k}|u_k|² e^{-φ} ≤ (1+δ)∫_U H e^{-φ}`. So
`exists_isWeakDbar_of_forall_nat` with the weight `φ` gives `u` with `∫_U |u|² e^{-φ} ≤ (1+δ)∫_U H e^{-φ}`, and `u ∈ L²(U)` since `φ ≤ B`. The exhaustion
is a hypothesis (`IsPshExhaustion`), so no exhaustion of a pseudoconvex domain is constructed. `U` may be empty.

## 3. The argument of Donnelly and Fefferman (`DonnellyFefferman.lean`)

**`IsWeakDbar.contDiffOn_mul`** (in `Adjoint/Compare.lean`). If `∂̄u = v` weakly on `D` and `ζ` is smooth on `D`, then `∂̄(ζu) = ζv + ∂̄ζ∧u` weakly on `D`.
Test with `ζφ`: `ζ` is only used on `D`, where the integrals are.

**`exists_minimal_isWeakDbar`**. Let `φ` be bounded and continuous on `U`, and `u ∈ L²(U)` of degree `q` with `∂̄u = f`. Then there is such a `w` that is
orthogonal in `L²(e^{-φ})` to all closed forms of degree `q` in `L²(U)`. *Proof.* Hilbert space `E = PiLp 2 (fun _ : Finset (Fin n) ↦ Lp ℂ 2 (volume.restrict U))`.
`N ⊂ E`: the `h` of degree `q` with `∂̄(e^{φ/2}h) = 0` weakly on `U`; it is closed, because `h ↦ ∑_j ± ∫_U h_{J\j} e^{φ/2} ∂̄_jη` is continuous for each
test function `η`. Let `w = u - e^{φ/2}P_N(e^{-φ/2}u)`. Then `∂̄w = f`, and `w ⊥` closed forms in `L²(e^{-φ})`: if `g` is closed, `e^{-φ/2}g ∈ N`, and
`e^{-φ/2}w = e^{-φ/2}u - P_N(e^{-φ/2}u)` is orthogonal to `N`.

**`exists_isWeakDbar_of_levi_add`** (the estimate). `φ` is `C²`, `ψ` is smooth, `φ`, `ψ` and `∂̄ψ` are bounded on `U`, `0 < κ < 1`,
`|(∂̄ψ)*⌟v|² ≤ κ levi(φ+ψ)v`, and `|⟨f,v⟩|² ≤ H levi(φ+ψ)v`. Then there is `u` of degree `q` with `∂̄u = f` and
`∫_U |u|² e^{ψ-φ} ≤ (1-√κ)⁻² ∫_U H e^{ψ-φ}`.
1. `0 ≤ levi(φ+ψ)v` follows from the bound with `κ` and `κ > 0`. `φ + ψ` is bounded and `C²`. `exists_isWeakDbar_of_levi` for the weight `φ + ψ`, the data
   `f`, `H`, and `δ = 1` gives one solution in `L²(U)`. Let `u` be the minimal one for the weight `φ` (`exists_minimal_isWeakDbar`).
2. Put `ζ = e^ψ`, `v = ζu`, `F = ζ(f + ∂̄ψ∧u)`. By `contDiffOn_mul`, `∂̄v = F` weakly, so `F` is closed (`IsWeakDbar.isWeakDbar_zero`), of degree `q + 1`,
   and in `L²(U)`.
3. *Curvature bound of `F`.* `⟨∂̄ψ∧u, v'⟩ = ⟨u, (∂̄ψ)*⌟v'⟩`, so `|⟨∂̄ψ∧u, v'⟩| ≤ |u| √κ √(levi(φ+ψ)v')`, and `|⟨f,v'⟩| ≤ √H √(levi(φ+ψ)v')`. As
   `(a+b)² ≤ a²/(1-√κ) + b²/√κ`, we get `|⟨F,v'⟩|² ≤ H_F levi(φ+ψ)v'` with `H_F = e^{2ψ}(H/(1-√κ) + √κ|u|²)`. `H_F` is integrable on `U`.
4. For each `δ > 0`, `exists_isWeakDbar_of_levi` gives `v_δ` of degree `q`, `∂̄v_δ = F`, `∫|v_δ|²e^{-φ-ψ} ≤ (1+δ)∫H_F e^{-φ-ψ}`.
5. *`v` is minimal for the weight `φ + ψ`.* `g = v_δ - v` is in `L²(U)`, of degree `q`, closed, and `∫⟨v,g⟩e^{-φ-ψ} = ∫⟨u,g⟩e^{-φ} = 0`. So
   `∫|v_δ|²e^{-φ-ψ} = ∫|v|²e^{-φ-ψ} + ∫|g|²e^{-φ-ψ} ≥ ∫|v|²e^{-φ-ψ} = ∫|u|²e^{ψ-φ} =: X²`.
6. `∫H_F e^{-φ-ψ} = Y²/(1-√κ) + √κX²`, `Y² = ∫H e^{ψ-φ}`. Hence `X² ≤ (1+δ)(Y²/(1-√κ) + √κX²)` for all `δ > 0`, and `(1-√κ)²X² ≤ Y²`, since
   `X < ∞` (`ψ - φ` is bounded on `U` and `u ∈ L²(U)`).

## 4. The theorem (`Solvability.lean`)

**`exists_isPshExhaustion_sublevel`**. `ρ_s = ρ + s`, `U = {ρ < -s} = {ρ_s < 0}`. `Ψ = -A log(-ρ_s)` is smooth on the open set `U`. `betaMatrix ρ_s = betaMatrix ρ`,
`dbarRho ρ_s = dbarRho ρ`. By `levi_logWeight`, applied to forms of degree 1 (`v_{{j}} = w_j`, all other components `0`; then the slices with `K ≠ ∅` are `0`), the
Levi form of `Ψ` at `w` is `≥ (A/(-ρ_s)) c|w|² ≥ (Ac/T)|w|²`, with `c` of `exists_le_re_betaMatrix` and `T ≥ -ρ` on `D`. Take `A = T/c`. `{z ∈ U | Ψ ≤ r} = {ρ_s ≤ -e^{-r/A}}` is closed and
contained in the bounded set `D`.

**`exists_isWeakDbar_sublevel`**. On `U = {ρ < -s}`: `s < t ≤ T`. Apply part 3 with `φ = logWeight ρ α`, `ψ = logWeight ρ 1`, `φ + ψ = logWeight ρ (α+1)`, `κ = 1/(1+α)`:
`hκ` is `normSum_contract_logWeight_le` with `a = α + 1`; `H = C₀ model ρ 2 z (f z)`, with `C₀` of `exists_sq_norm_pairing_le`, since `levi(logWeight ρ 1) ≤ levi(logWeight ρ (α+1))`: by `levi_logWeight` they
are `1` and `α + 1` times the same number, which is `≥ 0` (`normSum_contract_logWeight_le` with `a = 1`).
The functions `log t` and `∂̄_jψ = θ_j/t` are bounded on `U`. `f ∈ L²(U)` and `H` integrable on `U`: on `U`, `t^α ≥ min(s^α, T^α) > 0` and `f ∈ L²_{α+1}`
(`memLp_sublevel`, `integrableOn_model_two`); `f_∅ = 0` as `f` is of degree `q + 1`; `f` is closed on `U` (`IsWeakDbar.mono`). `e^{ψ-φ} = t^{α-1}`, and
`t^{α-1} model ρ 2 = model ρ (α+1)`. `C = C₀((1-√κ)²)⁻¹` does not depend on `s`, `f`, `q`.

**`theorem22`**. `s_k = 1/(k+1)`, `V_k = {ρ < -s_k}` increases to `D`. `exists_isWeakDbar_of_forall_nat` with `φ = -(α-1) log t`, so `e^{-φ} = t^{α-1}`, gives `u` on `D` with
`∫_D t^{α-1}|u|² ≤ C∫_D model ρ (α+1) z f`. By `exists_density_bounds`, `|density_α(u,u)| ≤ K t^{α-1}(t|u|² + |θ∧u|²) ≤ K' t^{α-1}|u|²` (`normSum_wedge_le`, `θ` and `t`
bounded), and `c·model ρ (α+1) z f ≤ |density_{α+1}(f,f)|`. The densities `density(f,f)` are real and `≥ 0`, so `(ip ρ α u u).re = c_α∫|density|`, where
`c_α = Γ(n+α)/(2ⁿπⁿΓ(α)) > 0`.

**`solvable`**. `L²_α ⊂ L²_{α+1}`: `density_{α+1} = t·density_α` and `t ≤ T`.

## 5. Differences from the paper
The paper says "`f` in `L²_loc`"; here `‖f‖_{α+1} < ∞`. For `‖f‖_{α+1} = ∞` the estimate says nothing, and only the existence of a local solution is left, which is not used; see `theorem22_loc`, M16.

## 6. Lean statements
They are in the five files of §0; the names here are those of Lean.
