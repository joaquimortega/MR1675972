# M06. Theorem 5.2: regularity up to the boundary in the ball

Paper: §5, Theorem 5.2 (p. 260).

## Contents

0. The result and the structure of the proof
1. Notation
2. Calculus: words, rotation fields, commutation (`Regularity/Calculus.lean`)
3. Two weighted identities and Hardy's inequality (`Regularity/Hardy.lean`)
4. Null families (`Regularity/Words.lean`)
5. The a priori estimate for `N_α` (`Regularity/Estimate.lean`)
6. Limits of smooth functions (`Regularity/Transfer.lean`)
7. Approximation by polynomial forms (`Regularity/Approx.lean`)
8. The decomposition and Theorem 5.2 (`Regularity.lean`)
10. NOTEBOOK candidates

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`.

| File | Contents |
|---|---|
| `Regularity/Calculus.lean` | `wd`, `rot`, `lieRot`; commutation of `∂_j` and `L_j` with `∂̄`, `∂̄*_α`, `□_α` |
| `Regularity/Hardy.lean` | the weight, `E2`, two integration-by-parts identities, Hardy's inequality |
| `Regularity/Words.lean` | `IsNullClass`, `UnifNull`, `L2Null`, `AllNull` |
| `Regularity/Estimate.lean` | polynomial functions; `null_polyN` |
| `Regularity/Transfer.lean` | `exists_limit` |
| `Regularity/Approx.lean` | `exists_poly_approx_smooth` |
| `Regularity.lean` | `exists_smooth_decomp` and the four forms of Theorem 5.2 |

## Dependencies

Imports, from the source files:

| File | Imports from the project | Imports from Tau Ceti |
|---|---|---|
| `Regularity/Calculus.lean` | `Fibre/Wirtinger.lean` (M01), `HilbertComplex.lean` (M03, and through it M02), `PolyForms.lean` (M04) | |
| `Regularity/Hardy.lean` | `Regularity/Calculus.lean` | `TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts` |
| `Regularity/Words.lean` | `Regularity/Hardy.lean` | |
| `Regularity/Estimate.lean` | `Regularity/Words.lean` | |
| `Regularity/Transfer.lean` | `Regularity/Words.lean` | `TauCeti.Analysis.Sobolev.Wkp.Classical`, `TauCeti.Analysis.Sobolev.Wkp.SmoothClosure` |
| `Regularity/Approx.lean` | `Regularity/Estimate.lean`, `Regularity/Transfer.lean` | |
| `Regularity.lean` | `Regularity/Approx.lean` | |

M05 is not imported. What is used from other modules:

* M01: the operators `dz`, `dzbar` and their rules (sum, product, conjugation, commutation of second
  derivatives).
* M02: `ip`, `density_rhoBall`, `prop36` (a form smooth up to the boundary is in the domain of the
  adjoint of `∂̄`), `SmoothUpTo.exists_dbar`, `SmoothUpTo.exists_dbarStar`, `dbarStar_rhoBall`.
* M03: `IsWeakDbar`, `ip_add_right`, `ip_sub_left`, `ip_conj_symm`, `ip_congr_ae`.
* M04: `IsPoly`, `boxBall`, `polyN`, `polyHarm`, `polyN_comm`, `polyN_add`, `norm_polyN_le`,
  `polyHarm_apply`, `dbar_polyHarm`, `polyHarm_eq_zero`, `dbar_dbar_of_isPoly`.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `theorem52_canonical` | `Regularity.lean` | Theorem 5.2, `K_α` |
| `theorem52_proj` | `Regularity.lean` | Theorem 5.2, the projections (`P_α` in degree 0) |
| `theorem52_adjoint` | `Regularity.lean` | Theorem 5.2, `K*_α` |
| `theorem52_box` | `Regularity.lean` | Theorem 5.2, the equation `□_α v = f − P_α f` |
| `exists_smooth_decomp` | `Regularity.lean` | the statement from which the four follow |

## 0. The result and the structure of the proof

Theorem 5.2 says that in the ball `K_α`, `P_α` and `K*_α` map forms smooth up to the boundary to
forms smooth up to the boundary. The proof here uses no kernels and holds for every `α > 0`. It
shows that every `f` smooth on the closed ball can be written

    f = □_α v + h,

with `v` smooth on the closed ball and `h` a holomorphic function. The four statements follow by
algebra.

The steps are:

1. `∂_j` carries `N_α` to `N_{α+1}`, and the rotation field `L_j` commutes with `N_α` (§2, §5).
2. An integration by parts exchanges `∂̄_j` for `∂_j` and `L_j`, and Hardy's inequality removes the
   weight (§3).
3. Together: if polynomial forms `f_i` tend to 0 uniformly on the ball with all derivatives, then
   `N_α f_i` tends to 0 in `L²(dm)` with all derivatives (§5).
4. Polynomial forms approximate every smooth form in this sense (§7).
5. A Cauchy sequence in `L²(dm)` with all derivatives has a limit smooth on the closed ball (§6).
6. So `N_α p_k` converges to a smooth `v` when `p_k → f` (§8).

## 1. Notation

`B` is the unit ball of `ℂ^n`, `ρ = |z|² − 1`, `dm` is Lebesgue measure. In Lean, `B` is
`dom (rhoBall n)`. A form `f` is a family of functions `f J`, `J ⊆ {1,…,n}`. `SmoothUpTo` means that
every `f J` is smooth on the closed ball. `∂_j`, `∂̄_j` are `dz j`, `dzbar j`. `N_α` is `polyN α`,
defined on polynomial forms (M04).

The weight is `r = max(1 − |z|², 0)` and `E_s(g) = ∫_B r^s |g|² dm`.

```lean
def rp (z : Fin n → ℂ) : ℝ := max (-rhoBall n z) 0
```

```lean
def E2 (s : ℝ) (g : (Fin n → ℂ) → ℂ) : ℝ := ∫ z in dom (rhoBall n), rp z ^ s * ‖g z‖ ^ 2
```

## 2. Calculus (`Regularity/Calculus.lean`)

### 2.1 Words in the derivatives: `wd`

A word is a list of letters `inl j` (meaning `∂_j`) and `inr j` (meaning `∂̄_j`). The first letter
is applied last.

```lean
def wd : List (Fin n ⊕ Fin n) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | [], g => g
  | .inl j :: D, g => dz j (wd D g)
  | .inr j :: D, g => dzbar j (wd D g)
```

*Basic rules.* All are proved by induction on the word, using the rules for one derivative on an
open set.

| Lean | Content |
|---|---|
| `ContDiffOn.wd`, `contDiff_wd` | derivatives of smooth functions are smooth |
| `wd_append` | `wd (D ++ D') g = wd D (wd D' g)` |
| `wd_congr` | functions equal on an open set have equal derivatives there |
| `wd_add`, `wd_sub`, `wd_const_mul` | linearity |
| `wd_dz_comm` | `∂_j` commutes with every word (for `g` smooth on `ℂ^n`), by the symmetry of second derivatives |

### 2.2 The rotation field: `rot`, `lieRot`

`rot j g = z_j ∂_j g − z̄_j ∂̄_j g`. On forms, `dz̄_j` has weight `−1`:
`(L_j f)_J = rot j (f_J) − [j∈J] f_J`.

```lean
def rot (j : Fin n) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  z j * dz j g z - conj (z j) * dzbar j g z
```

```lean
def lieRot (j : Fin n) (f : Form n) : Form n := fun J z ↦
  rot j (f J) z - (if j ∈ J then 1 else 0) * f J z
```

*Commutation of `rot` with the derivatives.* Differentiate the definition of `rot j g` with the
product rule, then use the symmetry of the second derivatives:

    L_j ∂_k g = ∂_k L_j g − [j=k] ∂_k g,    L_j ∂̄_k g = ∂̄_k L_j g + [j=k] ∂̄_k g.

```lean
theorem rot_dz (hg : ContDiff ℝ ∞ g) (j k : Fin n) (z : Fin n → ℂ) :
    rot j (dz k g) z = dz k (rot j g) z - if j = k then dz k g z else 0
```

```lean
theorem rot_dzbar (hg : ContDiff ℝ ∞ g) (j k : Fin n) (z : Fin n → ℂ) :
    rot j (dzbar k g) z = dzbar k (rot j g) z + if j = k then dzbar k g z else 0
```

For a word `D`, let `c_j(D)` be the number of letters `∂̄_j` minus the number of letters `∂_j`.
Induction on `D` with the two rules gives `L_j D g = D L_j g + c_j(D) D g`.

```lean
def wdChar (j : Fin n) : List (Fin n ⊕ Fin n) → ℂ
  | [] => 0
  | .inl k :: D => wdChar j D - if j = k then 1 else 0
  | .inr k :: D => wdChar j D + if j = k then 1 else 0
```

```lean
theorem rot_wd (hg : ContDiff ℝ ∞ g) (j : Fin n) (D : List (Fin n ⊕ Fin n)) :
    rot j (wd D g) = fun z ↦ wd D (rot j g) z + wdChar j D * wd D g z
```

`rot` is also additive and satisfies the Leibniz rule (`rot_add`, `rot_mul`, `rot_const_mul`,
`rot_neg`, `rot_sum`), and `rot_coord`, `rot_conj_coord` give `L_j z_k = [j=k] z_k`,
`L_j z̄_k = −[j=k] z̄_k`.

### 2.3 One term of `∂̄*_α`

With `E g = Σ_k z_k ∂_k g` (`eulerFn`), one summand of `∂̄*_α` is

```lean
def starTerm (l : Fin n) (c : ℂ) (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  -dz l g z + conj (z l) * (eulerFn g z + c * g z)
```

and `dbarStarBall_eq` writes `(∂̄*_α f)_J` as the signed sum over `l ∉ J` of `starTerm` with
constant `α + n − |J| − 1`.

```lean
theorem dz_starTerm (hg : ContDiff ℝ ∞ g) (j l : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    dz j (starTerm l c g) z = starTerm l (c + 1) (dz j g) z
```

*Proof.* `∂_j (E g) = ∂_j g + E(∂_j g)`, because `∂_j z_k = [j=k]` and second derivatives commute.
Since `∂_j z̄_l = 0`,
`∂_j[−∂_l g + z̄_l(E g + c g)] = −∂_l(∂_j g) + z̄_l(E(∂_j g) + (c+1) ∂_j g)`. □

```lean
theorem rot_starTerm (hg : ContDiff ℝ ∞ g) (j l : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    rot j (starTerm l c g) z =
      starTerm l c (rot j g) z - (if j = l then 1 else 0) * starTerm l c g z
```

*Proof.* `rot j (E g) = E (rot j g)`: apply the Leibniz rule to each `z_k ∂_k g`; the term
`z_j ∂_j g` from `L_j z_k` cancels the commutator from `rot_dz`. Then apply `L_j` to the two parts
of `starTerm`: the factor `∂_l` and the factor `z̄_l` each give `−[j=l]` times the same part. □

`starTerm_sub_mul` is linearity of `starTerm` in `g`.

### 2.4 Commutation of `∂_j` and `L_j` with `∂̄`, `∂̄*_α`, `□_α`

All statements are for forms smooth on all of `ℂ^n` (`Smooth`).

```lean
theorem lieDz_dbar_of_smooth (hf : Smooth f) (j : Fin n) : lieDz j (dbar f) = dbar (lieDz j f)
```

*Proof.* `∂_j` passes through the sum and commutes with each `∂̄_l`. □

```lean
theorem lieDz_dbarStarBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieDz j (dbarStarBall α f) = dbarStarBall (α + 1) (lieDz j f)
```

*Proof.* Term by term, by `dz_starTerm`. The constant `α + n − |J| − 1` increases by 1, which is the
change `α → α+1`. This is Proposition 3.2 of the paper on smooth forms. □

```lean
theorem lieRot_dbar_of_smooth (hf : Smooth f) (j : Fin n) :
    lieRot j (dbar f) = dbar (lieRot j f)
```

*Proof.* Compare the summands over `l ∈ J`. Use `rot_dzbar`. If `j = l`, the extra term `∂̄_l f`
from the commutator equals the difference of the weights of `J` and `J∖{l}`. If `j ≠ l`, both
weights agree. □

```lean
theorem lieRot_dbarStarBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieRot j (dbarStarBall α f) = dbarStarBall α (lieRot j f)
```

*Proof.* The same comparison for `l ∉ J`, with `rot_starTerm` and `starTerm_sub_mul`. □

```lean
theorem lieDz_boxBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieDz j (boxBall α f) = boxBall (α + 1) (lieDz j f)
```

```lean
theorem lieRot_boxBall_of_smooth (hf : Smooth f) (j : Fin n) (α : ℝ) :
    lieRot j (boxBall α f) = boxBall α (lieRot j f)
```

*Proof.* `□_α = ∂̄∂̄*_α + ∂̄*_α∂̄`. Apply the four statements above to each composition, and use
additivity of `∂_j` and `L_j`. □

## 3. Weighted identities and Hardy (`Regularity/Hardy.lean`)

### 3.1 The weight and `E2`

| Lean | Content |
|---|---|
| `rp_of_mem`, `rp_of_notMem`, `rp_pos`, `rp_le_one` | `r = −ρ` in `B`, `r = 0` outside, `0 < r ≤ 1` in `B` |
| `isOpen_domBall`, `isCompact_cball`, `volume_ball_lt_top` | the ball is open, bounded, of finite measure |
| `integrableOn_rp_mul`, `integrableOn_E2` | for `s ≥ 0` and continuous `g` the integrals converge |
| `E2_nonneg`, `E2_mono` | `E_s ≥ 0`, and `E_t ≤ E_s` for `0 ≤ s ≤ t` |
| `E2_add_le` | `E_s(g+h) ≤ 2E_s(g) + 2E_s(h)` |
| `E2_const_mul`, `E2_mul_le` | `E_s(cg) = \|c\|²E_s(g)`; `E_s(ag) ≤ E_s(g)` if `\|a\| ≤ 1` on `B` |
| `hasDerivAt_max_rpow`, `hasFDerivAt_rp_rpow`, `contDiff_rp_rpow` | `r^s` is `C¹` on `ℂ^n` for `s > 1` |

### 3.2 Integration by parts

```lean
theorem integral_fderiv_rp_mul (hs : 1 < s) (hh : ContDiff ℝ 1 h) (w : Fin n → ℂ) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * fderiv ℝ h z w =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) *
        (fderiv ℝ (rhoBall n) z w * h z)
```

*Proof.* `r^s h` is `C¹` with compact support. So the integral of its derivative along `w` over
`ℂ^n` is zero (Tau Ceti, `integral_fderiv_apply_eq_zero_of_hasCompactSupport`). The integrand
vanishes outside `B`, and `∂_w(r^s h) = r^s ∂_w h − s r^{s−1} (∂_wρ) h`. □

```lean
theorem integral_rp_dz (hs : 1 < s) (hh : ContDiff ℝ 1 h) (j : Fin n) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * dz j h z =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (conj (z j) * h z)
```

```lean
theorem integral_rp_dzbar (hs : 1 < s) (hh : ContDiff ℝ 1 h) (j : Fin n) :
    ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * dzbar j h z =
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (z j * h z)
```

*Proof.* For the first, combine the previous identity in the two real directions of the `j`-th
coordinate; there `∂ρ` equals `2 Re z_j` and `2 Im z_j`. The second follows from the first applied
to `h̄`, by conjugation. □

```lean
theorem integral_radial (hs : 1 < s) (hh : ContDiff ℝ ∞ h) :
    2 * s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * ((∑ j, ‖z j‖ ^ 2 : ℝ) * h z) =
      ∫ z in dom (rhoBall n), ((rp z ^ s : ℝ) : ℂ) * (2 * n * h z + radial h z)
```

Here `radial v = Σ_j (z_j ∂_j v + z̄_j ∂̄_j v)`:

```lean
def radial (v : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  ∑ j, (z j * dz j v z + conj (z j) * dzbar j v z)
```

*Proof.* Apply `integral_rp_dz` to `z_j h` and `integral_rp_dzbar` to `z̄_j h`, and add over `j`.
The left side of the sum is `∫ r^s (2n h + radial h)` and the right side is
`2s ∫ r^{s−1} |z|² h`. □

### 3.3 Exchange of `∂̄_j` for `∂_j`

```lean
theorem integral_dzbar_sq (hs : 1 < s) (hv : ContDiff ℝ ∞ v) (j : Fin n) :
    ((E2 s (dzbar j v) : ℝ) : ℂ) = (E2 s (dz j v) : ℝ) -
      s * ∫ z in dom (rhoBall n), ((rp z ^ (s - 1) : ℝ) : ℂ) * (rot j v z * conj (v z))
```

*Proof.* Apply `integral_rp_dz` to `(∂̄_j v) v̄` and `integral_rp_dzbar` to `(∂_j v) v̄`:

    ∫ r^s (∂_j∂̄_j v · v̄ + |∂̄_j v|²) = s ∫ r^{s−1} z̄_j (∂̄_j v) v̄,
    ∫ r^s (∂_j∂̄_j v · v̄ + |∂_j v|²) = s ∫ r^{s−1} z_j (∂_j v) v̄.

Subtract. The second derivatives cancel. □

```lean
theorem E2_dzbar_le (hs : 1 < s) (hv : ContDiff ℝ ∞ v) (j : Fin n) :
    E2 s (dzbar j v) ≤ E2 s (dz j v) + s / 2 * (E2 (s - 1) (rot j v) + E2 (s - 1) v)
```

*Proof.* In the identity, `|(L_j v) v̄| ≤ (|L_j v|² + |v|²)/2`. □

### 3.4 Hardy's inequality

```lean
theorem hardy_identity {t : ℝ} (ht : 1 < t) (hv : ContDiff ℝ ∞ v) :
    t * E2 (t - 1) v = (n + t) * E2 t v +
      ∫ z in dom (rhoBall n), rp z ^ t * (radial v z * conj (v z)).re
```

*Proof.* Apply `integral_radial` with `s = t` and `h = |v|²`. In `B`, `|z|² = 1 − r`, so the left
side is `2t(E_{t−1}(v) − E_t(v))`. By `radial_normSq`, `radial |v|² = 2 Re((radial v) v̄)`, so the
right side is `2n E_t(v) + 2∫ r^t Re((radial v) v̄)`. □

```lean
theorem hardy_aux (hs : 2 < s) (hv : ContDiff ℝ ∞ v) :
    E2 (s - 2) v ≤ 2 * (n + 1) ^ 2 * E2 s v + 2 * E2 s (radial v)
```

*Proof.* Put `t = s − 1` and write `R v` for `radial v`. The identity reads

    (s−1) E_{s−2}(v) = (n+s−1) E_{s−1}(v) + ∫ r^{s−1} Re((Rv) v̄).

Multiply by `s−1`. Pointwise, with `V = |v|`, `R = |Rv|`,

    (s−1) r^{s−1} ((n+s−1)V² + Re((Rv)v̄)) ≤ (s−1)²/2 · r^{s−2}V² + (n+s−1)² r^s V² + r^s R².

This follows from the squares `r^{s−2}((s−1)V/2 − (n+s−1)rV)² ≥ 0` and
`r^{s−2}((s−1)V/2 − rR)² ≥ 0`. After integration,
`(s−1)²/2 · E_{s−2}(v) ≤ (n+s−1)² E_s(v) + E_s(Rv)`. Since `s−1 > 1`, one has
`n+s−1 ≤ (s−1)(n+1)` and `E_s(Rv) ≤ (s−1)² E_s(Rv)`. Divide by `(s−1)²`. □

```lean
theorem hardy (hs : 2 ≤ s) (hv : ContDiff ℝ ∞ v) :
    E2 (s - 2) v ≤ 2 * (n + 1) ^ 2 * E2 s v + 2 * E2 s (radial v)
```

*Proof.* For `s > 2` this is `hardy_aux`. For `s = 2`, apply `hardy_aux` with `s = 2 + e_k`,
`e_k = 1/(k+1)`. The right side is at most the one with `s = 2`, by `E2_mono`. The left side
`E_{e_k}(v)` tends to `E_0(v)` by dominated convergence. □

## 4. Null families (`Regularity/Words.lean`)

A *null class* is a notion of convergence to 0 on `B` that respects equality on `B`, sums, and
multiplication by continuous functions.

```lean
structure IsNullClass (Q : (ι → (Fin n → ℂ) → ℂ) → Prop) : Prop where
  congr : ∀ {a b : ι → (Fin n → ℂ) → ℂ}, (∀ i, EqOn (a i) (b i) (dom (rhoBall n))) → Q a → Q b
  add : ∀ {a b : ι → (Fin n → ℂ) → ℂ}, (∀ i, ContinuousOn (a i) (dom (rhoBall n))) →
    (∀ i, ContinuousOn (b i) (dom (rhoBall n))) → Q a → Q b → Q fun i z ↦ a i z + b i z
  mul : ∀ {a : ι → (Fin n → ℂ) → ℂ} (c : (Fin n → ℂ) → ℂ), Continuous c →
    (∀ i, ContinuousOn (a i) (dom (rhoBall n))) → Q a → Q fun i z ↦ c z * a i z
```

The two examples are uniform convergence and convergence in `L²(dm)`:

```lean
def UnifNull (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ dom (rhoBall n), ‖a i z‖ ≤ ε
```

```lean
def L2Null (l : Filter ι) (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  Tendsto (fun i ↦ eLpNorm (a i) 2 (volume.restrict (dom (rhoBall n)))) l (𝓝 0)
```

`isNullClass_unif` and `isNullClass_L2` prove the axioms: for a product one uses that a continuous
function is bounded on `B` (`exists_bound_ball`). `UnifNull.l2Null` holds because `B` has finite
measure.

A family is *null with all derivatives* if

```lean
structure AllNull (Q : (ι → (Fin n → ℂ) → ℂ) → Prop) (g : ι → (Fin n → ℂ) → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (g i) (dom (rhoBall n))
  null : ∀ D, Q fun i ↦ wd D (g i)
```

*Closure properties* (namespace `AllNull`; `Q` a null class).

| Lean | Content and proof |
|---|---|
| `congr` | equality on `B` preserves the property (`wd_congr`) |
| `dz`, `dzbar` | stable under one derivative: append a letter to the word (`wd_append`) |
| `add`, `const_mul`, `sub`, `zero`, `sum` | linearity |
| `rot`, `lieRot`, `starTerm` | composed of derivatives, sums and smooth factors |
| `dbar`, `dbarStarBall`, `boxBall` | the operators of the complex, coefficient by coefficient |
| `l2Null` | uniformly null with all derivatives implies null in `L²` with all derivatives |

The step that needs a proof is multiplication by a smooth function:

```lean
theorem mul (hQ : IsNullClass Q) {c : (Fin n → ℂ) → ℂ} (hc : ContDiff ℝ ∞ c)
    (hg : AllNull Q g) : AllNull Q fun i z ↦ c z * g i z
```

*Proof.* Induction on the word, removing its innermost letter `d`:
`D d (c g) = D ((d c) g) + D (c (d g))`. The induction hypothesis applies to both terms, for the
pairs `(d c, g)` and `(c, d g)`. The empty word is the axiom `mul` of the null class. □

## 5. The a priori estimate (`Regularity/Estimate.lean`)

### 5.1 Polynomial functions

```lean
def IsPolyFun (g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℂ,
    (fun z ↦ MvPolynomial.eval (Sum.elim z fun j ↦ conj (z j)) p) = g
```

`isPoly_iff` says that `IsPoly f` (M04) means that every coefficient is a polynomial function.
Polynomial functions contain the constants, `z_j`, `z̄_j`, are stable under sums and products, and
satisfy an induction principle (`IsPolyFun.induction`). They are smooth (`IsPolyFun.contDiff`) and
stable under `∂_j`, `∂̄_j` (`IsPolyFun.dz_dzbar`). Hence `IsPoly.smooth` and `IsPoly.lieRot`.

### 5.2 Commutation of `N_α`

```lean
theorem lieDz_polyN' (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyN α f) = polyN (α + 1) (lieDz j f)
```

```lean
theorem lieRot_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieRot j (polyN α f) = polyN α (lieRot j f)
```

*Proof.* M04 gives `polyN_comm`: an additive operator `T` on polynomial forms with
`T □_α = □_β T` satisfies `T N_α = N_β T`. Apply it to `T = ∂_j` with `β = α+1`, and to `T = L_j`
with `β = α`, using §2.4. □

```lean
theorem rot_wd_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) (D : List (Fin n ⊕ Fin n))
    (J : Finset (Fin n)) : rot j (wd D (polyN α f J)) = fun z ↦
      wd D (polyN α (lieRot j f) J) z +
        ((if j ∈ J then 1 else 0) + wdChar j D) * wd D (polyN α f J) z
```

*Proof.* `rot j (g_J) = (L_j g)_J + [j∈J] g_J`. Apply this to `g = N_α f`, commute `L_j` with the
word by `rot_wd`, and commute `L_j` with `N_α`. □

### 5.3 The norm of `L²_α`

```lean
theorem density_self (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ((2 ^ n * rp z ^ (α - 1) *
      (rp z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2) : ℝ) : ℂ)
```

*Proof.* `density_rhoBall` (M02) with `r = −ρ`. □

```lean
theorem E2_le_ip (hα : 0 < α) (hf : IsPoly f) (J : Finset (Fin n)) :
    ipConst n α * 2 ^ n * E2 α (f J) ≤ (ip (rhoBall n) α f f).re
```

*Proof.* By `ip_self_eq`, `(f,f)_α` is `c_α 2^n` times the integral of
`r^{α−1}(r Σ|f_J|² + Σ|(z∧f)_J|²)`, where `c_α` is `ipConst n α`. Drop the wedge term and all but
one `J`. □

```lean
theorem exists_ip_le (hα : 0 < α) : ∃ C, ∀ (f : Form n) (ε : ℝ),
    (∀ J, ∀ z ∈ dom (rhoBall n), ‖f J z‖ ≤ ε) → (ip (rhoBall n) α f f).re ≤ C * ε ^ 2
```

*Proof.* If `|f_J| ≤ ε`, then `Σ|(z∧f)_J|² ≤ n|z|² Σ|f_J|²` (`sum_norm_wedge_sq_le`, M04), so the
bracket is at most `(n+1) 2^n ε²`. The weight `r^{α−1}` is integrable for `α > 0`. □

### 5.4 Length zero

```lean
theorem tendsto_E2_polyN_nil (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) :
    Tendsto (fun i ↦ E2 α (polyN α (F i) J)) l (𝓝 0)
```

*Proof.* If `|F_i J| ≤ ε` on `B` for all `J`, then by `E2_le_ip`, `norm_polyN_le`
(`α²‖N_α f‖² ≤ ‖f‖²`, M04) and `exists_ip_le`,
`α² c_α 2^n E_α((N_α F_i)_J) ≤ C ε²`. □

### 5.5 All derivatives, with weight

```lean
theorem tendsto_E2_polyN (b : ℕ) : ∀ (k : ℕ) (D : List (Fin n ⊕ Fin n)), barCount D = b →
    D.length = k → ∀ {α : ℝ}, 0 < α → ∀ {F : ι → Form n}, (∀ i, IsPoly (F i)) →
    (∀ J, AllNull (UnifNull l) fun i ↦ F i J) → ∀ J,
    Tendsto (fun i ↦ E2 (α + k) (wd D (polyN α (F i) J))) l (𝓝 0)
```

The statement: a word of length `k` applied to `N_α F_i` tends to 0 in `L²(r^{α+k})`.

*Proof.* Strong induction on the number `b` of letters `∂̄` (`barCount`), and inside it induction on
the length `k`, for all `α > 0` and all families at once. Length 0 is §5.4. Let the word be `d D`
read from the outside.

*Case `d = ∂_j`.* `∂_j` commutes with `D` (`wd_dz_comm`), so `wd (∂_j D) (N_α f) = wd D (∂_j N_α f)
= wd D (N_{α+1} ∂_j f)`. The word `D` has the same number of `∂̄` and is shorter. The family `∂_jF`
is uniformly null with all derivatives. Apply the inner induction with `α+1`; the exponent is
`α+1+(k) = α+(k+1)`.

*Case `d = ∂̄_j`.* Put `v_i = wd D (N_α F_i)_J` and `s = α+k+1 > 1`. By `E2_dzbar_le`,

    E_s(∂̄_j v) ≤ E_s(∂_j v) + s/2 (E_{s−1}(L_j v) + E_{s−1}(v)).

The words `∂_j D` and `D` have `b−1` letters `∂̄`, so the outer induction gives
`E_s(∂_j v_i) → 0` and `E_{s−1}(v_i) → 0`. By `rot_wd_polyN`,
`L_j v_i = wd D (N_α L_jF_i)_J + c v_i` with a constant `c`, and `L_jF` is again uniformly null.
So `E_{s−1}(L_j v_i) → 0`. □

### 5.6 Removing the weight

```lean
theorem tendsto_E2_radial {s : ℝ} (hs : 0 ≤ s) {v : ι → (Fin n → ℂ) → ℂ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (h1 : ∀ j, Tendsto (fun i ↦ E2 s (dz j (v i))) l (𝓝 0))
    (h2 : ∀ j, Tendsto (fun i ↦ E2 s (dzbar j (v i))) l (𝓝 0)) :
    Tendsto (fun i ↦ E2 s (radial (v i))) l (𝓝 0)
```

*Proof.* `radial v = Σ_j (z_j∂_jv + z̄_j∂̄_jv)` and `|z_j| ≤ 1` in `B`. Use `E2_mul_le` and
`E2_add_le`. □

```lean
theorem tendsto_E2_polyN_sub (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) (k : ℕ) :
    ∀ D : List (Fin n ⊕ Fin n),
      Tendsto (fun i ↦ E2 (max (α + D.length - k) 0) (wd D (polyN α (F i) J))) l (𝓝 0)
```

*Proof.* Induction on `k`, for all words `D`. `k = 0` is §5.5. For `k+1`, put
`s = max(α+|D|+1−k, 2)`. Then `max(α+|D|−(k+1), 0) = s−2`. By Hardy's inequality,
`E_{s−2}(v) ≤ 2(n+1)² E_s(v) + 2E_s(radial v)`. The induction hypothesis for the words `D`,
`∂_j D`, `∂̄_j D`, with `E2_mono`, gives `E_s(v_i)`, `E_s(∂_j v_i)`, `E_s(∂̄_j v_i)` → 0. □

```lean
theorem null_polyN (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) :
    AllNull (L2Null l) fun i ↦ polyN α (F i) J
```

*Proof.* Take `k ≥ α + |D|` in the previous statement. The exponent is 0, and `E_0(g)` is the square
of the `L²(dm)` norm of `g` (`eLpNorm_eq_E2`). □

## 6. Limits of smooth functions (`Regularity/Transfer.lean`)

### 6.1 Null jets

Tau Ceti's Sobolev spaces are written with iterated Fréchet derivatives. So convergence is restated
for them:

```lean
def JetNull (l : Filter ι) (μ : Measure V) (Ω : Set V) (i : ℕ) (g : ι → V → W) : Prop :=
  Tendsto (fun a ↦ eLpNorm (iteratedFDeriv ℝ i (g a)) 2 (μ.restrict Ω)) l (𝓝 0)
```

| Lean | Content |
|---|---|
| `aestronglyMeasurable_iteratedFDeriv` | measurability of the derivatives of a smooth function |
| `JetNull.of_le` | a pointwise bound of one jet by another transfers the property |
| `JetNull.clm`, `JetNull.congr`, `JetNull.add`, `JetNull.sum` | stability |
| `JetNull.smul_measure`, `JetNull.comp` | change of the measure by a constant; change of variables by a linear isomorphism that preserves measures |

### 6.2 The limit on a Euclidean space

```lean
theorem exists_limit_euclid (hc : Convex ℝ (Ω : Set E)) (hb : IsCompact (closure (Ω : Set E)))
    {u : ℕ → E → ℝ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : ∀ i, JetNull atTop volume (Ω : Set E) i fun p : ℕ × ℕ ↦ fun x ↦ u p.1 x - u p.2 x) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (closure (Ω : Set E)) ∧
      ∀ i, JetNull atTop volume (Ω : Set E) i fun k x ↦ u k x - g x
```

*Proof.* For each `m`, the functions `u_k` have classes `w_{m,k}` in `W^{m,2}(Ω)`. The hypothesis
and the bound of the Sobolev norm by the norms of the jets show that `(w_{m,k})_k` is a Cauchy
sequence. Let `U_m` be its limit. The values of all `U_m` in `L²` are the same function `u`,
because the values of `w_{m,k}` equal `u_k` almost everywhere. So `u` belongs to every `W^{m,2}`.
By Tau Ceti's `Convex.exists_contDiffOn_closure_ae_eq_of_forall_wkp`, `u` agrees almost everywhere
with a function `g` smooth on the closure of `Ω`. The jet of order `i` of `u_k − g` is bounded by
the norm of `w_{i,k} − U_i`, which tends to 0. □

### 6.3 Words and jets

```lean
theorem fderiv_eq_sum (g : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    fderiv ℝ g z = ∑ j, (dz j g z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j +
      dzbar j g z • (Complex.conjCLE.toContinuousLinearMap ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j))
```

```lean
theorem AllNull.jetNull {g : ι → (Fin n → ℂ) → ℂ} (hg : AllNull (L2Null l) g) (i : ℕ) :
    JetNull l volume (dom (rhoBall n)) i g
```

*Proof.* Induction on the order `i`. By `fderiv_eq_sum`, the derivative of `g` is a sum of
`∂_j g` and `∂̄_j g` times constant linear forms. The induction hypothesis applies to `∂_j g` and
`∂̄_j g`. □

```lean
theorem allNull_of_jetNull {g : ι → (Fin n → ℂ) → ℂ}
    (cg : ∀ a, ContDiffOn ℝ ∞ (g a) (dom (rhoBall n)))
    (hg : ∀ i, JetNull l volume (dom (rhoBall n)) i g) : AllNull (L2Null l) g
```

*Proof.* Induction on the word. `∂_j g` and `∂̄_j g` are fixed linear functions of `fderiv g`, and
the jets of `fderiv g` of order `i` are the jets of `g` of order `i+1`. □

### 6.4 The limit on the ball

```lean
theorem exists_limit {u : ℕ → (Fin n → ℂ) → ℂ} (cu : ∀ k, ContDiff ℝ ∞ (u k))
    (hu : AllNull (L2Null atTop) fun p : ℕ × ℕ ↦ fun z ↦ u p.1 z - u p.2 z) :
    ∃ v, ContDiffOn ℝ ∞ v (closure (dom (rhoBall n))) ∧
      AllNull (L2Null atTop) fun k z ↦ u k z - v z
```

*Proof.* The ball is convex and has compact closure (`convex_domBall`,
`isCompact_closure_domBall`). Pull back to `EuclideanSpace ℂ (Fin n)`, viewed as a real inner
product space. Lebesgue measure and the pushed measure are constant multiples of each other. By
`AllNull.jetNull` the jets of the differences `u_k − u_l` tend to 0. Apply `exists_limit_euclid` to
the real and to the imaginary parts, return to `ℂ^n`, add the two limits, and use
`allNull_of_jetNull`. □

## 7. Approximation by polynomial forms (`Regularity/Approx.lean`)

Here `nsq z = |z|² = Σ|z_j|²`, so `B = {nsq < 1}` (`mem_domBall`). The norm of `ℂ^n` in Lean is the
sup norm, and `norm_sq_le_nsq` compares the two.

### 7.1 Convolution with a polynomial

```lean
def conv (h q : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] q
```

```lean
theorem isPolyFun_conv {q : (Fin n → ℂ) → ℂ} (hq : IsPolyFun q) : ∀ {h : (Fin n → ℂ) → ℂ},
    Continuous h → HasCompactSupport h → IsPolyFun (conv h q)
```

*Proof.* Induction on the polynomial `q`. The nontrivial step is a factor `z_j`:
`(z−w)_j = z_j − w_j`, so `h * (q z_j) = (h * q) z_j − (h w_j) * q`. The same for `z̄_j`. □

```lean
theorem wd_conv {h q : (Fin n → ℂ) → ℂ} (ch : ContDiff ℝ ∞ h) (hh : HasCompactSupport h)
    (cq : Continuous q) (D : List (Fin n ⊕ Fin n)) : wd D (conv h q) = conv (wd D h) q
```

*Proof.* Induction on the word: differentiate under the integral on the factor `h`
(`fderiv_conv`). The support of `wd D h` is in that of `h` (`hasCompactSupport_wd`). □

### 7.2 The Landau kernels

```lean
def landauBase (u : Fin n → ℂ) : ℝ := 1 - nsq u / 9
```

```lean
def landauMass (n k : ℕ) : ℝ := ∫ u in {u : Fin n → ℂ | nsq u ≤ 9}, landauBase u ^ k
```

```lean
def landau (k : ℕ) (u : Fin n → ℂ) : ℂ := (((landauMass n k)⁻¹ * landauBase u ^ k : ℝ) : ℂ)
```

`isPolyFun_landau`: the kernel is a polynomial in `(z, z̄)`. `landauMass_pos`: the mass is positive.

```lean
theorem tendsto_landau {m : (Fin n → ℂ) → ℝ} (hm : Continuous m) :
    Tendsto (fun k ↦ (landauMass n k)⁻¹ * ∫ u in {u : Fin n → ℂ | nsq u ≤ 9},
      landauBase u ^ k * m u) atTop (𝓝 (m 0))
```

*Proof.* `1 − |u|²/9` has its unique maximum on `{|u| ≤ 3}` at 0, with value 1. Apply Mathlib's
theorem on the concentration of the powers of a function at its maximum. □

```lean
theorem unifNull_conv_landau {G : (Fin n → ℂ) → ℂ} (cG : Continuous G) (hG : HasCompactSupport G)
    (hs : tsupport G ⊆ {z | nsq z < 4}) :
    UnifNull atTop fun k z ↦ conv G (landau k) z - G z
```

*Proof.* If `z ∈ B` and `G(z−u) ≠ 0`, then `|u| < 3` (`nsq_lt_nine`). So
`(G * k_m)(z) = ∫_{|u|≤3} G(z−u) k_m(u)`, where `k_m` is the Landau kernel, and `G(z)` is the same
integral with `G(z)` in place of `G(z−u)`. By uniform continuity and `|G| ≤ M`,
`|G(z−u) − G(z)| ≤ μ(u) = ε/2 + (2M/δ²)|u|²`. The mean of `μ` against the kernel tends to
`μ(0) = ε/2`. □

```lean
theorem allNull_conv_landau {h : (Fin n → ℂ) → ℂ} (ch : ContDiff ℝ ∞ h)
    (hh : HasCompactSupport h) (hs : tsupport h ⊆ {z | nsq z < 4}) :
    AllNull (UnifNull atTop) fun k z ↦ conv h (landau k) z - h z
```

*Proof.* `wd D (h * k_m − h) = (wd D h) * k_m − wd D h` on `B`, and the previous statement applies
to `wd D h`. □

### 7.3 Dilation and cut-off

```lean
theorem exists_wd_ext {g : (Fin n → ℂ) → ℂ} (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n))))
    (D : List (Fin n ⊕ Fin n)) : ∃ G, ContDiffOn ℝ ∞ G (closure (dom (rhoBall n))) ∧
      EqOn G (wd D g) (dom (rhoBall n))
```

*Proof.* Induction on the word, with derivatives taken within the closed ball, which is convex with
interior. □

`smul_mem_domBall` and `wd_dilate`: for `0 < t < 1`, `tz ∈ B` and
`wd D (g(t·)) = t^{|D|} (wd D g)(t·)` on `B`. The factors are `t_k = 1 − 1/(k+2)`:

```lean
def dil (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
```

```lean
theorem allNull_dilate {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) :
    AllNull (UnifNull atTop) fun k z ↦ g (dil k • z) - g z
```

*Proof.* Let `G` be the continuous extension of `wd D g` to the closed ball. On `B`,
`wd D (g(t_k·) − g) = (t_k^{|D|} − 1) G(t_k z) + (G(t_k z) − G(z))`. The first term is small
because `G` is bounded, the second by uniform continuity. □

```lean
theorem exists_test_eq {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) (k : ℕ) :
    ∃ h, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ {z | nsq z < 4} ∧
      EqOn h (fun z ↦ g (dil k • z)) (dom (rhoBall n))
```

*Proof.* Choose `b > 1` with `t_k² b < 1`; then `b < 4`. Let `χ` be smooth, `χ = 1` for
`|z|² ≤ 1`, `χ = 0` for `|z|² ≥ b` (built with `Real.smoothTransition`). Put
`h = χ · g(t_k ·)`. Where `χ ≠ 0`, the point `t_k z` is in `B`, so `h` is smooth on `ℂ^n`. □

### 7.4 The approximation theorem

```lean
theorem exists_polyFun_approx {g : (Fin n → ℂ) → ℂ}
    (hg : ContDiffOn ℝ ∞ g (closure (dom (rhoBall n)))) :
    ∃ p : ℕ → (Fin n → ℂ) → ℂ, (∀ k, IsPolyFun (p k)) ∧
      AllNull (UnifNull atTop) fun k z ↦ p k z - g z
```

*Proof.* Take `h_k` from `exists_test_eq`. There are finitely many words of length at most `k`. By
`allNull_conv_landau`, choose `m(k)` such that all of these derivatives of
`h_k * k_{m(k)} − h_k` are at most `1/(k+1)` on `B`. Put `p_k = h_k * k_{m(k)}`, a polynomial by
`isPolyFun_conv`. Then `p_k − g = (p_k − h_k) + (g(t_k·) − g)` on `B`; both families are uniformly
null with all derivatives. □

```lean
theorem exists_poly_approx_smooth {f : Form n} (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p : ℕ → Form n, (∀ k, IsPoly (p k)) ∧ (∀ J, f J = 0 → ∀ k, p k J = 0) ∧
      ∀ J, AllNull (UnifNull atTop) fun k z ↦ p k J z - f J z
```

*Proof.* Apply the previous statement to each coefficient. For `f J = 0` take `p_k J = 0`. □

`UnifNull.eventually_closure` extends a uniform bound from `B` to the closed ball, for continuous
functions.

## 8. The decomposition and Theorem 5.2 (`Regularity.lean`)

### 8.1 Equality on the open ball

```lean
def EqB (f g : Form n) : Prop := ∀ J, EqOn (f J) (g J) (dom (rhoBall n))
```

```lean
def SmoothB (f : Form n) : Prop := ∀ J, ContDiffOn ℝ ∞ (f J) (dom (rhoBall n))
```

| Lean | Content |
|---|---|
| `dbar_congr`, `dbarStarBall_congr` | the operators depend only on the values on `B` |
| `dbar_sub`, `dbarStarBall_sub`, `boxBall_sub` | linearity on forms smooth on `B` |
| `exists_rep_dbar`, `exists_rep_dbarStar` | for `f` smooth on the closed ball, `∂̄f` and `∂̄*_α f` agree on `B` with forms smooth on the closed ball (M02) |
| `eqOn_zero_of_null` | a constant family that is null in `L²` vanishes on `B`, by continuity |
| `UnifNull.comp_tendsto` | change of the index filter |

```lean
theorem dbar_dbar_eqB (hf : SmoothUpTo (rhoBall n) f) : EqB (dbar (dbar f)) 0
```

*Proof.* Take polynomial forms `p_k → f` (§7). `∂̄∂̄p_k = 0` (M04). So
`∂̄∂̄(p_k − f) = −∂̄∂̄f`, a constant family. It is null in `L²` because `∂̄` preserves null
families. □

### 8.2 The limit of `N_α p_k`

```lean
theorem exists_limit_polyN (hα : 0 < α) {p : ℕ → Form n} (hp : ∀ k, IsPoly (p k))
    (h : ∀ J, AllNull (UnifNull atTop) fun k z ↦ p k J z - f J z) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧
      ∀ J, AllNull (L2Null atTop) fun k z ↦ polyN α (p k) J z - v J z
```

*Proof.* The family `p_k − p_l`, indexed by pairs, is uniformly null with all derivatives. By
`null_polyN` and the linearity of `N_α` (`polyN_add`), `N_α p_k − N_α p_l` is null in `L²` with all
derivatives. Apply `exists_limit` to each coefficient. □

### 8.3 The decomposition

```lean
theorem exists_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ (∀ J ≠ ∅, EqOn ((f - boxBall α v) J) 0 (dom (rhoBall n))) ∧
      EqB (dbar (f - boxBall α v)) 0 ∧ (f ∅ = 0 → EqB (f - boxBall α v) 0)
```

*Proof.* Take `p_k` and `v` as above. Let `P p = p − □_αN_α p` (`polyHarm`). By §4, `□_α` preserves
null families, so `P p_k → f − □_αv` in `L²` with all derivatives. `P p_k` vanishes in positive
degree and `∂̄P p_k = 0`; if `f ∅ = 0`, then `p_k ∅ = 0` and `P p_k = 0`. These three properties
pass to the limit by `eqOn_zero_of_null`. □

```lean
theorem exists_smooth_decomp (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v u w q r h : Form n, SmoothUpTo (rhoBall n) v ∧ SmoothUpTo (rhoBall n) u ∧
      SmoothUpTo (rhoBall n) w ∧ SmoothUpTo (rhoBall n) q ∧ SmoothUpTo (rhoBall n) r ∧
      SmoothUpTo (rhoBall n) h ∧ EqB u (dbarStarBall α v) ∧ EqB w (dbar v) ∧ w ∅ = 0 ∧
      EqB q (dbar u) ∧ EqB r (dbarStarBall α w) ∧ EqB f (q + r + h) ∧ EqB (dbar h) 0 ∧
      (∀ J ≠ ∅, h J = 0) ∧ (f ∅ = 0 → EqB h 0) ∧ EqB (boxBall α v) (q + r)
```

*Proof.* Take `v` from `exists_box`. Let `u`, `w`, `q`, `r` be smooth representatives of
`∂̄*_αv`, `∂̄v`, `∂̄u`, `∂̄*_αw`, with `w ∅ = 0`. Then `□_αv = q + r` on `B`. Let `h` be the
function `f ∅ − q ∅ − r ∅`, with all other coefficients 0. It agrees with `f − □_αv` on `B`. □

### 8.4 Closed and coclosed forms

```lean
theorem isWeakDbar_of_eqB (hf : SmoothUpTo (rhoBall n) f) (e : EqB g (dbar f)) :
    IsWeakDbar (dom (rhoBall n)) f g
```

```lean
theorem isClosedL2_of_dbar_eq (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (e : EqB (dbar f) 0) : IsClosedL2 (rhoBall n) α f
```

```lean
theorem ip_eq_of_eqB (hα : 0 < α) (hv : SmoothUpTo (rhoBall n) v)
    (e : EqB u (dbarStarBall α v)) (hf : MemL2 (rhoBall n) α f) (hg : MemL2 (rhoBall n) α g)
    (hfg : IsWeakDbar (dom (rhoBall n)) f g) :
    ip (rhoBall n) α f u = ip (rhoBall n) α g v
```

*Proof.* `prop36` (M02): `∂̄*_αv` is the von Neumann adjoint of `∂̄` applied to `v`. □

```lean
theorem isCoclosedL2_of_eqB (hα : 0 < α) (hv : SmoothUpTo (rhoBall n) v)
    (hu : MemL2 (rhoBall n) α u) (e : EqB u (dbarStarBall α v)) :
    IsCoclosedL2 (rhoBall n) α u
```

*Proof.* If `g` is closed in `L²_α`, then `(g, u)_α = (0, v)_α = 0` by `ip_eq_of_eqB`. □

```lean
theorem isProj_of_decomp {q r : Form n} (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f)
    (hu : SmoothUpTo (rhoBall n) u) (hw : SmoothUpTo (rhoBall n) w)
    (hq : SmoothUpTo (rhoBall n) q) (hh : SmoothUpTo (rhoBall n) h) (eq : EqB q (dbar u))
    (er : EqB r (dbarStarBall α w)) (ef : EqB f (q + r + h)) (eh : EqB (dbar h) 0) :
    IsProj (rhoBall n) α f (q + h)
```

*Proof.* `q + h` is closed: `∂̄q = ∂̄∂̄u = 0` and `∂̄h = 0`. The difference `f − (q+h)` agrees with
`∂̄*_αw` on `B`, so it is coclosed. □

`EqB.ae_eq`, `EqB.symm`, `EqB.trans`, `IsWeakDbar.congr_right`, `ip_zero_left` are the
bookkeeping lemmas used here.

### 8.5 Theorem 5.2

```lean
theorem theorem52_canonical (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) (h0 : f ∅ = 0) :
    ∃ u, SmoothUpTo (rhoBall n) u ∧ IsCanonical (rhoBall n) α f u
```

*Proof.* The solution is `u ∈ 𝓔_*` from the decomposition. It is coclosed (it represents `∂̄*_αv`).
`∂̄u = q` on `B`, and `q` is the projection of `f`: `q` is closed, and `f − q = r` represents
`∂̄*_αw`, because `h = 0` when `f ∅ = 0`. □

```lean
theorem theorem52_proj (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ p, SmoothUpTo (rhoBall n) p ∧ IsProj (rhoBall n) α f p
```

*Proof.* `isProj_of_decomp`: the projection is `q + h`. □

```lean
theorem theorem52_adjoint (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) :
    ∃ v, SmoothUpTo (rhoBall n) v ∧ v ∅ = 0 ∧
      ∀ g u, IsCanonical (rhoBall n) α g u → ip (rhoBall n) α u f = ip (rhoBall n) α g v
```

*Proof.* The adjoint is `w` (the representative of `∂̄v`); `w ∅ = 0`. Let `u'` be the canonical
solution for `g` and `π` the projection of `g`, so `∂̄u' = π`. `q + h` is closed and `u'` is
coclosed, so `(u', f)_α = (u', r)_α`. By `ip_eq_of_eqB`, `(u', r)_α = (π, w)_α`. `w` is closed and
`g − π` is coclosed, so `(π, w)_α = (g, w)_α`. □

```lean
theorem theorem52_box (hα : 0 < α) (hf : SmoothUpTo (rhoBall n) f) : ∃ v p,
    SmoothUpTo (rhoBall n) v ∧ IsProj (rhoBall n) α (fun J ↦ if J = ∅ then f ∅ else 0) p ∧
      ∀ J, EqOn (dbar (dbarStarBall α v) J + dbarStarBall α (dbar v) J) (f J - p J)
        (dom (rhoBall n))
```

*Proof.* The projection of the degree-zero part `f₀` of `f` is `h`: `h` is closed, and `f₀ − h`
agrees on `B` with `∂̄*_α w₁`, where `w₁` is the part of `w` of degree one. In degree zero this is
`f ∅ − h = r ∅`, because `q ∅ = 0`. In positive degrees both sides vanish. The equation is
`□_αv = q + r = f − h`. □

## 10. NOTEBOOK candidates

* **p. 260, Theorem 5.2, gap** (completes N-63). Printed: "by looking directly at the formula for the interior values one can check that this is true for all α", "it is then easy to check". There is no proof for 0 < α < 1 nor for K*_α.
  Correction: §§2–8, a proof without kernels for every α > 0, formalised.
* **p. 260, Theorem 5.2, "for any α ≥ 0"**: must be α > 0 (N-62).
* **Simplification** (sharpens N-92). Of the fields z_j∂_k − z̄_k∂̄_j only the diagonal ones are needed, by
  ∫r^s|∂̄_jv|² = ∫r^s|∂_jv|² − s∫r^{s−1}(L_jv)v̄; Hardy's inequality is needed only for s ≥ 2, where one integration by parts proves it.
* **Simplification.** All parts of Theorem 5.2 follow from one statement: every f ∈ 𝓔_* is □_αv + h with v ∈ 𝓔_* and h a holomorphic function in 𝓔; then K_αf = ∂̄*_αv, K*_αf = ∂̄v, P_αf = ∂̄∂̄*_αv + h.
