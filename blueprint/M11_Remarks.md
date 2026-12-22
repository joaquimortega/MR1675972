# M11. Remark 2 (p. 254) and Remark 4 (p. 260)

## Contents

0. Overview
- Remark 2: 1.1 `TopDegree.lean`, 1.2 `Radial.lean`, 1.3 `RadialForm.lean`, 1.4 `Sharp.lean`, 1.5 `NotSurjective.lean`, 1.6 what is
  not formalized, 1.7 `Disc.lean`
- Remark 4 (`Remark4.lean`)
- NOTEBOOK candidates
- Lean statements

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`. `Remarks.lean`
imports the parts.

| File | Contents |
|---|---|
| `Remarks/TopDegree.lean` | the metric on forms of top degree |
| `Remarks/Radial.lean` | a hypergeometric function and its bounds |
| `Remarks/RadialForm.lean` | the forms of the counterexample |
| `Remarks/Sharp.lean` | Proposition 3.4 fails for 0 < α < 1 |
| `Remarks/NotSurjective.lean` | `∂̄` is not surjective for 0 < α ≤ 1 |
| `Remarks/Disc.lean` | the kernel of `∂̄*_α` in the disc |
| `Remarks/Remark4.lean` | the kernel (5.3) |

## Dependencies

| File | Imports |
|---|---|
| `Remarks/TopDegree.lean` | `Adjoint.lean` (M02) |
| `Remarks/Radial.lean` | Mathlib; `TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric` |
| `Remarks/RadialForm.lean` | `DDbar/Smooth.lean` (M10), `Remarks/Radial.lean` |
| `Remarks/Sharp.lean` | `Remarks/RadialForm.lean`, `Remarks/Remark4.lean` |
| `Remarks/NotSurjective.lean` | `Remarks/Sharp.lean` |
| `Remarks/Disc.lean` | `Remarks/NotSurjective.lean`; `TauCeti.Analysis.Complex.Wirtinger.Weyl` |
| `Remarks/Remark4.lean` | `Remarks/TopDegree.lean` |

`DDbar/Smooth.lean` imports M06, hence M01 to M04. Used from M01: `formInner_one`,
`density_eq`. Used from M02: `prop31`, `integrableOn_rpow`, `MemL2.of_bounded`, the facts on the ball metric. Theorems 2.2,
5.1 and 5.2 are not used. The kernels of Remark 4 are the definitions of `Defs.lean`.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `remark2_sharp` | `Remarks/Sharp.lean` | Remark 2: Prop. 3.4 and (3.7) fail for 0 < α < 1 |
| `remark2_not_surjective` | `Remarks/NotSurjective.lean` | Remark 2: non-surjectivity |
| `remark2_kernel_disc` | `Remarks/Disc.lean` | Remark 2: the disc |
| `remark4_boundary`, `remark4_singularity` | `Remarks/Remark4.lean` | Remark 4: boundary values and singularity |
| `remark4_disc`, `remark4_disc_operator` | `Remarks/Remark4.lean` | Remark 4: n = 1 |

Notation: s = |z|² = `1 + rhoBall n z`, r = 1-s, D = 𝔹, dλ Lebesgue measure, q = #Q, `basisForm Q` = dz̄_Q.

## 0. Overview
| claim of the paper | here |
|---|---|
| Rem. 2: Prop. 3.4 is false for 0<α<1 on (0,n)-forms | `remark2_sharp`: false in **every** degree 1 ≤ q ≤ n |
| Rem. 2: "one could guess that (3.7) is true for 0<α<1, 1 ≤ q ≤ n-1" | **false** (N-37); same theorem |
| Rem. 2: in the disc Ker ∂̄*_α = {(1-\|z\|²)^{-α}h̄} | `remark2_kernel_disc`, both inclusions |
| Rem. 2: ∂̄: L²_{ℓ,ω} → 𝒦_α is not surjective for 0<α≤1 | `remark2_not_surjective`, with ∂̄h̄, h = z_j, |
| Rem. 2: (3.7) ⟺ the image of ∂̄: L²_{ℓ,ω} → 𝒦_α is dense | not formalized; see 1.6 |
| Rem. 4: Jacobi values at ±1; (5.3) = (5.2) tangentially on \|z\| = 1 | `remark4_jacobi_one`, `remark4_jacobi_neg_one`, `remark4_boundary` |
| Rem. 4: the kernel is O(\|ζ-z\|^{1-2n}) | `remark4_singularity`; needs the lower bound 1-\|a\|² ≥ c\|ζ-z\|² (N-65), `remark4_comparable` |
| Rem. 4: the kernel for n = 1 | `remark4_disc`, **corrected** (N-66): (1/α)dζ/((1-ζ̄z)^α(z-ζ)) |

## Remark 2
### 1.1 `TopDegree.lean`
`formInner_top`: if v_J = 0 for all J ≠ {1..n}, or w has this property, then ⟨v,w⟩_G = det G·v_{1..n}conj(w_{1..n}): only I = J = {1..n} contributes, and the minor is det G
(`Matrix.det_submatrix_equiv_self`). `density_top`: for forms of top degree the density is 2ⁿr^αf conj g, since det Ω⁻¹·det Ω = 1 (det Ω ≠ 0 by `posDef_omegaMatrix`).

### 1.2 `Radial.lean`: the function F
F = ₂F₁(q, α+n-q; n+1; ·) (`ordinaryHypergeometric`). `exists_radial` (0<α<1): F ∈ C^∞(-1,1), F(0) = 1,
  s(1-s)F'' + ((n+1)-(n+1+α)s)F' = q(α+n-q)F on (-1,1),
and there is C with |F| ≤ C, |F'| ≤ C(1-s)^{-α} on [0,1).
*Proof.* Analyticity: `TauCeti.analyticOnNhd_ordinaryHypergeometric`. Equation: `TauCeti.ordinaryHypergeometric_gaussEquation_of_norm_lt_one` (n+1 is not a nonpositive integer), a+b+1 = α+n+1.
On [0,1/2] F, F' are continuous on a compact set and (1-s)^{-α} ≥ 1. On [1/2,1) use `energy_le`.

`energy_le`. Let 0<α<1, c ≥ 0, κ real, s(1-s)F'' + (c-(c+α)s)F' = κF on [1/2,1). Then F² + Φ² is bounded there, Φ = (1-s)^αF'.
*Proof.* Φ' = (1-s)^αF'' - α(1-s)^{α-1}F'. Multiply by s and use the equation with b = (1-s)^{α-1}, (1-s)^α = b(1-s):
sΦ' = b(κF - (c-(c+α)s)F') - αsbF' = b(κF - c(1-s)F') = bκF - cΦ. Put a = (1-s)^{-α}; F' = aΦ. With E = F²+Φ²,
  E' = 2FΦa + 2Φ(bκF - cΦ)/s ≤ aE + 2|κ|bE,
because 2FΦ ≤ E, 1/s ≤ 2, -2cΦ²/s ≤ 0. Let G(s) = -(1-s)^{1-α}/(1-α) - 2|κ|(1-s)^α/α, so G' = a + 2|κ|b and G ≤ 0. Then (Ee^{-G})' ≤ 0
(`antitoneOn_of_deriv_nonpos`), hence E(s) ≤ E(s)e^{-G(s)} ≤ E(1/2)e^{-G(1/2)}. The bounds on F, F' follow from |x| ≤ 1+x². This needs no asymptotics of ₂F₁ at 1 and no connection coefficient.

### 1.3 `RadialForm.lean`: the form
u₀ = z̄⌟dz̄_Q (`coneForm`), u = F(s)u₀ (`radialForm`), f = F'(s)ω∧u₀ + qF(s)dz̄_Q (`radialDbar`), ω = Σz_jdz̄_j.

*Exterior algebra.* `contract_basisForm_of_card`: (a⌟dz̄_Q)_J = 0 unless #J+1 = q; so u₀ has degree q-1 and ω∧u₀ degree q.
`sum_sgn_mul_contract_single`: Σ_{j∈J}sgn(j,J)(e_j⌟v)_{J∖j} = #J·v_J. `sum_contract_wedge_single`: Σ_{j∉J}sgn(j,J)(e_j∧v)_{J∪j} = (n-#J)v_J. Both: each term is sgn²v_J.
`contract_wedge_coneForm`: z̄⌟(ω∧u₀) = s u₀, by `contract_wedge` and z̄⌟u₀ = 0.

*Derivatives.* ∂̄_jG(s) = G'(s)z_j, ∂_jG(s) = G'(s)z̄_j (`dzbar_radial`, `dz_radial`; chain rule and `dbarRho_rhoBall`); ∂̄_ju₀ = e_j⌟dz̄_Q, ∂_ju₀ = 0, ∂_j(ω∧u₀) = e_j∧u₀.

`dbar_radialForm`: ∂̄u = f on 𝔹. *Proof.* (∂̄u)_J = Σ_{j∈J}sgn(j,J)(F'z_ju₀_{J∖j} + F(e_j⌟dz̄_Q)_{J∖j}) = F'(ω∧u₀)_J + F·#J·(dz̄_Q)_J, and #J(dz̄_Q)_J = q(dz̄_Q)_J.

`dbarStarBall_radialDbar`: ∂̄*_αf = 0 on 𝔹. *Proof.* `dz_radialDbar`: ∂_jf = F''z̄_jω∧u₀ + F'e_j∧u₀ + qF'z̄_jdz̄_Q. So
Σ_jz_j∂_jf = sF''ω∧u₀ + F'ω∧u₀ + qsF'dz̄_Q (`wedge_eq_sum`). With m = α+n-(#J+1), at J:
  ∂̄*_αf = -Σ_je_j⌟∂_jf + z̄⌟(Σz_j∂_jf + mf)
      = -[sF'' + (n-#J)F' + qF']u₀ + [s²F'' + sF' + msF' + qsF' + mqF]u₀.
If #J+1 ≠ q then u₀_J = 0. If #J+1 = q, then n-#J+q = n+1, m = α+n-q, 1+m+q = n+1+α, and this is
-[s(1-s)F'' + ((n+1)-(n+1+α)s)F' - q(α+n-q)F]u₀ = 0.

### 1.4 `Sharp.lean`: Prop. 3.4 is false for 0<α<1
`density_ball_eq`: the density in 𝔹 is 2ⁿr^{α-1}(rΣf_Jḡ_J + Σ(ω∧f)_Jconj(ω∧g)_J) (`density_eq`, β = I, ∂̄ρ = ω).
`memL2_of_le`: 0<α<1, |f_J| ≤ Ar^{-α}, |(ω∧f)_J| ≤ B ⇒ f ∈ L²_α. *Proof.* With N = 2ⁿ the number of J, the density of |f|² is ≤ 2ⁿN(A²r^{(1-α)-1} + B²r^{α-1}); both powers are
integrable (`integrableOn_rpow` with 1-α and α).
`memL2_radialDbar`: ω∧f = qFω∧dz̄_Q is bounded (ω∧ω∧ = 0) and |f_J| ≤ Cr^{-α}n² + Cq ≤ (Cn²+Cq)r^{-α}. `memL2_radialForm`: u is bounded.

`ip_dbar_eq_zero`: f smooth in 𝔹 with ∂̄*_αf = 0 there ⇒ (∂̄φ,f)_α = 0 for test forms φ. *Proof.* f itself is not a test form. K = ⋃supp φ_J is compact, so s < R < 1 on K
(`IsCompact.exists_forall_le'`). `exists_cutoff`: χ = `Real.smoothTransition`((1+R-2s)/(1-R)) is a test function, χ = 1 for s ≤ R. χf is a test form (`IsTest.cutoff_mul`).
On {s<R} (open) χf = f, so ∂̄*_α(χf) = ∂̄*_αf = 0 there; off {s<R} φ and ∂̄φ vanish. Hence (∂̄φ,f) = (∂̄φ,χf) = (φ,∂̄*_α(χf)) = 0 by `prop31`.

```lean
theorem remark2_sharp (hα0 : 0 < α) (hα1 : α < 1) {q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) :
    ∃ f : Form n, IsDegree q f ∧ IsClosedL2 (rhoBall n) α f ∧
      (∀ φ : Form n, (∀ J, IsTest (dom (rhoBall n)) (φ J)) →
        ip (rhoBall n) α φ 0 = ip (rhoBall n) α (dbar φ) f) ∧
      ¬ IsCoclosedL2 (rhoBall n) α f ∧ ¬ IsAdjointDbar (rhoBall n) α f 0
```
Range: every n ≥ 1, every 1 ≤ q ≤ n and every real 0 < α < 1, in the unit ball only (`Q` may be any nonempty set of indices in `remark2_sharp_finset`). Nothing is claimed for α ≥ 1, where `prop34`
applies, nor for other domains.

*Proof.* Take Q with #Q = q. f is closed: ∂̄u = f weakly, so ∂̄f = 0 weakly. (f,f) ≠ 0: otherwise f = 0 a.e., so on 𝔹 by continuity, but f_Q(0) = qF(0) = q ≠ 0. If f ∈ 𝒦_α^⊥ then (f,f) = 0.
If f were in the domain of the von Neumann adjoint with ∂̄*f = 0, then with the pair (u, ∂̄u = f): (f,f) = (u,0) = 0. The third item is `prop34`'s hypothesis with g = 0, so `prop34` needs α ≥ 1.

### 1.5 `NotSurjective.lean`
The norm of (2.4) for a function u, ℓ = α+n-1, is ∫r^{α-2}|u|²dλ up to a constant, that is the norm of L²_{α-1}. It makes sense also when α-1 ≤ 0.
```lean
theorem remark2_not_surjective (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n) : ∃ f : Form n,
    IsDegree 1 f ∧ IsClosedL2 (rhoBall n) α f ∧
      ∀ u, MemL2 (rhoBall n) (α - 1) u → ¬ IsWeakDbar (dom (rhoBall n)) u f
```
f = dz̄_j. The paper takes f = ∂̄h̄ for any h ≠ 0 with h(0) = 0, C¹ up to the boundary; one h suffices for the conclusion and we take h = z_j. Different proof, without orthogonality of g and h̄:

`volume_real_shell_le`: for 0 ≤ t < 1 the shell S_t = {0 < r ≤ t} has volume ≤ ntV, V = λ(𝔹). *Proof.* S_t = 𝔹 ∖ √(1-t)𝔹, of volume V - (1-t)ⁿV (`Measure.addHaar_smul`, real dimension 2n), and
(1-t)ⁿ ≥ 1-nt (`one_add_mul_le_pow`).

*Test functions.* θ = `Real.smoothTransition`, |θ'| ≤ M on ℝ. For 0<2ε<1, φ(z) = θ((s-1)/ε+2) - 1 (`bump`): φ = -1 for r ≥ 2ε, φ = 0 for r ≤ ε, so it is a test function;
|1+φ| ≤ 1_{S_{2ε}}; ∂̄_jφ = θ'(·)z_j/ε, so |∂̄_jφ| ≤ (M/ε)1_{S_{2ε}}.

`young_shell`: α ≤ 1, 0<r≤2ε<1, A>0 ⇒ x/ε ≤ A r^{α-2}x² + 1/(2Aε). *Proof.* r^{α-2} ≥ r^{-1} ≥ 1/(2ε), and A x²/(2ε) + 1/(2Aε) - x/ε = (Ax-1)²/(2Aε) ≥ 0. Here α ≤ 1 is used.

`volume_le_of_weak`: if ∫φ = -∫u∂̄_jφ for all test functions, g = r^{α-2}|u|² ∈ L¹, then for A>0, 0<2ε<1
  V ≤ MA∫_{S_{2ε}}g + MnV/A + 2εnV.
*Proof.* |V+∫φ| = |∫(1+φ)| ≤ λ(S_{2ε}) ≤ 2εnV; |∫u∂̄_jφ| ≤ M∫_{S_{2ε}}|u|/ε ≤ MA∫_{S_{2ε}}g + (M/(2Aε))·2εnV. Add.

`not_weak_of_integrableOn`: contradiction. Take ε_k = 1/(3(k+1)) → 0. The shells decrease to ∅, so ∫_{S_{2ε_k}}g → 0 (`tendsto_setIntegral_of_antitone`); V ≤ MnV/A for A = Mn+1, against V>0.

`integrableOn_of_memL2`: u ∈ L²_{α-1} ⇒ r^{α-2}|u_∅|² ∈ L¹: the density is 2ⁿr^{α-2}(rΣ|u_J|² + Σ|(ω∧u)_J|²) and the terms J = ∅, resp. J = {j}, give r|u_∅|² + s|u_∅|² = |u_∅|².
The theorem follows by testing the equation at the component {j}.

### 1.6 What is not formalized
"(3.7) holds iff the image of ∂̄: L²_{ℓ,ω} → 𝒦_α is dense in 𝒦_α" (completeness of ω, density of test forms in the graph norms). It is not used elsewhere. Granting it, `remark2_sharp` says that the
image is not dense when 0<α<1. For α = 1 the image is dense and, by `remark2_not_surjective`, not closed.

### 1.7 `Disc.lean`
```lean
theorem remark2_kernel_disc (hα : 0 < α) (hf : MemL2 (rhoBall 1) α f) :
    (∀ φ : Form 1, (∀ J, IsTest (dom (rhoBall 1)) (φ J)) → ip (rhoBall 1) α (dbar φ) f = 0) ↔
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
        ∀ᵐ z ∂volume.restrict (dom (rhoBall 1)),
          f {0} z = ((-rhoBall 1 z) ^ (-α) : ℝ) * conj (h (z 0))
```
*Proof.* Let w = r^αf̄_{0} (`discWeight`). `ip_dbar_disc`: (∂̄φ,f)_α = c·2∫w∂̄φ_∅, c>0 (`density_top`; (∂̄φ)_∅ = 0). So the left side says ∫w∂̄ψ = 0 for all test functions ψ, and the right side w = h(z_0) a.e.
(⇐) IBP (`IsWeakDbar.of_contDiffOn`) for the function h, ∂̄h = 0. (⇒) `integrableOn_discWeight`: |w| ≤ 1 + r^α|f|² ∈ L¹, since r^α ≤ 1. Transport to ℂ by z ↦ z_0, which preserves the measure
(`volume_preserving_funUnique`). For ψ real, ∂̄(ψ(z_0)) = (∂_1ψ+i∂_iψ)/2 (`dzbar_disc`), so w is a weak solution of ∂̄w = 0 in the sense of `TauCeti.HasWeakConjWirtingerDerivOn`; the integrals over ℂ
are over the disc because the derivatives of ψ vanish off supp ψ, and each is finite (`integrable_lineDeriv_mul`). Weyl's lemma
`TauCeti.HasWeakConjWirtingerDerivOn.exists_differentiableOn_ae_eq` gives h.

## Remark 4 (`Remark4.lean`)
Notation A = 1-ζ̄·z = `1 - bdot ζ z`, |a|² = `absASq ζ z`, P_1(t) = `jacobiAt (n-q-1) (α-1) (-n) t`, P_2(t) = `jacobiAt (n-q-1) α (-n) t`, q = #J. t = 0 is the argument 1 and t = 1 the argument -1.

**Jacobi values.** `sum_choose_mul_ascPochhammer`: ΣC(m,k)(a)_k(b)_{m-k} = (a+b)_m, by induction on m (`Finset.sum_antidiagonal_choose_succ_mul`; (a+k)+(b+l) = a+b+m).
`ascPochhammer_eval_reflect`: (x)_j = (-1)^j(1-x-j)_j. `jacobiAt_at_zero`: P^{α,β}_m(1) = (α+1)_m/m!, only k = 0 survives.
`jacobiAt_at_one`: P^{α,β}_m(-1) = (-1)^m(β+1)_m/m!: (α+k+1)_{m-k} = (-1)^{m-k}(-α-m)_{m-k}, then Vandermonde with a = α+β+m+1, b = -α-m. It does not depend on α, so
`remark4_jacobi_neg_one`: P_1(1) = P_2(1). `remark4_jacobi_one`: P_1(0) = (α)_{n-q-1}/(n-q-1)! = Γ(n+α-q-1)/(Γ(α)Γ(n-q)).

**Elementary estimates.** `norm_bdot_le`: |ζ̄·z| ≤ (|ζ|²+|z|²)/2. `re_one_sub_bdot_ge`: Re A ≥ (r(ζ)+r(z))/2; so A ≠ 0 if one point is in 𝔹 and the other in the closed ball, and the powers A^s are continuous
there. `norm_wedge_le_mul`, `norm_contract_le_mul`: a sum of at most n terms.

```lean
theorem remark4_boundary (hα : 0 < α) {ζ z : Fin n → ℂ} (hζ : rhoBall n ζ < 0)
    (hz : rhoBall n z = 0) (I : Finset (Fin n)) :
    wedge z (fun J ↦ kernelInt α J ζ z I) = wedge z (fun J ↦ kernelBdry α J ζ z I)
```

**`remark4_boundary`**: |ζ|<1, |z| = 1 ⇒ ω∧k_{(5.3)} = ω∧k_{(5.2)} as forms in dz̄. *Proof.* For |z| = 1, |a|² = 0 and the second term in the bracket of (5.3) is 0. As A^{n+α-q} = A·A^{α+n-q-1}, the value P_1(0) gives
(`kernelInt_sub_kernelBdry`) k_{(5.3)} = k_{(5.2)} + c_q·z̄∧(ζ̄∧(z⌟dζ_J)), with c_q depending only on q = #J. Now form Σ_{j∈K}sgn(j,K)z_j(·)_{K∖j}: all K∖j have the same degree, and
Σ_{j∈K}sgn(j,K)z_j z⌟dζ_{K∖j} = z⌟(z⌟dζ_K) = 0 (`sum_contract_basisForm_erase`).

**`remark4_absASq`**: for A ≠ 0, 1-|a|² = (r(z)Σ|ζ_j-z_j|² + |Σconj(z_j-ζ_j)z_j|²)/|A|². *Proof.* Expand |A|² - r(ζ)r(z), with Σconj(z_j-ζ_j)z_j = |z|²-ζ̄·z.

**`remark4_comparable`**: S ⊂ 𝔹×𝔹 compact ⇒ c|ζ-z|² ≤ 1-|a|² ≤ C|ζ-z|² on S (sup norm). *Proof.* r(z) ≥ δ>0 on S (`IsCompact.exists_forall_le'`), so δ/2 ≤ |A| ≤ 2. Let d = |ζ-z|; d² ≤ Σ|ζ_j-z_j|² ≤ nd² and
|Σconj(z_j-ζ_j)z_j| ≤ nd. So c = δ/4, C = (n+n²+1)/(δ/2)². The upper bound alone (the paper) does not bound the kernel.

```lean
theorem remark4_singularity (α : ℝ) {J : Finset (Fin n)} (hJ : J ≠ Finset.univ)
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) :
    ∃ C, ∀ p ∈ S, ∀ I, ‖kernelInt α J p.1 p.2 I‖ ≤ C / ‖p.1 - p.2‖ ^ (2 * n - 1)
```

**`remark4_singularity`**: J ≠ {1..n}, S compact ⇒ |k_I| ≤ C/|ζ-z|^{2n-1} on S. *Proof.* k = G·(1-|a|²)^{-n}·V, V the bracket (`kernelBracket`).
(1) G = c/(A^{n+α-q}(1-z̄ζ)^{q+1}) is continuous on S, so |G| ≤ M (`exists_kernelInt_prefactor_le`).
(2) |V| ≤ B d (`exists_kernelBracket_le`). Let p = P_1(1) = P_2(1). `exists_jacobiAt_sub_le`: |P_i(t)-p| ≤ L_i(1-t) on [0,1] (|t^k-1| ≤ k(1-t)). `kernelInt_bracket_eq`, with e = dζ_J, ρ = -r(z), δ̄ = z̄-ζ̄:
  V = A(P_1-p)z̄∧e + ρ(P_2-p)ζ̄∧e + p(Σδ̄_jz_j)z̄∧e - pρδ̄∧e + P_2δ̄∧(ζ̄∧(z⌟e)),
because A+ρ = |z|²-ζ̄·z = Σδ̄_jz_j, ζ̄∧e = z̄∧e-δ̄∧e and ζ̄∧ζ̄∧ = 0. The first two terms are O(1-|a|²) = O(d²) ≤ O(d) as d ≤ 2, the others O(d).
(3) If d>0: |k| ≤ M(cd²)^{-n}Bd. If d = 0 then V = 0, and the right side is C/0 = 0 (n ≥ 1 because J ≠ {1..n}).

```lean
theorem remark4_disc (hα : 0 < α) {ζ z : Fin 1 → ℂ} (hζ : rhoBall 1 ζ < 0)
    (hz : rhoBall 1 z < 0) : kernelInt α ∅ ζ z =
      Pi.single {0} (1 / (α * (1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0)))
```

**`remark4_disc`**, n = 1, ζ, z in the disc: `kernelInt α ∅ ζ z` has the single coefficient (dζ) 1/(α(1-ζ̄z)^α(z-ζ)). *Proof.* P_1 = P_2 = 1, z⌟1 = 0, Γ(1+α) = αΓ(α). V = Az̄+ρζ̄ = z̄-ζ̄ and
(1-|a|²)A(1-z̄ζ) = |z-ζ|². At ζ = z both sides are 0 in Lean.

```lean
theorem remark4_disc_operator (hα : 0 < α) (f : Form 1) {z : Fin 1 → ℂ} (hz : rhoBall 1 z < 0) :
    opKInt α f ∅ z = 1 / Real.pi * ∫ ζ in dom (rhoBall 1), ((-rhoBall 1 ζ) ^ α : ℝ) *
      f {0} ζ / ((1 - conj (ζ 0) * z 0) ^ (α : ℂ) * (z 0 - ζ 0))
```

**`remark4_disc_operator`**: K_α(f dζ̄)(z) = (1/π)∫(1-|ζ|²)^αf(ζ)/((1-ζ̄z)^α(z-ζ))dλ. *Proof.* `density_top` and the constant Γ(1+α)/(2πΓ(α)) = α/(2π) of `ip`. (As α → 0 this is the Cauchy transform, of the right sign.)

## NOTEBOOK candidates
* p. 254, N-37: confirmed independently and proved. Bounds of F by the energy estimate of 1.2 instead of the connection formula.
* p. 254–255: non-surjectivity of ∂̄: L²_{ℓ,ω} → 𝒦_α has a proof with one family of radial test functions (1.5), without g ⊥ h̄. The case α = 1 is included.
* p. 261, N-65: lower bound needed; explicit constant c = δ/4 with δ = min_S r(z).
* p. 261, N-66: corrected kernel for n = 1 proved, also as an operator.

## Lean statements

The other declarations. The implicit variables are those declared at the top of each file.

### `Remarks/TopDegree.lean`

```lean
theorem formInner_top (G : Matrix (Fin n) (Fin n) ℂ) {v w : Finset (Fin n) → ℂ}
    (h : (∀ J, J ≠ Finset.univ → v J = 0) ∨ ∀ J, J ≠ Finset.univ → w J = 0) :
    formInner G v w = G.det * v Finset.univ * conj (w Finset.univ)

theorem density_top (hρ : IsDefining ρ) (α : ℝ) (hz : z ∈ dom ρ)
    (h : (∀ J, J ≠ Finset.univ → f J z = 0) ∨ ∀ J, J ≠ Finset.univ → g J z = 0) :
    density ρ α f g z =
      2 ^ n * ((-ρ z) ^ α : ℝ) * (f Finset.univ z * conj (g Finset.univ z))
```

### `Remarks/Radial.lean`

```lean
theorem hasDerivAt_one_sub_rpow (β : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) ^ β) (-β * (1 - s) ^ (β - 1)) s

theorem energy_le (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c)
    (hF : ∀ s ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt F (deriv F s) s)
    (hF' : ∀ s ∈ Ico (1 / 2 : ℝ) 1, HasDerivAt (deriv F) (deriv (deriv F) s) s)
    (ode : ∀ s ∈ Ico (1 / 2 : ℝ) 1,
      s * (1 - s) * deriv (deriv F) s + (c - (c + α) * s) * deriv F s = κ * F s) :
    ∃ C, ∀ s ∈ Ico (1 / 2 : ℝ) 1, F s ^ 2 + ((1 - s) ^ α * deriv F s) ^ 2 ≤ C

theorem exists_radial (n q : ℕ) (hα0 : 0 < α) (hα1 : α < 1) : ∃ F : ℝ → ℝ,
    ContDiffOn ℝ ∞ F (Ioo (-1) 1) ∧ F 0 = 1 ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, s * (1 - s) * deriv (deriv F) s +
        ((n + 1) - (n + 1 + α) * s) * deriv F s = q * (α + n - q) * F s) ∧
      ∃ C, ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C ∧ |deriv F s| ≤ C * (1 - s) ^ (-α)
```

### `Remarks/RadialForm.lean`

```lean
def coneForm (Q : Finset (Fin n)) (z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  contract (fun j ↦ conj (z j)) (basisForm Q)

def radialForm (F : ℝ → ℝ) (Q : Finset (Fin n)) : Form n := fun J z ↦
  (F (1 + rhoBall n z) : ℂ) * coneForm Q z J

def radialDbar (F : ℝ → ℝ) (Q : Finset (Fin n)) : Form n := fun J z ↦
  ((deriv F (1 + rhoBall n z) : ℝ) : ℂ) * wedge z (coneForm Q z) J +
    (F (1 + rhoBall n z) : ℂ) * (#Q * basisForm Q J)

theorem contract_basisForm_of_card (a : Fin n → ℂ) {J : Finset (Fin n)} (h : #J + 1 ≠ #Q) :
    contract a (basisForm Q) J = 0

theorem coneForm_eq_zero {J : Finset (Fin n)} (h : #J + 1 ≠ #Q) : coneForm Q z J = 0

theorem wedge_coneForm_eq_zero {J : Finset (Fin n)} (h : #J ≠ #Q) :
    wedge z (coneForm Q z) J = 0

theorem sum_sgn_mul_contract_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ J, sgn j J * contract (Pi.single j 1) v (J.erase j) = #J * v J

theorem sum_contract_wedge_single (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ∑ j ∈ Jᶜ, sgn j J * wedge (Pi.single j 1) v (insert j J) = (n - #J) * v J

theorem sum_conj_mul_self (z : Fin n → ℂ) :
    ∑ j, conj (z j) * z j = ((1 + rhoBall n z : ℝ) : ℂ)

theorem contract_wedge_coneForm (Q : Finset (Fin n)) (z : Fin n → ℂ) :
    contract (fun j ↦ conj (z j)) (wedge z (coneForm Q z)) =
      ((1 + rhoBall n z : ℝ) : ℂ) • coneForm Q z

theorem one_add_rhoBall_mem (hz : z ∈ dom (rhoBall n)) : 1 + rhoBall n z ∈ Ico (0 : ℝ) 1

theorem one_add_rhoBall_mem' (hz : z ∈ dom (rhoBall n)) : 1 + rhoBall n z ∈ Ioo (-1 : ℝ) 1

theorem contDiff_rhoBall' : ContDiff ℝ ∞ (rhoBall n)

theorem dzbar_radial {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (1 + rhoBall n z)) (j : Fin n) :
    dzbar j (fun w ↦ (G (1 + rhoBall n w) : ℂ)) z = deriv G (1 + rhoBall n z) * z j

theorem dz_radial {G : ℝ → ℝ} (hG : DifferentiableAt ℝ G (1 + rhoBall n z)) (j : Fin n) :
    dz j (fun w ↦ (G (1 + rhoBall n w) : ℂ)) z = deriv G (1 + rhoBall n z) * conj (z j)

theorem contDiff_coneForm (Q J : Finset (Fin n)) : ContDiff ℝ ∞ fun z ↦ coneForm Q z J

theorem contDiff_wedge_coneForm (Q J : Finset (Fin n)) :
    ContDiff ℝ ∞ fun z ↦ wedge z (coneForm Q z) J

theorem dzbar_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dzbar j (fun w ↦ coneForm Q w J) z = contract (Pi.single j 1) (basisForm Q) J

theorem dz_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dz j (fun w ↦ coneForm Q w J) z = 0

theorem dz_wedge_coneForm (Q J : Finset (Fin n)) (j : Fin n) :
    dz j (fun w ↦ wedge w (coneForm Q w) J) z = wedge (Pi.single j 1) (coneForm Q z) J

theorem dbar_radialForm (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (hz : z ∈ dom (rhoBall n))
    (J : Finset (Fin n)) : dbar (radialForm F Q) J z = radialDbar F Q J z

theorem dz_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (hz : z ∈ dom (rhoBall n))
    (K : Finset (Fin n)) (j : Fin n) : dz j (radialDbar F Q K) z =
      deriv (deriv F) (1 + rhoBall n z) * conj (z j) * wedge z (coneForm Q z) K +
        deriv F (1 + rhoBall n z) * wedge (Pi.single j 1) (coneForm Q z) K +
          deriv F (1 + rhoBall n z) * conj (z j) * (#Q * basisForm Q K)

theorem dbarStarBall_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1))
    (ode : ∀ s ∈ Ioo (-1 : ℝ) 1, s * (1 - s) * deriv (deriv F) s +
      ((n + 1) - (n + 1 + α) * s) * deriv F s = #Q * (α + n - #Q) * F s)
    (hz : z ∈ dom (rhoBall n)) (J : Finset (Fin n)) :
    dbarStarBall α (radialDbar F Q) J z = 0
```

### `Remarks/Sharp.lean`

```lean
theorem contDiffOn_radial {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioo (-1) 1)) :
    ContDiffOn ℝ ∞ (fun w : Fin n → ℂ ↦ (G (1 + rhoBall n w) : ℂ)) (dom (rhoBall n))

theorem contDiffOn_radialForm (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (radialForm F Q J) (dom (rhoBall n))

theorem contDiffOn_radialDbar (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) (J : Finset (Fin n)) :
    ContDiffOn ℝ ∞ (radialDbar F Q J) (dom (rhoBall n))

theorem norm_basisForm_le (J K : Finset (Fin n)) : ‖basisForm J K‖ ≤ 1

theorem norm_coneForm_le (hz : z ∈ dom (rhoBall n)) (J : Finset (Fin n)) :
    ‖coneForm Q z J‖ ≤ n * (1 * 1)

theorem memL2_radialForm (hα : 0 < α) (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) {C : ℝ}
    (hC : ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C) : MemL2 (rhoBall n) α (radialForm F Q)

theorem density_ball_eq (f g : Form n) (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f g z = 2 ^ n * ((-rhoBall n z) ^ (α - 1) : ℝ) *
      (-rhoBall n z * ∑ J, f J z * conj (g J z) +
        ∑ J, wedge z (f · z) J * conj (wedge z (g · z) J))

theorem density_ball_self (f : Form n) (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ((2 ^ n * ((-rhoBall n z) ^ (α - 1) *
      (-rhoBall n z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2)) : ℝ) : ℂ)

theorem memL2_of_le (hα0 : 0 < α) (hα1 : α < 1)
    (hm : ∀ J, AEStronglyMeasurable (f J) (volume.restrict (dom (rhoBall n)))) {A B : ℝ}
    (hA : ∀ J, ∀ z ∈ dom (rhoBall n), ‖f J z‖ ≤ A * (-rhoBall n z) ^ (-α))
    (hB : ∀ J, ∀ z ∈ dom (rhoBall n), ‖wedge z (f · z) J‖ ≤ B) : MemL2 (rhoBall n) α f

theorem memL2_radialDbar (hα0 : 0 < α) (hα1 : α < 1) (hF : ContDiffOn ℝ ∞ F (Ioo (-1) 1)) {C : ℝ}
    (hC : ∀ s ∈ Ico (0 : ℝ) 1, |F s| ≤ C ∧ |deriv F s| ≤ C * (1 - s) ^ (-α)) :
    MemL2 (rhoBall n) α (radialDbar F Q)

theorem density_eq_zero {ρ : (Fin n → ℂ) → ℝ} (h : (∀ J, f J z = 0) ∨ ∀ J, g J z = 0) :
    density ρ α f g z = 0

theorem exists_cutoff {R : ℝ} (hR : R < 1) : ∃ χ : (Fin n → ℂ) → ℂ, IsTest (dom (rhoBall n)) χ ∧
    ∀ z, 1 + rhoBall n z ≤ R → χ z = 1

theorem IsTest.cutoff_mul {D : Set (Fin n → ℂ)} (hD : IsOpen D) {χ u : (Fin n → ℂ) → ℂ}
    (hχ : IsTest D χ) (hu : ContDiffOn ℝ ∞ u D) : IsTest D fun z ↦ χ z * u z

theorem ip_dbar_eq_zero (hf : ∀ J, ContDiffOn ℝ ∞ (f J) (dom (rhoBall n)))
    (h : ∀ J, ∀ z ∈ dom (rhoBall n), dbarStarBall α f J z = 0) {φ : Form n}
    (hφ : ∀ J, IsTest (dom (rhoBall n)) (φ J)) : ip (rhoBall n) α (dbar φ) f = 0

theorem remark2_sharp_finset (hα0 : 0 < α) (hα1 : α < 1) (hQ : Q.Nonempty) : ∃ f : Form n,
    IsDegree #Q f ∧ IsClosedL2 (rhoBall n) α f ∧
      (∀ φ : Form n, (∀ J, IsTest (dom (rhoBall n)) (φ J)) →
        ip (rhoBall n) α φ 0 = ip (rhoBall n) α (dbar φ) f) ∧
      ¬ IsCoclosedL2 (rhoBall n) α f ∧ ¬ IsAdjointDbar (rhoBall n) α f 0
```

### `Remarks/NotSurjective.lean`

```lean
def shell (n : ℕ) (t : ℝ) : Set (Fin n → ℂ) := {z | rhoBall n z < 0 ∧ -rhoBall n z ≤ t}

theorem shell_subset (t : ℝ) : shell n t ⊆ dom (rhoBall n)

theorem measurableSet_shell (t : ℝ) : MeasurableSet (shell n t)

theorem volume_dom_rhoBall_ne_top : volume (dom (rhoBall n)) ≠ ⊤

theorem volume_real_dom_pos : 0 < volume.real (dom (rhoBall n))

theorem volume_real_shell_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    volume.real (shell n t) ≤ n * t * volume.real (dom (rhoBall n))

theorem deriv_smoothTransition_of_neg {t : ℝ} (h : t < 0) :
    deriv Real.smoothTransition t = 0

theorem exists_deriv_smoothTransition_le :
    ∃ M, 0 < M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M

def profile (ε : ℝ) (s : ℝ) : ℝ := Real.smoothTransition ((s - 1) / ε + 2) - 1

theorem contDiff_profile (ε : ℝ) : ContDiff ℝ ∞ (profile ε)

theorem deriv_profile (ε s : ℝ) :
    deriv (profile ε) s = deriv Real.smoothTransition ((s - 1) / ε + 2) / ε

def bump (n : ℕ) (ε : ℝ) (z : Fin n → ℂ) : ℂ := (profile ε (1 + rhoBall n z) : ℂ)

theorem isTest_bump (hε : 0 < ε) : IsTest (dom (rhoBall n)) (bump n ε)

theorem norm_one_add_bump_le (hε : 0 < ε) (hz : z ∈ dom (rhoBall n)) :
    ‖1 + bump n ε z‖ ≤ (shell n (2 * ε)).indicator (fun _ ↦ 1) z

theorem norm_dzbar_bump_le (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hε : 0 < ε)
    (j : Fin n) (hz : z ∈ dom (rhoBall n)) :
    ‖dzbar j (bump n ε) z‖ ≤ (shell n (2 * ε)).indicator (fun _ ↦ M / ε) z

theorem young_shell (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : 2 * ε < 1) (hA : 0 < A) {x r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 2 * ε) : x / ε ≤ A * (r ^ (α - 2) * x ^ 2) + 1 / (2 * A * ε)

theorem volume_le_of_weak (hα1 : α ≤ 1) (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (hε : 0 < ε) (hε1 : 2 * ε < 1) (hA : 0 < A) (j : Fin n) {u : (Fin n → ℂ) → ℂ}
    (hu : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) (dom (rhoBall n)))
    (hw : ∀ φ, IsTest (dom (rhoBall n)) φ →
      ∫ z in dom (rhoBall n), φ z = -∫ z in dom (rhoBall n), u z * dzbar j φ z) :
    volume.real (dom (rhoBall n)) ≤
      M * A * (∫ z in shell n (2 * ε), (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) +
        M * n * volume.real (dom (rhoBall n)) / A +
          2 * ε * n * volume.real (dom (rhoBall n))

theorem not_weak_of_integrableOn (hα1 : α ≤ 1) (j : Fin n) {u : (Fin n → ℂ) → ℂ}
    (hu : IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u z‖ ^ 2) (dom (rhoBall n)))
    (hw : ∀ φ, IsTest (dom (rhoBall n)) φ →
      ∫ z in dom (rhoBall n), φ z = -∫ z in dom (rhoBall n), u z * dzbar j φ z) : False

theorem integrableOn_of_memL2 {u : Form n} (hu : MemL2 (rhoBall n) (α - 1) u) :
    IntegrableOn (fun z ↦ (-rhoBall n z) ^ (α - 2) * ‖u ∅ z‖ ^ 2) (dom (rhoBall n))
```

### `Remarks/Disc.lean`

```lean
def discWeight (α : ℝ) (f : Form 1) (z : Fin 1 → ℂ) : ℂ :=
  ((-rhoBall 1 z) ^ α : ℝ) * conj (f {0} z)

theorem ip_dbar_disc (φ : Form 1) : ip (rhoBall 1) α (dbar φ) f =
    (Real.Gamma ((1 : ℕ) + α) / (2 ^ 1 * Real.pi ^ 1 * Real.Gamma α) : ℝ) *
      (2 * ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 (φ ∅) z)

theorem ip_dbar_disc_eq_zero_iff (hα : 0 < α) :
    (∀ φ : Form 1, (∀ J, IsTest (dom (rhoBall 1)) (φ J)) → ip (rhoBall 1) α (dbar φ) f = 0) ↔
      ∀ ψ, IsTest (dom (rhoBall 1)) ψ →
        ∫ z in dom (rhoBall 1), discWeight α f z * dzbar 0 ψ z = 0

theorem integrableOn_discWeight (hα : 0 < α) (hf : MemL2 (rhoBall 1) α f) :
    IntegrableOn (discWeight α f) (dom (rhoBall 1))

theorem mem_dom_disc {z : Fin 1 → ℂ} : z ∈ dom (rhoBall 1) ↔ z 0 ∈ Metric.ball (0 : ℂ) 1

theorem measurePreserving_disc : MeasurePreserving (fun z : Fin 1 → ℂ ↦ z 0) volume volume

theorem measurableEmbedding_disc : MeasurableEmbedding (fun z : Fin 1 → ℂ ↦ z 0)

theorem preimage_disc : (fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Metric.ball 0 1 = dom (rhoBall 1)

theorem const_apply_zero (z : Fin 1 → ℂ) : (fun _ ↦ z 0) = z

theorem isTest_disc {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball 0 1) :
    IsTest (dom (rhoBall 1)) fun z ↦ (ψ (z 0) : ℂ)

theorem dzbar_disc {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) (z : Fin 1 → ℂ) :
    dzbar 0 (fun z ↦ (ψ (z 0) : ℂ)) z =
      (lineDeriv ℝ ψ (z 0) 1 + Complex.I * lineDeriv ℝ ψ (z 0) Complex.I) / 2

theorem lineDeriv_eq_zero_of_notMem {ψ : ℂ → ℝ} (h : ContDiff ℝ ∞ ψ) {ζ v : ℂ}
    (hζ : ζ ∉ tsupport ψ) : lineDeriv ℝ ψ ζ v = 0

theorem integrable_lineDeriv_mul {W : ℂ → ℂ} (hW : IntegrableOn W (Metric.ball 0 1)) {ψ : ℂ → ℝ}
    (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : ℂ) :
    IntegrableOn (fun ζ ↦ lineDeriv ℝ ψ ζ v • W ζ) (Metric.ball 0 1)
```

### `Remarks/Remark4.lean`

```lean
theorem sum_choose_mul_ascPochhammer (a b : ℝ) (m : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose ij.1 : ℝ) *
      ((ascPochhammer ℝ ij.1).eval a * (ascPochhammer ℝ ij.2).eval b) =
        (ascPochhammer ℝ m).eval (a + b)

theorem ascPochhammer_eval_reflect (j : ℕ) (x : ℝ) :
    (ascPochhammer ℝ j).eval x = (-1) ^ j * (ascPochhammer ℝ j).eval (1 - x - j)

theorem jacobiAt_at_zero (m : ℕ) (α β : ℝ) :
    jacobiAt m α β 0 = (ascPochhammer ℝ m).eval (α + 1) / m.factorial

theorem jacobiAt_at_one (m : ℕ) (α β : ℝ) :
    jacobiAt m α β 1 = (-1) ^ m * (ascPochhammer ℝ m).eval (β + 1) / m.factorial

theorem remark4_jacobi_one (hα : 0 < α) {q : ℕ} (hq : q < n) :
    jacobiAt (n - q - 1) (α - 1) (-n) 0 =
      Real.Gamma (n + α - q - 1) / (Real.Gamma α * Real.Gamma (n - q))

theorem remark4_jacobi_neg_one (n q : ℕ) (α : ℝ) :
    jacobiAt (n - q - 1) (α - 1) (-n) 1 = jacobiAt (n - q - 1) α (-n) 1

theorem rhoBall_eq_bdot (z : Fin n → ℂ) : (rhoBall n z : ℂ) = bdot z z - 1

theorem norm_bdot_le (ζ z : Fin n → ℂ) :
    ‖bdot ζ z‖ ≤ 1 + (rhoBall n ζ + rhoBall n z) / 2

theorem re_one_sub_bdot_ge (ζ z : Fin n → ℂ) :
    -(rhoBall n ζ + rhoBall n z) / 2 ≤ (1 - bdot ζ z).re

theorem conj_bdot' (ζ z : Fin n → ℂ) : conj (bdot ζ z) = bdot z ζ

theorem remark4_absASq {ζ z : Fin n → ℂ} (h : 1 - bdot ζ z ≠ 0) :
    1 - absASq ζ z = (-rhoBall n z * ∑ j, ‖ζ j - z j‖ ^ 2 +
      ‖∑ j, conj (z j - ζ j) * z j‖ ^ 2) / ‖1 - bdot ζ z‖ ^ 2

theorem sq_norm_le_sum (w : Fin n → ℂ) : ‖w‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2

theorem norm_apply_le_one {z : Fin n → ℂ} (hz : rhoBall n z ≤ 0) (j : Fin n) : ‖z j‖ ≤ 1

theorem norm_wedge_le_mul {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {R T : ℝ} (ha : ∀ j, ‖a j‖ ≤ R)
    (hv : ∀ J, ‖v J‖ ≤ T) (hR : 0 ≤ R) (J : Finset (Fin n)) : ‖wedge a v J‖ ≤ n * (R * T)

theorem norm_contract_le_mul {a : Fin n → ℂ} {v : Finset (Fin n) → ℂ} {R T : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ R) (hv : ∀ J, ‖v J‖ ≤ T) (hR : 0 ≤ R) (J : Finset (Fin n)) :
    ‖contract a v J‖ ≤ n * (R * T)

theorem contract_basisForm_sum (a : Fin n → ℂ) (K : Finset (Fin n)) :
    contract a (basisForm K) = ∑ j ∈ K, (sgn j K * a j) • basisForm (K.erase j)

theorem sum_contract_basisForm_erase (z : Fin n → ℂ) (K : Finset (Fin n)) :
    ∑ j ∈ K, (sgn j K * z j) • contract z (basisForm (K.erase j)) = 0

theorem wedge_sum_right {ι : Type*} (s : Finset ι) (a : Fin n → ℂ)
    (V : ι → Finset (Fin n) → ℂ) : wedge a (∑ i ∈ s, V i) = ∑ i ∈ s, wedge a (V i)

theorem kernelInt_sub_kernelBdry (hα : 0 < α) {ζ z : Fin n → ℂ} (hA : 1 - bdot ζ z ≠ 0)
    (hz : rhoBall n z = 0) {q : ℕ} (hq : q < n) : ∃ c : ℂ, ∀ J, #J = q → ∀ I,
      kernelInt α J ζ z I = kernelBdry α J ζ z I + c * wedge (fun j ↦ conj (z j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) I

theorem exists_jacobiAt_sub_le (m : ℕ) (α β : ℝ) : ∃ L, 0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    |jacobiAt m α β t - jacobiAt m α β 1| ≤ L * (1 - t)

theorem remark4_comparable {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ p ∈ S,
      c * ‖p.1 - p.2‖ ^ 2 ≤ 1 - absASq p.1 p.2 ∧
        1 - absASq p.1 p.2 ≤ C * ‖p.1 - p.2‖ ^ 2

theorem kernelInt_bracket_eq (P₁ P₂ p : ℂ) (ζ z : Fin n → ℂ) (J : Finset (Fin n)) :
    ((1 - bdot ζ z) * P₁) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (rhoBall n z * P₂) • wedge (fun j ↦ conj (ζ j)) (basisForm J) +
      P₂ • wedge (fun j ↦ conj (z j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J))) =
    ((1 - bdot ζ z) * (P₁ - p)) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (rhoBall n z * (P₂ - p)) • wedge (fun j ↦ conj (ζ j)) (basisForm J) +
      (p * ∑ j, conj (z j - ζ j) * z j) • wedge (fun j ↦ conj (z j)) (basisForm J) +
      (-(p * rhoBall n z)) • wedge (fun j ↦ conj (z j - ζ j)) (basisForm J) +
      P₂ • wedge (fun j ↦ conj (z j - ζ j))
        (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)))

def kernelBracket (α : ℝ) (J : Finset (Fin n)) (ζ z : Fin n → ℂ) : Finset (Fin n) → ℂ :=
  ((1 - bdot ζ z) * (jacobiAt (n - #J - 1) (α - 1) (-n) (absASq ζ z) : ℝ)) •
      wedge (fun j ↦ conj (z j)) (basisForm J) +
    ((rhoBall n z : ℂ) * (jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ)) •
      wedge (fun j ↦ conj (ζ j)) (basisForm J) +
    ((jacobiAt (n - #J - 1) α (-n) (absASq ζ z) : ℝ) : ℂ) • wedge (fun j ↦ conj (z j))
      (wedge (fun j ↦ conj (ζ j)) (contract z (basisForm J)))

theorem exists_kernelBracket_le (α : ℝ) (J : Finset (Fin n))
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) :
    ∃ B, ∀ p ∈ S, ∀ I, ‖kernelBracket α J p.1 p.2 I‖ ≤ B * ‖p.1 - p.2‖

theorem exists_kernelInt_prefactor_le (α : ℝ) (J : Finset (Fin n))
    {S : Set ((Fin n → ℂ) × (Fin n → ℂ))} (hS : IsCompact S)
    (hS' : S ⊆ dom (rhoBall n) ×ˢ dom (rhoBall n)) : ∃ M, ∀ p ∈ S,
    ‖(((#J).factorial * Real.Gamma α * Real.Gamma (n - #J) / Real.Gamma (n + α) : ℝ) : ℂ) /
      ((1 - bdot p.1 p.2) ^ ((n + α - #J : ℝ) : ℂ) * (1 - bdot p.2 p.1) ^ (#J + 1))‖ ≤ M
```
