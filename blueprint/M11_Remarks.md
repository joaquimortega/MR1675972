# M11 Remarks: Remark 2 (p. 254) and Remark 4 (p. 260)

* Files: `CanonicalHomotopy/Remarks/TopDegree.lean`, `Radial.lean`, `RadialForm.lean`, `Sharp.lean`, `NotSurjective.lean`, `Disc.lean` (Remark 2), `Remark4.lean`;
  `Remarks.lean` imports them.
* Provides: `remark2_sharp`, `remark2_kernel_disc`, `remark2_not_surjective`, `remark4_jacobi_one`, `remark4_jacobi_neg_one`, `remark4_boundary`, `remark4_absASq`,
  `remark4_comparable`, `remark4_singularity`, `remark4_disc`, `remark4_disc_operator`.
* Depends on: M01, M02 and the ball metric (interface in `Stub/F.lean`), `prop31`, `DDbar/Smooth.lean`; Tau Ceti (hypergeometric equation, Weyl's lemma). No Theorem 2.2, no Theorem 5.x.
* **Status: every declaration of these files is proved**, from the interface just listed, which is `sorry`ed on this branch. Built against
  the modules `Fibre`, `Adjoint` of author A (commit 37030af) instead of the stub, these theorems use only the axioms propext, Classical.choice, Quot.sound. This document records the proofs.

Notation: s = |z|² = `1 + rhoBall n z`, r = 1-s, D = 𝔹, dλ Lebesgue measure, q = #Q, `basisForm Q` = dz̄_Q.

## Overview; differences from the paper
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

Checks made before the proofs. N-37: exact, on the coefficients of the series, for n ≤ 3, all q, α = 1/3, 3/4. Remark 4: Jacobi values exact; tangential equality of the kernels
to 4·10^{-15} for n ≤ 3; n = 1: k·α(1-ζ̄z)^α(z-ζ) = 1; k·|ζ-z|^{2n-1} bounded near the diagonal for n = 2, 3.

# 1. Remark 2
## 1.1 `TopDegree.lean`
`formInner_top`: if v_J = 0 for all J ≠ {1..n}, or w has this property, then ⟨v,w⟩_G = det G·v_{1..n}conj(w_{1..n}): only I = J = {1..n} contributes, and the minor is det G
(`Matrix.det_submatrix_equiv_self`). `density_top`: for forms of top degree the density is 2ⁿr^αf conj g, since det Ω⁻¹·det Ω = 1 (det Ω ≠ 0 by `posDef_omegaMatrix`).

## 1.2 `Radial.lean`: the function F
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

## 1.3 `RadialForm.lean`: the form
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

## 1.4 `Sharp.lean`: Prop. 3.4 is false for 0<α<1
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

## 1.5 `NotSurjective.lean`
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

## 1.6 What is not formalized
"(3.7) holds iff the image of ∂̄: L²_{ℓ,ω} → 𝒦_α is dense in 𝒦_α" (completeness of ω, density of test forms in the graph norms). It is not used elsewhere. Granting it, `remark2_sharp` says that the
image is not dense when 0<α<1. For α = 1 the image is dense and, by `remark2_not_surjective`, not closed.

## 1.7 `Disc.lean`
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

# 2. Remark 4 (`Remark4.lean`)
Notation A = 1-ζ̄·z = `1 - bdot ζ z`, |a|² = `absASq ζ z`, P_1(t) = `jacobiAt (n-q-1) (α-1) (-n) t`, P_2(t) = `jacobiAt (n-q-1) α (-n) t`, q = #J. t = 0 is the argument 1 and t = 1 the argument -1.

**Jacobi values.** `sum_choose_mul_ascPochhammer`: ΣC(m,k)(a)_k(b)_{m-k} = (a+b)_m, by induction on m (`Finset.sum_antidiagonal_choose_succ_mul`; (a+k)+(b+l) = a+b+m).
`ascPochhammer_eval_reflect`: (x)_j = (-1)^j(1-x-j)_j. `jacobiAt_at_zero`: P^{α,β}_m(1) = (α+1)_m/m!, only k = 0 survives.
`jacobiAt_at_one`: P^{α,β}_m(-1) = (-1)^m(β+1)_m/m!: (α+k+1)_{m-k} = (-1)^{m-k}(-α-m)_{m-k}, then Vandermonde with a = α+β+m+1, b = -α-m. It does not depend on α, so
`remark4_jacobi_neg_one`: P_1(1) = P_2(1). `remark4_jacobi_one`: P_1(0) = (α)_{n-q-1}/(n-q-1)! = Γ(n+α-q-1)/(Γ(α)Γ(n-q)).

**Elementary estimates.** `norm_bdot_le`: |ζ̄·z| ≤ (|ζ|²+|z|²)/2. `re_one_sub_bdot_ge`: Re A ≥ (r(ζ)+r(z))/2; so A ≠ 0 if one point is in 𝔹 and the other in the closed ball, and the powers A^s are continuous
there. `norm_wedge_le_mul`, `norm_contract_le_mul`: a sum of at most n terms.

**`remark4_boundary`**: |ζ|<1, |z| = 1 ⇒ ω∧k_{(5.3)} = ω∧k_{(5.2)} as forms in dz̄. *Proof.* For |z| = 1, |a|² = 0 and the second term in the bracket of (5.3) is 0. As A^{n+α-q} = A·A^{α+n-q-1}, the value P_1(0) gives
(`kernelInt_sub_kernelBdry`) k_{(5.3)} = k_{(5.2)} + c_q·z̄∧(ζ̄∧(z⌟dζ_J)), with c_q depending only on q = #J. Now form Σ_{j∈K}sgn(j,K)z_j(·)_{K∖j}: all K∖j have the same degree, and
Σ_{j∈K}sgn(j,K)z_j z⌟dζ_{K∖j} = z⌟(z⌟dζ_K) = 0 (`sum_contract_basisForm_erase`).

**`remark4_absASq`**: for A ≠ 0, 1-|a|² = (r(z)Σ|ζ_j-z_j|² + |Σconj(z_j-ζ_j)z_j|²)/|A|². *Proof.* Expand |A|² - r(ζ)r(z), with Σconj(z_j-ζ_j)z_j = |z|²-ζ̄·z.

**`remark4_comparable`**: S ⊂ 𝔹×𝔹 compact ⇒ c|ζ-z|² ≤ 1-|a|² ≤ C|ζ-z|² on S (sup norm). *Proof.* r(z) ≥ δ>0 on S (`IsCompact.exists_forall_le'`), so δ/2 ≤ |A| ≤ 2. Let d = |ζ-z|; d² ≤ Σ|ζ_j-z_j|² ≤ nd² and
|Σconj(z_j-ζ_j)z_j| ≤ nd. So c = δ/4, C = (n+n²+1)/(δ/2)². The upper bound alone (the paper) does not bound the kernel.

**`remark4_singularity`**: J ≠ {1..n}, S compact ⇒ |k_I| ≤ C/|ζ-z|^{2n-1} on S. *Proof.* k = G·(1-|a|²)^{-n}·V, V the bracket (`kernelBracket`).
(1) G = c/(A^{n+α-q}(1-z̄ζ)^{q+1}) is continuous on S, so |G| ≤ M (`exists_kernelInt_prefactor_le`).
(2) |V| ≤ B d (`exists_kernelBracket_le`). Let p = P_1(1) = P_2(1). `exists_jacobiAt_sub_le`: |P_i(t)-p| ≤ L_i(1-t) on [0,1] (|t^k-1| ≤ k(1-t)). `kernelInt_bracket_eq`, with e = dζ_J, ρ = -r(z), δ̄ = z̄-ζ̄:
  V = A(P_1-p)z̄∧e + ρ(P_2-p)ζ̄∧e + p(Σδ̄_jz_j)z̄∧e - pρδ̄∧e + P_2δ̄∧(ζ̄∧(z⌟e)),
because A+ρ = |z|²-ζ̄·z = Σδ̄_jz_j, ζ̄∧e = z̄∧e-δ̄∧e and ζ̄∧ζ̄∧ = 0. The first two terms are O(1-|a|²) = O(d²) ≤ O(d) as d ≤ 2, the others O(d).
(3) If d>0: |k| ≤ M(cd²)^{-n}Bd. If d = 0 then V = 0, and the right side is C/0 = 0 (n ≥ 1 because J ≠ {1..n}).

**`remark4_disc`**, n = 1, ζ, z in the disc: `kernelInt α ∅ ζ z` has the single coefficient (dζ) 1/(α(1-ζ̄z)^α(z-ζ)). *Proof.* P_1 = P_2 = 1, z⌟1 = 0, Γ(1+α) = αΓ(α). V = Az̄+ρζ̄ = z̄-ζ̄ and
(1-|a|²)A(1-z̄ζ) = |z-ζ|². At ζ = z both sides are 0 in Lean.

**`remark4_disc_operator`**: K_α(f dζ̄)(z) = (1/π)∫(1-|ζ|²)^αf(ζ)/((1-ζ̄z)^α(z-ζ))dλ. *Proof.* `density_top` and the constant Γ(1+α)/(2πΓ(α)) = α/(2π) of `ip`. (As α → 0 this is the Cauchy transform, of the right sign.)

## NOTEBOOK candidates
* p. 254, N-37: confirmed independently and proved. Bounds of F by the energy estimate of 1.2 instead of the connection formula.
* p. 254–255: non-surjectivity of ∂̄: L²_{ℓ,ω} → 𝒦_α has a proof with one family of radial test functions (1.5), without g ⊥ h̄. The case α = 1 is included.
* p. 261, N-65: lower bound needed; explicit constant c = δ/4 with δ = min_S r(z).
* p. 261, N-66: corrected kernel for n = 1 proved, also as an operator.

## Requests
* Coordinator: add `CanonicalHomotopy.Remarks` to the root; stub as in M10.
* A: `dbarRho_rhoBall`, `betaMatrix_rhoBall`, `isDefining_rhoBall`, `formInner_one`, `density_eq`, `aestronglyMeasurable_density`, `integrableOn_rpow`, `MemL2.of_bounded`, `prop31`.
