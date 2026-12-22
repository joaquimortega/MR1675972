# M03 HilbertComplex: the canonical homotopy operator

* Files: `CanonicalHomotopy/HilbertComplex/{Abstract,Dictionary,Canonical}.lean`; `HilbertComplex.lean` imports them.
* Depends on: `Defs.lean`, M02 (`Adjoint`). Nothing about ρ is used except through M02.
* Provides (pinned): `exists_isCanonical`, `IsCanonical.ae_eq`, `homotopy`, `prop37`, `eq36`. Also `exists_isProj`, `IsProj.ae_eq`,
  `exists_isCanonical_le` (K_α is bounded), `IsProj.congr_ae`, `IsCanonical.congr_ae`, `IsCanonicalAdj`, `IsGreen` (the operator E_α) and
  both identities of (3.6).
* **Status: no `sorry` in these files.** What is still open is only in M02 (list in section 4). This document records the proofs.

## Overview; differences from the paper
1. All degrees are treated together. "K_α = 0 on functions" and "the image of ∂̄ is 𝒦_α in positive degree" become statements about the
   closed subspace S = {forms without component of degree 0} of L²_α: the range of ∂̄ is 𝒦_α ∩ S, and K_αf solves ∂̄u = P_𝒦P_S f.
2. K_α is bounded by the closed graph theorem, from the hypothesis `Solvable` (existence only, no estimate). The paper takes boundedness from
   Theorem 2.2.
3. (3.6) is proved ("by similar arguments" in the paper), including the second identity, which is not pinned.
4. The Hilbert space argument is separated from the forms: section 1 is abstract, section 2 translates, section 3 states the results.

Notation: H = `L2 ρ α`; `ip` and `formInner` are linear in the *first* variable, Mathlib's `⟪·,·⟫_ℂ` in the *second*; the bridge is
`inner_toL2 hρ hα hg hf : ⟪hg.toL2 hρ, hf.toL2 hρ⟫_ℂ = ip ρ α f g`.

## 1. `Abstract.lean` (namespace `CH.HilbertComplex`)
H is a complex Hilbert space, Γ ⊆ H×H a subspace, N, S ⊆ H subspaces with orthogonal projections P_N, P_S (`Submodule.starProjection`).
Hypotheses, collected in the structure `IsCanon Γ N S K` together with the defining properties of K:
(h0) f ∈ N ⇔ (f,0) ∈ Γ; (h1) (u,f) ∈ Γ ⇒ f ∈ N∩S; (h3) P_S N ⊆ N; (K1) Kf ∈ N^⊥; (K2) (Kf, P_NP_Sf) ∈ Γ.
Existence uses also: Γ closed, and (h2) f ∈ N∩S ⇒ ∃u, (u,f) ∈ Γ.

**`proj_comm`**: P_NP_S = P_SP_N. *Proof.* P_SP_Nf ∈ N by (h3). For m ∈ N, ⟨P_Sf - P_SP_Nf, m⟩ = ⟨f - P_Nf, P_Sm⟩ = 0 since P_Sm ∈ N. So P_SP_Nf is the
projection of P_Sf on N (`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`).

**`exists_canonical`**: there is a bounded K with (K1), (K2). *Proof.* N is closed (preimage of Γ under f ↦ (f,0)), S is closed (S = S^⊥⊥), so
E = Γ ∩ (N^⊥×H) and N∩S are complete. T: E → N∩S, (u,f) ↦ f, is well defined by (h1) and bounded. It is injective: if f = 0 then u ∈ N by (h0),
and u ∈ N^⊥, so u = 0. It is onto: take u from (h2); (u - P_Nu, f) = (u,f) - (P_Nu,0) ∈ E. By the open mapping theorem
(`ContinuousLinearEquiv.ofBijective`) T⁻¹ is bounded. By `proj_comm`, P_NP_Sf ∈ N∩S for all f, and K = pr₁∘T⁻¹∘(P_NP_S).

**`IsCanon.eq_of_mem`** (uniqueness): u ∈ N^⊥, (u,P_NP_Sf) ∈ Γ ⇒ u = Kf. *Proof.* (u-Kf,0) ∈ Γ, so u - Kf ∈ N ∩ N^⊥.

**`apply_eq_zero`**: f ∈ N^⊥ ⇒ Kf = 0. *Proof.* P_NP_Sf = P_SP_Nf = 0; use uniqueness with u = 0. In the same way P_Sf = 0 ⇒ Kf = 0.

**`apply_of_mem`** (homotopy formula): (a,b) ∈ Γ ⇒ Kb = a - P_Na. *Proof.* b ∈ N∩S, so P_NP_Sb = b, and (a-P_Na, b) ∈ Γ; uniqueness.

**`IsAdj Γ f g`** (g = d*f): ⟨g,a⟩ = ⟨f,b⟩ for all (a,b) ∈ Γ.

**`isAdj_adjoint`** (Proposition 3.7): d*K*f = f - P_Nf. *Proof.* For (a,b) ∈ Γ: ⟨K*f,b⟩ = ⟨f,Kb⟩ = ⟨f,a-P_Na⟩ = ⟨f-P_Nf,a⟩.

**`adjoint_mem`**: K*f ∈ N∩S. *Proof.* If g ∈ N^⊥, ⟨g,K*f⟩ = ⟨Kg,f⟩ = 0, so K*f ∈ N^⊥⊥ = N; for g ∈ S^⊥, Kg = 0 as well, so K*f ∈ S^⊥⊥ = S.

**`isAdj_zero`**: f ∈ N^⊥ ⇒ d*f = 0, because b ∈ N for (a,b) ∈ Γ. **`mem_orthogonal_of_isAdj`**: d*f ∈ N^⊥, taking (m,0) ∈ Γ, m ∈ N.

**`box_green`**: for e = KK*f + K*Kf: d*e = Kf and (e,K*f) ∈ Γ. *Proof.* d*KK*f = 0 by `isAdj_zero`; d*K*Kf = Kf - P_NKf = Kf. Next
(KK*f, P_NP_SK*f) ∈ Γ and P_NP_SK*f = K*f by `adjoint_mem`; and (K*Kf,0) ∈ Γ. Add. With (K2) and Prop 3.7, d d*e + d*d e = P_NP_Sf + f - P_Nf.

**`green_box`**: if a = d*f, (f,b) ∈ Γ, (a,c) ∈ Γ, h = d*b, then (KK*+K*K)(c+h) = f - P_N(f-P_Sf). *Proof.*
* K(c+h) = a: Kc = a - P_Na = a as a ∈ N^⊥; Kh = 0 as h ∈ N^⊥.
* K*c = 0: ⟨K*c,g⟩ = ⟨c,Kg⟩ = 0 as c ∈ N.
* K*h = b: ⟨K*h,g⟩ = ⟨h,Kg⟩ = ⟨b,P_NP_Sg⟩ = ⟨P_SP_Nb,g⟩ = ⟨b,g⟩.
* K*a = P_NP_Sf: ⟨a,Kg⟩ = ⟨f,P_NP_Sg⟩ = ⟨f,P_SP_Ng⟩ = ⟨P_NP_Sf,g⟩.

So the left side is Kb + K*a = f - P_Nf + P_NP_Sf.

## 2. `Dictionary.lean`
**`graphL2 hρ α`** = {(U,F) : ⟨[∂̄*_αg],U⟩ = ⟨[g],F⟩ for all test forms g}. It is a subspace, and closed as an intersection of closed sets
(`isClosed_graphL2`). **`mem_graphL2_iff`**: ([u],[f]) ∈ graphL2 ⇔ `IsWeakDbar (dom ρ) u f`; this is `isWeakDbar_iff_ip` of M02 and `inner_toL2`.
Defining the graph by test forms makes it closed with no approximation argument.

**`kerL2`** = {F : (F,0) ∈ graphL2} (closed; `mem_kerL2` is `Iff.rfl`). **`functionsL2`** = classes of forms f with `IsDegree 0 f`; S = `functionsL2ᗮ`.
The instances `hasOrthogonalProjection_kerL2`, `hasOrthogonalProjection_functionsL2` are given explicitly, since inference times out.
`toL2_congr`, `toL2_zero`: technical, `toL2` depends on a proof.

**`mem_functionsL2_orthogonal_iff`**: [f] ∈ S ⇔ f_∅ = 0 a.e. in D. *Proof.* ⇒: test with f₀ = `degPart 0 f`: 0 = (f,f₀) = (f₀,f₀) (`ip_degPart_left`), so f₀ = 0 a.e.
(`ae_eq_zero_of_ip_self`). ⇐: for g of degree 0, (f,g) = (f₀,g) = (0,g) = 0.

**`starProjection_functionsL2_orthogonal`**: P_S[f] = [f-f₀]. *Proof.* f - f₀ ∈ S by the previous lemma and f₀ ∈ functionsL2 ⊆ S^⊥.

**Dictionary** (each by `exists_rep` for ⇒ and by inspection for ⇐): `isClosedL2_iff` (f ∈ 𝒦_α ⇔ [f] ∈ N), `isCoclosedL2_iff` (⇔ [f] ∈ N^⊥), `isProj_iff`
([p] = P_N[f]; `Submodule.eq_starProjection_of_mem_orthogonal`, `Submodule.sub_starProjection_mem_orthogonal`), `isAdjointDbar_iff` (⇔ `IsAdj`).

**`proj_mem_kerL2`** is (h3): if ∂̄f = 0 then ∂̄f₀ = 0, by `IsWeakDbar.degPart` with q = 0 and degPart 1 0 = 0; so f - f₀ ∈ 𝒦_α.

**`mem_inf_of_mem_graphL2`** is (h1): ∂̄f = ∂̄²u = 0 (`IsWeakDbar.isWeakDbar_zero`) and f_∅ = 0 a.e. (`IsWeakDbar.empty_ae_eq_zero`: the sum over j ∈ ∅ is empty).

**`toL2_eq_sum_degPart`**: [f] = Σ_{q≤n}[f_q]. *Proof.* Induction on m for the partial sums (the membership proof is carried in an existential), then `sum_degPart`.

**`exists_mem_graphL2`** is (h2): for f ∈ 𝒦_α with f₀ = 0 a.e., `Solvable` gives u_{q+1} ∈ L²_α with ∂̄u_{q+1} = f_{q+1} (f_{q+1} is closed by
`IsWeakDbar.degPart`); for q = 0 take U = 0, as [f₀] = 0. Sum, since the graph is a subspace.

**`exists_isCanon`**: section 1 applies. **`isCanonical_iff`**: for f_∅ = 0, `IsCanonical ρ α f u` ⇔ [u] = K[f]. *Proof.* P_S[f] = [f]. ⇒: p is P_N[f] by
`isProj_iff`; use `eq_of_mem`. ⇐: take a representative p of P_N[f].

## 3. `Canonical.lean`
**`*.congr_ae`**: the predicates do not change on null sets (`IsWeakDbar.congr_ae`, `ip_congr_ae`, `MemL2.congr_ae`). `IsCanonical.congr_ae` needs f'_∅ = 0 exactly.

**`exists_isProj`, `IsProj.ae_eq`**: from `isProj_iff`; no solvability. **`ae_eq_zero_of_isClosedL2_of_isCoclosedL2`**: f ∈ 𝒦_α ∩ 𝒦_α^⊥ ⇒ (f,f) = 0 ⇒ f = 0 a.e.

**`exists_isCanonical`**: a representative of K[f]. **`exists_isCanonical_le`**: ∃C ∀f,u: ‖u‖_α ≤ C‖f‖_α, with C = ‖K‖.

**`IsCanonical.ae_eq`** (without solvability). ∂̄u = p, ∂̄v = p' and p = p' a.e.; so ∂̄(u-v) = 0 (`IsWeakDbar.sub`, which needs local integrability:
`MemL2.locallyIntegrableOn`), u - v ∈ 𝒦_α ∩ 𝒦_α^⊥.

**`homotopy`** (1.3) (without solvability). Data: g = ∂̄f, p = P(f₀), v = K_αg, w = K_α(f-f₀); claim ∂̄w = f - p - v. *Proof.* g is closed (∂̄²=0), hence is its own
projection and ∂̄v = g. Let p' be the projection of f - f₀, so ∂̄w = p'. X = f - p - v - p' satisfies ∂̄X = g - 0 - g - 0 = 0. And
X = (f-f₀-p') + (f₀-p) - v is a sum of three elements of 𝒦_α^⊥. So X = 0 a.e. and ∂̄w = p' = f - p - v a.e. The formula for f₀ is not
used: this is `homotopy_of_sub`, and the pinned `homotopy` is its case f₀ = component of degree 0.

**`IsCanonicalAdj ρ α f v`** (v = K*_αf): f, v ∈ L²_α, v_∅ = 0 and (u,f) = (g,v) whenever u = K_αg. `exists_isCanonicalAdj_toL2`: a representative of K*[f] with
v_∅ = 0 exactly, by `exists_rep_of_mem_orthogonal` (replace v by v - v₀; allowed as K*[f] ∈ S). `IsCanonicalAdj.toL2_eq`: [v] = K*[f]; if v, v' are two values, test with
g = v - v' (g_∅ = 0): (v-v',v) = (K_αg,f) = (v-v',v'), so v = v'. `IsCanonicalAdj.isClosedL2`: ∂̄K*_αf = 0.

**`prop37`**: `exists_isCanonicalAdj_toL2` and `isAdj_adjoint` through `isAdjointDbar_iff`. Here p is the projection of f on 𝒦_α, which is ∂̄K_αf in positive degree and P_αf
on functions, so this is (3.5).

**`IsGreen ρ α f e`**: e = K_αK*_αf + K*_αK_αf with K_α applied to f - f₀. `map_sub_degPart`: K[f-f₀] = K[f]. `exists_isGreen`, `IsGreen.toL2_eq`: [e] = KK*[f]+K*K[f].

**`IsGreen.box_eq`** ((3.6), first line): a = K[f], b = K*[f], c = P_NP_S[f], d = f - p - c. By `box_green`, a = ∂̄*e, b = ∂̄e; ∂̄a = c by (K2); d = ∂̄*b by Prop 3.7, since
[d] = [f] - P_N[f₀] - P_N[f-f₀] = [f] - P_N[f]. **`eq36`** follows. **`IsGreen.of_box`** ((3.6), second line): `green_box`, with P_N(f-P_Sf) = [p].

## 4. Statements used from M02 and still `sorry` there
`isWeakDbar_iff_ip`, `isTest_dbarStar`, `MemL2.of_isTest`, `MemL2.locallyIntegrableOn`, `IsWeakDbar.sub`, `IsWeakDbar.congr_ae`, `IsWeakDbar.degPart`,
`IsWeakDbar.isWeakDbar_zero`, `IsWeakDbar.empty_ae_eq_zero`. This list was computed from the proof terms. They must be proved without using M03.

## 5. Lean statements
The pinned ones are verbatim those of `Statements.lean`. The main others:
```lean
theorem exists_isProj (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) : ∃ p, IsProj ρ α f p
theorem exists_isCanonical_le (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) :
    ∃ C, ∀ f u, IsCanonical ρ α f u → √(ip ρ α u u).re ≤ C * √(ip ρ α f f).re
theorem IsGreen.of_box (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    {a b c d e f₀ p : Form n} (ha : IsAdjointDbar ρ α f a) (hb : IsWeakDbar (dom ρ) f b)
    (hc : IsWeakDbar (dom ρ) a c) (hd : IsAdjointDbar ρ α b d) (hc' : MemL2 ρ α c)
    (he : IsGreen ρ α (c + d) e) (h₀ : f₀ = fun J ↦ if J = ∅ then f ∅ else 0)
    (hp : IsProj ρ α f₀ p) (J : Finset (Fin n)) : e J =ᵐ[volume.restrict (dom ρ)] (f - p) J
```

## 6. NOTEBOOK candidates
* p. 253, proof of Prop 3.6: printed "(∂̄*_{α'}φ,g)_{α'} = 0 for α' ≥ 1"; should be "= (φ,∂̄g)_{α'}". Otherwise it contradicts the statement. (Concerns M02.)
* p. 253, proof of Prop 3.7: "If f is a function, then the equality is just (1.3)". For a function (1.3) reads K_α∂̄f = f - P_αf and needs f ∈ Dom ∂̄, while (3.5) is
  ∂̄*_αK*_αf = f - P_αf for all f ∈ L²_α. The duality computation of the same proof covers functions as well: (K*f,∂̄g) = (f,K∂̄g) = (f,g-Pg) = (f-Pf,g).
* p. 254, (3.6): only "by similar arguments". Proof here: `box_green`, `green_box`. The second identity uses that K* vanishes on 𝒦_α, because the range of K is in 𝒦_α^⊥.
* p. 254, after (3.6): printed "K_b^*, □_b and E_b^*" and "f - P_b - S_b"; should be E_b and f - P_bf - S_bf (checked on the scan).

## 7. Requests
None for new declarations. M02 must keep the names of section 4.
