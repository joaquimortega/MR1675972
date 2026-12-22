# M03. The canonical homotopy operator

Paper: §1 (formula (1.3)) and §3 (Proposition 3.7, formula (3.6)).

## Contents

0. Notation and the idea
1. The abstract Hilbert complex (`HilbertComplex/Abstract.lean`)
2. The `∂̄` complex as a Hilbert complex (`HilbertComplex/Dictionary.lean`)
3. The results for forms (`HilbertComplex/Canonical.lean`)
6. NOTEBOOK candidates

## Lean files

All files are in `CanonicalHomotopy/`. All statements are proved, without `sorry`.

| File | Contents |
|---|---|
| `HilbertComplex/Abstract.lean` | the canonical operator of a closed operator `d` with `d² = 0` on a Hilbert space |
| `HilbertComplex/Dictionary.lean` | the graph of `∂̄` in `L²_α`; translation of the predicates on forms |
| `HilbertComplex/Canonical.lean` | `K_α`, `K*_α`, the homotopy relation, `E_α` |
| `HilbertComplex.lean` | imports the three |

## Dependencies

| File | Imports |
|---|---|
| `HilbertComplex/Abstract.lean` | Mathlib only |
| `HilbertComplex/Dictionary.lean` | `Adjoint.lean` (M02), `HilbertComplex/Abstract.lean` |
| `HilbertComplex/Canonical.lean` | `HilbertComplex/Dictionary.lean` |

Used from `Defs.lean`: the predicates `IsClosedL2`, `IsCoclosedL2`, `IsProj`, `IsCanonical`,
`IsAdjointDbar`, `Solvable`, `IsCanonicalAdj`, `IsGreen`. Used from M02: the Hilbert space `L2 ρ α`, `MemL2.toL2`, `exists_rep`,
`inner_toL2`, `isWeakDbar_iff_ip`, `isTest_dbarStar`, `MemL2.of_isTest`, and the rules for
`IsWeakDbar` and `ip`. Nothing about `ρ` is used except through M02.

## Main theorems

| Lean | File | Paper |
|---|---|---|
| `exists_isProj`, `IsProj.ae_eq` | `HilbertComplex/Canonical.lean` | the projection on `𝒦_α` |
| `exists_isCanonical`, `IsCanonical.ae_eq` | `HilbertComplex/Canonical.lean` | existence and uniqueness of `K_α` |
| `homotopy` | `HilbertComplex/Canonical.lean` | (1.3) |
| `prop37` | `HilbertComplex/Canonical.lean` | Proposition 3.7, (3.5) |
| `exists_isGreen` | `HilbertComplex/Canonical.lean` | `E_α` is defined on `L²_α` |
| `IsGreen.box_eq`, `IsGreen.of_box` | `HilbertComplex/Canonical.lean` | (3.6): `□_α E_α f = f - P_α f` and `E_α □_α f = f - P_α f` |

## 0. Notation and the idea

`H = L2 ρ α`. `ip` and `formInner` are linear in the first variable, Mathlib's `⟪·,·⟫_ℂ` in the
second. The bridge is `inner_toL2` of M02.

All degrees are treated together. Let `N` be the closed forms, `S` the forms without component of
degree 0. Then the range of `∂̄` is `N ∩ S`, and `K_α f` is the solution of
`∂̄u = P_N P_S f` orthogonal to `N`. `K_α` is bounded by the closed graph theorem, from the
hypothesis `Solvable` (existence of solutions, no estimate).

```lean
def IsProj (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f p : Form n) : Prop :=
  MemL2 ρ α f ∧ IsClosedL2 ρ α p ∧ IsCoclosedL2 ρ α (f - p)
```

```lean
def IsCanonical (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f u : Form n) : Prop :=
  f ∅ = 0 ∧ IsCoclosedL2 ρ α u ∧ ∃ p, IsProj ρ α f p ∧ IsWeakDbar (dom ρ) u p
```

```lean
def IsAdjointDbar (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f g : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α g ∧ ∀ u v, MemL2 ρ α u → MemL2 ρ α v →
    IsWeakDbar (dom ρ) u v → ip ρ α u g = ip ρ α v f
```

```lean
def Solvable (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) : Prop :=
  ∀ q, ∀ f, IsDegree (q + 1) f → IsClosedL2 ρ α f →
    ∃ u, IsDegree q u ∧ MemL2 ρ α u ∧ IsWeakDbar (dom ρ) u f
```

## 1. `HilbertComplex/Abstract.lean` (namespace CH.HilbertComplex)

`H` is a complex Hilbert space, `Γ ⊆ H × H` a subspace (the graph of `d`), `N, S ⊆ H` subspaces
with orthogonal projections `P_N`, `P_S`.

```lean
structure IsCanon (Γ : Submodule ℂ (H × H)) (N S : Submodule ℂ H) [N.HasOrthogonalProjection]
    [S.HasOrthogonalProjection] (K : H →L[ℂ] H) : Prop where
  mem_ker : ∀ f, f ∈ N ↔ (f, 0) ∈ Γ
  mem_inf : ∀ u f, (u, f) ∈ Γ → f ∈ N ⊓ S
  proj_mem : ∀ m ∈ N, S.starProjection m ∈ N
  mem_orthogonal : ∀ f, K f ∈ Nᗮ
  mem_graph : ∀ f, (K f, N.starProjection (S.starProjection f)) ∈ Γ
```

The fields are: (h0) `f ∈ N` if and only if `(f,0) ∈ Γ`; (h1) `(u,f) ∈ Γ` implies `f ∈ N∩S`;
(h3) `P_S N ⊆ N`; (K1) `Kf ∈ N^⊥`; (K2) `(Kf, P_N P_S f) ∈ Γ`.

### 1.1 The projections commute

```lean
theorem proj_comm (h3 : ∀ m ∈ N, S.starProjection m ∈ N) (f : H) :
    N.starProjection (S.starProjection f) = S.starProjection (N.starProjection f)
```

*Proof.* `P_S P_N f ∈ N` by (h3). For `m ∈ N`,
`⟨P_S f − P_S P_N f, m⟩ = ⟨f − P_N f, P_S m⟩ = 0`, since `P_S m ∈ N`. So `P_S P_N f` is the
projection of `P_S f` on `N`. □

### 1.2 Existence and boundedness

```lean
theorem exists_canonical (hΓ : IsClosed (Γ : Set (H × H))) (hN : ∀ f, f ∈ N ↔ (f, 0) ∈ Γ)
    (h1 : ∀ u f, (u, f) ∈ Γ → f ∈ N ⊓ S) (h2 : ∀ f ∈ N ⊓ S, ∃ u, (u, f) ∈ Γ)
    (h3 : ∀ m ∈ N, S.starProjection m ∈ N) :
    ∃ K : H →L[ℂ] H, ∀ f, K f ∈ Nᗮ ∧ (K f, N.starProjection (S.starProjection f)) ∈ Γ
```

*Proof.* `N` is closed, as the preimage of `Γ` under `f ↦ (f,0)`. `S` is closed, since the
hypothesis of orthogonal projection gives `S = S^⊥⊥`. So `E = Γ ∩ (N^⊥ × H)` and `N ∩ S` are
complete. The map `T : E → N∩S`, `(u,f) ↦ f`, is well defined by (h1) and bounded. It is
injective: if `f = 0` then `u ∈ N` by (h0), and `u ∈ N^⊥`, so `u = 0`. It is onto: take `u` from
(h2); then `(u − P_N u, f) = (u,f) − (P_N u, 0)` lies in `E`. By the open mapping theorem `T⁻¹` is
bounded. By `proj_comm`, `P_N P_S f ∈ N∩S` for all `f`. Put `K f` = first component of
`T⁻¹(P_N P_S f)`. □

### 1.3 Properties of `K`

```lean
theorem eq_of_mem (hK : IsCanon Γ N S K) (hu : u ∈ Nᗮ)
    (h : (u, N.starProjection (S.starProjection f)) ∈ Γ) : u = K f
```

*Proof.* `(u − Kf, 0) ∈ Γ`, so `u − Kf ∈ N ∩ N^⊥`. □

```lean
theorem apply_eq_zero (hK : IsCanon Γ N S K) (hf : f ∈ Nᗮ) : K f = 0
```

*Proof.* `P_N P_S f = P_S P_N f = 0`. Use uniqueness with `u = 0`. □

```lean
theorem apply_of_mem (hK : IsCanon Γ N S K) (h : (a, b) ∈ Γ) :
    K b = a - N.starProjection a
```

*Proof.* `b ∈ N∩S`, so `P_N P_S b = b`, and `(a − P_N a, b) ∈ Γ`. Use uniqueness. This is the
homotopy formula. □

The adjoint `d*` is described by its graph:

```lean
def IsAdj (Γ : Submodule ℂ (H × H)) (f g : H) : Prop :=
  ∀ a b, (a, b) ∈ Γ → ⟪g, a⟫_ℂ = ⟪f, b⟫_ℂ
```

```lean
theorem isAdj_adjoint (hK : IsCanon Γ N S K) (f : H) :
    IsAdj Γ (K.adjoint f) (f - N.starProjection f)
```

*Proof.* For `(a,b) ∈ Γ`: `⟨K*f, b⟩ = ⟨f, Kb⟩ = ⟨f, a − P_N a⟩ = ⟨f − P_N f, a⟩`. □

```lean
theorem adjoint_mem (hK : IsCanon Γ N S K) (f : H) : K.adjoint f ∈ N ⊓ S
```

*Proof.* If `g ∈ N^⊥`, then `⟨g, K*f⟩ = ⟨Kg, f⟩ = 0`; so `K*f ∈ N^⊥⊥ = N`. If `g ∈ S^⊥`, then
`P_S g = 0`, so `Kg = 0` by uniqueness; so `K*f ∈ S^⊥⊥ = S`. □

```lean
theorem isAdj_zero (hK : IsCanon Γ N S K) (hf : f ∈ Nᗮ) : IsAdj Γ f 0
```

*Proof.* For `(a,b) ∈ Γ` one has `b ∈ N`, so `⟨f, b⟩ = 0`. □

```lean
theorem mem_orthogonal_of_isAdj (hK : IsCanon Γ N S K) (h : IsAdj Γ f a) : a ∈ Nᗮ
```

*Proof.* Test with `(m, 0) ∈ Γ`, `m ∈ N`. □

### 1.4 The two identities of (3.6)

```lean
theorem box_green (hK : IsCanon Γ N S K) (f : H) :
    IsAdj Γ (K (K.adjoint f) + K.adjoint (K f)) (K f) ∧
      (K (K.adjoint f) + K.adjoint (K f), K.adjoint f) ∈ Γ
```

*Proof.* Put `e = KK*f + K*Kf`. First, `d*KK*f = 0` by `isAdj_zero`, and
`d*K*Kf = Kf − P_N Kf = Kf` by `isAdj_adjoint`. So `d*e = Kf`. Second, `(KK*f, P_N P_S K*f) ∈ Γ`
and `P_N P_S K*f = K*f` by `adjoint_mem`; and `(K*Kf, 0) ∈ Γ` because `K*Kf ∈ N`. So `de = K*f`. □

```lean
theorem green_box (hK : IsCanon Γ N S K) {c h : H} (ha : IsAdj Γ f a) (hb : (f, b) ∈ Γ)
    (hc : (a, c) ∈ Γ) (hh : IsAdj Γ b h) :
    K (K.adjoint (c + h)) + K.adjoint (K (c + h)) =
      f - N.starProjection (f - S.starProjection f)
```

*Proof.* Here `a = d*f`, `b = df`, `c = da`, `h = d*b`.

* `K(c+h) = a`: `Kc = a − P_N a = a`, as `a ∈ N^⊥`; `Kh = 0`, as `h ∈ N^⊥`.
* `K*c = 0`: `⟨K*c, g⟩ = ⟨c, Kg⟩ = 0`, as `c ∈ N`.
* `K*h = b`: `⟨K*h, g⟩ = ⟨h, Kg⟩ = ⟨b, P_N P_S g⟩ = ⟨P_S P_N b, g⟩ = ⟨b, g⟩`.
* `K*a = P_N P_S f`: `⟨a, Kg⟩ = ⟨f, P_N P_S g⟩ = ⟨f, P_S P_N g⟩ = ⟨P_N P_S f, g⟩`.

So the left side is `Kb + K*a = f − P_N f + P_N P_S f`. □

## 2. `HilbertComplex/Dictionary.lean`

### 2.1 The graph of `∂̄`

```lean
def graphL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α × L2 ρ α) where
  carrier := {F | ∀ g : Form n, ∀ hg : ∀ J, IsTest (dom ρ) (g J),
    ⟪(MemL2.of_isTest (α := α) hρ (isTest_dbarStar (α := α) hρ hg)).toL2 hρ, F.1⟫_ℂ =
      ⟪(MemL2.of_isTest (α := α) hρ hg).toL2 hρ, F.2⟫_ℂ}
  add_mem' h h' g hg := by
    rw [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_right, h g hg, h' g hg]
  zero_mem' g hg := by
    rw [Prod.fst_zero, Prod.snd_zero, inner_zero_right, inner_zero_right]
  smul_mem' c F h g hg := by
    rw [Prod.smul_fst, Prod.smul_snd, inner_smul_right, inner_smul_right, h g hg]
```

It is defined by test forms. So it is closed as an intersection of closed sets, with no
approximation argument.

```lean
theorem isClosed_graphL2 (hρ : IsDefining ρ) :
    IsClosed (graphL2 hρ α : Set (L2 ρ α × L2 ρ α))
```

```lean
theorem mem_graphL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hu : MemL2 ρ α u) (hf : MemL2 ρ α f) :
    (hu.toL2 hρ, hf.toL2 hρ) ∈ graphL2 hρ α ↔ IsWeakDbar (dom ρ) u f
```

*Proof.* `isWeakDbar_iff_ip` (M02) and `inner_toL2`. □

```lean
def kerL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α) :=
  (graphL2 hρ α).comap (LinearMap.inl ℂ (L2 ρ α) (L2 ρ α))
```

```lean
def functionsL2 (hρ : IsDefining ρ) (α : ℝ) : Submodule ℂ (L2 ρ α) where
  carrier := {F | ∃ (f : Form n) (hf : MemL2 ρ α f), IsDegree 0 f ∧ hf.toL2 hρ = F}
  add_mem' := by
    rintro _ _ ⟨f, hf, h, rfl⟩ ⟨g, hg, h', rfl⟩
    exact ⟨f + g, hf.add hρ hg, fun J hJ ↦ by simp [h J hJ, h' J hJ], toL2_add hρ hf hg⟩
  zero_mem' := ⟨0, MemL2.zero, fun _ _ ↦ rfl, toL2_zero hρ⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, h, rfl⟩
    exact ⟨c • f, hf.const_smul c, fun J hJ ↦ by simp [h J hJ], toL2_const_smul hρ hf c⟩
```

`kerL2` is `N` and the orthogonal complement of `functionsL2` is `S`. `mem_kerL2`, `toL2_zero`
(in `Adjoint/Basic.lean`), and the instances `completeSpace_kerL2`, `hasOrthogonalProjection_kerL2`,
`hasOrthogonalProjection_functionsL2` are technical.

```lean
theorem mem_functionsL2_orthogonal_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    hf.toL2 hρ ∈ (functionsL2 hρ α)ᗮ ↔ f ∅ =ᵐ[volume.restrict (dom ρ)] 0
```

*Proof.* Let `f₀ = degPart 0 f`. If `[f] ∈ S`, test with `f₀`: `0 = (f,f₀) = (f₀,f₀)`
(`ip_degPart_left`), so `f₀ = 0` a.e. (`ae_eq_zero_of_ip_self`). Conversely, for `g` of degree 0,
`(f,g) = (f₀,g) = 0`. `degPart_zero_ae_iff` says that `f₀ = 0` a.e. means `f ∅ = 0` a.e. □

```lean
theorem starProjection_functionsL2_orthogonal (hρ : IsDefining ρ) (hα : 0 < α)
    (hf : MemL2 ρ α f) :
    (functionsL2 hρ α)ᗮ.starProjection (hf.toL2 hρ) =
      (hf.sub hρ (hf.degPart hρ 0)).toL2 hρ
```

*Proof.* `f − f₀ ∈ S` by the previous statement, and `f₀` lies in `functionsL2 ⊆ S^⊥`. □

### 2.2 The dictionary

```lean
theorem isClosedL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    IsClosedL2 ρ α f ↔ hf.toL2 hρ ∈ kerL2 hρ α
```

```lean
theorem isCoclosedL2_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    IsCoclosedL2 ρ α f ↔ hf.toL2 hρ ∈ (kerL2 hρ α)ᗮ
```

```lean
theorem isProj_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) (hp : MemL2 ρ α p) :
    IsProj ρ α f p ↔ hp.toL2 hρ = (kerL2 hρ α).starProjection (hf.toL2 hρ)
```

```lean
theorem isAdjointDbar_iff (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f)
    (hg : MemL2 ρ α g) : IsAdjointDbar ρ α f g ↔
      HilbertComplex.IsAdj (graphL2 hρ α) (hf.toL2 hρ) (hg.toL2 hρ)
```

*Proofs.* In each, one passes from classes to forms with `exists_rep`, and uses `inner_toL2`. For
`isProj_iff` one uses the characterisation of the orthogonal projection: `p ∈ N` and
`f − p ∈ N^⊥`. □

### 2.3 The hypotheses of §1

```lean
theorem proj_mem_kerL2 (hρ : IsDefining ρ) (hα : 0 < α) {F : L2 ρ α} (hF : F ∈ kerL2 hρ α) :
    (functionsL2 hρ α)ᗮ.starProjection F ∈ kerL2 hρ α
```

*Proof.* This is (h3). If `∂̄f = 0` then `∂̄f₀ = 0`, by `IsWeakDbar.degPart` (M02). So `f − f₀` is
closed. □

```lean
theorem mem_inf_of_mem_graphL2 (hρ : IsDefining ρ) (hα : 0 < α) {U F : L2 ρ α}
    (h : (U, F) ∈ graphL2 hρ α) : F ∈ kerL2 hρ α ⊓ (functionsL2 hρ α)ᗮ
```

*Proof.* This is (h1). `∂̄f = ∂̄²u = 0` (`IsWeakDbar.isWeakDbar_zero`) and `f ∅ = 0` a.e.
(`IsWeakDbar.empty_ae_eq_zero`). □

```lean
theorem toL2_eq_sum_degPart (hρ : IsDefining ρ) (hf : MemL2 ρ α f) :
    hf.toL2 hρ = ∑ q ∈ range (n + 1), (hf.degPart hρ q).toL2 hρ
```

*Proof.* Induction on the number of terms, then `sum_degPart`. □

```lean
theorem exists_mem_graphL2 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {F : L2 ρ α}
    (hF : F ∈ kerL2 hρ α ⊓ (functionsL2 hρ α)ᗮ) : ∃ U, (U, F) ∈ graphL2 hρ α
```

*Proof.* This is (h2). Let `f` be closed with `f₀ = 0` a.e. Each component `f_q` is closed. For
`q+1`, `Solvable` gives `u_q ∈ L²_α` with `∂̄u_q = f_{q+1}`. For `q = 0` take 0. Add; the graph is
a subspace. □

```lean
theorem exists_isCanon (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) :
    ∃ K : L2 ρ α →L[ℂ] L2 ρ α,
      HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K
```

```lean
theorem isCanonical_iff (hρ : IsDefining ρ) (hα : 0 < α) {K : L2 ρ α →L[ℂ] L2 ρ α}
    (hK : HilbertComplex.IsCanon (graphL2 hρ α) (kerL2 hρ α) (functionsL2 hρ α)ᗮ K)
    (h0 : f ∅ = 0) (hf : MemL2 ρ α f) (hu : MemL2 ρ α u) :
    IsCanonical ρ α f u ↔ hu.toL2 hρ = K (hf.toL2 hρ)
```

*Proof.* `f ∅ = 0` gives `P_S[f] = [f]`. If `IsCanonical ρ α f u`, the projection `p` in the
definition is `P_N[f]` by `isProj_iff`; then `[u] = K[f]` by `eq_of_mem`. Conversely, take a
representative `p` of `P_N[f]`. □

## 3. `HilbertComplex/Canonical.lean`

### 3.1 Changes on null sets

`IsClosedL2.congr_ae`, `IsCoclosedL2.congr_ae`, `IsProj.congr_ae`, `IsCanonical.congr_ae`: the
predicates do not change on null sets. The last one requires `f' ∅ = 0` exactly.

### 3.2 Projection and canonical operator

```lean
theorem exists_isProj (hρ : IsDefining ρ) (hα : 0 < α) (hf : MemL2 ρ α f) :
    ∃ p, IsProj ρ α f p
```

```lean
theorem IsProj.ae_eq (hρ : IsDefining ρ) (hα : 0 < α) {p' : Form n} (h : IsProj ρ α f p)
    (h' : IsProj ρ α f p') (J : Finset (Fin n)) : p J =ᵐ[volume.restrict (dom ρ)] p' J
```

*Proof.* Take a representative of `P_N[f]`; uniqueness is `isProj_iff`. Solvability is not
needed. □

```lean
theorem ae_eq_zero_of_isClosedL2_of_isCoclosedL2 (hρ : IsDefining ρ) (hα : 0 < α)
    (h : IsClosedL2 ρ α f) (h' : IsCoclosedL2 ρ α f) (J : Finset (Fin n)) :
    f J =ᵐ[volume.restrict (dom ρ)] 0
```

*Proof.* `(f,f) = 0`. □

```lean
theorem exists_isCanonical (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) (h0 : f ∅ = 0) : ∃ u, IsCanonical ρ α f u
```

*Proof.* A representative of `K[f]` (`exists_isCanonical_toL2`), with `K` from `exists_isCanon`
and `isCanonical_iff`. □

```lean
theorem IsCanonical.ae_eq (hρ : IsDefining ρ) (hα : 0 < α) {u v : Form n}
    (hu : IsCanonical ρ α f u) (hv : IsCanonical ρ α f v) (J : Finset (Fin n)) :
    u J =ᵐ[volume.restrict (dom ρ)] v J
```

*Proof.* Let `∂̄u = p` and `∂̄v = p'`, where `p`, `p'` are projections of `f`. Then `p = p'` a.e.,
so `∂̄(u−v) = 0` (`IsWeakDbar.sub`, which needs local integrability). Also `u − v ∈ N^⊥`. So
`u − v` is closed and coclosed, hence 0. Solvability is not needed. □

```lean
theorem exists_isCanonical_le (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) :
    ∃ C, ∀ f u, IsCanonical ρ α f u → √(ip ρ α u u).re ≤ C * √(ip ρ α f f).re
```

*Proof.* The constant is the norm of `K`. □

### 3.3 The homotopy relation

```lean
theorem homotopy_of_sub (hρ : IsDefining ρ) (hα : 0 < α) {f₀ p v w : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g)
    (hp : IsProj ρ α f₀ p) (hv : IsCanonical ρ α g v) (hw : IsCanonical ρ α (f - f₀) w) :
    IsWeakDbar (dom ρ) w (f - p - v)
```

*Proof.* Data: `g = ∂̄f`, `p` the projection of `f₀`, `v = K_α g`, `w = K_α(f−f₀)`. The form `g` is
closed, hence is its own projection, and so `∂̄v = g`. Let `p'` be the projection of `f − f₀`, so
`∂̄w = p'`. Put `X = f − p − v − p'`. Then `∂̄X = g − 0 − g − 0 = 0`. Also
`X = (f − f₀ − p') + (f₀ − p) − v` is a sum of elements of `N^⊥`. So `X = 0` a.e., that is
`∂̄w = f − p − v`. □

```lean
theorem homotopy (hρ : IsDefining ρ) (hα : 0 < α) {p v w : Form n}
    (hf : MemL2 ρ α f) (hg : MemL2 ρ α g) (hfg : IsWeakDbar (dom ρ) f g)
    (hp : IsProj ρ α (fun J ↦ if J = ∅ then f ∅ else 0) p) (hv : IsCanonical ρ α g v)
    (hw : IsCanonical ρ α (f - fun J ↦ if J = ∅ then f ∅ else 0) w) :
    IsWeakDbar (dom ρ) w (f - p - v)
```

*Proof.* The previous statement with `f₀` the component of degree 0. □

### 3.4 The adjoint and Proposition 3.7

The definition of `K*_α` in `Defs.lean`:

```lean
def IsCanonicalAdj (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f v : Form n) : Prop :=
  MemL2 ρ α f ∧ MemL2 ρ α v ∧ v ∅ = 0 ∧
    ∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v
```

* `exists_rep_of_mem_orthogonal`: a class in `S` has a representative `v` with `v ∅ = 0` exactly
  (replace `v` by `v − v₀`).
* `exists_isCanonicalAdj_toL2`: such a representative of `K*[f]`; `K*[f] ∈ S` by `adjoint_mem`.
* `IsCanonicalAdj.toL2_eq`: any `v` with `IsCanonicalAdj ρ α f v` has class `K*[f]`. If `v'` is the
  representative above, test with `g = v − v'` and `u = K_α g`:
  `(v−v', v) = (u, f) = (v−v', v')`, so `v = v'`.
* `IsCanonicalAdj.isClosedL2`: `∂̄K*_α f = 0`, from `adjoint_mem`.

```lean
theorem IsCanonicalAdj.isAdjointDbar (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (h : IsCanonicalAdj ρ α f v) (hp : IsProj ρ α f p) : IsAdjointDbar ρ α v (f - p)
```

```lean
theorem prop37 (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {p : Form n}
    (hp : IsProj ρ α f p) : ∃ v, v ∅ = 0 ∧
      (∀ g u, IsCanonical ρ α g u → ip ρ α u f = ip ρ α g v) ∧ IsAdjointDbar ρ α v (f - p)
```

*Proof.* `exists_isCanonicalAdj_toL2`, and `isAdj_adjoint` translated by `isAdjointDbar_iff`. Here
`p` is the projection of `f`, which is `∂̄K_α f` in positive degree and `P_α f` on functions. □

### 3.5 The operator `E_α`

```lean
def IsGreen (ρ : (Fin n → ℂ) → ℝ) (α : ℝ) (f e : Form n) : Prop :=
  ∃ s t k₁ k₂, IsCanonicalAdj ρ α f s ∧ IsCanonical ρ α s k₁ ∧
    IsCanonical ρ α (fun J ↦ if J = ∅ then 0 else f J) t ∧ IsCanonicalAdj ρ α t k₂ ∧ e = k₁ + k₂
```

The definition is in `Defs.lean`. `E_α = K_α K*_α + K*_α K_α`, with `K_α` applied to the part of positive degree.
Here and below `f₀` is the component of `f` of degree 0.
`map_sub_degPart`: `K[f − f₀] = K[f]` (`sub_degPart_zero`, `degPart_zero_eq` rewrite the parts).
```lean
theorem exists_isGreen (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    (hf : MemL2 ρ α f) : ∃ e, IsGreen ρ α f e
```

*Proof.* Take `s = K*_α f`, `k₁ = K_α s`, `t = K_α` of the part of `f` of positive degree and
`k₂ = K*_α t` (`exists_isCanonicalAdj_toL2`, `exists_isCanonical_toL2`), and `e = k₁ + k₂`. □

`IsGreen.toL2_eq`: `[e] = KK*[f] + K*K[f]`.

```lean
theorem IsGreen.box_eq (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α) {e p : Form n}
    (h : IsGreen ρ α f e) (hp : IsProj ρ α (fun J ↦ if J = ∅ then f ∅ else 0) p) :
    ∃ a b c d, IsAdjointDbar ρ α e a ∧ IsWeakDbar (dom ρ) e b ∧ IsWeakDbar (dom ρ) a c ∧
      IsAdjointDbar ρ α b d ∧ MemL2 ρ α c ∧ f - p = c + d
```

*Proof.* Put `a = K[f]`, `b = K*[f]`, `c = P_N P_S[f]`, `d = f − p − c`. By `box_green`,
`a = ∂̄*e` and `b = ∂̄e`. `∂̄a = c` by (K2). `d = ∂̄*b` by `isAdj_adjoint`, since
`[d] = [f] − P_N[f₀] − P_N[f − f₀] = [f] − P_N[f]`. □

```lean
theorem IsGreen.of_box (hρ : IsDefining ρ) (hα : 0 < α) (hs : Solvable ρ α)
    {a b c d e p : Form n} (ha : IsAdjointDbar ρ α f a) (hb : IsWeakDbar (dom ρ) f b)
    (hc : IsWeakDbar (dom ρ) a c) (hd : IsAdjointDbar ρ α b d) (hc' : MemL2 ρ α c)
    (he : IsGreen ρ α (c + d) e)
    (hp : IsProj ρ α (fun J ↦ if J = ∅ then f ∅ else 0) p) (J : Finset (Fin n)) :
    e J =ᵐ[volume.restrict (dom ρ)] (f - p) J
```

*Proof.* `green_box`, with `P_N(f − P_S f) = [p]`. □

## 6. NOTEBOOK candidates
* p. 253, proof of Prop 3.6: printed "(∂̄*_{α'}φ,g)_{α'} = 0 for α' ≥ 1"; should be "= (φ,∂̄g)_{α'}". Otherwise it contradicts the statement. (Concerns M02.)
* p. 253, proof of Prop 3.7: "If f is a function, then the equality is just (1.3)". For a function (1.3) reads K_α∂̄f = f - P_αf and needs f ∈ Dom ∂̄, while (3.5) is
  ∂̄*_αK*_αf = f - P_αf for all f ∈ L²_α. The duality computation of the same proof covers functions as well: (K*f,∂̄g) = (f,K∂̄g) = (f,g-Pg) = (f-Pf,g).
* p. 254, (3.6): only "by similar arguments". Proof here: `box_green`, `green_box`. The second identity uses that K* vanishes on 𝒦_α, because the range of K is in 𝒦_α^⊥.
* p. 254, after (3.6): printed "K_b^*, □_b and E_b^*" and "f - P_b - S_b"; should be E_b and f - P_bf - S_bf (checked on the scan).
