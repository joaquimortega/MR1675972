/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms.Eigen

/-!
# The spectral gap and the Hodge decomposition on polynomial forms

For a positive definite Hermitian form for which `∂̄*_α` is the adjoint of `∂̄`, the operator `□_α`
is symmetric; the spectral theorem on the finite-dimensional invariant spaces of forms of bounded
total degree and `PForm.eigenvalue_boxP` give the spectral gap and the decomposition of every form
into the kernel and the range of `□_α`.
-/

@[expose] public noncomputable section

open Finset MvPolynomial
open scoped ComplexConjugate

namespace CH

/-- The spectral theorem in the form used here: if the eigenvalues of a symmetric operator are `0`
or at least `δ`, then `δ (Tx, x) ≤ |Tx|²` and `δ |Tx|² ≤ (T²x, Tx)`. -/
theorem gap_of_eigenvalues {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) {δ : ℝ}
    (h : ∀ x ≠ 0, ∀ l : ℝ, T x = (l : ℂ) • x → l = 0 ∨ δ ≤ l) (hδ : 0 ≤ δ) (x : V) :
    δ * (inner ℂ (T x) x).re ≤ (inner ℂ (T x) (T x)).re ∧
      δ * (inner ℂ (T x) (T x)).re ≤ (inner ℂ (T (T x)) (T x)).re := by
  let b := hT.eigenvectorBasis rfl
  let e := hT.eigenvalues rfl
  have hb (i) : T (b i) = (e i : ℂ) • b i := hT.apply_eigenvectorBasis rfl i
  have h1 (i) : inner ℂ (T x) (b i) = e i * inner ℂ x (b i) := by
    rw [hT, hb, inner_smul_right]
  have h2 (i) : inner ℂ (b i) (T x) = e i * inner ℂ (b i) x := by
    rw [← hT, hb, inner_smul_left, Complex.conj_ofReal]
  have h3 (i) : (inner ℂ x (b i) * inner ℂ (b i) x : ℂ) = ((‖inner ℂ x (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (b i) x, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1' (i) : inner ℂ (T (T x)) (b i) = e i * (e i * inner ℂ x (b i)) := by
    rw [hT, hb, inner_smul_right, h1]
  have h4 : (inner ℂ (T x) x).re = ∑ i, e i * ‖inner ℂ x (b i)‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h1, mul_assoc, h3, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h5 : (inner ℂ (T x) (T x)).re = ∑ i, e i * e i * ‖inner ℂ x (b i)‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h1, h2, mul_mul_mul_comm, h3, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have h6 : (inner ℂ (T (T x)) (T x)).re = ∑ i, e i * e i * e i * ‖inner ℂ x (b i)‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h1', h2, show
      (e i * (e i * inner ℂ x (b i)) * (e i * inner ℂ (b i) x) : ℂ) =
      e i * e i * e i * (inner ℂ x (b i) * inner ℂ (b i) x) by ring, h3,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h7 (i) : δ * e i ≤ e i * e i := by
    rcases h (b i) (b.orthonormal.ne_zero i) (e i) (hb i) with h0 | h0
    · rw [h0]; simp
    · exact mul_le_mul_of_nonneg_right h0 (hδ.trans h0)
  have h8 (i) : δ * (e i * e i) ≤ e i * e i * e i := by
    rcases h (b i) (b.orthonormal.ne_zero i) (e i) (hb i) with h0 | h0
    · rw [h0]; simp
    · nlinarith [mul_self_nonneg (e i)]
  rw [h4, h5, h6, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h7 i) (by positivity)
  · refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h8 i) (by positivity)

/-- A symmetric operator on a finite-dimensional space: `x = T²w + h` with `Th = 0`. -/
theorem exists_eq_apply_apply_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (x : V) :
    ∃ w h, x = T (T w) + h ∧ T h = 0 := by
  have h1 (x : V) : ∃ w h, x = T w + h ∧ T h = 0 := by
    obtain ⟨y, ⟨w, rfl⟩, h, hh, hx⟩ := (LinearMap.range T).exists_add_mem_mem_orthogonal x
    rw [hT.orthogonal_range] at hh
    exact ⟨w, h, hx, hh⟩
  obtain ⟨w, h, hx, hh⟩ := h1 x
  obtain ⟨w', h', hw, hh'⟩ := h1 w
  exact ⟨w', h, by rw [hx, hw, map_add, hh', add_zero], hh⟩

variable {n : ℕ}

namespace PForm

/-- A positive definite Hermitian form on `PForm n`, linear in the first variable, for which
`∂̄*_α` is the adjoint of `∂̄`. -/
structure IsHodgeForm (α : ℝ) (B : PForm n → PForm n → ℂ) : Prop where
  add_left : ∀ F G H, B (F + G) H = B F H + B G H
  smul_left : ∀ (c : ℂ) F G, B (c • F) G = c * B F G
  conj_symm : ∀ F G, conj (B F G) = B G F
  nonneg : ∀ F, 0 ≤ (B F F).re
  definite : ∀ F, B F F = 0 → F = 0
  adjoint : ∀ F G, B (dbarP F) G = B F (dstarP α G)

/-- Forms whose coefficients have total degree at most `N`. -/
def degLE (N : ℕ) : Submodule ℂ (PForm n) :=
  Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin n ⊕ Fin n) ℂ N

instance (N : ℕ) : FiniteDimensional ℂ (degLE (n := n) N) := by
  let φ : degLE (n := n) N →ₗ[ℂ]
      (Finset (Fin n) → restrictTotalDegree (Fin n ⊕ Fin n) ℂ N) :=
    { toFun F J := ⟨F.val J, F.property J (Set.mem_univ J)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine FiniteDimensional.of_injective φ fun F G h ↦ Subtype.ext (funext fun J ↦ ?_)
  exact congrArg Subtype.val (congrFun h J)

theorem mem_degLE {N : ℕ} {F : PForm n} :
    F ∈ degLE N ↔ ∀ q a b : ℤ, N < a + b → proj (q, a, b) F = 0 := by
  have h0 (m : Fin n ⊕ Fin n →₀ ℕ) : ((m.sum fun _ e ↦ e : ℕ) : ℤ) =
      (Finsupp.weight wt m).1 + (Finsupp.weight wt m).2 := by
    rw [weight_wt, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]; push_cast; rfl
  simp only [degLE, Submodule.mem_pi, Set.mem_univ, true_imp_iff, mem_restrictTotalDegree,
    totalDegree, Finset.sup_le_iff]
  constructor
  · intro h q a b hab
    refine funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
    rw [coeff_proj]
    split_ifs with h1
    · by_contra h2
      have h3 := h J m (mem_support_iff.2 h2)
      have h4 := h0 m
      simp only [Prod.ext_iff] at h1
      omega
    · rfl
  · intro h J m hm
    by_contra h2
    have h4 := h0 m
    have h3 := h #J (Finsupp.weight wt m).1 (Finsupp.weight wt m).2 (by omega)
    have h5 := coeff_proj ((#J : ℤ), Finsupp.weight wt m) F J m
    rw [ite_eq_left rfl] at h5
    exact mem_support_iff.1 hm (h5.symm.trans (by rw [h3]; rfl))

theorem exists_mem_degLE (F : PForm n) : ∃ N, F ∈ degLE N :=
  ⟨univ.sup fun J ↦ (F J).totalDegree, fun J _ ↦ (mem_restrictTotalDegree _ _ _).2
    (le_sup (f := fun J ↦ (F J).totalDegree) (mem_univ J))⟩

/-- `□_α` does not increase the total degree. -/
theorem boxP_mem_degLE (α : ℝ) {N : ℕ} {F : PForm n} (hF : F ∈ degLE N) :
    boxP α F ∈ degLE N := by
  rw [mem_degLE] at hF ⊢
  intro q a b hab
  rw [proj_boxP, hF _ _ _ hab, hF _ _ _ (by omega)]
  simp

/-- `□_α` on the forms of total degree at most `N`. -/
def boxLE (α : ℝ) (N : ℕ) : degLE (n := n) N →ₗ[ℂ] degLE (n := n) N :=
  (boxP α).restrict fun _ ↦ boxP_mem_degLE α

namespace IsHodgeForm

variable {α : ℝ} {B : PForm n → PForm n → ℂ} (h : IsHodgeForm α B)
include h

theorem add_right (F G H : PForm n) : B F (G + H) = B F G + B F H := by
  rw [← h.conj_symm, h.add_left, map_add, h.conj_symm, h.conj_symm]

theorem smul_right (c : ℂ) (F G : PForm n) : B F (c • G) = conj c * B F G := by
  rw [← h.conj_symm, h.smul_left, map_mul, h.conj_symm]

theorem adjoint' (F G : PForm n) : B (dstarP α F) G = B F (dbarP G) := by
  rw [← h.conj_symm, ← h.adjoint, h.conj_symm]

theorem symm_boxP (F G : PForm n) : B (boxP α F) G = B F (boxP α G) := by
  simp only [boxP, LinearMap.add_apply, mul_apply_eq_comp, h.add_left, h.add_right, h.adjoint,
    h.adjoint']

/-- `(□u, u) = |∂̄u|² + |∂̄*u|²`. -/
theorem boxP_self (F : PForm n) :
    B (boxP α F) F = B (dbarP F) (dbarP F) + B (dstarP α F) (dstarP α F) := by
  simp only [boxP, LinearMap.add_apply, mul_apply_eq_comp, h.add_left, h.adjoint, h.adjoint']
  rw [add_comm]

/-- The inner product on the forms of total degree at most `N`. -/
@[reducible] def core (N : ℕ) : InnerProductSpace.Core ℂ (degLE (n := n) N) where
  inner F G := B G.val F.val
  conj_inner_symm _ _ := h.conj_symm _ _
  re_inner_nonneg _ := h.nonneg _
  add_left _ _ _ := h.add_right _ _ _
  smul_left _ _ _ := h.smul_right _ _ _
  definite _ hF := Subtype.ext (h.definite _ hF)

/-- **The spectral gap**. -/
theorem gap (hα : 0 < α) (F : PForm n) :
    α * (B (boxP α F) F).re ≤ (B (boxP α F) (boxP α F)).re ∧
      α * (B (boxP α F) (boxP α F)).re ≤ (B (boxP α (boxP α F)) (boxP α F)).re := by
  obtain ⟨N, hN⟩ := exists_mem_degLE F
  let _ : NormedAddCommGroup (degLE (n := n) N) := (h.core N).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (degLE (n := n) N) := .ofCore (h.core N).toCore
  have hT : (boxLE (n := n) α N).IsSymmetric := fun F G ↦ (h.symm_boxP G.val F.val).symm
  have h1 := gap_of_eigenvalues hT (δ := α) (fun x hx l hl ↦
    eigenvalue_boxP hα (fun h0 ↦ hx (Subtype.ext h0)) (congrArg Subtype.val hl)) hα.le ⟨F, hN⟩
  have h2 : (B F (boxP α F)).re = (B (boxP α F) F).re := by rw [h.symm_boxP]
  have h3 : (B (boxP α F) (boxP α (boxP α F))).re = (B (boxP α (boxP α F)) (boxP α F)).re := by
    rw [h.symm_boxP (boxP α F)]
  rw [← h2, ← h3]
  exact h1

/-- **The Hodge decomposition**. -/
theorem exists_decomp (F : PForm n) :
    ∃ W H, F = boxP α (boxP α W) + H ∧ boxP α H = 0 := by
  obtain ⟨N, hN⟩ := exists_mem_degLE F
  let _ : NormedAddCommGroup (degLE (n := n) N) := (h.core N).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (degLE (n := n) N) := .ofCore (h.core N).toCore
  have hT : (boxLE (n := n) α N).IsSymmetric := fun F G ↦ (h.symm_boxP G.val F.val).symm
  obtain ⟨W, H, h1, h2⟩ := exists_eq_apply_apply_add hT ⟨F, hN⟩
  exact ⟨W.val, H.val, congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- `□_α` is injective on its range. -/
theorem boxP_eq_zero_of_boxP_boxP {W : PForm n} (hW : boxP α (boxP α W) = 0) :
    boxP α W = 0 := by
  refine h.definite _ ?_
  rw [h.symm_boxP, hW, ← h.conj_symm]
  have := h.smul_left 0 0 W
  rw [zero_smul, zero_mul] at this
  rw [this, map_zero]

/-- The kernel of `□_α` consists of closed and coclosed forms. -/
theorem boxP_eq_zero_iff (F : PForm n) : boxP α F = 0 ↔ dbarP F = 0 ∧ dstarP α F = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [boxP, h1, h2]⟩
  have h1 := h.boxP_self F
  have h2 : B (boxP α F) F = 0 := by
    rw [h0]; simpa using h.smul_left 0 0 F
  have h3 (G : PForm n) (hG : (B G G).re = 0) : G = 0 := by
    refine h.definite _ (Complex.ext hG ?_)
    have := congrArg Complex.im (h.conj_symm G G)
    rw [Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  have h4 := congrArg Complex.re h1
  rw [h2, Complex.add_re, Complex.zero_re] at h4
  have h5 := h.nonneg (dbarP F)
  have h6 := h.nonneg (dstarP α F)
  exact ⟨h3 _ (by linarith), h3 _ (by linarith)⟩

/-- The kernel of `□_α` has only components of degree `0`. -/
theorem apply_eq_zero_of_boxP (hα : 0 < α) {F : PForm n} (hF : boxP α F = 0)
    {J : Finset (Fin n)} (hJ : J ≠ ∅) : F J = 0 := by
  obtain ⟨N, hN⟩ := exists_mem_degLE F
  rw [mem_degLE] at hN
  have hd := ((h.boxP_eq_zero_iff F).1 hF).1
  have hq : (1 : ℤ) ≤ #J := by exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hJ)
  have hqn : (#J : ℤ) ≤ n := by exact_mod_cast (by simpa using card_le_univ J : #J ≤ n)
  -- downward induction on the bidegree
  have h1 (k : ℕ) : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → N < a + b + 2 * k →
      proj (#J, a, b) F = 0 := by
    induction k with
    | zero => intro a b _ _ hab; exact hN _ _ _ (by simpa using hab)
    | succ k ih =>
      intro a b ha hb hab
      have h2 := proj_boxP α #J a b F
      have h3 : dbarP (proj ((#J : ℤ), a, b) F) = 0 := by
        rw [← hasShift_dbarP.apply rfl, hd, map_zero]
      rw [hF, map_zero, h3, map_zero, ih (a + 1) (b + 1) (by omega) (by omega)
        (by push_cast at hab ⊢; linarith), map_zero, sub_zero, sub_zero] at h2
      refine (smul_eq_zero.1 h2.symm).resolve_left ?_
      have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      have hq' : (1 : ℝ) ≤ (#J : ℤ) := by exact_mod_cast hq
      have hqn' : ((#J : ℤ) : ℝ) ≤ n := by exact_mod_cast hqn
      have h4 : ((b + (#J : ℤ)) * (a + (α + n) - (#J : ℤ)) : ℝ) ≠ 0 := by
        refine (mul_pos ?_ ?_).ne' <;> linarith
      exact_mod_cast h4
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have h5 := coeff_proj ((#J : ℤ), Finsupp.weight wt m) F J m
  rw [ite_eq_left rfl] at h5
  have h6 : proj ((#J : ℤ), Finsupp.weight wt m) F = 0 := by
    rw [weight_wt]
    refine h1 (N + 1) _ _ (sum_nonneg fun _ _ ↦ by positivity)
      (sum_nonneg fun _ _ ↦ by positivity) ?_
    have h7 : (0 : ℤ) ≤ ∑ i, (m (.inl i) : ℤ) := sum_nonneg fun _ _ ↦ by positivity
    have h8 : (0 : ℤ) ≤ ∑ i, (m (.inr i) : ℤ) := sum_nonneg fun _ _ ↦ by positivity
    push_cast; linarith
  rw [← h5, h6]; rfl

end IsHodgeForm

end PForm

end CH
