/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.PolyForms.Concrete

/-!
# The eigenvalues of `□_α` on polynomial forms

`PForm.proj k`, `k = (q, a, b)`, is the projection on the forms of degree `q` whose coefficients
have bidegree `(a, b)`. By (H3), an eigenvalue of `□_α` is `0` or at least `α`.
-/

@[expose] public noncomputable section

open Finset MvPolynomial

namespace CH

variable {n : ℕ}

namespace PForm

theorem cf_smul (c : ℂ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (m : Fin n ⊕ Fin n →₀ ℕ) :
    (c • p).coeff m = c * p.coeff m := by simp

theorem cf_add (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (m : Fin n ⊕ Fin n →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

/-- The bidegree of the variables. -/
def wt : Fin n ⊕ Fin n → ℤ × ℤ := Sum.elim (fun _ ↦ (1, 0)) fun _ ↦ (0, 1)

/-- The projection on the forms of degree `k.1` with coefficients of bidegree `k.2`. -/
def proj (k : ℤ × ℤ × ℤ) : Module.End ℂ (PForm n) where
  toFun F J := if (#J : ℤ) = k.1 then weightedHomogeneousComponent wt k.2 (F J) else 0
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem coeff_proj (k : ℤ × ℤ × ℤ) (F : PForm n) (J : Finset (Fin n))
    (m : Fin n ⊕ Fin n →₀ ℕ) : (proj k F J).coeff m =
      if ((#J : ℤ), Finsupp.weight wt m) = k then (F J).coeff m else 0 := by
  obtain ⟨q, k⟩ := k
  simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
  by_cases h : (#J : ℤ) = q
  · simp only [h, ite_true, true_and]
    exact coeff_weightedHomogeneousComponent _ _ _
  · simp [h]

theorem weight_wt (m : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.weight wt m = ((∑ i, m (.inl i) : ℤ), (∑ i, m (.inr i) : ℤ)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  ext <;> simp [wt, Prod.fst_sum, Prod.snd_sum]

/-- The operator `D` shifts the degree and the bidegree by `s`. -/
def HasShift (s : ℤ × ℤ × ℤ) (D : Module.End ℂ (PForm n)) : Prop :=
  ∀ k, proj (k + s) * D = D * proj k

theorem HasShift.mul {s t : ℤ × ℤ × ℤ} {D D' : Module.End ℂ (PForm n)} (h : HasShift s D)
    (h' : HasShift t D') : HasShift (t + s) (D * D') := fun k ↦ by
  rw [← add_assoc, ← mul_assoc, h, mul_assoc, h', mul_assoc]

theorem HasShift.sum {ι : Type*} {s : ℤ × ℤ × ℤ} {D : ι → Module.End ℂ (PForm n)} (t : Finset ι)
    (h : ∀ i, HasShift s (D i)) : HasShift s (∑ i ∈ t, D i) := fun k ↦ by
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun i _ ↦ h i k

theorem HasShift.apply {s : ℤ × ℤ × ℤ} {D : Module.End ℂ (PForm n)} (h : HasShift s D)
    {k k' : ℤ × ℤ × ℤ} (hk : k + s = k') (F : PForm n) : proj k' (D F) = D (proj k F) := by
  subst hk
  exact LinearMap.congr_fun (h k) F

theorem hasShift_eps (j : Fin n) : HasShift (1, 0, 0) (eps j) := fun k ↦ by
  refine LinearMap.ext fun F ↦ funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_proj, eps_apply, eps_apply]
  by_cases hj : j ∈ J
  · have h1 : ((#(J.erase j) : ℕ) : ℤ) = #J - 1 := by
      rw [card_erase_of_mem hj, Nat.cast_sub (card_pos.2 ⟨j, hj⟩)]; simp
    simp only [hj, ite_true, cf_smul, coeff_proj, h1]
    have h2 : (((#J : ℤ), Finsupp.weight wt m) = k + (1, 0, 0)) ↔
        (((#J : ℤ) - 1, Finsupp.weight wt m) = k) := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; constructor <;> intro h <;> grind
    simp only [h2]
    split_ifs <;> simp
  · simp [hj]

theorem hasShift_iot (j : Fin n) : HasShift (-1, 0, 0) (iot j) := fun k ↦ by
  refine LinearMap.ext fun F ↦ funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_proj, iot_apply, iot_apply]
  by_cases hj : j ∈ J
  · simp [hj]
  · have h1 : ((#(insert j J) : ℕ) : ℤ) = #J + 1 := by
      rw [card_insert_of_notMem hj]; simp
    simp only [hj, ite_false, cf_smul, coeff_proj, h1]
    have h2 : (((#J : ℤ), Finsupp.weight wt m) = k + (-1, 0, 0)) ↔
        (((#J : ℤ) + 1, Finsupp.weight wt m) = k) := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]; constructor <;> intro h <;> grind
    simp only [h2]
    split_ifs <;> simp

theorem hasShift_der (s : Fin n ⊕ Fin n) : HasShift (0, -wt s) (der s) := fun k ↦ by
  refine LinearMap.ext fun F ↦ funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_proj, der_apply, der_apply, coeff_pderiv,
    coeff_pderiv, coeff_proj, map_add (Finsupp.weight wt), Finsupp.weight_single, one_smul]
  have h2 : (((#J : ℤ), Finsupp.weight wt m) = k + (0, -wt s)) ↔
      (((#J : ℤ), Finsupp.weight wt m + wt s) = k) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    constructor <;> intro h <;> grind
  simp only [h2]
  split_ifs <;> simp

theorem hasShift_mulX (s : Fin n ⊕ Fin n) : HasShift (0, wt s) (mulX s) := fun k ↦ by
  classical
  refine LinearMap.ext fun F ↦ funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coeff_proj, mulX_apply, mulX_apply, coeff_X_mul',
    coeff_X_mul', coeff_proj]
  by_cases hs : s ∈ m.support
  · have h1 : m - Finsupp.single s 1 + Finsupp.single s 1 = m :=
      Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hs)
    have h3 : Finsupp.weight wt m = Finsupp.weight wt (m - Finsupp.single s 1) + wt s := by
      conv_lhs => rw [← h1, map_add, Finsupp.weight_single, one_smul]
    have h2 : (((#J : ℤ), Finsupp.weight wt m) = k + (0, wt s)) ↔
        (((#J : ℤ), Finsupp.weight wt (m - Finsupp.single s 1)) = k) := by
      rw [h3]
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      constructor <;> intro h <;> grind
    simp only [h2, hs, ite_true]
  · simp [hs]

/-! ### The diagonal operators -/

theorem coeff_X_mul_pderiv (s : Fin n ⊕ Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (m : Fin n ⊕ Fin n →₀ ℕ) : (X s * pderiv s p).coeff m = m s * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, cf_add, hp, hq]
  | monomial u a =>
    rw [X_mul_pderiv_monomial, ← Nat.cast_smul_eq_nsmul ℂ, cf_smul, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

/-- The Euler operator `∑ z_i ∂_i`. -/
abbrev euler : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ mulX (.inl i)) fun i ↦ der (.inl i)

/-- The Euler operator `∑ z̄_i ∂̄_i`. -/
abbrev eulerBar : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ mulX (.inr i)) fun i ↦ der (.inr i)

/-- The degree operator. -/
abbrev degOp : Module.End ℂ (PForm n) := FormAlg.Q eps iot

/-- The contraction with `∑ z̄_i ∂/∂z̄_i`. -/
abbrev contrZ : Module.End ℂ (PForm n) := FormAlg.Z iot fun i ↦ mulX (.inr i)

/-- `∑ ∂_i ∂̄_i`. -/
abbrev lap : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ der (.inl i)) fun i ↦ der (.inr i)

theorem euler_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    euler (proj k F) = (k.2.1 : ℂ) • proj k F := by
  refine funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  simp only [euler, FormAlg.E, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp,
    mulX_apply, der_apply, coeff_sum, coeff_X_mul_pderiv, Pi.smul_apply, cf_smul]
  rw [← sum_mul, coeff_proj]
  split_ifs with h
  · subst h; simp [weight_wt]
  · simp

theorem eulerBar_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    eulerBar (proj k F) = (k.2.2 : ℂ) • proj k F := by
  refine funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  simp only [eulerBar, FormAlg.E, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp,
    mulX_apply, der_apply, coeff_sum, coeff_X_mul_pderiv, Pi.smul_apply, cf_smul]
  rw [← sum_mul, coeff_proj]
  split_ifs with h
  · subst h; simp [weight_wt]
  · simp

theorem degOp_apply (F : PForm n) (J : Finset (Fin n)) : degOp F J = (#J : ℂ) • F J := by
  simp only [degOp, FormAlg.Q, LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp,
    eps_apply, iot_apply]
  have h (j : Fin n) : (if j ∈ J then sgn j J • (if j ∈ J.erase j then 0 else
      sgn j (J.erase j) • F (insert j (J.erase j))) else 0) = if j ∈ J then F J else 0 := by
    split_ifs with hj h'
    · simp at h'
    · rw [insert_erase hj, sgn_erase_self, smul_smul, sgn_mul_self, one_smul]
    · rfl
  simp only [h, sum_ite_mem, univ_inter, sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

theorem degOp_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    degOp (proj k F) = (k.1 : ℂ) • proj k F := by
  refine funext fun J ↦ ?_
  rw [degOp_apply, Pi.smul_apply]
  by_cases h : (#J : ℤ) = k.1
  · rw [← h]; simp
  · simp [proj, h]

theorem hasShift_dbarP : HasShift (1, 0, -1) (dbarP (n := n)) := by
  rw [dbarP]
  refine HasShift.sum _ fun i ↦ ?_
  simpa [wt] using (hasShift_der (.inr i)).mul (hasShift_eps i)

theorem hasShift_contrZ : HasShift (-1, 0, 1) (contrZ (n := n)) := by
  refine HasShift.sum _ fun i ↦ ?_
  simpa [wt] using (hasShift_mulX (.inr i)).mul (hasShift_iot i)

theorem hasShift_lap : HasShift (0, -1, -1) (lap (n := n)) := by
  refine HasShift.sum _ fun i ↦ ?_
  simpa [wt] using (hasShift_der (.inl i)).mul (hasShift_der (.inr i))

theorem hasShift_euler : HasShift (0, 0, 0) (euler (n := n)) := by
  refine HasShift.sum _ fun i ↦ ?_
  simpa [wt] using (hasShift_mulX (.inl i)).mul (hasShift_der (.inl i))

theorem hasShift_eulerBar : HasShift (0, 0, 0) (eulerBar (n := n)) := by
  refine HasShift.sum _ fun i ↦ ?_
  simpa [wt] using (hasShift_mulX (.inr i)).mul (hasShift_der (.inr i))

theorem hasShift_degOp : HasShift (0, 0, 0) (degOp (n := n)) := by
  refine HasShift.sum _ fun i ↦ ?_
  simpa using (hasShift_eps i).mul (hasShift_iot i)

/-- **(H3)** on algebraic forms. -/
theorem boxP_apply (α : ℝ) (F : PForm n) : boxP α F =
    (eulerBar + degOp : Module.End ℂ (PForm n))
      (euler F + ((α : ℂ) + n) • F - degOp F) - contrZ (dbarP F) - lap F := by
  have h : boxP (n := n) α = (eulerBar + degOp) * (euler + algebraMap ℂ _ ((α : ℂ) + n) - degOp) -
      contrZ * dbarP - lap := by
    rw [boxP, dstarP, dbarP]
    exact (formAlg n).box_eq _
  rw [h]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
    Module.algebraMap_end_apply]

/-- The projections and `□_α`: the diagonal part, and the part of bidegree `(-1, -1)`. -/
theorem proj_boxP (α : ℝ) (q a b : ℤ) (F : PForm n) : proj (q, a, b) (boxP α F) =
    (((b : ℂ) + q) * (a + (α + n) - q)) • proj (q, a, b) F -
      contrZ (dbarP (proj (q, a, b) F)) - lap (proj (q, a + 1, b + 1) F) := by
  rw [boxP_apply, map_sub, map_sub, hasShift_lap.apply (k := (q, a + 1, b + 1)) (by simp),
    hasShift_contrZ.apply (k := (q + 1, a, b - 1)) (by simp),
    hasShift_dbarP.apply (k := (q, a, b)) (by simp [sub_eq_add_neg])]
  congr 2
  rw [LinearMap.add_apply, map_add, hasShift_eulerBar.apply (add_zero _),
    hasShift_degOp.apply (add_zero _), eulerBar_proj, degOp_proj, ← add_smul, map_sub, map_add,
    map_smul, hasShift_euler.apply (add_zero _), hasShift_degOp.apply (add_zero _), euler_proj,
    degOp_proj, ← add_smul, ← sub_smul, smul_smul]

theorem proj_eq_zero_of_neg {k : ℤ × ℤ × ℤ} (h : k.1 < 0 ∨ (n : ℤ) < k.1 ∨ k.2.1 < 0 ∨ k.2.2 < 0)
    (F : PForm n) : proj k F = 0 := by
  refine funext fun J ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  rw [coeff_proj, ite_eq_right]
  · rfl
  · rintro rfl
    have h1 : #J ≤ n := by simpa using card_le_univ J
    have h2 : (0 : ℤ) ≤ ∑ i, (m (.inl i) : ℤ) := sum_nonneg fun _ _ ↦ by positivity
    have h3 : (0 : ℤ) ≤ ∑ i, (m (.inr i) : ℤ) := sum_nonneg fun _ _ ↦ by positivity
    simp only [weight_wt] at h
    omega

/-- The quadratic relation for `ι∂̄` on a component. -/
theorem contrZ_dbarP_sq (k : ℤ × ℤ × ℤ) (F : PForm n) :
    contrZ (dbarP (contrZ (dbarP (proj k F)))) =
      ((k.2.2 : ℂ) + k.1) • contrZ (dbarP (proj k F)) := by
  have h : contrZ * dbarP * (contrZ * dbarP) =
      (eulerBar + degOp) * (contrZ * (dbarP (n := n))) := by
    rw [dbarP]
    exact (formAlg n).ZP_mul_ZP
  have h1 := LinearMap.congr_fun h (proj k F)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h1
  have h2 : contrZ (dbarP (proj k F)) = proj k (contrZ (dbarP F)) := by
    rw [hasShift_contrZ.apply (k := k + (1, 0, -1)) (by simp [add_assoc]),
      hasShift_dbarP.apply rfl]
  rw [h1, h2, eulerBar_proj, degOp_proj, add_smul]

/-- A nonzero form has a nonzero component whose successor in bidegree vanishes. -/
private theorem exists_top_component {F : PForm n} (hF : F ≠ 0) :
    ∃ q a b, proj (q, a, b) F ≠ 0 ∧ proj (q, a + 1, b + 1) F = 0 := by
  let S : Finset (Finset (Fin n) × (Fin n ⊕ Fin n →₀ ℕ)) :=
    univ.biUnion fun J ↦ (F J).support.map ⟨Prod.mk J, Prod.mk_right_injective J⟩
  have hS : S.Nonempty := by
    obtain ⟨J, hJ⟩ := Function.ne_iff.1 hF
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hJ
    exact ⟨(J, m), by simpa [S] using hm⟩
  obtain ⟨⟨J, m⟩, hJ, hmax⟩ := S.exists_max_image
    (fun p ↦ (Finsupp.weight wt p.2).1 + (Finsupp.weight wt p.2).2) hS
  refine ⟨#J, (Finsupp.weight wt m).1, (Finsupp.weight wt m).2, fun h0 ↦ ?_, ?_⟩
  · have h1 := coeff_proj ((#J : ℤ), Finsupp.weight wt m) F J m
    rw [ite_eq_left rfl] at h1
    have h2 : (F J).coeff m ≠ 0 := by simpa [S] using hJ
    exact h2 (h1.symm.trans (by rw [h0]; rfl))
  · refine funext fun J' ↦ MvPolynomial.ext _ _ fun m' ↦ ?_
    rw [coeff_proj]
    split_ifs with h1
    · by_contra h2
      have h3 := hmax (J', m') (by simpa [S] using h2)
      simp only [Prod.mk.injEq] at h1
      simp only [h1.2] at h3
      omega
    · rfl

/-- Without variables every component has bidegree `(0, 0)`. -/
private theorem snd_eq_zero_of_proj_ne_zero (hn : n = 0) (k : ℤ × ℤ × ℤ) {F : PForm n}
    (hG : proj k F ≠ 0) : k.2.2 = 0 := by
  subst hn
  obtain ⟨J, hJ⟩ := Function.ne_iff.1 hG
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hJ
  rw [mem_support_iff, coeff_proj] at hm
  split_ifs at hm with h
  · subst h
    simp [weight_wt]
  · exact absurd rfl hm

/-- The two possible eigenvalues, from the quadratic relation for `ι∂̄`. -/
private theorem eq_or_eq_of_contrZ_dbarP {α l : ℝ} (k : ℤ × ℤ × ℤ) {F : PForm n}
    (hG : proj k F ≠ 0) (h1 : contrZ (dbarP (proj k F)) =
      (((k.2.2 : ℂ) + k.1) * (k.2.1 + (α + n) - k.1) - l) • proj k F) :
    l = (k.2.2 + k.1) * (k.2.1 + (α + n) - k.1) ∨
      l = (k.2.2 + k.1) * (k.2.1 + (α + n) - k.1 - 1) := by
  obtain ⟨q, a, b⟩ := k
  dsimp only at h1 ⊢
  have h2 := contrZ_dbarP_sq (q, a, b) F
  rw [h1, map_smul, map_smul, h1, smul_smul, smul_smul] at h2
  have h3 := smul_left_injective ℂ hG h2
  have h3' : ((b + q) * (a + (α + n) - q) - l) * ((b + q) * (a + (α + n) - q) - l) =
      (b + q) * ((b + q) * (a + (α + n) - q) - l) := by exact_mod_cast h3
  have h5 : (l - (b + q) * (a + (α + n) - q)) * (l - (b + q) * (a + (α + n) - q - 1)) = 0 := by
    linear_combination h3'
  rcases mul_eq_zero.1 h5 with h5 | h5
  · left; linarith
  · right; linarith

/-- An eigenvalue of `□_α` on polynomial forms is `0` or at least `α`. -/
theorem eigenvalue_boxP {α : ℝ} (hα : 0 < α) {F : PForm n} (hF : F ≠ 0) {l : ℝ}
    (h : boxP α F = (l : ℂ) • F) : l = 0 ∨ α ≤ l := by
  -- a component of maximal total degree
  obtain ⟨q, a, b, hG, htop⟩ := exists_top_component hF
  set G := proj (q, a, b) F with hGdef
  have hpos : 0 ≤ q ∧ q ≤ n ∧ 0 ≤ a ∧ 0 ≤ b := by
    by_contra h0
    exact hG (proj_eq_zero_of_neg (by simp only; omega) F)
  obtain ⟨hq, hqn, ha, hb⟩ := hpos
  have h1 : contrZ (dbarP G) =
      (((b : ℂ) + q) * (a + (α + n) - q) - l) • G := by
    have h2 := proj_boxP α q a b F
    rw [h, map_smul, htop, map_zero, sub_zero, ← hGdef] at h2
    rw [sub_smul, h2]; abel
  have h4 : l = (b + q) * (a + (α + n) - q) ∨ l = (b + q) * (a + (α + n) - q - 1) :=
    eq_or_eq_of_contrZ_dbarP (q, a, b) hG h1
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hqn' : (q : ℝ) ≤ n := by exact_mod_cast hqn
  by_cases hqn1 : q = n
  · -- top degree: `∂̄G = 0`
    have h5 : dbarP G = 0 := by
      rw [hGdef, ← hasShift_dbarP.apply rfl]
      exact proj_eq_zero_of_neg (by simp only [Prod.mk_add_mk]; omega) _
    rw [h5, map_zero] at h1
    have h6 := (smul_eq_zero.1 h1.symm).resolve_right hG
    have h7 : l = (b + q) * (a + (α + n) - q) := by
      have : (b + q) * (a + (α + n) - q) - l = 0 := by exact_mod_cast h6
      linarith
    have h8 : (q : ℝ) = n := by exact_mod_cast hqn1
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · -- `n = 0`: `b = 0`
      have hb0 : b = 0 := snd_eq_zero_of_proj_ne_zero h0 (q, a, b) hG
      left; rw [h7, h8, hb0, h0]; simp
    · right
      have h9 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      rw [h7, h8]; nlinarith
  · have hqn2 : (q : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : q + 1 ≤ (n : ℤ))
    by_cases h0 : b + q = 0
    · left
      have h5 : (b : ℝ) + q = 0 := by exact_mod_cast h0
      rcases h4 with h4 | h4 <;> rw [h4, h5, zero_mul]
    · right
      have h5 : (1 : ℝ) ≤ b + q := by exact_mod_cast (by omega : 1 ≤ b + q)
      rcases h4 with h4 | h4 <;> rw [h4] <;> nlinarith

end PForm

end CH
