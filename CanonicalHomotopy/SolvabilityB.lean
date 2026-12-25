/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.SolvabilityB.Extension

/-!
# Solvability of `∂̄_b`

The range of `∂̄_b` in `L²_b(∂D)` is `(Ker ∂̄*_b)^⊥`, and in the degrees `1, …, n - 2` it is `Ker
∂̄_b`. The paper quotes this from G. B. Folland and J. J. Kohn, *The Neumann problem for the
Cauchy-Riemann complex* ([13], p. 250). Here it is proved for every defining function, without the
`∂̄`-Neumann problem: a boundary form is extended to a closed form in `L²(D)`, and the solution in
`D` is restricted to `∂D` (module M15; see `blueprint/M15_SolvabilityB.md`).

## Main statement

* `solvableB`: `SolvableB ρ` for every defining function `ρ`.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace CH

variable {n p m : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f : Form n} {N : Set (Fin n → ℂ)} {c s₀ : ℝ}

/-- The two steps together, in the degrees `1, …, n - 1`. -/
theorem KillsClosed.exists_isWeakDbarB (hρ : IsDefining ρ) (hN : IsCollar ρ N c s₀)
    (hf : MemL2B ρ f) (hfp : IsDegree p f) (hp : 1 ≤ p) (hpm : p + m + 1 = n)
    (h : KillsClosed ρ N s₀ m f) : ∃ u, MemL2B ρ u ∧ IsWeakDbarB ρ u f := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨F, hFp, hF, h1⟩ := h.exists_hasTrace hρ hN hf hfp hpm
  exact h1.exists_isWeakDbarB hρ hFp hF

/-- In degree `0` only `f = 0` is orthogonal to `Ker ∂̄*_b`. -/
theorem tangEq_zero_of_isDegree_zero (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hf0 : IsDegree 0 f)
    (h : ∀ s, IsAdjointDbarB ρ s 0 → ipB ρ f s = 0) : TangEq ρ f 0 := by
  refine tangEq_zero_of_ipB_self hρ hf (h f ?_)
  refine (isAdjointDbarB_zero_iff hρ).2 ⟨hf, fun u v _ hv huv ↦ ?_⟩
  have h1 := ipB_degPart_zero hρ hv huv f
  rwa [degPart_eq_self hf0] at h1

/-- A form of degree `n` is `0` on `∂D`. -/
theorem tangEq_zero_of_isDegree_top (hfn : IsDegree n f) : TangEq ρ f 0 := by
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [tang_zero]
  funext K
  have hK : #K ≠ n + 1 := by
    have h1 : #K ≤ n := by simpa using card_le_univ K
    omega
  exact wedge_eq_zero_of_card (q := n) (fun I hI ↦ by rw [hfn I hI]; rfl) _ _ hK

/-- The first half of `SolvableB`, for a form of pure degree. -/
theorem exists_isWeakDbarB_of_orthogonal (hρ : IsDefining ρ) (hf : MemL2B ρ f) (hfp : IsDegree p f)
    (hpn : p ≤ n) (h : ∀ s, IsAdjointDbarB ρ s 0 → ipB ρ f s = 0) :
    ∃ u, MemL2B ρ u ∧ IsWeakDbarB ρ u f := by
  by_cases h0 : p = 0 ∨ p = n
  · have ht : TangEq ρ f 0 := by
      rcases h0 with rfl | rfl
      · exact tangEq_zero_of_isDegree_zero hρ hf hfp h
      · exact tangEq_zero_of_isDegree_top hfp
    exact ⟨0, MemL2B.zero, TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl)
      (ht.mono fun _ hx ↦ hx.symm) isWeakDbarB_zero_zero⟩
  · obtain ⟨N, c, s₀, hN⟩ := exists_isCollar hρ
    exact (killsClosed_of_orthogonal hρ hN hf h (n - p - 1)).exists_isWeakDbarB hρ hN hf hfp
      (by omega) (by omega)

/-- The equation `∂̄_b u = f` for finite sums. -/
theorem isWeakDbarB_sum (hρ : IsDefining ρ) (s : Finset ℕ) {U F : ℕ → Form n}
    (hU : ∀ q ∈ s, MemL2B ρ (U q)) (hF : ∀ q ∈ s, MemL2B ρ (F q))
    (h : ∀ q ∈ s, IsWeakDbarB ρ (U q) (F q)) :
    MemL2B ρ (∑ q ∈ s, U q) ∧ MemL2B ρ (∑ q ∈ s, F q) ∧
      IsWeakDbarB ρ (∑ q ∈ s, U q) (∑ q ∈ s, F q) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨MemL2B.zero, MemL2B.zero, isWeakDbarB_zero_zero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun q hq ↦ hU q (mem_insert_of_mem hq))
      (fun q hq ↦ hF q (mem_insert_of_mem hq)) fun q hq ↦ h q (mem_insert_of_mem hq)
    have hUa := hU a (mem_insert_self _ _)
    have hFa := hF a (mem_insert_self _ _)
    simp only [sum_insert ha]
    refine ⟨hUa.add hρ h1, hFa.add hρ h2, ?_⟩
    have h4 := (h a (mem_insert_self _ _)).sub hρ (h3.smul (-1)) hUa hFa
      (h1.const_smul _) (h2.const_smul _)
    simpa only [neg_one_smul, sub_neg_eq_add] using h4

/-- **Solvability of `∂̄_b`** (quoted in the paper from [13], p. 250): the range of `∂̄_b` is
`(Ker ∂̄*_b)^⊥`, and in the degrees `1, …, n - 2` it is the space of the closed forms. -/
theorem solvableB (hρ : IsDefining ρ) : SolvableB ρ := by
  refine ⟨fun f hf h ↦ ?_, fun q hq hqn f hfq hf ↦ ?_⟩
  · have h1 : ∀ p : ℕ, ∃ u, p ≤ n → MemL2B ρ u ∧ IsWeakDbarB ρ u (degPart p f) := fun p ↦ by
      by_cases hp : p ≤ n
      · obtain ⟨u, hu⟩ := exists_isWeakDbarB_of_orthogonal hρ (hf.degPart hρ p)
          (isDegree_degPart p f) hp fun s hs ↦ by
            rw [ipB_degPart_left]
            exact h _ (isAdjointDbarB_degPart hρ hs p)
        exact ⟨u, fun _ ↦ hu⟩
      · exact ⟨0, fun h ↦ absurd h hp⟩
    choose U hU using h1
    have hr : ∀ p ∈ range (n + 1), p ≤ n := fun p hp ↦ Nat.le_of_lt_succ (Finset.mem_range.1 hp)
    have h2 := isWeakDbarB_sum hρ (range (n + 1)) (U := U) (F := fun p ↦ degPart p f)
      (fun p hp ↦ (hU p (hr p hp)).1) (fun p _ ↦ hf.degPart hρ p) fun p hp ↦ (hU p (hr p hp)).2
    rw [sum_degPart] at h2
    exact ⟨_, h2.1, h2.2.2⟩
  · obtain ⟨N, c, s₀, hN⟩ := exists_isCollar hρ
    obtain ⟨m, rfl⟩ : ∃ m, n = q + (m + 1) + 1 := ⟨n - q - 2, by omega⟩
    exact (killsClosed_of_isClosedB hρ hN hf m).exists_isWeakDbarB hρ hN hf.1 hfq hq rfl

end CH
