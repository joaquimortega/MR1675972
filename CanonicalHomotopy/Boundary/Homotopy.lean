/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Boundary.Hilbert
public import CanonicalHomotopy.SolvabilityB

/-!
# The operator `K_b` and the homotopy relation on `∂D`

With the solvability of `∂̄_b` (`solvableB`) the operator `K_b` is defined on `L²_b`, and the
homotopy relation of p. 251 holds; see `blueprint/M12_Boundary.md`, sections 5 and 6.

## Main statements

* `exists_isCanonicalB`: the existence of `K_b f`.
* `homotopyB`: `∂̄_b K_b f + K_b ∂̄_b f = f - P_b f - S_b f`, for `n ≥ 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Matrix Filter
open scoped ComplexConjugate ComplexOrder ContDiff Topology

namespace CH

variable {n : ℕ} {ρ : (Fin n → ℂ) → ℝ} {f g h u v p : Form n}

/-! ## The operator `K_b` -/

/-- The operator `K_b` is defined on `L²_b`, because the range of `∂̄_b` is `(Ker ∂̄*_b)^⊥`
(`solvableB`). -/
theorem exists_isCanonicalB (hρ : IsDefining ρ) (hf : MemL2B ρ f) :
    ∃ u, IsCanonicalB ρ f u := by
  obtain ⟨s, -, hsa, hso⟩ := exists_isSzegoB hρ hf
  have hfs := hf.sub hρ hsa.1
  obtain ⟨u, hu, huf⟩ := (solvableB hρ).1 (f - s) hfs hso
  obtain ⟨p, -, hp, hup⟩ := exists_isProjB hρ hu
  refine ⟨u - p, hf, hup, s, hsa, ?_⟩
  have h := huf.sub hρ hp.2 hu hfs hp.1 MemL2B.zero
  rwa [sub_zero] at h

/-! ## The homotopy relation -/

private theorem space_degPart_zero_form (q : ℕ) : degPart q (0 : Form n) = 0 := by
  ext J x; simp [degPart]

private theorem space_degPart_sub (q : ℕ) (f g : Form n) :
    degPart q (f - g) = degPart q f - degPart q g := by
  ext J x; by_cases h : #J = q <;> simp [degPart, h]

private theorem space_degPart_degPart (q r : ℕ) (f : Form n) :
    degPart q (degPart r f) = if q = r then degPart q f else 0 := by
  ext J x
  by_cases h : q = r
  · subst h
    by_cases hJ : #J = q <;> simp [degPart, hJ]
  · by_cases hJ : #J = q <;> simp [degPart, hJ, h]

private theorem space_closed_degPart (hρ : IsDefining ρ) (h : IsClosedB ρ f) (q : ℕ) :
    IsClosedB ρ (degPart q f) := by
  refine ⟨h.1.degPart hρ q, ?_⟩
  have := h.2.degPart q
  rwa [space_degPart_zero_form] at this

private theorem space_coclosed_degPart (hρ : IsDefining ρ) (h : IsCoclosedB ρ f) (q : ℕ) :
    IsCoclosedB ρ (degPart q f) := by
  refine ⟨h.1.degPart hρ q, fun g hg ↦ ?_⟩
  rw [ipB_degPart_left]
  exact h.2 _ (space_closed_degPart hρ hg q)

private theorem space_ipB_sum_left (hρ : IsDefining ρ) (hh : MemL2B ρ h) (F : ℕ → Form n)
    (s : Finset ℕ) (hF : ∀ q ∈ s, MemL2B ρ (F q)) :
    MemL2B ρ (∑ q ∈ s, F q) ∧ ipB ρ (∑ q ∈ s, F q) h = ∑ q ∈ s, ipB ρ (F q) h := by
  induction s using Finset.induction_on with
  | empty => exact ⟨MemL2B.zero, ipB_zero_left _⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq ↦ hF q (mem_insert_of_mem hq)
    have h3 := hF a (mem_insert_self a s)
    rw [sum_insert ha, sum_insert ha, ipB_add_left hρ h3 h1 hh, h2]
    exact ⟨h3.add hρ h1, rfl⟩

/-- The closed form `f - p - s - v` is orthogonal to `Ker ∂̄*_b`. -/
private theorem space_ipB_remainder (hρ : IsDefining ρ) (hn : 2 ≤ n)
    {s k : Form n} (hf : MemL2B ρ f) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s) (hv : IsCoclosedB ρ v)
    (hp0 : degPart 0 p = p) (hsn : degPart (n - 1) s = s)
    (hX : IsClosedB ρ (f - p - s - v)) (hk : IsAdjointDbarB ρ k 0) :
    ipB ρ (f - p - s - v) k = 0 := by
  set X := f - p - s - v with hXdef
  have hkm := hk.1
  have hp' : ∀ q, q ≠ 0 → degPart q p = 0 := fun q hq ↦ by
    rw [← hp0, space_degPart_degPart, ite_eq_right hq]
  have hs' : ∀ q, q ≠ n - 1 → degPart q s = 0 := fun q hq ↦ by
    rw [← hsn, space_degPart_degPart, ite_eq_right hq]
  have key : ∀ q ∈ range (n + 1), ipB ρ (degPart q X) k = 0 := by
    intro q hq
    have hqn : q ≤ n := Nat.le_of_lt_succ (mem_range.1 hq)
    have hXq := space_closed_degPart hρ hX q
    have hvq := space_coclosed_degPart hρ hv q
    by_cases h0 : q = 0
    · have e : degPart q X = (degPart 0 f - p) - degPart 0 v := by
        rw [h0, hXdef]
        simp only [space_degPart_sub, hp0, hs' 0 (by omega), sub_zero]
      have hc : IsCoclosedB ρ (degPart q X) := by
        refine ⟨hXq.1, fun g hg ↦ ?_⟩
        have hv0 := space_coclosed_degPart hρ hv 0
        rw [e, ipB_sub_left hρ hp.2.2.1 hv0.1 hg.1, hp.2.2.2 g hg, hv0.2 g hg, sub_zero]
      rw [TangEq.ipB (tangEq_zero_of_isClosedB_of_isCoclosedB hρ hXq hc)
        (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
    by_cases h1 : q + 2 ≤ n
    · obtain ⟨u, hu, huX⟩ := (solvableB hρ).2 q (by omega) h1 _ (isDegree_degPart q X) hXq
      exact ((isAdjointDbarB_zero_iff hρ).1 hk).2 u _ hu hXq.1 huX
    by_cases h2 : q = n - 1
    · have hvc : IsClosedB ρ (degPart q v) :=
        ⟨hvq.1, isWeakDbarB_zero_of_isDegree (q := q) (by omega) (isDegree_degPart q v)⟩
      have hv0 : ipB ρ (degPart q v) k = 0 := by
        rw [TangEq.ipB (tangEq_zero_of_isClosedB_of_isCoclosedB hρ hvc hvq)
          (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
      have e : degPart q X = (degPart (n - 1) f - s) - degPart q v := by
        rw [h2, hXdef]
        simp only [space_degPart_sub, hsn, hp' (n - 1) (by omega), sub_zero]
      have hfs := (hf.degPart hρ (n - 1)).sub hρ hS.2.1.1
      rw [e, ipB_sub_left hρ hfs hvq.1 hkm, hS.2.2 k hk, hv0, sub_zero]
    · have hz : TangEq ρ (degPart q X) 0 := Filter.Eventually.of_forall fun x ↦ by
        rw [tang_zero]
        funext K
        have hK := card_le_univ K
        rw [Fintype.card_fin] at hK
        rw [tang_degPart, ite_eq_right (by omega), Pi.zero_apply]
      rw [TangEq.ipB hz (Filter.Eventually.of_forall fun _ ↦ rfl), ipB_zero_left]
  have h := (space_ipB_sum_left hρ hkm (fun q ↦ degPart q X) (range (n + 1))
    fun q _ ↦ hX.1.degPart hρ q).2
  rw [sum_degPart] at h
  rw [h]
  exact sum_eq_zero key

/-- The homotopy relation, for `p` of degree `0` and `s` of degree `n - 1`. -/
private theorem space_homotopy (hρ : IsDefining ρ) (hn : 2 ≤ n)
    {s w : Form n} (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s) (hv : IsCanonicalB ρ g v)
    (hw : IsCanonicalB ρ f w) (hp0 : degPart 0 p = p) (hsn : degPart (n - 1) s = s) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  have hf := hw.1
  have hg := hv.1
  have hdv := hv.isWeakDbarB hρ hf hfg
  obtain ⟨-, hwm, s', hs', hws⟩ := hw
  have hvc := hv.2.1
  have hpm := hp.2.1.1
  have hsm := hS.2.1.1
  have hsc : IsWeakDbarB ρ s 0 := by
    refine isWeakDbarB_zero_of_isDegree (q := n - 1) (by omega) ?_
    rw [← hsn]
    exact isDegree_degPart _ _
  have hX : IsClosedB ρ (f - p - s - v) := by
    refine ⟨((hf.sub hρ hpm).sub hρ hsm).sub hρ hvc.1, ?_⟩
    have h := ((hfg.sub hρ hp.2.1.2 hf hg hpm MemL2B.zero).sub hρ hsc (hf.sub hρ hpm)
      (hg.sub hρ MemL2B.zero) hsm MemL2B.zero).sub hρ hdv ((hf.sub hρ hpm).sub hρ hsm)
      ((hg.sub hρ MemL2B.zero).sub hρ MemL2B.zero) hvc.1 hg
    simpa using h
  have hY : IsAdjointDbarB ρ (p + s + v) 0 := by
    refine (isAdjointDbarB_zero_iff hρ).2 ⟨(hpm.add hρ hsm).add hρ hvc.1,
      fun u r hu hr hur ↦ ?_⟩
    have h1 : ipB ρ r p = 0 := by
      rw [← hp0]
      exact ipB_degPart_zero hρ hr hur p
    have h2 : ipB ρ r s = 0 := ((isAdjointDbarB_zero_iff hρ).1 hS.2.1).2 u r hu hr hur
    have h3 : ipB ρ r v = 0 := by
      rw [← ipB_conj_symm hρ, hvc.2 r ⟨hr, hur.isWeakDbarB_zero hρ hu hr⟩, map_zero]
    rw [ipB_add_right hρ hr (hpm.add hρ hsm) hvc.1, ipB_add_right hρ hr hpm hsm,
      h1, h2, h3, add_zero, add_zero]
  have hk := isAdjointDbarB_sub hρ hs' hY
  have e : s' - (p + s + v) = (f - p - s - v) - (f - s') := by abel
  have hfs := hf.sub hρ hs'.1
  have h0 : ipB ρ (s' - (p + s + v)) (s' - (p + s + v)) = 0 := by
    have h1 := space_ipB_remainder hρ hn hf hp hS hvc hp0 hsn hX hk
    have h2 : ipB ρ (f - s') (s' - (p + s + v)) = 0 :=
      ((isAdjointDbarB_zero_iff hρ).1 hk).2 w _ hwm.1 hfs hws
    conv_lhs => arg 2; rw [e]
    rw [ipB_sub_left hρ hX.1 hfs hk.1, h1, h2, sub_zero]
  have hz := tangEq_zero_of_ipB_self hρ hk.1 h0
  refine TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) ?_ hws
  filter_upwards [hz] with x hx
  rw [tang_zero, e, tang_sub, sub_eq_zero] at hx
  exact hx.symm

/-- The homotopy relation of p. 251, `∂̄_b K_b f + K_b ∂̄_b f = f - P_b f - S_b f`, for `n ≥ 2`.
Here `P_b` acts on the component of degree `0` and `S_b` on that of degree `n - 1`. -/
theorem homotopyB (hρ : IsDefining ρ) (hn : 2 ≤ n) {s w : Form n}
    (hfg : IsWeakDbarB ρ f g) (hp : IsProjB ρ (degPart 0 f) p)
    (hS : IsSzegoB ρ (degPart (n - 1) f) s)
    (hv : IsCanonicalB ρ g v) (hw : IsCanonicalB ρ f w) :
    IsWeakDbarB ρ w (f - p - s - v) := by
  have hf := hw.1
  have hf0 := hf.degPart hρ 0
  have hfn := hf.degPart hρ (n - 1)
  -- `p` has only degree `0`
  have hp' : IsProjB ρ (CH.degPart 0 f) (CH.degPart 0 p) := by
    refine ⟨hf0, space_closed_degPart hρ hp.2.1 0, ?_⟩
    have h := space_coclosed_degPart hρ hp.2.2 0
    rwa [space_degPart_sub, space_degPart_degPart, ite_eq_left rfl] at h
  -- and `s` only degree `n - 1`
  have hS' : IsSzegoB ρ (CH.degPart (n - 1) f) (CH.degPart (n - 1) s) := by
    refine ⟨hfn, isAdjointDbarB_degPart hρ hS.2.1 _, fun k hk ↦ ?_⟩
    have e : CH.degPart (n - 1) f - CH.degPart (n - 1) s =
        CH.degPart (n - 1) (CH.degPart (n - 1) f - s) := by
      rw [space_degPart_sub, space_degPart_degPart, ite_eq_left rfl]
    rw [e, ipB_degPart_left]
    exact hS.2.2 _ (isAdjointDbarB_degPart hρ hk _)
  have h := space_homotopy hρ hn hfg hp' hS' hv hw
    (by rw [space_degPart_degPart, ite_eq_left rfl])
    (by rw [space_degPart_degPart, ite_eq_left rfl])
  refine TangEq.isWeakDbarB (Filter.Eventually.of_forall fun _ ↦ rfl) ?_ h
  filter_upwards [hp.tangEq hρ hp', hS.tangEq hρ hS'] with x h1 h2
  simp only [tang_sub, h1, h2]

end CH
