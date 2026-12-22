/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.DDbar.Operators

/-!
# Theorem 6.3: homotopy formulas for `∂∂̄`

`D_α` and `Π_α` are projections on the `d`-closed and on the `∂∂̄`-closed forms, and `M_α` is a
homotopy operator for `i∂∂̄`. Everything is algebra with the relations of
`CanonicalHomotopy.DDbar.Operators` and their conjugates. Parts (a), (b) and (6.4) hold for forms
of any bidegree (`theorem63_a_general`, `theorem63_b_general`, `opMdd_ddbar`).
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ComplexConjugate ComplexOrder ContDiff

namespace CH

variable {n q : ℕ} {α : ℝ} {f g θ : PQForm n}

/-! ### The conjugate operators -/

theorem pqSmooth_opKbar (α : ℝ) (f : PQForm n) : PQSmooth (opKbar α f) :=
  (pqSmooth_opK α _).conjugate

theorem pqSmooth_opQbar (α : ℝ) (f : PQForm n) : PQSmooth (opQbar α f) :=
  (pqSmooth_opQ α _).conjugate

theorem opKbar_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opKbar α f) (opKbar α g) :=
  pqConj_congr (opK_congr hα hg.conjugate (pqConj_congr h))

theorem opQbar_congr (hα : 0 < α) (hg : PQBall g) (h : EqBall f g) :
    EqBall (opQbar α f) (opQbar α g) :=
  pqConj_congr (opQ_congr hα hg.conjugate (pqConj_congr h))

theorem opKbar_smul (hα : 0 < α) (c : ℂ) (hf : PQBall f) :
    EqBall (opKbar α (c • f)) (c • opKbar α f) := by
  have := pqConj_congr (opK_smul hα (conj c) hf.conjugate)
  simpa only [opKbar, pqConj_smul, Complex.conj_conj] using this

theorem opQbar_sub (hα : 0 < α) (hf : PQBall f) (hg : PQBall g) :
    EqBall (opQbar α (f - g)) (opQbar α f - opQbar α g) := by
  have := pqConj_congr (opQ_sub hα hf.conjugate hg.conjugate)
  simpa only [opQbar, pqConj_sub] using this

theorem pqD_opQbar (hα : 0 < α) (hf : PQBall f) : EqBall (pqD (opQbar α f)) 0 := by
  have := pqConj_congr (pqDbar_opQ hα hf.conjugate)
  simpa only [opQbar, pqD_pqConj, pqConj_zero] using this

theorem opQbar_eq_self (hα : 0 < α) (hf : PQBall f) (h : EqBall (pqD f) 0) :
    EqBall (opQbar α f) f := by
  have h1 := pqConj_congr h
  rw [← pqDbar_pqConj, pqConj_zero] at h1
  simpa only [opQbar, pqConj_pqConj] using pqConj_congr (opQ_eq_self hα hf.conjugate h1)

/-- `K̄_α∂f = f - Q̄_α f`. -/
theorem opKbar_pqD (hα : 0 < α) (hf : PQBall f) :
    EqBall (opKbar α (pqD f)) (f - opQbar α f) := by
  have := pqConj_congr (opK_pqDbar hα hf.conjugate)
  simpa only [opKbar, opQbar, pqConj_sub, pqDbar_pqConj, pqConj_pqConj] using this

/-- `∂K̄_α = Q̄_α` on the forms without component of degree `(0,q)`. -/
theorem pqD_opKbar (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ J, EqOn (f ∅ J) 0 (dom (rhoBall n))) :
    EqBall (pqD (opKbar α f)) (opQbar α f) := by
  have := pqConj_congr (pqDbar_opK hα hf.conjugate fun I z hz ↦ by simp [pqConj, h0 I hz])
  simpa only [opKbar, opQbar, pqD_pqConj] using this

theorem pqDbar_opKbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqDbar (opKbar α f)) (-opKbar (α + 1) (pqDbar f)) := by
  have := pqConj_congr (pqD_opK hα hf.conjugate)
  simpa only [opKbar, pqDbar_pqConj, pqConj_neg, pqD_pqConj] using this

theorem pqDbar_opQbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (pqDbar (opQbar α f)) (opQbar (α + 1) (pqDbar f)) := by
  have := pqConj_congr (pqD_opQ hα hf.conjugate)
  simpa only [opQbar, pqDbar_pqConj, pqD_pqConj] using this

/-- `Q_α` acts on the coefficients of `dζ_I` separately. -/
theorem opQ_eq_zero (hα : 0 < α) (hf : PQBall f) {I : Finset (Fin n)}
    (h : BallEq (f I) 0) : BallEq (opQ α f I) 0 :=
  opQ_unique hα hf (fun _ ↦ .zero)
    ⟨(hf I).memL2 hα, ⟨MemL2.zero, IsWeakDbar.zero⟩,
      isCoclosedL2_zero.congr (by simpa using h.symm.aeForm)⟩

theorem opQbar_eq_zero (hα : 0 < α) (hf : PQBall f) {J : Finset (Fin n)}
    (h : ∀ I, EqOn (f I J) 0 (dom (rhoBall n))) (I : Finset (Fin n)) :
    EqOn (opQbar α f I J) 0 (dom (rhoBall n)) := fun z hz ↦ by
  have := opQ_eq_zero hα hf.conjugate (I := J) (fun K w hw ↦ by simp [pqConj, h K hw]) I hz
  simp only [Pi.zero_apply] at this
  simp [opQbar, pqConj, this]

/-! ### The two products -/

/-- `(I - Q̄_α)(I - Q_α)`. -/
theorem opKbar_opK_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opKbar α (opK (α + 1) (pqD (pqDbar f))))
      (-(f - opQ α f - opQbar α f + opQbar α (opQ α f))) := by
  have hQ : PQBall (f - opQ α f) := hf.sub (.opQ α f)
  have h1 : EqBall (opK (α + 1) (pqD (pqDbar f))) ((-1 : ℂ) • pqD (f - opQ α f)) := by
    have := (pqD_opK hα hf.dbar).neg.symm.trans (pqD_congr (opK_pqDbar hα hf)).neg
    simpa using this
  refine ((opKbar_congr hα (hQ.d.smul _) h1).trans (opKbar_smul hα _ hQ.d)).trans
    fun I J z hz ↦ ?_
  have h2 := opKbar_pqD hα hQ I J hz
  have h3 := opQbar_sub hα hf (.opQ α f) I J hz
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
  rw [h2, h3]
  ring

/-- `(I - Q_α)(I - Q̄_α)`. -/
theorem opK_opKbar_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opK α (opKbar (α + 1) (pqD (pqDbar f))))
      (f - opQ α f - opQbar α f + opQ α (opQbar α f)) := by
  have hα' : 0 < α + 1 := by linarith
  have h := pqConj_congr (opKbar_opK_ddbar hα hf.conjugate)
  have e : EqBall (pqConj (opKbar α (opK (α + 1) (pqD (pqDbar (pqConj f))))))
      (-opK α (opKbar (α + 1) (pqD (pqDbar f)))) := by
    rw [pqDbar_pqConj, pqD_pqConj, opKbar, pqConj_pqConj]
    have h1 : EqBall (pqConj (opK (α + 1) (pqConj (pqDbar (pqD f)))))
        ((-1 : ℂ) • opKbar (α + 1) (pqD (pqDbar f))) :=
      (opKbar_congr (f := pqDbar (pqD f)) hα' (hf.dbar.d.smul (-1))
        (by simpa using (pqD_pqDbar hf).neg.symm)).trans (opKbar_smul hα' _ hf.dbar.d)
    have hs := (pqSmooth_opKbar (α + 1) (pqD (pqDbar f))).pqBall
    simpa using (opK_congr hα (hs.smul _) h1).trans (opK_smul hα _ hs)
  have h2 := e.symm.trans h
  simpa only [pqConj_neg, neg_neg, opQbar, pqConj_pqConj, pqConj_sub, pqConj_add,
    sub_right_comm] using h2.neg

/-- `∂∂̄K̄_αK_{α+1} = -Q̄_{α+1}Q_{α+1}` on the forms without components of degrees `(p,0)` and
`(0,q)`. -/
theorem ddbar_opKbar_opK (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) (h1 : BallEq (f ∅) 0) :
    EqBall (pqD (pqDbar (opKbar α (opK (α + 1) f)))) (-opQbar (α + 1) (opQ (α + 1) f)) := by
  have hα' : 0 < α + 1 := by linarith
  have hQ := PQBall.opQ (α + 1) f
  have e1 : EqBall (pqDbar (opKbar α (opK (α + 1) f)))
      ((-1 : ℂ) • opKbar (α + 1) (opQ (α + 1) f)) := by
    have := (pqDbar_opKbar hα (PQBall.opK (α + 1) f)).trans
      (opKbar_congr hα' hQ (pqDbar_opK hα' hf h0)).neg
    simpa using this
  refine (pqD_congr e1).trans ?_
  rw [pqD_smul]
  have e2 := pqD_opKbar hα' hQ fun J ↦ opQ_eq_zero hα' hf h1 J
  simpa using e2.neg

/-- `∂∂̄K_αK̄_{α+1} = Q_{α+1}Q̄_{α+1}` on the same forms. -/
theorem ddbar_opK_opKbar (hα : 0 < α) (hf : PQBall f)
    (h0 : ∀ I, EqOn (f I ∅) 0 (dom (rhoBall n))) (h1 : BallEq (f ∅) 0) :
    EqBall (pqD (pqDbar (opK α (opKbar (α + 1) f)))) (opQ (α + 1) (opQbar (α + 1) f)) := by
  have hα' : 0 < α + 1 := by linarith
  have hQ := (pqSmooth_opQbar (α + 1) f).pqBall
  have hK := (pqSmooth_opKbar (α + 1) f).pqBall
  have e1 : EqBall (pqD (opK α (opKbar (α + 1) f)))
      ((-1 : ℂ) • opK (α + 1) (opQbar (α + 1) f)) := by
    have := (pqD_opK hα hK).trans (opK_congr hα' hQ (pqD_opKbar hα' hf h1)).neg
    simpa using this
  refine (pqD_pqDbar (PQBall.opK α _)).trans ((pqDbar_congr e1).neg.trans ?_)
  rw [pqDbar_smul]
  have e2 := pqDbar_opK hα' hQ fun I ↦ opQbar_eq_zero hα' hf h0 I
  simpa using e2

/-! ### Theorem 6.3 -/

/-- **(6.4)** for forms of any bidegree: `M_α(i∂∂̄u) = u - Π_α u`. -/
theorem opMdd_ddbar (hα : 0 < α) (hf : PQBall f) :
    EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f) := by
  have hα' : 0 < α + 1 := by linarith
  have hd := hf.dbar.d
  have e1 := ((opKbar_congr hα ((PQBall.opK (α + 1) _).smul Complex.I)
    (opK_smul hα' Complex.I hd)).trans (opKbar_smul hα Complex.I (PQBall.opK (α + 1) _))).trans
      ((opKbar_opK_ddbar hα hf).smul Complex.I)
  have hK := (pqSmooth_opKbar (α + 1) (pqD (pqDbar f))).pqBall
  have e2 := ((opK_congr hα (hK.smul Complex.I)
    (opKbar_smul hα' Complex.I hd)).trans (opK_smul hα Complex.I hK)).trans
      ((opK_opKbar_ddbar hα hf).smul Complex.I)
  intro I J z hz
  have h1 := e1 I J hz
  have h2 := e2 I J hz
  simp only [opMdd, opPi, opD, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]
  linear_combination (-(f I J z) + opQ α f I J z + opQbar α f I J z -
    (opQbar α (opQ α f) I J z + opQ α (opQbar α f) I J z) / 2) * Complex.I_sq

theorem pqSmooth_opD (α : ℝ) (f : PQForm n) : PQSmooth (opD α f) :=
  ((pqSmooth_opQbar α _).add (pqSmooth_opQ α _)).smul _

theorem pqD_add (hf : PQBall f) (hg : PQBall g) : EqBall (pqD (f + g)) (pqD f + pqD g) := by
  have := pqD_sub hf (hg.smul (-1))
  rw [pqD_smul] at this
  simpa [sub_eq_add_neg] using this

theorem pqDbar_add (hf : PQBall f) (hg : PQBall g) :
    EqBall (pqDbar (f + g)) (pqDbar f + pqDbar g) := fun I ↦ dbar_add_ballEq (hf I) (hg I)

theorem pqD_opD (hα : 0 < α) (hf : PQBall f) : EqBall (pqD (opD α f)) 0 := by
  have hα' : 0 < α + 1 := by linarith
  have hQ := (pqSmooth_opQbar α f).pqBall
  have h1 := pqD_opQbar hα (PQBall.opQ α f)
  have h2 : EqBall (pqD (opQ α (opQbar α f))) 0 := ((pqD_opQ hα hQ).trans
    (opQ_congr hα' (fun _ _ ↦ .zero) (pqD_opQbar hα hf))).trans fun I ↦
      opQ_eq_zero hα' (fun _ _ ↦ .zero) fun _ _ _ ↦ rfl
  rw [opD, pqD_smul]
  have := ((pqD_add (pqSmooth_opQbar α _).pqBall (PQBall.opQ α _)).trans
    (h1.add h2)).smul (1 / 2)
  simpa using this

theorem pqDbar_opD (hα : 0 < α) (hf : PQBall f) : EqBall (pqDbar (opD α f)) 0 := by
  have h := pqConj_congr (pqD_opD hα hf.conjugate)
  have e : pqConj (opD α (pqConj f)) = opD α f := by
    simp only [opD, pqConj_smul, pqConj_add, opQbar, pqConj_pqConj]
    rw [add_comm]
    simp [Complex.conj_ofNat]
  rwa [← pqDbar_pqConj, e, pqConj_zero] at h

/-- Theorem 6.3 (a) for forms of any bidegree. -/
theorem theorem63_a_general (hα : 0 < α) (hf : PQBall f) :
    PQSmooth (opD α f) ∧ EqBall (pqD (opD α f)) 0 ∧ EqBall (pqDbar (opD α f)) 0 ∧
      (EqBall (pqD f) 0 → EqBall (pqDbar f) 0 → EqBall (opD α f) f) := by
  refine ⟨pqSmooth_opD α f, pqD_opD hα hf, pqDbar_opD hα hf, fun h1 h2 ↦ ?_⟩
  have e1 := opQ_eq_self hα hf h2
  have e2 := opQbar_eq_self hα hf h1
  have e3 := (opQbar_congr hα hf e1).trans e2
  have e4 := (opQ_congr hα hf e2).trans e1
  intro I J z hz
  simp only [opD, Pi.smul_apply, Pi.add_apply, e3 I J hz, e4 I J hz, smul_eq_mul]
  ring

/-- Theorem 6.3 (b) for forms of any bidegree. -/
theorem theorem63_b_general (hα : 0 < α) (hf : PQBall f) :
    PQSmooth (opPi α f) ∧ EqBall (pqD (pqDbar (opPi α f))) 0 ∧
      (EqBall (pqD (pqDbar f)) 0 → EqBall (opPi α f) f) := by
  have hQ := PQBall.opQ α f
  have hQb := (pqSmooth_opQbar α f).pqBall
  have hD := (pqSmooth_opD α f).pqBall
  have db0 : pqDbar (0 : PQForm n) = 0 := by simpa using pqDbar_smul 0 (0 : PQForm n)
  refine ⟨((pqSmooth_opQ α f).add (pqSmooth_opQbar α f)).sub (pqSmooth_opD α f), ?_, fun h ↦ ?_⟩
  · have e1 : EqBall (pqDbar (opPi α f)) (pqDbar (opQbar α f)) := by
      have := (pqDbar_sub (hQ.add hQb) hD).trans
        (((pqDbar_add hQ hQb).trans ((pqDbar_opQ hα hf).add (.refl _))).sub (pqDbar_opD hα hf))
      simpa [opPi] using this
    have e2 := (pqD_pqDbar hQb).trans (pqDbar_congr (pqD_opQbar hα hf)).neg
    rw [db0, neg_zero] at e2
    exact (pqD_congr e1).trans e2
  · have hz : PQBall (0 : PQForm n) := fun _ _ ↦ .zero
    have hα' : 0 < α + 1 := by linarith
    have e : EqBall (opMdd α (Complex.I • pqD (pqDbar f))) 0 := by
      have k0 : ∀ {β : ℝ}, 0 < β → EqBall (opK β (0 : PQForm n)) 0 := fun hβ ↦ by
        simpa using opK_smul hβ 0 hz
      have k1 : ∀ {β : ℝ}, 0 < β → EqBall (opKbar β (0 : PQForm n)) 0 := fun hβ ↦ by
        simpa using opKbar_smul hβ 0 hz
      have h' : EqBall (Complex.I • pqD (pqDbar f)) 0 := by simpa using h.smul Complex.I
      have a1 := (opKbar_congr hα hz ((opK_congr hα' hz h').trans (k0 hα'))).trans (k1 hα)
      have a2 := (opK_congr hα hz ((opKbar_congr hα' hz h').trans (k1 hα'))).trans (k0 hα)
      simpa [opMdd] using (a1.sub a2).smul (Complex.I / 2)
    intro I J z hz
    have := (opMdd_ddbar hα hf I J hz).symm.trans (e I J hz)
    exact (sub_eq_zero.1 this).symm

/-- `D_α = I - R_α d`, for forms of any bidegree. -/
theorem opD_eq_sub_opRd (hα : 0 < α) (hf : PQBall f) : EqBall (opD α f) (f - opRd α f) := by
  have hQ := PQBall.opQ α f
  have hQb := (pqSmooth_opQbar α f).pqBall
  have a1 := opKbar_pqD hα hf
  have a2 := opK_pqDbar hα hf
  have a3 := (opKbar_congr hα (hf.sub hQ).d (pqD_congr a2)).trans (opKbar_pqD hα (hf.sub hQ))
  have a4 := (opK_congr hα (hf.sub hQb).dbar (pqDbar_congr a1)).trans
    (opK_pqDbar hα (hf.sub hQb))
  have b3 := opQbar_sub hα hf hQ
  have b4 := opQ_sub hα hf hQb
  intro I J z hz
  have h1 := a1 I J hz
  have h2 := a2 I J hz
  have h3 := a3 I J hz
  have h4 := a4 I J hz
  have h5 := b3 I J hz
  have h6 := b4 I J hz
  simp only [opD, opRd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- **Theorem 6.3 (a)**: `D_α` is a projection onto the forms with `∂f = 0` and `∂̄f = 0`; for a
form of pure bidegree this is `df = 0`. The paper states it for `(q,q)`-forms; it holds in every
bidegree, with `∂̄K_α` and `∂K̄_α` read as the projections `opQ` and `opQbar`. -/
theorem theorem63_a (hα : 0 < α) (hf : PQSmooth f) :
    PQSmooth (opD α f) ∧ EqBall (pqD (opD α f)) 0 ∧ EqBall (pqDbar (opD α f)) 0 ∧
      (EqBall (pqD f) 0 → EqBall (pqDbar f) 0 → EqBall (opD α f) f) :=
  theorem63_a_general hα hf.pqBall

/-- **Theorem 6.3 (b)**: `Π_α` is a projection onto the `∂∂̄`-closed forms.
The paper states it for `(q,q)`-forms; it holds in every bidegree, with
`∂̄K_α` and `∂K̄_α` read as the projections `opQ` and `opQbar`. -/
theorem theorem63_b (hα : 0 < α) (hf : PQSmooth f) :
    PQSmooth (opPi α f) ∧ EqBall (pqD (pqDbar (opPi α f))) 0 ∧
      (EqBall (pqD (pqDbar f)) 0 → EqBall (opPi α f) f) :=
  theorem63_b_general hα hf.pqBall

/-- **Theorem 6.3 (c), (6.4)**: `M_α(i∂∂̄u) = u - Π_α u`.
The paper states it for `(q,q)`-forms; it holds in every bidegree, with
`∂̄K_α` and `∂K̄_α` read as the projections `opQ` and `opQbar`. -/
theorem theorem63_c1 (hα : 0 < α) (hf : PQSmooth f) :
    EqBall (opMdd α (Complex.I • pqD (pqDbar f))) (f - opPi α f) :=
  opMdd_ddbar hα hf.pqBall

/-- **Theorem 6.3 (c), (6.5)**: `i∂∂̄M_α θ = D_{α+1} θ = θ - R_{α+1} dθ`. The hypothesis
`1 ≤ q` is not in the print, but it is necessary (NOTEBOOK N-101). -/
theorem theorem63_c2 (hα : 0 < α) (hθ : PQSmooth θ) (hq : 1 ≤ q) (hd : IsBidegree q q θ) :
    EqBall (Complex.I • pqD (pqDbar (opMdd α θ))) (opD (α + 1) θ) ∧
      EqBall (opD (α + 1) θ) (θ - opRd (α + 1) θ) := by
  refine ⟨?_, opD_eq_sub_opRd (by linarith) hθ.pqBall⟩
  have hq' : q ≠ 0 := by lia
  have h0 : ∀ I, EqOn (θ I ∅) 0 (dom (rhoBall n)) := fun I z _ ↦
    congrFun (hd.apply_empty_right hq' I) z
  have h1 : BallEq (θ ∅) 0 := fun J z _ ↦ congrFun (hd.apply_empty_left hq' J) z
  have e1 := ddbar_opKbar_opK hα hθ.pqBall h0 h1
  have e2 := ddbar_opK_opKbar hα hθ.pqBall h0 h1
  have hA := (pqSmooth_opKbar α (opK (α + 1) θ)).pqBall
  have hB := PQBall.opK α (opKbar (α + 1) θ)
  have e3 := ((pqD_congr (pqDbar_sub hA hB)).trans (pqD_sub hA.dbar hB.dbar)).trans (e1.sub e2)
  rw [opMdd, pqDbar_smul, pqD_smul]
  intro I J z hz
  have := e3 I J hz
  simp only [opD, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    at this ⊢
  rw [this]
  linear_combination (-(opQbar (α + 1) (opQ (α + 1) θ) I J z +
    opQ (α + 1) (opQbar (α + 1) θ) I J z) / 2) * Complex.I_sq

end CH
