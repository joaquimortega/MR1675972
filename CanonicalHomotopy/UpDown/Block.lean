/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Stub.FibreAlgebra

/-!
# The algebra of one more variable

Covectors on `ℂⁿ⁺¹` are pairs `g = a + (terms with dw̄)`; here `lowPart g = a` and
`topPart g` are the coefficients of the forms without and with the last differential. The file
contains the block matrices, the signs, the wedge product and `formInner` in these terms; see
`blueprint/M09_UpDown.md`, section 2.
-/

@[expose] public noncomputable section

open Set Finset Matrix
open scoped ComplexConjugate ComplexOrder

namespace CH

variable {n : ℕ}

/-! ## Index sets -/

/-- A subset of `{0, …, n-1}` seen in `{0, …, n}`. -/
def lowSet (I : Finset (Fin n)) : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb

@[simp] theorem castSucc_mem_lowSet {I : Finset (Fin n)} {j : Fin n} :
    Fin.castSucc j ∈ lowSet I ↔ j ∈ I := by simp [lowSet]

@[simp] theorem last_notMem_lowSet (I : Finset (Fin n)) : Fin.last n ∉ lowSet I := by
  simp [lowSet, Fin.castSucc_ne_last]

@[simp] theorem card_lowSet (I : Finset (Fin n)) : #(lowSet I) = #I := card_map _

theorem card_insert_last (I : Finset (Fin n)) : #(insert (Fin.last n) (lowSet I)) = #I + 1 := by
  rw [card_insert_of_notMem (last_notMem_lowSet I), card_lowSet]

/-- Every subset of `{0, …, n}` is `I` or `I ∪ {n}`. -/
theorem finset_up_cases (J : Finset (Fin (n + 1))) :
    ∃ I : Finset (Fin n), J = lowSet I ∨ J = insert (Fin.last n) (lowSet I) := by
  refine ⟨Finset.univ.filter fun j ↦ Fin.castSucc j ∈ J, ?_⟩
  by_cases h : Fin.last n ∈ J
  · right
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [h, Fin.castSucc_ne_last]
  · left
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [h]

/-- Sums over subsets of `{0, …, n}`. -/
theorem sum_finset_up {M : Type*} [AddCommMonoid M] (F : Finset (Fin (n + 1)) → M) :
    ∑ J, F J = ∑ I, F (lowSet I) + ∑ I, F (insert (Fin.last n) (lowSet I)) := by
  have h0 : (Finset.univ : Finset (Fin (n + 1))) = insert (Fin.last n) (lowSet Finset.univ) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have h1 : ∀ H : Finset (Fin (n + 1)) → M,
      ∑ J ∈ (lowSet (Finset.univ : Finset (Fin n))).powerset, H J = ∑ I, H (lowSet I) := by
    intro H
    refine (Finset.sum_bij (fun I _ ↦ lowSet I) (fun I _ ↦ ?_) (fun I _ J _ h ↦ ?_)
      (fun J hJ ↦ ?_) fun _ _ ↦ rfl).symm
    · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.subset_univ I))
    · exact Finset.map_injective _ h
    · obtain ⟨I, hI | hI⟩ := finset_up_cases J
      · exact ⟨I, Finset.mem_univ I, hI.symm⟩
      · exact absurd (Finset.mem_powerset.1 hJ (hI ▸ Finset.mem_insert_self _ _))
          (last_notMem_lowSet _)
  rw [← Finset.powerset_univ, h0, Finset.sum_powerset_insert (last_notMem_lowSet _), h1,
    h1 fun J ↦ F (insert (Fin.last n) J)]

theorem lowSet_erase (I : Finset (Fin n)) (j : Fin n) :
    (lowSet I).erase (Fin.castSucc j) = lowSet (I.erase j) := by
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp

theorem lowSet_insert (I : Finset (Fin n)) (j : Fin n) :
    insert (Fin.castSucc j) (lowSet I) = lowSet (insert j I) := by
  simp [lowSet, Finset.map_insert]

theorem insert_last_erase (I : Finset (Fin n)) (j : Fin n) :
    (insert (Fin.last n) (lowSet I)).erase (Fin.castSucc j) =
      insert (Fin.last n) (lowSet (I.erase j)) := by
  rw [← lowSet_erase, Finset.erase_insert_of_ne (Fin.castSucc_ne_last j).symm]

theorem insert_last_insert (I : Finset (Fin n)) (j : Fin n) :
    insert (Fin.castSucc j) (insert (Fin.last n) (lowSet I)) =
      insert (Fin.last n) (lowSet (insert j I)) := by
  rw [Finset.insert_comm, lowSet_insert]

/-! ## Signs -/

theorem sgn_castSucc_lowSet (j : Fin n) (I : Finset (Fin n)) :
    sgn (Fin.castSucc j) (lowSet I) = sgn j I := by
  simp only [sgn, lowSet, Finset.filter_map, card_map]
  rfl

theorem sgn_castSucc_insert (j : Fin n) (I : Finset (Fin n)) :
    sgn (Fin.castSucc j) (insert (Fin.last n) (lowSet I)) = sgn j I := by
  rw [← sgn_castSucc_lowSet j I]
  simp only [sgn, Finset.filter_insert, not_lt.2 (Fin.le_last (Fin.castSucc j)), ite_false]

theorem sgn_last_lowSet (I : Finset (Fin n)) : sgn (Fin.last n) (lowSet I) = (-1) ^ #I := by
  rw [sgn, Finset.filter_true_of_mem, card_lowSet]
  intro i hi
  exact lt_of_le_of_ne (Fin.le_last i) fun h ↦ last_notMem_lowSet I (h ▸ hi)

theorem sgn_last_insert (I : Finset (Fin n)) :
    sgn (Fin.last n) (insert (Fin.last n) (lowSet I)) = (-1) ^ #I := by
  rw [← sgn_last_lowSet, sgn, Finset.filter_insert, ite_eq_right (lt_irrefl _), sgn]

/-! ## The two parts of a covector -/

/-- The part of a covector on `ℂⁿ⁺¹` without the last differential. -/
def lowPart (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ := g (lowSet I)

/-- The coefficients of `dz̄_I ∧ dw̄`. -/
def topPart (g : Finset (Fin (n + 1)) → ℂ) (I : Finset (Fin n)) : ℂ :=
  g (insert (Fin.last n) (lowSet I))

theorem lowPart_wedge (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ) :
    lowPart (wedge a g) = wedge (Fin.init a) (lowPart g) := by
  ext I
  simp only [lowPart, wedge]
  rw [lowSet, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ _ (congrArg₂ _ (sgn_castSucc_lowSet j I) rfl) (congrArg g (lowSet_erase I j))

theorem topPart_wedge (a : Fin (n + 1) → ℂ) (g : Finset (Fin (n + 1)) → ℂ)
    (I : Finset (Fin n)) : topPart (wedge a g) I =
      (-1) ^ #I * a (Fin.last n) * lowPart g I + wedge (Fin.init a) (topPart g) I := by
  simp only [topPart, wedge]
  rw [Finset.sum_insert (last_notMem_lowSet I), sgn_last_insert,
    Finset.erase_insert (last_notMem_lowSet I)]
  congr 1
  conv_lhs => rw [show lowSet I = I.map Fin.castSuccEmb from rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ _ (congrArg₂ _ (sgn_castSucc_insert j I) rfl)
    (congrArg g (insert_last_erase I j))

theorem lowPart_lift (f : Form n) (x : Fin (n + 1) → ℂ) :
    lowPart (lift f · x) = (f · (Fin.init x)) := by
  ext I
  simp [lowPart, lift]

theorem topPart_lift (f : Form n) (x : Fin (n + 1) → ℂ) : topPart (lift f · x) = 0 := by
  ext I
  simp [topPart, lift]

/-! ## Block matrices -/

/-- The block diagonal matrix with blocks `G` and `1`, the last index being the second block. -/
def blockUp (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k ↦ Fin.lastCases (motive := fun _ ↦ ℂ)
    (Fin.lastCases (motive := fun _ ↦ ℂ) 1 (fun _ ↦ 0) k)
    (fun j' ↦ Fin.lastCases (motive := fun _ ↦ ℂ) 0 (fun k' ↦ G j' k') k) j

variable (G : Matrix (Fin n) (Fin n) ℂ)

@[simp] theorem blockUp_castSucc (j k : Fin n) :
    blockUp G (Fin.castSucc j) (Fin.castSucc k) = G j k := by simp [blockUp]

@[simp] theorem blockUp_castSucc_last (j : Fin n) :
    blockUp G (Fin.castSucc j) (Fin.last n) = 0 := by simp [blockUp]

@[simp] theorem blockUp_last_castSucc (k : Fin n) :
    blockUp G (Fin.last n) (Fin.castSucc k) = 0 := by simp [blockUp]

@[simp] theorem blockUp_last : blockUp G (Fin.last n) (Fin.last n) = 1 := by simp [blockUp]

/-- A determinant whose last row and column vanish outside the corner. -/
theorem det_corner {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (h : ∀ j : Fin k, A (Fin.last k) (Fin.castSucc j) = 0) :
    A.det = A (Fin.last k) (Fin.last k) *
      (A.submatrix (Fin.castSucc (n := k)) (Fin.castSucc (n := k))).det := by
  rw [Matrix.det_succ_row A (Fin.last k), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · simp [Fin.succAbove_last, ← two_mul]
  · intro j _
    simp [h j]

theorem blockUp_det : (blockUp G).det = G.det := by
  rw [det_corner _ (blockUp_last_castSucc G), blockUp_last, one_mul]
  congr 1
  ext j k
  simp

theorem blockUp_inv (hG : IsUnit G.det) : (blockUp G)⁻¹ = blockUp G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · simp
  · simp [(Fin.castSucc_ne_last k).symm]
  · simp [Fin.castSucc_ne_last j]
  · simp only [blockUp_castSucc, blockUp_castSucc_last, zero_mul, add_zero]
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv G hG]
    simp [Matrix.one_apply]

theorem blockUp_posDef (hG : G.PosDef) : (blockUp G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext j k
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · simp
    · simp
    · simp
    · simpa using hG.isHermitian.apply j k
  · have h : star x ⬝ᵥ (blockUp G *ᵥ x) =
        star (Fin.init x) ⬝ᵥ (G *ᵥ (Fin.init x)) + star (x (Fin.last n)) * x (Fin.last n) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.init]
    rw [h]
    by_cases h0 : Fin.init x = (0 : Fin n → ℂ)
    · have hl : x (Fin.last n) ≠ 0 := fun hl ↦ hx (by
        ext i
        refine Fin.lastCases hl (fun j ↦ congrFun h0 j) i)
      rw [h0]
      simpa using star_mul_self_pos hl.isUnit.isRegular
    · exact add_pos_of_pos_of_nonneg (hG.dotProduct_mulVec_pos h0) (star_mul_self_nonneg _)

/-! ## `formInner` -/

theorem orderEmbOfFin_lowSet (I : Finset (Fin n)) {k : ℕ} (h : #I = k) (i : Fin k) :
    (lowSet I).orderEmbOfFin ((card_lowSet I).trans h) i =
      Fin.castSucc (I.orderEmbOfFin h i) := by
  refine (congrFun (Finset.orderEmbOfFin_unique (s := lowSet I) ((card_lowSet I).trans h)
    (f := fun i ↦ Fin.castSucc (I.orderEmbOfFin h i)) (fun i ↦ ?_) ?_) i).symm
  · simp
  · exact Fin.strictMono_castSucc.comp (I.orderEmbOfFin h).strictMono

theorem orderEmbOfFin_insert_last (I : Finset (Fin n)) {k : ℕ} (h : #I = k) (i : Fin (k + 1)) :
    (insert (Fin.last n) (lowSet I)).orderEmbOfFin
        ((card_insert_last I).trans (congrArg (· + 1) h)) i =
      Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) (Fin.last n)
        (fun i ↦ Fin.castSucc (I.orderEmbOfFin h i)) i := by
  refine (congrFun (Finset.orderEmbOfFin_unique (s := insert (Fin.last n) (lowSet I))
    ((card_insert_last I).trans (congrArg (· + 1) h))
    (f := fun i ↦ Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) (Fin.last n)
        (fun i ↦ Fin.castSucc (I.orderEmbOfFin h i)) i) (fun i ↦ ?_) ?_) i).symm
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.2 (Fin.le_last j))
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using hij

/-- The minors of `blockUp G` without the last index. -/
theorem gramMatrix_low_low (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (lowSet I) (lowSet J) = gramMatrix G I J := by
  by_cases h : #J = #I
  · rw [gramMatrix_eq_det _ (card_lowSet I) ((card_lowSet J).trans h), gramMatrix_eq_det G rfl h]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [orderEmbOfFin_lowSet I rfl, orderEmbOfFin_lowSet J h, blockUp_castSucc]
  · rw [gramMatrix_eq_zero _ (by simpa using h), gramMatrix_eq_zero _ h]

/-- The minors of `blockUp G` with the last index in rows and columns. -/
theorem gramMatrix_top_top (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (insert (Fin.last n) (lowSet I)) (insert (Fin.last n) (lowSet J)) =
      gramMatrix G I J := by
  by_cases h : #J = #I
  · rw [gramMatrix_eq_det _ (card_insert_last I)
      ((card_insert_last J).trans (congrArg (· + 1) h)), gramMatrix_eq_det G rfl h, det_corner]
    · simp only [Matrix.submatrix_apply]
      rw [orderEmbOfFin_insert_last I rfl, orderEmbOfFin_insert_last J h, Fin.lastCases_last,
        Fin.lastCases_last, blockUp_last, one_mul]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply]
      rw [orderEmbOfFin_insert_last I rfl, orderEmbOfFin_insert_last J h, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc, blockUp_castSucc]
    · intro j
      simp only [Matrix.submatrix_apply]
      rw [orderEmbOfFin_insert_last I rfl, orderEmbOfFin_insert_last J h, Fin.lastCases_last,
        Fin.lastCases_castSucc, blockUp_last_castSucc]
  · rw [gramMatrix_eq_zero _ (by simpa [card_insert_last] using h), gramMatrix_eq_zero _ h]

/-- The mixed minors of `blockUp G` vanish. -/
theorem gramMatrix_low_top (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (lowSet I) (insert (Fin.last n) (lowSet J)) = 0 := by
  by_cases h : #(insert (Fin.last n) (lowSet J)) = #(lowSet I)
  · have hI : #I = #J + 1 := by rw [← card_lowSet I, ← h, card_insert_last]
    rw [gramMatrix_eq_det _ ((card_lowSet I).trans hI) (card_insert_last J)]
    refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last _) fun i ↦ ?_
    simp only [Matrix.submatrix_apply]
    rw [orderEmbOfFin_lowSet I hI, orderEmbOfFin_insert_last J rfl, Fin.lastCases_last,
      blockUp_castSucc_last]
  · exact gramMatrix_eq_zero _ h

/-- The mixed minors of `blockUp G` vanish. -/
theorem gramMatrix_top_low (I J : Finset (Fin n)) :
    gramMatrix (blockUp G) (insert (Fin.last n) (lowSet I)) (lowSet J) = 0 := by
  by_cases h : #(lowSet J) = #(insert (Fin.last n) (lowSet I))
  · have hJ : #J = #I + 1 := by rw [← card_lowSet J, h, card_insert_last]
    rw [gramMatrix_eq_det _ (card_insert_last I) ((card_lowSet J).trans hJ)]
    refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last _) fun i ↦ ?_
    simp only [Matrix.submatrix_apply]
    rw [orderEmbOfFin_lowSet J hJ, orderEmbOfFin_insert_last I rfl, Fin.lastCases_last,
      blockUp_last_castSucc]
  · exact gramMatrix_eq_zero _ h

/-- `formInner` for a block diagonal Gram matrix. -/
theorem formInner_blockUp (v w : Finset (Fin (n + 1)) → ℂ) :
    formInner (blockUp G) v w =
      formInner G (lowPart v) (lowPart w) + formInner G (topPart v) (topPart w) := by
  simp only [formInner_eq_sum]
  rw [sum_finset_up]
  congr 1 <;> refine Finset.sum_congr rfl fun I _ ↦ ?_ <;> rw [sum_finset_up]
  · simp only [gramMatrix_low_low, gramMatrix_low_top, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · simp only [gramMatrix_top_top, gramMatrix_top_low, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

end CH
