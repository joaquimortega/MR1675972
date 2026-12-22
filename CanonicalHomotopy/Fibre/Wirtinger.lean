/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Defs

/-!
# Rules for the derivatives `∂/∂z_j` and `∂/∂z̄_j`

Module M01, part 2; see `blueprint/M01_Fibre.md`.
-/

@[expose] public section

open Set Finset
open scoped ComplexConjugate ContDiff Topology

namespace CH

variable {n : ℕ} {j k : Fin n} {z : Fin n → ℂ} {g h : (Fin n → ℂ) → ℂ}

theorem dz_congr (H : g =ᶠ[𝓝 z] h) : dz j g z = dz j h z := by
  rw [dz, dz, H.fderiv_eq]

theorem dzbar_congr (H : g =ᶠ[𝓝 z] h) : dzbar j g z = dzbar j h z := by
  rw [dzbar, dzbar, H.fderiv_eq]

theorem dz_add (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dz j (fun w ↦ g w + h w) z = dz j g z + dz j h z := by
  simp only [dz, fderiv_fun_add hg hh, _root_.add_apply]; ring

theorem dzbar_add (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dzbar j (fun w ↦ g w + h w) z = dzbar j g z + dzbar j h z := by
  simp only [dzbar, fderiv_fun_add hg hh, _root_.add_apply]; ring

theorem dz_sub (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dz j (fun w ↦ g w - h w) z = dz j g z - dz j h z := by
  simp only [dz, fderiv_fun_sub hg hh, _root_.sub_apply]; ring

theorem dzbar_sub (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dzbar j (fun w ↦ g w - h w) z = dzbar j g z - dzbar j h z := by
  simp only [dzbar, fderiv_fun_sub hg hh, _root_.sub_apply]; ring

theorem dz_mul (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dz j (fun w ↦ g w * h w) z = dz j g z * h z + g z * dz j h z := by
  simp only [dz, fderiv_fun_mul hg hh, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

theorem dzbar_mul (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dzbar j (fun w ↦ g w * h w) z = dzbar j g z * h z + g z * dzbar j h z := by
  simp only [dzbar, fderiv_fun_mul hg hh, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

@[simp]
theorem dz_const (c : ℂ) : dz j (fun _ ↦ c) z = 0 := by simp [dz]

@[simp]
theorem dzbar_const (c : ℂ) : dzbar j (fun _ ↦ c) z = 0 := by simp [dzbar]

theorem dz_const_mul (c : ℂ) (hg : DifferentiableAt ℝ g z) :
    dz j (fun w ↦ c * g w) z = c * dz j g z := by
  rw [dz_mul (differentiableAt_const c) hg, dz_const, zero_mul, zero_add]

theorem dzbar_const_mul (c : ℂ) (hg : DifferentiableAt ℝ g z) :
    dzbar j (fun w ↦ c * g w) z = c * dzbar j g z := by
  rw [dzbar_mul (differentiableAt_const c) hg, dzbar_const, zero_mul, zero_add]

theorem dz_neg : dz j (fun w ↦ -g w) z = -dz j g z := by
  simp only [dz, fderiv_fun_neg, _root_.neg_apply]; ring

theorem dzbar_neg : dzbar j (fun w ↦ -g w) z = -dzbar j g z := by
  simp only [dzbar, fderiv_fun_neg, _root_.neg_apply]; ring

theorem dz_sum {ι : Type*} (s : Finset ι) {G : ι → (Fin n → ℂ) → ℂ}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) z) :
    dz j (fun w ↦ ∑ i ∈ s, G i w) z = ∑ i ∈ s, dz j (G i) z := by
  simp only [dz, fderiv_fun_sum hG, _root_.sum_apply, mul_sum, ← sum_sub_distrib,
    sum_div]

theorem dzbar_sum {ι : Type*} (s : Finset ι) {G : ι → (Fin n → ℂ) → ℂ}
    (hG : ∀ i ∈ s, DifferentiableAt ℝ (G i) z) :
    dzbar j (fun w ↦ ∑ i ∈ s, G i w) z = ∑ i ∈ s, dzbar j (G i) z := by
  simp only [dzbar, fderiv_fun_sum hG, _root_.sum_apply, mul_sum,
    ← sum_add_distrib, sum_div]

theorem fderiv_conj_apply (z v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ conj (g w)) z v = conj (fderiv ℝ g z v) := by
  have : (fun w ↦ conj (g w)) = Complex.conjCLE ∘ g := rfl
  rw [this, Complex.conjCLE.comp_fderiv]
  rfl

theorem dz_conj : dz j (fun w ↦ conj (g w)) z = conj (dzbar j g z) := by
  simp only [dz, dzbar, fderiv_conj_apply, map_div₀, map_add, map_mul, Complex.conj_I,
    Complex.conj_ofNat]; ring

theorem dzbar_conj : dzbar j (fun w ↦ conj (g w)) z = conj (dz j g z) := by
  simp only [dz, dzbar, fderiv_conj_apply, map_div₀, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofNat]; ring

theorem fderiv_coord (z v : Fin n → ℂ) (k : Fin n) :
    fderiv ℝ (fun w : Fin n → ℂ ↦ w k) z v = v k := by
  have : (fun w : Fin n → ℂ ↦ w k) = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) k := rfl
  rw [this, ContinuousLinearMap.fderiv]; rfl

theorem dz_coord : dz j (fun w ↦ w k) z = if j = k then 1 else 0 := by
  simp only [dz, fderiv_coord, Pi.single_apply, eq_comm (a := k)]
  split_ifs <;> simp

theorem dzbar_coord : dzbar j (fun w ↦ w k) z = 0 := by
  simp only [dzbar, fderiv_coord, Pi.single_apply]
  split_ifs <;> simp

theorem dz_conj_coord : dz j (fun w ↦ conj (w k)) z = 0 := by
  rw [dz_conj, dzbar_coord, map_zero]

theorem dzbar_conj_coord : dzbar j (fun w ↦ conj (w k)) z = if j = k then 1 else 0 := by
  rw [dzbar_conj, dz_coord]; split_ifs <;> simp

/-- Chain rule for `φ ∘ r`, `r` real. -/
theorem fderiv_ofReal_comp {φ : ℝ → ℝ} {φ' : ℝ} {r : (Fin n → ℂ) → ℝ}
    (hφ : HasDerivAt φ φ' (r z)) (hr : DifferentiableAt ℝ r z) (v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ ((φ (r w) : ℝ) : ℂ)) z v =
      φ' * fderiv ℝ (fun w ↦ ((r w : ℝ) : ℂ)) z v := by
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z (hφ.comp_hasFDerivAt z hr.hasFDerivAt)).fderiv
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at h1 h2
  rw [h1, h2]
  simp

theorem dz_ofReal_comp {φ : ℝ → ℝ} {φ' : ℝ} {r : (Fin n → ℂ) → ℝ}
    (hφ : HasDerivAt φ φ' (r z)) (hr : DifferentiableAt ℝ r z) :
    dz j (fun w ↦ ((φ (r w) : ℝ) : ℂ)) z = φ' * dz j (fun w ↦ ((r w : ℝ) : ℂ)) z := by
  simp only [dz, fderiv_ofReal_comp hφ hr]; ring

theorem dzbar_ofReal_comp {φ : ℝ → ℝ} {φ' : ℝ} {r : (Fin n → ℂ) → ℝ}
    (hφ : HasDerivAt φ φ' (r z)) (hr : DifferentiableAt ℝ r z) :
    dzbar j (fun w ↦ ((φ (r w) : ℝ) : ℂ)) z = φ' * dzbar j (fun w ↦ ((r w : ℝ) : ℂ)) z := by
  simp only [dzbar, fderiv_ofReal_comp hφ hr]; ring

/-- For real `r`, `∂r/∂z_j` is the conjugate of `∂r/∂z̄_j`. -/
theorem dz_ofReal (r : (Fin n → ℂ) → ℝ) :
    dz j (fun w ↦ ((r w : ℝ) : ℂ)) z = conj (dzbar j (fun w ↦ ((r w : ℝ) : ℂ)) z) := by
  rw [← dz_conj]; simp

/-! ### Regularity -/

section Regularity

variable {s : Set (Fin n → ℂ)} {m m' : WithTop ℕ∞}

theorem contDiffAt_dz (hg : ContDiffAt ℝ m' g z) (hm : m + 1 ≤ m') :
    ContDiffAt ℝ m (dz j g) z := by
  have h := hg.fderiv_right hm
  exact ((h.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2

theorem contDiffAt_dzbar (hg : ContDiffAt ℝ m' g z) (hm : m + 1 ≤ m') :
    ContDiffAt ℝ m (dzbar j g) z := by
  have h := hg.fderiv_right hm
  exact ((h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))).div_const 2

theorem contDiff_dz (hg : ContDiff ℝ m' g) (hm : m + 1 ≤ m') : ContDiff ℝ m (dz j g) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_dz hg.contDiffAt hm

theorem contDiff_dzbar (hg : ContDiff ℝ m' g) (hm : m + 1 ≤ m') : ContDiff ℝ m (dzbar j g) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_dzbar hg.contDiffAt hm

theorem contDiffOn_dz (hs : IsOpen s) (hg : ContDiffOn ℝ m' g s) (hm : m + 1 ≤ m') :
    ContDiffOn ℝ m (dz j g) s := fun _ hz ↦
  (contDiffAt_dz (hg.contDiffAt (hs.mem_nhds hz)) hm).contDiffWithinAt

theorem contDiffOn_dzbar (hs : IsOpen s) (hg : ContDiffOn ℝ m' g s) (hm : m + 1 ≤ m') :
    ContDiffOn ℝ m (dzbar j g) s := fun _ hz ↦
  (contDiffAt_dzbar (hg.contDiffAt (hs.mem_nhds hz)) hm).contDiffWithinAt

/-- The derivatives of any function are measurable. -/
theorem measurable_dz (g : (Fin n → ℂ) → ℂ) : Measurable (dz j g) :=
  ((measurable_fderiv_apply_const ℝ g _).sub
    ((measurable_fderiv_apply_const ℝ g _).const_mul _)).div_const 2

theorem measurable_dzbar (g : (Fin n → ℂ) → ℂ) : Measurable (dzbar j g) :=
  ((measurable_fderiv_apply_const ℝ g _).add
    ((measurable_fderiv_apply_const ℝ g _).const_mul _)).div_const 2

end Regularity

/-! ### Second derivatives commute -/

theorem fderiv_fderiv_apply (hg : ContDiffAt ℝ 2 g z) (u v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ g w u) z v = fderiv ℝ (fderiv ℝ g) z v u := by
  have h : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply h (differentiableAt_const u)]
  simp

theorem fderiv_fderiv_comm (hg : ContDiffAt ℝ 2 g z) (u v : Fin n → ℂ) :
    fderiv ℝ (fderiv ℝ g) z v u = fderiv ℝ (fderiv ℝ g) z u v :=
  (hg.isSymmSndFDerivAt (by simp)).eq v u

private theorem hasFDerivAt_fderiv_apply (hg : ContDiffAt ℝ 2 g z) (u : Fin n → ℂ) :
    HasFDerivAt (fun w ↦ fderiv ℝ g w u) (fderiv ℝ (fun w ↦ fderiv ℝ g w u) z) z :=
  (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const u)).hasFDerivAt

private theorem fderiv_dz (hg : ContDiffAt ℝ 2 g z) (v : Fin n → ℂ) :
    fderiv ℝ (dz j g) z v = (fderiv ℝ (fderiv ℝ g) z v (Pi.single j 1) -
      Complex.I * fderiv ℝ (fderiv ℝ g) z v (Pi.single j Complex.I)) / 2 := by
  have h := (((hasFDerivAt_fderiv_apply hg (Pi.single j 1)).sub
    ((hasFDerivAt_fderiv_apply hg (Pi.single j Complex.I)).const_mul Complex.I)).mul_const
      (2⁻¹ : ℂ)).fderiv
  simp only [div_eq_mul_inv]
  rw [← fderiv_fderiv_apply hg, ← fderiv_fderiv_apply hg]
  erw [h]
  simp [mul_comm]

private theorem fderiv_dzbar (hg : ContDiffAt ℝ 2 g z) (v : Fin n → ℂ) :
    fderiv ℝ (dzbar j g) z v = (fderiv ℝ (fderiv ℝ g) z v (Pi.single j 1) +
      Complex.I * fderiv ℝ (fderiv ℝ g) z v (Pi.single j Complex.I)) / 2 := by
  have h := (((hasFDerivAt_fderiv_apply hg (Pi.single j 1)).add
    ((hasFDerivAt_fderiv_apply hg (Pi.single j Complex.I)).const_mul Complex.I)).mul_const
      (2⁻¹ : ℂ)).fderiv
  simp only [div_eq_mul_inv]
  rw [← fderiv_fderiv_apply hg, ← fderiv_fderiv_apply hg]
  erw [h]
  simp [mul_comm, mul_add]

theorem dz_dzbar_comm (hg : ContDiffAt ℝ 2 g z) :
    dz j (dzbar k g) z = dzbar k (dz j g) z := by
  rw [dz, dzbar, fderiv_dzbar hg, fderiv_dzbar hg, fderiv_dz hg, fderiv_dz hg,
    fderiv_fderiv_comm hg (Pi.single j 1), fderiv_fderiv_comm hg (Pi.single j 1),
    fderiv_fderiv_comm hg (Pi.single j Complex.I), fderiv_fderiv_comm hg (Pi.single j Complex.I)]
  ring

theorem dz_dz_comm (hg : ContDiffAt ℝ 2 g z) : dz j (dz k g) z = dz k (dz j g) z := by
  rw [dz, dz, fderiv_dz hg, fderiv_dz hg, fderiv_dz hg, fderiv_dz hg,
    fderiv_fderiv_comm hg (Pi.single j 1), fderiv_fderiv_comm hg (Pi.single j 1),
    fderiv_fderiv_comm hg (Pi.single j Complex.I), fderiv_fderiv_comm hg (Pi.single j Complex.I)]
  ring

theorem dzbar_dzbar_comm (hg : ContDiffAt ℝ 2 g z) :
    dzbar j (dzbar k g) z = dzbar k (dzbar j g) z := by
  rw [dzbar, dzbar, fderiv_dzbar hg, fderiv_dzbar hg, fderiv_dzbar hg, fderiv_dzbar hg,
    fderiv_fderiv_comm hg (Pi.single j 1), fderiv_fderiv_comm hg (Pi.single j 1),
    fderiv_fderiv_comm hg (Pi.single j Complex.I), fderiv_fderiv_comm hg (Pi.single j Complex.I)]
  ring

end CH
