/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import CanonicalHomotopy.Regularity.Words

/-!
# Regularity in the ball: the a priori estimate for `N_α` on polynomial forms

If a family of polynomial forms `f i` tends to zero uniformly on the ball with all derivatives,
then `N_α (f i)` tends to zero in `L²(dm)` with all derivatives (`CH.null_polyN`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset Filter Topology
open scoped ComplexConjugate ContDiff

namespace CH

variable {n : ℕ} {ι : Type*} {l : Filter ι} {α : ℝ} {f : Form n}

/-! ### Polynomial functions -/

/-- `g` is a polynomial in `(z, z̄)`. -/
def IsPolyFun (g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℂ,
    (fun z ↦ MvPolynomial.eval (Sum.elim z fun j ↦ conj (z j)) p) = g

theorem isPoly_iff : IsPoly f ↔ ∀ J, IsPolyFun (f J) := by
  constructor
  · rintro ⟨F, rfl⟩ J
    exact ⟨F J, rfl⟩
  · intro h
    choose F hF using h
    exact ⟨F, funext hF⟩

namespace IsPolyFun

variable {g h : (Fin n → ℂ) → ℂ}

theorem const (c : ℂ) : IsPolyFun fun _ : Fin n → ℂ ↦ c := ⟨.C c, by ext; simp⟩

theorem coord (j : Fin n) : IsPolyFun fun z : Fin n → ℂ ↦ z j := ⟨.X (.inl j), by ext; simp⟩

theorem conj_coord (j : Fin n) : IsPolyFun fun z : Fin n → ℂ ↦ conj (z j) :=
  ⟨.X (.inr j), by ext; simp⟩

theorem add (hg : IsPolyFun g) (hh : IsPolyFun h) : IsPolyFun fun z ↦ g z + h z := by
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := hh
  exact ⟨p + q, by ext; simp⟩

theorem mul (hg : IsPolyFun g) (hh : IsPolyFun h) : IsPolyFun fun z ↦ g z * h z := by
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := hh
  exact ⟨p * q, by ext; simp⟩

theorem sub (hg : IsPolyFun g) (hh : IsPolyFun h) : IsPolyFun fun z ↦ g z - h z := by
  obtain ⟨p, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := hh
  exact ⟨p - q, by ext; simp⟩

/-- Induction on polynomial functions. -/
theorem induction {P : ((Fin n → ℂ) → ℂ) → Prop} (h1 : ∀ c, P fun _ ↦ c)
    (h2 : ∀ g h, IsPolyFun g → IsPolyFun h → P g → P h → P fun z ↦ g z + h z)
    (h3 : ∀ g j, IsPolyFun g → P g → P fun z ↦ g z * z j)
    (h4 : ∀ g j, IsPolyFun g → P g → P fun z ↦ g z * conj (z j)) (hg : IsPolyFun g) : P g := by
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => simpa using h1 a
  | add p q hp hq => simpa using h2 _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ hp hq
  | mul_X p i hp =>
    rcases i with j | j
    · simpa using h3 _ j ⟨p, rfl⟩ hp
    · simpa using h4 _ j ⟨p, rfl⟩ hp

theorem contDiff (hg : IsPolyFun g) : ContDiff ℝ ∞ g :=
  hg.induction (fun _ ↦ contDiff_const) (fun _ _ _ _ h h' ↦ h.add h')
    (fun _ j _ h ↦ h.mul (contDiff_coord j)) (fun _ j _ h ↦ h.mul (contDiff_conj_coord j))

theorem dz_dzbar (hg : IsPolyFun g) (j : Fin n) : IsPolyFun (dz j g) ∧ IsPolyFun (dzbar j g) := by
  have dc (k : Fin n) (z : Fin n → ℂ) : DifferentiableAt ℝ (fun w : Fin n → ℂ ↦ conj (w k)) z :=
    (contDiff_conj_coord (m := 1) k).differentiable (by simp) z
  refine hg.induction (P := fun g ↦ IsPolyFun (CH.dz j g) ∧ IsPolyFun (CH.dzbar j g))
    (fun c ↦ ?_) (fun g h hg hh h1 h2 ↦ ?_) (fun g k hg h1 ↦ ?_) (fun g k hg h1 ↦ ?_)
  · have e1 : CH.dz j (fun _ ↦ c) = fun _ ↦ 0 := funext fun z ↦ dz_const c
    have e2 : CH.dzbar j (fun _ ↦ c) = fun _ ↦ 0 := funext fun z ↦ dzbar_const c
    rw [e1, e2]; exact ⟨const 0, const 0⟩
  · have d1 := hg.contDiff.differentiable (by simp)
    have d2 := hh.contDiff.differentiable (by simp)
    have e1 : CH.dz j (fun z ↦ g z + h z) = fun z ↦ _ := funext fun z ↦ dz_add (d1 z) (d2 z)
    have e2 : CH.dzbar j (fun z ↦ g z + h z) = fun z ↦ _ :=
      funext fun z ↦ dzbar_add (d1 z) (d2 z)
    rw [e1, e2]
    exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  · have d1 := hg.contDiff.differentiable (by simp)
    have e1 : CH.dz j (fun z ↦ g z * z k) = fun z ↦ _ :=
      funext fun z ↦ dz_mul (d1 z) (differentiableAt_coord k z)
    have e2 : CH.dzbar j (fun z ↦ g z * z k) = fun z ↦ _ :=
      funext fun z ↦ dzbar_mul (d1 z) (differentiableAt_coord k z)
    rw [e1, e2]
    simp only [dz_coord, dzbar_coord]
    exact ⟨(h1.1.mul (coord k)).add (hg.mul (const _)),
      (h1.2.mul (coord k)).add (hg.mul (const _))⟩
  · have d1 := hg.contDiff.differentiable (by simp)
    have e1 : CH.dz j (fun z ↦ g z * conj (z k)) = fun z ↦ _ :=
      funext fun z ↦ dz_mul (d1 z) (dc k z)
    have e2 : CH.dzbar j (fun z ↦ g z * conj (z k)) = fun z ↦ _ :=
      funext fun z ↦ dzbar_mul (d1 z) (dc k z)
    rw [e1, e2]
    simp only [dz_conj_coord, dzbar_conj_coord]
    exact ⟨(h1.1.mul (conj_coord k)).add (hg.mul (const _)),
      (h1.2.mul (conj_coord k)).add (hg.mul (const _))⟩

end IsPolyFun

theorem IsPoly.smooth (hf : IsPoly f) : Smooth f := fun J ↦ (isPoly_iff.1 hf J).contDiff

theorem IsPoly.lieRot (hf : IsPoly f) (j : Fin n) : IsPoly (lieRot j f) :=
  isPoly_iff.2 fun J ↦ by
    have h := isPoly_iff.1 hf J
    exact (((IsPolyFun.coord j).mul (h.dz_dzbar j).1).sub
      ((IsPolyFun.conj_coord j).mul (h.dz_dzbar j).2)).sub ((IsPolyFun.const _).mul h)

/-! ### Commutation of `N_α` -/

theorem lieDz_polyN' (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyN α f) = polyN (α + 1) (lieDz j f) :=
  polyN_comm hα (by linarith) (lieDz j) (fun _ h ↦ h.lieDz j)
    (fun f g hf hg ↦ by
      ext J z
      exact dz_add ((hf.smooth J).differentiable (by simp) z)
        ((hg.smooth J).differentiable (by simp) z))
    (fun _ h ↦ lieDz_boxBall_of_smooth h.smooth j α) hf

theorem lieRot_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieRot j (polyN α f) = polyN α (lieRot j f) :=
  polyN_comm hα hα (lieRot j) (fun _ h ↦ h.lieRot j)
    (fun f g hf hg ↦ by
      ext J z
      have : rot j ((f + g) J) z = _ := rot_add j ((hf.smooth J).differentiable (by simp) z)
        ((hg.smooth J).differentiable (by simp) z)
      change rot j ((f + g) J) z - _ * (_ + _) = _
      rw [this]; simp only [CH.lieRot, Pi.add_apply]; ring)
    (fun _ h ↦ lieRot_boxBall_of_smooth h.smooth j α) hf

/-! ### The norm of `L²_α` -/

theorem density_self (f : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f f z = ((2 ^ n * rp z ^ (α - 1) *
      (rp z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2) : ℝ) : ℂ) := by
  rw [density_rhoBall f f hz, ← rp_of_mem hz]
  have hρ : -(rhoBall n z : ℂ) = (rp z : ℂ) := by rw [rp_of_mem hz]; push_cast; rfl
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, hρ]
  push_cast; ring

theorem ip_self_eq (f : Form n) : (ip (rhoBall n) α f f).re = ipConst n α *
    ∫ z in dom (rhoBall n), 2 ^ n * rp z ^ (α - 1) *
      (rp z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2) := by
  rw [ip, setIntegral_congr_fun measurableSet_domBall fun z hz ↦ density_self f hz,
    integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ipConst]

theorem E2_le_ip (hα : 0 < α) (hf : IsPoly f) (J : Finset (Fin n)) :
    ipConst n α * 2 ^ n * E2 α (f J) ≤ (ip (rhoBall n) α f f).re := by
  rw [ip_self_eq, mul_assoc, E2, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (ipConst_pos n hα).le
  have hi : IntegrableOn (fun z ↦ 2 ^ n * rp z ^ (α - 1) *
      (rp z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2)) (dom (rhoBall n)) := by
    refine (hf.memL2 hα).integrable.re.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
    rw [density_self f hz]; exact Complex.ofReal_re _
  refine setIntegral_mono_on ((integrableOn_E2 hα.le (hf.smooth J).continuous).const_mul _) hi
    measurableSet_domBall fun z hz ↦ ?_
  have h1 : rp z ^ α = rp z ^ (α - 1) * rp z := by
    rw [← Real.rpow_add_one (rp_pos hz).ne', sub_add_cancel]
  have h2 : ‖f J z‖ ^ 2 ≤ ∑ J, ‖f J z‖ ^ 2 :=
    Finset.single_le_sum (f := fun J ↦ ‖f J z‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ J)
  have h3 : 0 ≤ ∑ J, ‖wedge z (f · z) J‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have h4 := Real.rpow_nonneg (rp_nonneg z) (α - 1)
  rw [h1, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h4) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h2 (rp_nonneg z)]

/-- A uniform bound controls the norm of `L²_α`. -/
theorem exists_ip_le (hα : 0 < α) : ∃ C, ∀ (f : Form n) (ε : ℝ),
    (∀ J, ∀ z ∈ dom (rhoBall n), ‖f J z‖ ≤ ε) → (ip (rhoBall n) α f f).re ≤ C * ε ^ 2 := by
  have hi : IntegrableOn (fun z ↦ rp z ^ (α - 1)) (dom (rhoBall n)) := by
    refine (integrableOn_rpow (isDefining_rhoBall n) hα).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
    rw [rp_of_mem hz]
  refine ⟨ipConst n α * ∫ z in dom (rhoBall n), (n + 1) * (2 ^ n * 2 ^ n) * rp z ^ (α - 1),
    fun f ε h ↦ ?_⟩
  rw [ip_self_eq, mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (ipConst_pos n hα).le
  refine integral_mono_of_nonneg (.of_forall fun z ↦ ?_) ((hi.const_mul _).mul_const _) ?_
  · have _h4 := Real.rpow_nonneg (rp_nonneg z) (α - 1)
    have h5 := rp_nonneg z
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_domBall] with z hz
    have _h4 := Real.rpow_nonneg (rp_nonneg z) (α - 1)
    have h5 : ∑ J, ‖f J z‖ ^ 2 ≤ 2 ^ n * ε ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ (ε ^ 2) fun J _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (h J z hz) 2).trans ?_
      simp
    have h6 := sum_norm_wedge_sq_le z (f · z)
    have h7 : ∑ j, ‖z j‖ ^ 2 = 1 - rp z := by rw [rp_of_mem hz, rhoBall]; ring
    rw [h7] at h6
    have h9 : 0 ≤ ∑ J, ‖f J z‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h10 := rp_le_one z
    have h11 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h12 := rp_nonneg z
    have h8 : rp z * ∑ J, ‖f J z‖ ^ 2 + ∑ J, ‖wedge z (f · z) J‖ ^ 2 ≤
        (n + 1) * (2 ^ n * ε ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg h11 h12) h9, mul_nonneg h11 h9, mul_nonneg
        (sub_nonneg.2 h10) h9, mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ n + 1)]
    calc _ ≤ 2 ^ n * rp z ^ (α - 1) * ((n + 1) * (2 ^ n * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring

/-! ### The estimate -/

variable {F : ι → Form n}

/-- Length zero: the bound of `N_α` in `L²_α`. -/
theorem tendsto_E2_polyN_nil (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) :
    Tendsto (fun i ↦ E2 α (polyN α (F i) J)) l (𝓝 0) := by
  obtain ⟨C, hb⟩ := exists_ip_le (n := n) hα
  have hc := ipConst_pos n hα
  set A := α ^ 2 * (ipConst n α * 2 ^ n) with hA
  have hA0 : 0 < A := by positivity
  have key (i : ι) (ε : ℝ) (hε : ∀ J, ∀ z ∈ dom (rhoBall n), ‖F i J z‖ ≤ ε) :
      E2 α (polyN α (F i) J) ≤ C / A * ε ^ 2 := by
    have h1 := E2_le_ip hα ((hF i).polyN hα) J
    have h2 := norm_polyN_le hα (hF i)
    have h3 := hb (F i) ε hε
    rw [div_mul_eq_mul_div, le_div_iff₀ hA0, hA]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg α)]
  have hlim : Tendsto (fun ε : ℝ ↦ C / A * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ C / A * ε ^ 2) (𝓝 0) (𝓝 (C / A * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun i ↦ ha.trans_le (E2_nonneg _ _), fun a ha ↦ ?_⟩
  obtain ⟨ε, h1, h2⟩ := ((hlim.eventually_lt_const ha).and self_mem_nhdsWithin).exists
  filter_upwards [Filter.eventually_all.2 fun J ↦ (h J).null [] ε h2] with i hi
  exact (key i ε hi).trans_lt h1

/-- The number of letters `∂/∂z̄_j`. -/
def barCount : List (Fin n ⊕ Fin n) → ℕ
  | [] => 0
  | .inl _ :: D => barCount D
  | .inr _ :: D => barCount D + 1

theorem tendsto_E2_zero_of_le {a b : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i)
    (hb : Tendsto b l (𝓝 0)) : Tendsto a l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb h0 h

theorem tendsto_E2_add {s : ℝ} (hs : 0 ≤ s) {a b : ι → (Fin n → ℂ) → ℂ}
    (ca : ∀ i, Continuous (a i)) (cb : ∀ i, Continuous (b i))
    (ha : Tendsto (fun i ↦ E2 s (a i)) l (𝓝 0)) (hb : Tendsto (fun i ↦ E2 s (b i)) l (𝓝 0)) :
    Tendsto (fun i ↦ E2 s fun z ↦ a i z + b i z) l (𝓝 0) :=
  tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _) (fun i ↦ E2_add_le hs (ca i) (cb i))
    (by simpa using (ha.const_mul 2).add (hb.const_mul 2))

/-- `L_j D N_α f = D N_α (L_j f) + c D N_α f`. -/
theorem rot_wd_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) (D : List (Fin n ⊕ Fin n))
    (J : Finset (Fin n)) : rot j (wd D (polyN α f J)) = fun z ↦
      wd D (polyN α (lieRot j f) J) z +
        ((if j ∈ J then 1 else 0) + wdChar j D) * wd D (polyN α f J) z := by
  have hN := (hf.polyN hα).smooth
  rw [← lieRot_polyN hα hf j]
  ext z
  rw [rot_wd (hN J)]
  have e : lieRot j (polyN α f) J =
      fun z ↦ rot j (polyN α f J) z - (if j ∈ J then 1 else 0) * polyN α f J z := rfl
  have h := wd_sub isOpen_univ (contDiff_rot j (hN J)).contDiffOn
    ((contDiff_const (c := if j ∈ J then (1 : ℂ) else 0)).mul (hN J)).contDiffOn D (mem_univ z)
  rw [e, h, wd_const_mul (hN J)]
  ring

/-- **(R1), (R2)**: every derivative of order `m` of `N_α f` is controlled in `L²(r^{α+m})`. -/
theorem tendsto_E2_polyN (b : ℕ) : ∀ (k : ℕ) (D : List (Fin n ⊕ Fin n)), barCount D = b →
    D.length = k → ∀ {α : ℝ}, 0 < α → ∀ {F : ι → Form n}, (∀ i, IsPoly (F i)) →
    (∀ J, AllNull (UnifNull l) fun i ↦ F i J) → ∀ J,
    Tendsto (fun i ↦ E2 (α + k) (wd D (polyN α (F i) J))) l (𝓝 0) := by
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro k
  induction k with
  | zero =>
    intro D _ hk α hα F hF h J
    rw [List.length_eq_zero_iff.1 hk]
    simpa using tendsto_E2_polyN_nil hα hF h J
  | succ k ihk =>
    intro D hb hk α hα F hF h J
    have hQ := isNullClass_unif (n := n) l
    rcases D with _ | ⟨j | j, D⟩
    · simp at hk
    · have := ihk D hb (by simpa using hk) (α := α + 1) (by linarith)
        (F := fun i ↦ lieDz j (F i)) (fun i ↦ (hF i).lieDz j) (fun I ↦ (h I).dz j) J
      convert this using 3 with i
      · push_cast; ring
      · rw [← lieDz_polyN' hα (hF i) j, wd_inl]
        exact (wd_dz_comm (((hF i).polyN hα).smooth J) j D).symm
    · have hk' : D.length = k := by simpa using hk
      have hs : 1 < α + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hs' : α + ((k + 1 : ℕ) : ℝ) - 1 = α + k := by push_cast; ring
      have h0 : 0 ≤ α + (k : ℝ) := by positivity
      have hN (i : ι) := contDiff_wd (((hF i).polyN hα).smooth J) D
      have hN' (i : ι) := contDiff_wd ((((hF i).lieRot j).polyN hα).smooth J) D
      have hb' : barCount D < b := by rw [← hb]; exact Nat.lt_succ_self _
      have t1 := ihb _ hb' (k + 1) (.inl j :: D) rfl (by simp [hk']) hα hF h J
      have t2 := ihb _ hb' k D rfl hk' hα hF h J
      have t3 := ihb _ hb' k D rfl hk' hα (F := fun i ↦ lieRot j (F i))
        (fun i ↦ (hF i).lieRot j) (fun I ↦ AllNull.lieRot hQ h j I) J
      have t4 : Tendsto (fun i ↦ E2 (α + k) (rot j (wd D (polyN α (F i) J)))) l (𝓝 0) := by
        simp only [rot_wd_polyN hα (hF _) j D J]
        refine tendsto_E2_add h0 (fun i ↦ (hN' i).continuous)
          (fun i ↦ continuous_const.mul (hN i).continuous) t3 ?_
        simp only [E2_const_mul]
        simpa using t2.const_mul _
      refine tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _) (fun i ↦ E2_dzbar_le hs (hN i) j) ?_
      rw [hs']
      simpa using t1.add ((t4.add t2).const_mul _)

theorem tendsto_E2_radial {s : ℝ} (hs : 0 ≤ s) {v : ι → (Fin n → ℂ) → ℂ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (h1 : ∀ j, Tendsto (fun i ↦ E2 s (dz j (v i))) l (𝓝 0))
    (h2 : ∀ j, Tendsto (fun i ↦ E2 s (dzbar j (v i))) l (𝓝 0)) :
    Tendsto (fun i ↦ E2 s (radial (v i))) l (𝓝 0) := by
  have c0 (j : Fin n) : Continuous fun z : Fin n → ℂ ↦ z j := continuous_apply j
  have c1 (j : Fin n) : Continuous fun z : Fin n → ℂ ↦ conj (z j) :=
    Complex.continuous_conj.comp (c0 j)
  have b0 (j : Fin n) (z : Fin n → ℂ) (hz : z ∈ dom (rhoBall n)) : ‖z j‖ ≤ 1 := by
    have h1 : ‖z j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    have h2 : rhoBall n z < 0 := hz
    simp only [rhoBall] at h2
    nlinarith [norm_nonneg (z j)]
  have d1 (i : ι) (j : Fin n) := (contDiff_infty_dz j (hv i)).continuous
  have d2 (i : ι) (j : Fin n) := (contDiff_infty_dzbar j (hv i)).continuous
  suffices H : ∀ S : Finset (Fin n), Tendsto (fun i ↦ E2 s fun z ↦
      ∑ j ∈ S, (z j * dz j (v i) z + conj (z j) * dzbar j (v i) z)) l (𝓝 0) from H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa [E2] using tendsto_const_nhds
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    refine tendsto_E2_add hs
      (fun i ↦ ((c0 a).mul (d1 i a)).add ((c1 a).mul (d2 i a)))
      (fun i ↦ continuous_finsetSum _ fun j _ ↦
        ((c0 j).mul (d1 i j)).add ((c1 j).mul (d2 i j)))
      (tendsto_E2_add hs (fun i ↦ (c0 a).mul (d1 i a)) (fun i ↦ (c1 a).mul (d2 i a)) ?_ ?_) ih
    · exact tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _)
        (fun i ↦ E2_mul_le hs (c0 a) (d1 i a) (b0 a)) (h1 a)
    · exact tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _)
        (fun i ↦ E2_mul_le hs (c1 a) (d2 i a) fun z hz ↦ by
          rw [RCLike.norm_conj]; exact b0 a z hz) (h2 a)

/-- **(R4)**: with the Hardy inequality the weight is removed. -/
theorem tendsto_E2_polyN_sub (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) (k : ℕ) :
    ∀ D : List (Fin n ⊕ Fin n),
      Tendsto (fun i ↦ E2 (max (α + D.length - k) 0) (wd D (polyN α (F i) J))) l (𝓝 0) := by
  induction k with
  | zero =>
    intro D
    have : max (α + D.length - (0 : ℕ)) 0 = α + D.length := by
      rw [Nat.cast_zero, sub_zero]; exact max_eq_left (by positivity)
    rw [this]
    exact tendsto_E2_polyN _ _ D rfl rfl hα hF h J
  | succ k ih =>
    intro D
    have hN (i : ι) := contDiff_wd (((hF i).polyN hα).smooth J) D
    set s := max (α + (D.length + 1 : ℕ) - k) 2 with hs
    have h2 : 2 ≤ s := le_max_right _ _
    have e : max (α + D.length - (k + 1 : ℕ)) 0 = s - 2 := by
      rw [hs, ← max_sub_sub_right]; push_cast; ring_nf
    have m1 : max (α + D.length - k) 0 ≤ s :=
      max_le ((by push_cast; linarith : _ ≤ _).trans (le_max_left _ _)) (by linarith)
    have m2 : max (α + (D.length + 1 : ℕ) - k) 0 ≤ s :=
      max_le (le_max_left _ _) (by linarith)
    have t0 : Tendsto (fun i ↦ E2 s (wd D (polyN α (F i) J))) l (𝓝 0) :=
      tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _)
        (fun i ↦ E2_mono (le_max_right _ _) m1 (hN i).continuous) (ih D)
    have t1 (j : Fin n) : Tendsto (fun i ↦ E2 s (dz j (wd D (polyN α (F i) J)))) l (𝓝 0) :=
      tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _)
        (fun i ↦ E2_mono (le_max_right _ _) m2 (contDiff_infty_dz j (hN i)).continuous)
          (ih (.inl j :: D))
    have t2 (j : Fin n) : Tendsto (fun i ↦ E2 s (dzbar j (wd D (polyN α (F i) J)))) l (𝓝 0) :=
      tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _)
        (fun i ↦ E2_mono (le_max_right _ _) m2 (contDiff_infty_dzbar j (hN i)).continuous)
          (ih (.inr j :: D))
    rw [e]
    refine tendsto_E2_zero_of_le (fun _ ↦ E2_nonneg _ _) (fun i ↦ hardy h2 (hN i)) ?_
    simpa using (t0.const_mul _).add ((tendsto_E2_radial (by linarith) hN t1 t2).const_mul 2)

theorem eLpNorm_eq_E2 {g : (Fin n → ℂ) → ℂ} (hg : Continuous g) :
    eLpNorm g 2 (volume.restrict (dom (rhoBall n))) = ENNReal.ofReal (√(E2 0 g)) := by
  have hm : MemLp g 2 (volume.restrict (dom (rhoBall n))) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      ((integrableOn_E2 (s := 0) le_rfl hg).congr (.of_forall fun z ↦ by simp))
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp [E2]

/-- The a priori estimate: `N_α` maps families that are uniformly null with all derivatives to
families that are null in `L²(dm)` with all derivatives. -/
theorem null_polyN (hα : 0 < α) (hF : ∀ i, IsPoly (F i))
    (h : ∀ J, AllNull (UnifNull l) fun i ↦ F i J) (J : Finset (Fin n)) :
    AllNull (L2Null l) fun i ↦ polyN α (F i) J := by
  refine ⟨fun i ↦ (((hF i).polyN hα).smooth J).contDiffOn, fun D ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (α + D.length)
  have := tendsto_E2_polyN_sub hα hF h J k D
  rw [max_eq_right (by linarith)] at this
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp this)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
  exact h2.congr fun i ↦
    (eLpNorm_eq_E2 (contDiff_wd (((hF i).polyN hα).smooth J) D).continuous).symm

end CH
