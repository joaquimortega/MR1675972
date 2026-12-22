# M04 PolyForms: Hodge theory of □_α on polynomial forms in the ball

**Depends on**: M01 (`lemma21_inner`, `lemma21_volume`, `formInner_one`), M02 (algebra of `ip`, `MemL2.of_smoothUpTo`,
`ae_eq_zero_of_ip_self`, `prop36`; and for the ball `contDiff_rhoBall`, `dbarRho_rhoBall`, `betaMatrix_rhoBall`, `isDefining_rhoBall`,
`dbarStar_rhoBall`, which `bp/bp-A` proves in `Adjoint/Formal.lean`). The dependency on M02 is new with respect to the table of the README, and it is not circular.
**Provides**: `bigB_rhoBall`, `density_rhoBall`, `sum_norm_wedge_sq_le`; the predicate `IsPoly`; the operators `polyN`, `polyK`,
`polyKstar`, `polyHarm`, `polyProj` with all identities, bounds, degrees, adjoints and commutations; `analyticOnNhd_polyK`.
**Files**: `PolyForms/{Algebra, Concrete, Eigen, Gap, Pev, BallMetric, Basic, Operators}.lean`, imported by `PolyForms.lean`.
**Status**: every proof is complete in Lean. The only `sorry`s below these files are the copies of M01–M03 in `Stub/C.lean`.
`eigenvalue_boxP` and `IsHodgeForm.gap` depend on no `sorry` at all; the statements about (,)_α inherit `sorryAx` from the interface.
The proofs below are the ones formalized.

## 0. Overview, and differences from the paper

The paper takes the solvability of ∂̄ in L²_α from integral formulas (Thm 2.2). Here it comes from linear algebra on forms with
coefficients in ℂ[z, z̄]:

1. ∂̄, ∂̄*_α, □_α are words in operators satisfying canonical (anti)commutation relations. In that algebra
   □_α = (Ē+q)(E+α+n−q) − ι∂̄ − Σ∂_i∂̄_i **(H3)** and (ι∂̄)² = (Ē+q)ι∂̄.
2. □_α preserves the finite-dimensional space of forms of total degree ≤ N. On a component of maximal total degree of an
   eigenvector the last term of (H3) disappears, so an eigenvalue λ is tA or t(A−1), with t = b+q, A = a+α+n−q.
   Hence λ = 0 or λ ≥ α.
3. (,)_α is positive definite and ∂̄*_α is the adjoint of ∂̄ (Prop 3.6), so □_α is symmetric. The spectral theorem gives the gap
   α and f = □²w + h, □h = 0. Then N_α f := □w, K_α = ∂̄*N, K*_α = ∂̄N, P_α f = h, Π_α = I − ∂̄*K*.
4. N_α is characterized by an equation, and every commutation (with ∂̄, ∂̄*, ∂/∂z_j, truncation of degree) follows from
   uniqueness.

Differences from the plan in the README: (a) no moments: adjointness comes from `prop36`; (b) the gap is the explicit number
**α**, for all n and q at once, so ‖N_α‖ ≤ 1/α and ‖K_α‖², ‖K*_α‖² ≤ 1/α; (c) no triangularity argument: the top component of an
eigenvector suffices; (d) the commutation of P_α with ∂_j in degree 0 needs no separate argument.

Conventions: `PForm n = Finset (Fin n) → MvPolynomial (Fin n ⊕ Fin n) ℂ`, `inl j` is z_j and `inr j` is z̄_j. ∂_j, ∂̄_j are `pderiv`;
E = Σz_i∂_i, Ē = Σz̄_i∂̄_i, q is the degree operator, ι the contraction with Σz̄_i∂/∂z̄_i.

## 1. `PolyForms/Algebra.lean`: the abstract algebra

`FormAlg ε ι x y d b` lists the relations in a ring R: ε_iι_j + ι_jε_i = δ_ij; the ε's anticommute, the ι's anticommute; x, y, d, b
commute with every ε, ι; y's commute, d's commute, b's commute, and [d,b] = [d,y] = [x,b] = [x,y] = 0; d_ix_j = x_jd_i + δ_ij,
b_iy_j = y_jb_i + δ_ij. (The relation xx is not needed.) Definitions: P = Σb_iε_i (∂̄), Z = Σy_iι_i (ι), G = Σd_iι_i, E x d = Σx_id_i,
Q = Σε_iι_i, S c = −G + Z(E + c − Q) (∂̄* with c = α+n).

* `sum_delta`, `sum_add_delta`: sums with a Kronecker delta (`simp`, `sum_add_distrib`).
* `sum_antisymm`: if t_ij = −t_ji then Σ_ijt_ij = 0. Exchange the sums (`sum_comm`): s = −s, so 2s = 0, and R is a ℂ-algebra.
* `P_mul_P`, `Z_mul_Z`, `G_mul_G` = 0. P² = Σ b_iε_ib_jε_j = Σ b_ib_jε_iε_j (`Commute.mul_mul_mul_comm`), antisymmetric. Same for Z, G.
* `G_mul_Z`: GZ = −ZG. d_iι_iy_jι_j = d_iy_jι_iι_j = −y_jd_iι_jι_i = −(y_jι_j)(d_iι_i). Sum.
* `P_mul_Z`: PZ + ZP = Ē + Q. The (j,i) term is b_jε_jy_iι_i + y_iι_ib_jε_j = b_jy_iε_jι_i + y_ib_jι_iε_j. For i ≠ j, b_jy_i = y_ib_j and
  ε_jι_i + ι_iε_j = 0. For i = j it is (y_ib_i + 1)ε_iι_i + y_ib_iι_iε_i = y_ib_i + ε_iι_i.
* `P_mul_G`: PG + GP = E d b = Σd_ib_i. Same computation, d and b commute.
* `Q_mul_ε`: Qε_j = ε_jQ + ε_j. ε_iι_iε_j = ε_i(δ_ij − ε_jι_i) = δ_ijε_i + ε_jε_iι_i. `Q_mul_ι`: Qι_j = ι_jQ − ι_j:
  ε_iι_iι_j = −ε_iι_jι_i = −(δ_ij − ι_jε_i)ι_i.
* `commute_Q`: an element that commutes with every ε_i, ι_i commutes with Q (`Commute.sum_right`, `Commute.mul_right`).
* `Q_mul_P`: QP = PQ + P; `Q_mul_Z`: QZ = ZQ − Z; `Q_mul_G`: QG = GQ − G. Termwise from the three previous items.
* `d_mul_E`: d_jE = Ed_j + d_j. `E_mul_G`: EG = GE − G (E commutes with ι_i, and Ed_i = d_iE − d_i). `E_comm_P`, `E_comm_Z`: E commutes
  with P and Z (every factor does).
* `S_mul_S`: S² = 0. Put A = E + c − Q. By `Q_mul_G`, `E_mul_G`: AG = GA. By `Q_mul_Z`, `E_comm_Z`: AZ = Z(A+1). Then
  (−G + ZA)² = G² − GZA − ZAG + ZAZA = −(GZ + ZG)A + Z²(A+1)A = 0.
* `box_eq` **(H3)**: PS + SP = (Ē+Q)(E+c−Q) − ZP − E d b. By `Q_mul_P`, `E_comm_P`: AP = P(A − 1). Then
  P(−G+ZA) + (−G+ZA)P = −(PG+GP) + PZA + ZP(A−1) = −Σd_ib_i + (PZ+ZP)A − ZP, and PZ + ZP = Ē + Q.
* `ZP_mul_ZP`: (ZP)² = (Ē+Q)ZP. (PZ+ZP)ZP = PZ²P + ZPZP = ZPZP because Z² = 0.
* `d_mul_P`: d_jP = Pd_j. `d_mul_S` **(H2)**: d_jS(c) = S(c+1)d_j: d_j commutes with G, Z, Q, and d_jE = (E+1)d_j.

In Lean the end of each computation is `noncomm_ring` after abbreviating A with `set`.

## 2. `PolyForms/Concrete.lean`: the generators on `PForm n`

* Signs. sgn j J = (−1)^{#{i∈J | i<j}}. `sgn_mul_self`: the square is 1. `sgn_insert_self`, `sgn_erase_self`: j itself is not counted.
  `sgn_insert` (j ∉ J): sgn i (insert j J) = (−1 if j<i, else 1)·sgn i J, by `filter_insert`, `card_insert_of_notMem`.
  `sgn_erase` (j ∈ J): the same factor, from `sgn_insert` for J.erase j.
* `eps j F J` = sgn j J • F(J∖j) if j ∈ J, else 0. `iot j F J` = sgn j J • F(J∪j) if j ∉ J, else 0. `coef D` applies D to every
  coefficient (`LinearMap.compLeft`). `mulX s = coef (X s ·)`, `der s = coef (pderiv s)`. `coef_comm_eps`, `coef_comm_iot`: D is linear.
* `car`. i = j: if i ∈ J only ε_iι_i contributes, sgn(i,J)·sgn(i,J∖i) = 1; if i ∉ J only ι_iε_i contributes. i ≠ j: both terms vanish
  unless i ∈ J, j ∉ J, and then the coefficients of F((J∖i)∪j) are sgn i J·sgn j (J∖i) and sgn j J·sgn i (J∪j). By `sgn_erase`,
  `sgn_insert` they are sgn i J·sgn j J times (−1 if i<j) and (−1 if j<i); exactly one of i<j, j<i holds, so they cancel.
* `eps_anti`, `iot_anti`: the same case analysis (for i = j both sides are 0).
* `coef_comm`, `der_comm` (`pderiv` commute), `mulX_comm`, `der_mul_mulX` (Leibniz, `pderiv_X`), `der_comm_mulX` for s ≠ t.
* `formAlg n`: these operators satisfy `FormAlg`.
* `dbarP`, `dstarP α`, `boxP α`: the words P, S(α+n), and dbarP·dstarP + dstarP·dbarP. **`dbarP`, `dstarP` are `@[irreducible]`**: with
  transparent definitions `whnf` times out in later files; unfold with `rw [dbarP]`.
* `dbarP_dbarP`, `dstarP_dstarP`, `der_dbarP`, `der_dstarP`, `der_boxP`: section 1 applied to a form (`LinearMap.congr_fun`).
  In `der_dstarP`, (α+n)+1 = (α+1)+n after `push_cast`.

## 3. `PolyForms/Eigen.lean`: bidegrees and eigenvalues

* `wt`: weight (1,0) for z_j, (0,1) for z̄_j. `proj (q,a,b)` keeps the degree-q components and, in their coefficients, the monomials of
  bidegree (a,b) (`weightedHomogeneousComponent`). Indices are integers so that shifts by −1 need no care. `coeff_proj`, `weight_wt`:
  explicit coefficients.
* `HasShift s D`: proj(k+s)D = D proj k for all k. `HasShift.mul`, `.sum`, `.apply`. Shifts: `eps` (1,0,0); `iot` (−1,0,0);
  `der s` (0,−wt s); `mulX s` (0,wt s). Each is proved on coefficients: `coeff_pderiv` relates m with m+e_s, `coeff_X_mul'` relates m with
  m−e_s, and the two conditions on k are equivalent (`grind`).
* `coeff_X_mul_pderiv`: the coefficient of m in X_s∂_sp is m_s·p_m. Hence `euler_proj`: E = a on proj(q,a,b); `eulerBar_proj`: Ē = b;
  `degOp_apply`, `degOp_proj`: Q = #J, that is q (ε_jι_jF(J) = F(J) if j ∈ J, else 0).
* `hasShift_dbarP` (1,0,−1), `hasShift_contrZ` (−1,0,1), `hasShift_lap` (0,−1,−1), and shift 0 for E, Ē, Q.
* `boxP_apply`: (H3) applied to F. `proj_boxP`: with μ = (b+q)(a+α+n−q),
  proj_{q,a,b}(□F) = μ proj_{q,a,b}F − ι∂̄ proj_{q,a,b}F − Σ∂_i∂̄_i proj_{q,a+1,b+1}F.
* `proj_eq_zero_of_neg`: proj k = 0 if q<0, q>n, a<0 or b<0. `contrZ_dbarP_sq`: for G = proj_{q,a,b}F, (ι∂̄)²G = (b+q)ι∂̄G, from
  `ZP_mul_ZP`, since ι∂̄G = proj_{q,a,b}(ι∂̄F).

### `eigenvalue_boxP`: if F ≠ 0, □F = lF, l ∈ ℝ, α > 0, then l = 0 or l ≥ α.

Take a pair (J,m), m a monomial of F(J), with a+b maximal, (a,b) its bidegree (`Finset.exists_max_image` on a finite nonempty set), and
q = #J. Then G := proj_{q,a,b}F ≠ 0 and proj_{q,a+1,b+1}F = 0, and 0 ≤ q ≤ n, a,b ≥ 0. Put t = b+q, A = a+α+n−q.
By `proj_boxP`, lG = tAG − ι∂̄G, that is ι∂̄G = (tA−l)G. Apply ι∂̄ again and `contrZ_dbarP_sq`: (tA−l)² = t(tA−l) as G ≠ 0, so
(l − tA)(l − t(A−1)) = 0.
* q = n. ∂̄G = 0 (its degree is n+1), so l = tA = (b+n)(a+α). If n ≥ 1, l ≥ α. If n = 0 there are no variables, so b = 0 and l = 0.
  The other root t(A−1) = (b+n)(a+α−1) can be negative for α<1, so this case must be separated.
* q ≤ n−1. If t = 0 then l = 0. Otherwise t ≥ 1, A − 1 = a + α + (n−q−1) ≥ α, and l ≥ t(A−1) ≥ α.

## 4. `PolyForms/Gap.lean`

* `gap_of_eigenvalues`. V finite-dimensional, T symmetric, every real eigenvalue 0 or ≥ δ ≥ 0. Then δ(Tx,x) ≤ |Tx|² and
  δ|Tx|² ≤ (T²x,Tx). Let b_i be an orthonormal basis of eigenvectors (`LinearMap.IsSymmetric.eigenvectorBasis`, `eigenvalues`,
  `apply_eigenvectorBasis`), c_i = |(x,b_i)|². By `OrthonormalBasis.sum_inner_mul_inner` the quantities (Tx,x), |Tx|², (T²x,Tx) are
  Σe_ic_i, Σe_i²c_i, Σe_i³c_i. For e_i = 0 or e_i ≥ δ: δe_i ≤ e_i² and δe_i² ≤ e_i³. (b_i ≠ 0: `Orthonormal.ne_zero`.)
* `exists_eq_apply_apply_add`: x = T²w + h, Th = 0. V = ran T ⊕ (ran T)^⊥ (`Submodule.exists_add_mem_mem_orthogonal`) and
  (ran T)^⊥ = ker T (`LinearMap.IsSymmetric.orthogonal_range`), so x = Tw₁ + h; the same for w₁ = Tw + h' gives x = T²w + h.
* `IsHodgeForm α B`: B is additive and homogeneous in the first variable, conj-symmetric, Re B(F,F) ≥ 0, definite, and
  B(∂̄F,G) = B(F,∂̄*_αG). Consequences: `add_right`, `smul_right`, `adjoint'`, `symm_boxP`, `boxP_self`: B(□F,F) = B(∂̄F,∂̄F) + B(∂̄*F,∂̄*F).
* `degLE N`: total degree ≤ N; finite-dimensional (it injects in a finite product of `restrictTotalDegree`). `mem_degLE`: F ∈ degLE N iff
  proj_{q,a,b}F = 0 for a+b>N. `exists_mem_degLE`. `boxP_mem_degLE`: by `proj_boxP`.
* `core N`, `boxN N`: the inner product ⟨F,G⟩ = B(G,F) on degLE N (Mathlib's is linear in the second variable) and the restriction of □.
* `gap`: α B(□F,F) ≤ B(□F,□F) and α B(□F,□F) ≤ B(□²F,□F) (real parts): `gap_of_eigenvalues` on degLE N ∋ F, `eigenvalue_boxP`.
* `exists_decomp`: F = □²W + H, □H = 0.
* `boxP_eq_zero_of_boxP_boxP`: □²W = 0 ⇒ B(□W,□W) = B(W,□²W) = 0 ⇒ □W = 0.
* `boxP_eq_zero_iff`: □F = 0 ⇔ ∂̄F = 0 and ∂̄*F = 0. (⇒) by `boxP_self` both squares have zero real part; B(G,G) is real, so zero; definite.
* `apply_eq_zero_of_boxP`: □F = 0, J ≠ ∅ ⇒ F(J) = 0. Let q = #J ≥ 1; ∂̄F = 0. Downward induction (on k with a+b+2k > N): if
  proj_{q,a+1,b+1}F = 0 then `proj_boxP` gives 0 = (b+q)(a+α+n−q)proj_{q,a,b}F, and the factor is ≥ 1·α > 0. So every component is 0.

## 5. `PolyForms/Pev.lean`: polynomials as functions

* `pev p z = eval (z, z̄) p`. `hasFDerivAt_pev`: the real derivative is v ↦ Σ(∂_jp·v_j + ∂̄_jp·v̄_j): `MvPolynomial.induction_on` (constants,
  sums, product by a variable with the Leibniz rule). `fderiv_pev`, `fderiv_pev_single`. `dz_pev`, `dzbar_pev`: with v = e_j, ie_j,
  ½[(p₁+p₂) ∓ i(ip₁−ip₂)] is p₁, resp. p₂. `contDiff_pev`: the same induction.
* `eq_zero_of_pev`: if p(z,z̄) = 0 on the open ball then p = 0. Let φ be the substitution z = x+iy, z̄ = x−iy, an algebra map with left
  inverse ψ: x = (z+z̄)/2, y = −i(z−z̄)/2. φp vanishes at all real (x,y) ∈ (0,ε)^{2n}, ε = 1/(2(n+1)), because there
  |z|² ≤ Σ2ε² ≤ nε < 1. A polynomial that vanishes on a product of infinite sets is zero (`MvPolynomial.funext_set`), so φp = 0 and
  p = ψφp = 0.

## 6. `PolyForms/BallMetric.lean`

* `rhoPoly`, `pev_rhoPoly` (|z|²−1 = Σz_jz̄_j − 1), `dzbar_rhoBall` (∂̄_kρ = z_k), `isOpen_dom_rhoBall`, `bigB_rhoBall`: B = −ρ + |z|² = 1, as β = 1
  and ∂̄ρ = Σz_kdz̄_k. (β = 1, ∂̄ρ, `isDefining_rhoBall` and `dbarStar_rhoBall` are in `Adjoint/Formal.lean`.)
* `density_rhoBall`: the integrand of (,)_α is 2ⁿr^{α−1}(r Σf_Jḡ_J + Σ(z∧f)_J conj (z∧g)_J), r = 1−|z|². By `lemma21_inner` the inner
  product is r(f,g) + (z∧f,z∧g) (`formInner_one`), by `lemma21_volume` r·det Ω = 1, and r^α = r^{α−1}r (`Real.rpow_sub_one`).
* `sum_erase_le`: Σ_{J∋j}u(J∖j) ≤ Σ_Ju(J), u ≥ 0 (J ↦ J∖j is injective there). `norm_wedge_sq_le`: Cauchy–Schwarz with #J ≤ n terms
  (`sq_sum_le_card_mul_sum_sq`). `sum_norm_wedge_sq_le`: |z∧v|² ≤ n|z|²|v|². (The sharp constant is 1; it is not needed.)

## 7. `PolyForms/Basic.lean`: the bridge

* `toForm F J = pev (F J)`, `IsPoly f := ∃ F, toForm F = f`, `boxBall α f = ∂̄∂̄*f + ∂̄*∂̄f`. `toForm_injective` by `eq_zero_of_pev`.
  `toForm_add/sub/smul/zero`.
* `lieDz_toForm`, `dbar_toForm`, `dstarP_apply` (coefficients: (E + α+n − Q)F at J∪j is (E+α+n−(#J+1))F(J∪j)), `dbarStarBall_toForm`,
  `boxBall_toForm`: the analytic operators on `toForm F` are the algebraic ones.
* `IsPoly.contDiff`, `.smoothUpTo`, `.memL2` (`MemL2.of_smoothUpTo`, α > 0), `.eq_of_eqOn`, closure under 0, +, −, scalars, ∂̄, ∂̄*, □, ∂_j.
* Definitions. `polyN α f`: by choice, a polynomial u in the range of □_α with □_α(f − □_αu) = 0 if there is one, else 0.
  `polyHarm = f − □N f`, `polyK = ∂̄*N f`, `polyKstar = ∂̄N f`, `polyProj = f − ∂̄*K*f`.

## 8. `PolyForms/Operators.lean`

All statements are for polynomial f, g and α > 0 unless the Lean statement says otherwise.

* `*_add_poly`, `*_sub_poly`, `*_smul_poly`, `*_zero_poly`, `dbarStarBall_sum_poly`: linearity on polynomial forms, through `toForm`.
  (For general functions these fail without differentiability; hence the suffix `_poly`, which also avoids clashes with `IsPoly.*`.)
* `dbar_dbar_of_isPoly`, `dbarStarBall_dbarStarBall`, `lieDz_dbar_poly`, `lieDz_dbarStarBall_poly`, `lieDz_boxBall`: sections 2 and 7.
* `ip_dbar_left`: (∂̄f,g) = (f,∂̄*g): `prop36` for g, tested on u = f, v = ∂̄f (`IsWeakDbar.of_contDiffOn`).
* `isHodgeForm`: (F,G) ↦ (toForm F,toForm G)_α is a Hodge form. Definite: (f,f)_α = 0 ⇒ f = 0 a.e. in D (`ae_eq_zero_of_ip_self`) ⇒ f = 0
  in D by continuity (`Measure.eqOn_open_of_ae_eq`) ⇒ F = 0.
* `boxBall_eq_zero_iff`: □f = 0 ⇔ f_J = 0 for J ≠ ∅ and ∂̄f = 0. (⇒) `apply_eq_zero_of_boxP`, `boxP_eq_zero_iff`. (⇐) ∂̄*f only involves
  components J∪j ≠ ∅, so it is 0.
* `spectral_gap`: α(□u,u) ≤ |□u|². Section `ip`: additivity, `ip_self_nonneg_poly`, `ip_dbarStarBall_left`, `ip_boxBall_left`,
  `ip_boxBall_self`, `ip_add_self_of_orth` (Pythagoras).
* `polyN_spec`: the defining property holds: F = □²W + H, u = □W, f − □u = H.
* `polyN_unique`: if w is polynomial and □(f − □□w) = 0 then N f = □w. If N f = □v, subtract: □³(v−w) = 0, so □(v−w) = 0 by
  `boxBall_eq_zero_of_boxBall_boxBall` twice.
* **`polyN_comm`**: T additive on polynomial forms, preserving them, with T□_α = □_βT. Then TN_α = N_βT. With N_αf = □_αw:
  Tf = □_βTN_αf + TP_αf, □_βTP_αf = T□_αP_αf = T0 = 0 and TN_αf = □_βTw. Apply `polyN_unique` for β.
* `polyN_add` (uniqueness), `polyN_smul` (`polyN_comm`), `polyN_zero`; the same for `polyK`, `polyKstar`, `polyProj`.
* `polyHarm_apply`, `dbar_polyHarm`: P_αf is a holomorphic polynomial of degree 0.
* `trunc S f`: components with S(#J). `dbar_trunc`, `dbarStarBall_trunc`, `boxBall_trunc`, `trunc_polyN` (`polyN_comm`);
  `isDegree_iff_trunc`. `polyHarm_eq_zero`: f_∅ = 0 ⇒ P_αf = 0: the degree-0 part of f = □Nf + P_αf reads 0 = □N0 + (P_αf)₀.
* `polyProj_eq`: Π = ∂̄K + P (from f = ∂̄∂̄*Nf + ∂̄*∂̄Nf + Pf). `dbar_polyK`: ∂̄Kf = Πf if f_∅ = 0. `dbar_polyProj`: ∂̄Πf = 0.
  `dbarStarBall_polyKstar`: ∂̄*K*f = f − Πf. `polyK_eq`: K = N∂̄*; `polyKstar_eq`: K* = N∂̄ (`polyN_comm` with T = ∂̄*, ∂̄, since
  ∂̄*□ = ∂̄*∂̄∂̄* = □∂̄* and ∂̄□ = ∂̄∂̄*∂̄ = □∂̄). `polyProj_of_dbar_eq_zero`: ∂̄f = 0 ⇒ K*f = N0 = 0 ⇒ Πf = f. `dbarStarBall_polyK`.
  `polyK_homotopy`: ∂̄Kf + K∂̄f = f − Pf, since K∂̄f = ∂̄*N∂̄f = ∂̄*∂̄Nf.
* Degrees: `IsDegree.dbar_succ`, `.dbarStarBall_pred`, `.polyN`, `.polyK`, `.polyKstar`, `.polyProj`, `polyKstar_empty`.
* Adjoints. `ip_polyN_left`: (Nf,g) = (Nf,□Ng) + (□w,Pg) with Nf = □w, and (□w,Pg) = (w,□Pg) = 0; so (Nf,g) = (Nf,□Ng) = (□Nf,Ng), and
  by symmetry = (f,Ng). `ip_polyK_left`: (Kf,g) = (∂̄*Nf,g) = (Nf,∂̄g) = (f,N∂̄g) = (f,K*g). `ip_polyProj_left`: (Πf,∂̄*K*g) = (∂̄Πf,K*g) = 0, so
  (Πf,g) = (Πf,Πg) = (f,Πg).
* Bounds. `norm_boxBall_polyN_add`: |f|² = |□Nf|² + |Pf|². `gap_polyN`: α|Nf|² ≤ (□Nf,Nf) (second half of `gap`, Nf = □w).
  `norm_dbar_polyN_add`: α(|K*f|² + |Kf|²) = α(□Nf,Nf) ≤ |□Nf|² ≤ |f|². `norm_polyN_le`: α²|Nf|² ≤ α(□Nf,Nf) ≤ |f|². `norm_polyK_le`,
  `norm_polyKstar_le`: α|Kf|² ≤ |f|², α|K*f|² ≤ |f|². `norm_polyProj_le`, `norm_polyHarm_le`: Pythagoras.
* Commutation with ∂_j for **every α > 0**: `lieDz_polyN` (`polyN_comm`, β = α+1), `lieDz_polyK`, `lieDz_polyKstar`, `lieDz_polyHarm`,
  `lieDz_polyProj`.

### Dependence on α: `analyticOnNhd_polyK`

For f polynomial with f_∅ = 0, J and z fixed, α ↦ K_αf_J(z) is real-analytic on (0,∞).
* `analyticAt_det` (`Matrix.det_apply'`), `analyticAt_inv_apply` (A⁻¹ = det⁻¹·adjugate, `Matrix.inv_def`, `Matrix.adjugate_apply`).
* `degPos N`: forms in degLE N with F(∅) = 0, preserved by □_α (`boxP_apply_empty`: □ preserves the degree). `boxPos α N` the restriction.
  `boxPos_affine`: it is affine in α, by `boxP_apply`. `boxPos_injective`: `apply_eq_zero_of_boxP`. `polyN_toForm_boxPos`:
  N_α□_αG = G on degPos N: □ is onto there (finite dimension), G = □W, and `polyN_unique`.
* Let F ∈ degPos N represent f, b a basis, A(s) the matrix of `boxPos s N`: entries affine in s, det A(s) ≠ 0 for s > 0. The coordinates
  x(s) = A(s)⁻¹[F] are analytic, N_sf = Σx_i(s)b_i, and K_sf_J(z) = Σx_i(s)(∂̄*_sb_i)_J(z), where ∂̄*_sb_i is affine in s
  (`analyticAt_dbarStarBall`).

## 9. Checks

`hodge_check.py` in exact arithmetic for (n,α) = (1,1/3), (2,1/2), (3,3/2): adjointness, ∂̄² = ∂̄*² = 0, commutation, (H3) and the list of
eigenvalues hold. For n = 1, □(dz̄) = α dz̄, so for n = 1 the constant α in the gap and ‖K_α‖² ≤ 1/α are sharp.

## 10. NOTEBOOK candidates

* **p. 266, proof of Thm 6.1 (gap).** Printed: "If u is the L²_α minimal solution to ∂̄u = f, then by the same argument, ∂u/∂z_j is the
  L²_{α+1} minimal solution to ∂̄v = ∂f/∂z_j." The argument is "∂̄*_αu = 0, so ∂̄*_{α+1}(∂u/∂z_j) = 0 (Prop 3.2), so ∂u/∂z_j ∈ 𝒦^⊥_{α+1}
  (Prop 3.4)". If f is a (0,1)-form, u is a function, ∂̄*u = 0 is empty and does not imply u ⟂ 𝒦. This is the case used to deduce (6.1).
  Correction: use (∂u/∂z_j,h)_{α+1} = (n+α)(u,z_jh)_α = 0 for holomorphic h, or, on polynomials, `lieDz_polyHarm`, `lieDz_polyK`: N_αf is
  characterized by range and kernel of □_α, in every degree. The theorem is true.
* **p. 266, after Thm 6.1 (constant).** Printed: (∂f/∂z_j,h)_{α+1} = (f,z_jh)_α for holomorphic h. With the normalization (1.1) the right-hand
  side needs the factor n+α. For functions (f,g)_α = c_α2ⁿ∫r^{α−1}fḡ dm; integrating by parts, with ∂_jr = −z̄_j,
  (∂_jf,h)_{α+1} = c_{α+1}2ⁿα∫r^{α−1}f z̄_jh̄ dm = (αc_{α+1}/c_α)(f,z_jh)_α, and c_{α+1}/c_α = (n+α)/α. Harmless.
* **p. 250, Thm 2.2 (simplification).** The paper refers to integral formulas and to the Donnelly–Fefferman argument. In the ball, solvability in
  L²_α for every α > 0 follows from linear algebra on polynomials, with ‖K_α‖², ‖K*_α‖² ≤ 1/α. (This is the weak form with ‖f‖_α, not (2.3).)
* Remark for the write-up: in top degree q = n only the eigenvalue (b+n)(a+α) occurs. The other root (b+n)(a+α−1) is negative for a = 0,
  α < 1, so positivity requires separating this case.

## 11. Requests and integration notes

* Integration: delete `Stub/C.lean`, and in `PolyForms/BallMetric.lean` replace `CanonicalHomotopy.Stub.C` by
  `CanonicalHomotopy.HilbertComplex.Canonical`. Nothing else changes in M04 and M05. Tested in a scratch copy with `bp/bp-A` at 872750f and
  `bp/bp-B` at 34d87a0, after these changes outside my files:
  - `HilbertComplex/Dictionary.lean`: import `CanonicalHomotopy.Adjoint` instead of `CanonicalHomotopy.Stub.AuthorB`;
  - `IsWeakDbar.isWeakDbar_zero` takes `hD : IsOpen D` in A, not in B's stub: write `.isWeakDbar_zero (isOpen_dom hρ)` in
    `Dictionary.lean:205` and `Canonical.lean:123`;
  - `Adjoint/Boundary.lean` does not compile at 872750f (lines 84, 90, 157); I used the version of 288f45d, which has the same interface.
* The stubs of D, E, F agree with the statements here, except that E takes α implicit in `dbarStar_rhoBall`; in A it is explicit.
* `trunc (· = q) f` is `degPart q f` of M02 up to the decidability instance. The sign lemmas `CH.PForm.sgn_*` duplicate `CH.sgn_*` of
  `Fibre/Algebra.lean` in another namespace, without clash.

## 12. Lean statements

Generated from the source files.

### `PolyForms/Algebra.lean`
```lean
namespace CH
structure FormAlg {I R : Type*} [DecidableEq I] [Ring R] (ε ι x y d b : I → R) : Prop where
  car : ∀ i j, ε i * ι j + ι j * ε i = if i = j then 1 else 0
  εε : ∀ i j, ε i * ε j = -(ε j * ε i)
  ιι : ∀ i j, ι i * ι j = -(ι j * ι i)
  xε : ∀ i j, Commute (x i) (ε j)
  yε : ∀ i j, Commute (y i) (ε j)
  dε : ∀ i j, Commute (d i) (ε j)
  bε : ∀ i j, Commute (b i) (ε j)
  xι : ∀ i j, Commute (x i) (ι j)
  yι : ∀ i j, Commute (y i) (ι j)
  dι : ∀ i j, Commute (d i) (ι j)
  bι : ∀ i j, Commute (b i) (ι j)
  yy : ∀ i j, Commute (y i) (y j)
  dd : ∀ i j, Commute (d i) (d j)
  bb : ∀ i j, Commute (b i) (b j)
  db : ∀ i j, Commute (d i) (b j)
  dy : ∀ i j, Commute (d i) (y j)
  xb : ∀ i j, Commute (x i) (b j)
  xy : ∀ i j, Commute (x i) (y j)
  dx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0
  bY : ∀ i j, b i * y j = y j * b i + if i = j then 1 else 0
namespace FormAlg
variable {I R : Type*} [DecidableEq I] [Fintype I] [Ring R]
theorem sum_delta (i : I) (a : I → R) : ∑ j, (if i = j then a j else 0) = a i
theorem sum_add_delta (j : I) (f g a : I → R) (h : ∀ i, f i = g i + if j = i then a i else 0) :
    ∑ i, f i = ∑ i, g i + a j
omit [DecidableEq I] in
theorem sum_antisymm [Algebra ℂ R] (t : I → I → R) (h : ∀ i j, t i j = -t j i) :
    ∑ i, ∑ j, t i j = 0
def P (ε b : I → R) : R := ∑ i, b i * ε i
/-- Contraction with `∑ z̄_i ∂/∂z̄_i`. -/
def Z (ι y : I → R) : R := ∑ i, y i * ι i
/-- `∑ ∂_i ι_i`. -/
def G (ι d : I → R) : R := ∑ i, d i * ι i
/-- The Euler operator `∑ z_i ∂_i`, also used for `∑ z̄_i ∂̄_i`. -/
def E (x d : I → R) : R := ∑ i, x i * d i
/-- The degree operator. -/
def Q (ε ι : I → R) : R := ∑ i, ε i * ι i
/-- `∂̄*_α`, with `c = α + n`. -/
def S [Algebra ℂ R] (ε ι x y d : I → R) (c : ℂ) : R :=
  -G ι d + Z ι y * (E x d + algebraMap ℂ R c - Q ε ι)
variable {ε ι x y d b : I → R} (h : FormAlg ε ι x y d b)
include h
theorem P_mul_P [Algebra ℂ R] : P ε b * P ε b = 0
theorem Z_mul_Z [Algebra ℂ R] : Z ι y * Z ι y = 0
theorem G_mul_G [Algebra ℂ R] : G ι d * G ι d = 0
theorem G_mul_Z : G ι d * Z ι y = -(Z ι y * G ι d)
theorem P_mul_Z : P ε b * Z ι y + Z ι y * P ε b = E y b + Q ε ι
theorem P_mul_G : P ε b * G ι d + G ι d * P ε b = E d b
theorem Q_mul_ε (j : I) : Q ε ι * ε j = ε j * Q ε ι + ε j
theorem Q_mul_ι (j : I) : Q ε ι * ι j = ι j * Q ε ι - ι j
omit [DecidableEq I] h in
theorem commute_Q {a : R} (h1 : ∀ i, Commute a (ε i)) (h2 : ∀ i, Commute a (ι i)) :
    Commute a (Q ε ι)
theorem Q_mul_P : Q ε ι * P ε b = P ε b * Q ε ι + P ε b
theorem Q_mul_Z : Q ε ι * Z ι y = Z ι y * Q ε ι - Z ι y
theorem Q_mul_G : Q ε ι * G ι d = G ι d * Q ε ι - G ι d
theorem d_mul_E (j : I) : d j * E x d = E x d * d j + d j
theorem E_mul_G : E x d * G ι d = G ι d * E x d - G ι d
theorem E_comm_P : Commute (E x d) (P ε b)
theorem E_comm_Z : Commute (E x d) (Z ι y)
theorem S_mul_S [Algebra ℂ R] (c : ℂ) : S ε ι x y d c * S ε ι x y d c = 0
theorem box_eq [Algebra ℂ R] (c : ℂ) : P ε b * S ε ι x y d c + S ε ι x y d c * P ε b =
    (E y b + Q ε ι) * (E x d + algebraMap ℂ R c - Q ε ι) - Z ι y * P ε b - E d b
theorem ZP_mul_ZP [Algebra ℂ R] :
    Z ι y * P ε b * (Z ι y * P ε b) = (E y b + Q ε ι) * (Z ι y * P ε b)
theorem d_mul_P (j : I) : Commute (d j) (P ε b)
theorem d_mul_S [Algebra ℂ R] (j : I) (c : ℂ) :
    d j * S ε ι x y d c = S ε ι x y d (c + 1) * d j
end FormAlg
end CH
```

### `PolyForms/Concrete.lean`
```lean
namespace CH
variable {n : ℕ}
abbrev PForm (n : ℕ) := Finset (Fin n) → MvPolynomial (Fin n ⊕ Fin n) ℂ
namespace PForm
theorem sgn_mul_self (i : Fin n) (J : Finset (Fin n)) : sgn i J * sgn i J = 1
theorem sgn_insert_self (i : Fin n) (J : Finset (Fin n)) : sgn i (insert i J) = sgn i J
theorem sgn_erase_self (i : Fin n) (J : Finset (Fin n)) : sgn i (J.erase i) = sgn i J
theorem sgn_insert {i j : Fin n} {J : Finset (Fin n)} (hj : j ∉ J) :
    sgn i (insert j J) = (if j < i then -1 else 1) * sgn i J
theorem sgn_erase {i j : Fin n} {J : Finset (Fin n)} (hj : j ∈ J) :
    sgn i (J.erase j) = (if j < i then -1 else 1) * sgn i J
def eps (j : Fin n) : Module.End ℂ (PForm n) where
  toFun F J := if j ∈ J then sgn j J • F (J.erase j) else 0
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by
    ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [smul_comm c]
def iot (j : Fin n) : Module.End ℂ (PForm n) where
  toFun F J := if j ∈ J then 0 else sgn j J • F (insert j J)
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by
    ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [smul_comm c]
def coef (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) : Module.End ℂ (PForm n) :=
  D.compLeft _
theorem eps_apply (j : Fin n) (F : PForm n) (J : Finset (Fin n)) :
    eps j F J = if j ∈ J then sgn j J • F (J.erase j) else 0
theorem iot_apply (j : Fin n) (F : PForm n) (J : Finset (Fin n)) :
    iot j F J = if j ∈ J then 0 else sgn j J • F (insert j J)
theorem coef_apply (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (F : PForm n)
    (J : Finset (Fin n)) : coef D F J = D (F J)
def mulX (s : Fin n ⊕ Fin n) : Module.End ℂ (PForm n) := coef (LinearMap.mulLeft ℂ (X s))
def der (s : Fin n ⊕ Fin n) : Module.End ℂ (PForm n) := coef (pderiv s).toLinearMap
theorem mulX_apply (s : Fin n ⊕ Fin n) (F : PForm n) (J : Finset (Fin n)) :
    mulX s F J = X s * F J
theorem der_apply (s : Fin n ⊕ Fin n) (F : PForm n) (J : Finset (Fin n)) :
    der s F J = pderiv s (F J)
theorem coef_comm_eps (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (j : Fin n) :
    Commute (coef D) (eps j)
theorem coef_comm_iot (D : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (j : Fin n) :
    Commute (coef D) (iot j)
theorem car (i j : Fin n) : eps i * iot j + iot j * eps i = if i = j then 1 else 0
theorem eps_anti (i j : Fin n) : eps i * eps j = -(eps j * eps i)
theorem iot_anti (i j : Fin n) : iot i * iot j = -(iot j * iot i)
theorem coef_comm {D D' : Module.End ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)}
    (h : ∀ p, D (D' p) = D' (D p)) : Commute (coef D) (coef D')
theorem der_comm (s t : Fin n ⊕ Fin n) : Commute (der s) (der t)
theorem mulX_comm (s t : Fin n ⊕ Fin n) : Commute (mulX s) (mulX t)
theorem der_mul_mulX (s t : Fin n ⊕ Fin n) :
    der s * mulX t = mulX t * der s + if s = t then 1 else 0
theorem der_comm_mulX {s t : Fin n ⊕ Fin n} (h : s ≠ t) : Commute (der s) (mulX t)
theorem formAlg (n : ℕ) : FormAlg (R := Module.End ℂ (PForm n)) eps iot
    (fun i ↦ mulX (.inl i)) (fun i ↦ mulX (.inr i)) (fun i ↦ der (.inl i))
    (fun i ↦ der (.inr i))
@[irreducible] def dbarP : Module.End ℂ (PForm n) := FormAlg.P eps fun i ↦ der (.inr i)
@[irreducible] def dstarP (α : ℝ) : Module.End ℂ (PForm n) :=
  FormAlg.S eps iot (fun i ↦ mulX (.inl i)) (fun i ↦ mulX (.inr i)) (fun i ↦ der (.inl i))
    ((α : ℂ) + n)
def boxP (α : ℝ) : Module.End ℂ (PForm n) := dbarP * dstarP α + dstarP α * dbarP
theorem dbarP_dbarP (F : PForm n) : dbarP (dbarP F) = 0
theorem dstarP_dstarP (α : ℝ) (F : PForm n) : dstarP α (dstarP α F) = 0
theorem der_dbarP (j : Fin n) (F : PForm n) :
    der (.inl j) (dbarP F) = dbarP (der (.inl j) F)
theorem der_dstarP (α : ℝ) (j : Fin n) (F : PForm n) :
    der (.inl j) (dstarP α F) = dstarP (α + 1) (der (.inl j) F)
theorem der_boxP (α : ℝ) (j : Fin n) (F : PForm n) :
    der (.inl j) (boxP α F) = boxP (α + 1) (der (.inl j) F)
end PForm
end CH
```

### `PolyForms/Eigen.lean`
```lean
namespace CH
variable {n : ℕ}
namespace PForm
theorem cf_smul (c : ℂ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (m : Fin n ⊕ Fin n →₀ ℕ) :
    (c • p).coeff m = c * p.coeff m
theorem cf_add (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (m : Fin n ⊕ Fin n →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m
def wt : Fin n ⊕ Fin n → ℤ × ℤ := Sum.elim (fun _ ↦ (1, 0)) fun _ ↦ (0, 1)
def proj (k : ℤ × ℤ × ℤ) : Module.End ℂ (PForm n) where
  toFun F J := if (#J : ℤ) = k.1 then weightedHomogeneousComponent wt k.2 (F J) else 0
  map_add' F G := by ext1 J; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c F := by ext1 J; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
theorem coeff_proj (k : ℤ × ℤ × ℤ) (F : PForm n) (J : Finset (Fin n))
    (m : Fin n ⊕ Fin n →₀ ℕ) : (proj k F J).coeff m =
      if ((#J : ℤ), Finsupp.weight wt m) = k then (F J).coeff m else 0
theorem weight_wt (m : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.weight wt m = ((∑ i, m (.inl i) : ℤ), (∑ i, m (.inr i) : ℤ))
def HasShift (s : ℤ × ℤ × ℤ) (D : Module.End ℂ (PForm n)) : Prop :=
  ∀ k, proj (k + s) * D = D * proj k
theorem HasShift.mul {s t : ℤ × ℤ × ℤ} {D D' : Module.End ℂ (PForm n)} (h : HasShift s D)
    (h' : HasShift t D') : HasShift (t + s) (D * D')
theorem HasShift.sum {ι : Type*} {s : ℤ × ℤ × ℤ} {D : ι → Module.End ℂ (PForm n)} (t : Finset ι)
    (h : ∀ i, HasShift s (D i)) : HasShift s (∑ i ∈ t, D i)
theorem HasShift.apply {s : ℤ × ℤ × ℤ} {D : Module.End ℂ (PForm n)} (h : HasShift s D)
    {k k' : ℤ × ℤ × ℤ} (hk : k + s = k') (F : PForm n) : proj k' (D F) = D (proj k F)
theorem hasShift_eps (j : Fin n) : HasShift (1, 0, 0) (eps j)
theorem hasShift_iot (j : Fin n) : HasShift (-1, 0, 0) (iot j)
theorem hasShift_der (s : Fin n ⊕ Fin n) : HasShift (0, -wt s) (der s)
theorem hasShift_mulX (s : Fin n ⊕ Fin n) : HasShift (0, wt s) (mulX s)
theorem coeff_X_mul_pderiv (s : Fin n ⊕ Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (m : Fin n ⊕ Fin n →₀ ℕ) : (X s * pderiv s p).coeff m = m s * p.coeff m
abbrev euler : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ mulX (.inl i)) fun i ↦ der (.inl i)
abbrev eulerBar : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ mulX (.inr i)) fun i ↦ der (.inr i)
abbrev degOp : Module.End ℂ (PForm n) := FormAlg.Q eps iot
abbrev contrZ : Module.End ℂ (PForm n) := FormAlg.Z iot fun i ↦ mulX (.inr i)
abbrev lap : Module.End ℂ (PForm n) :=
  FormAlg.E (fun i ↦ der (.inl i)) fun i ↦ der (.inr i)
theorem euler_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    euler (proj k F) = (k.2.1 : ℂ) • proj k F
theorem eulerBar_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    eulerBar (proj k F) = (k.2.2 : ℂ) • proj k F
theorem degOp_apply (F : PForm n) (J : Finset (Fin n)) : degOp F J = (#J : ℂ) • F J
theorem degOp_proj (k : ℤ × ℤ × ℤ) (F : PForm n) :
    degOp (proj k F) = (k.1 : ℂ) • proj k F
theorem hasShift_dbarP : HasShift (1, 0, -1) (dbarP (n := n))
theorem hasShift_contrZ : HasShift (-1, 0, 1) (contrZ (n := n))
theorem hasShift_lap : HasShift (0, -1, -1) (lap (n := n))
theorem hasShift_euler : HasShift (0, 0, 0) (euler (n := n))
theorem hasShift_eulerBar : HasShift (0, 0, 0) (eulerBar (n := n))
theorem hasShift_degOp : HasShift (0, 0, 0) (degOp (n := n))
theorem boxP_apply (α : ℝ) (F : PForm n) : boxP α F =
    (eulerBar + degOp : Module.End ℂ (PForm n))
      (euler F + ((α : ℂ) + n) • F - degOp F) - contrZ (dbarP F) - lap F
theorem proj_boxP (α : ℝ) (q a b : ℤ) (F : PForm n) : proj (q, a, b) (boxP α F) =
    (((b : ℂ) + q) * (a + (α + n) - q)) • proj (q, a, b) F -
      contrZ (dbarP (proj (q, a, b) F)) - lap (proj (q, a + 1, b + 1) F)
theorem proj_eq_zero_of_neg {k : ℤ × ℤ × ℤ} (h : k.1 < 0 ∨ (n : ℤ) < k.1 ∨ k.2.1 < 0 ∨ k.2.2 < 0)
    (F : PForm n) : proj k F = 0
theorem contrZ_dbarP_sq (k : ℤ × ℤ × ℤ) (F : PForm n) :
    contrZ (dbarP (contrZ (dbarP (proj k F)))) =
      ((k.2.2 : ℂ) + k.1) • contrZ (dbarP (proj k F))
theorem eigenvalue_boxP {α : ℝ} (hα : 0 < α) {F : PForm n} (hF : F ≠ 0) {l : ℝ}
    (h : boxP α F = (l : ℂ) • F) : l = 0 ∨ α ≤ l
end PForm
end CH
```

### `PolyForms/Gap.lean`
```lean
namespace CH
theorem gap_of_eigenvalues {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) {δ : ℝ}
    (h : ∀ x ≠ 0, ∀ l : ℝ, T x = (l : ℂ) • x → l = 0 ∨ δ ≤ l) (hδ : 0 ≤ δ) (x : V) :
    δ * (inner ℂ (T x) x).re ≤ (inner ℂ (T x) (T x)).re ∧
      δ * (inner ℂ (T x) (T x)).re ≤ (inner ℂ (T (T x)) (T x)).re
theorem exists_eq_apply_apply_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (x : V) :
    ∃ w h, x = T (T w) + h ∧ T h = 0
variable {n : ℕ}
namespace PForm
structure IsHodgeForm (α : ℝ) (B : PForm n → PForm n → ℂ) : Prop where
  add_left : ∀ F G H, B (F + G) H = B F H + B G H
  smul_left : ∀ (c : ℂ) F G, B (c • F) G = c * B F G
  conj_symm : ∀ F G, conj (B F G) = B G F
  nonneg : ∀ F, 0 ≤ (B F F).re
  definite : ∀ F, B F F = 0 → F = 0
  adjoint : ∀ F G, B (dbarP F) G = B F (dstarP α G)
def degLE (N : ℕ) : Submodule ℂ (PForm n) :=
  Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin n ⊕ Fin n) ℂ N
instance (N : ℕ) : FiniteDimensional ℂ (degLE (n := n) N)
theorem mem_degLE {N : ℕ} {F : PForm n} :
    F ∈ degLE N ↔ ∀ q a b : ℤ, N < a + b → proj (q, a, b) F = 0
theorem exists_mem_degLE (F : PForm n) : ∃ N, F ∈ degLE N
theorem boxP_mem_degLE (α : ℝ) {N : ℕ} {F : PForm n} (hF : F ∈ degLE N) :
    boxP α F ∈ degLE N
namespace IsHodgeForm
variable {α : ℝ} {B : PForm n → PForm n → ℂ} (h : IsHodgeForm α B)
include h
theorem add_right (F G H : PForm n) : B F (G + H) = B F G + B F H
theorem smul_right (c : ℂ) (F G : PForm n) : B F (c • G) = conj c * B F G
theorem adjoint' (F G : PForm n) : B (dstarP α F) G = B F (dbarP G)
theorem symm_boxP (F G : PForm n) : B (boxP α F) G = B F (boxP α G)
theorem boxP_self (F : PForm n) :
    B (boxP α F) F = B (dbarP F) (dbarP F) + B (dstarP α F) (dstarP α F)
@[reducible] def core (N : ℕ) : InnerProductSpace.Core ℂ (degLE (n := n) N) where
  inner F G := B G.val F.val
  conj_inner_symm _ _ := h.conj_symm _ _
  re_inner_nonneg _ := h.nonneg _
  add_left _ _ _ := h.add_right _ _ _
  smul_left _ _ _ := h.smul_right _ _ _
  definite _ hF := Subtype.ext (h.definite _ hF)
def boxN (_ : IsHodgeForm α B) (N : ℕ) : degLE (n := n) N →ₗ[ℂ] degLE (n := n) N :=
  (boxP α).restrict fun _ ↦ boxP_mem_degLE α
theorem gap (hα : 0 < α) (F : PForm n) :
    α * (B (boxP α F) F).re ≤ (B (boxP α F) (boxP α F)).re ∧
      α * (B (boxP α F) (boxP α F)).re ≤ (B (boxP α (boxP α F)) (boxP α F)).re
theorem exists_decomp (F : PForm n) :
    ∃ W H, F = boxP α (boxP α W) + H ∧ boxP α H = 0
theorem boxP_eq_zero_of_boxP_boxP {W : PForm n} (hW : boxP α (boxP α W) = 0) :
    boxP α W = 0
theorem boxP_eq_zero_iff (F : PForm n) : boxP α F = 0 ↔ dbarP F = 0 ∧ dstarP α F = 0
theorem apply_eq_zero_of_boxP (hα : 0 < α) {F : PForm n} (hF : boxP α F = 0)
    {J : Finset (Fin n)} (hJ : J ≠ ∅) : F J = 0
end IsHodgeForm
end PForm
end CH
```

### `PolyForms/Pev.lean`
```lean
namespace CH
variable {n : ℕ}
def pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z fun j ↦ conj (z j)) p
theorem hasFDerivAt_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) :
    ∃ L : (Fin n → ℂ) →L[ℝ] ℂ, HasFDerivAt (pev p) L z ∧ ∀ v, L v =
      ∑ j, (pev (MvPolynomial.pderiv (.inl j) p) z * v j +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj (v j))
theorem fderiv_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z v : Fin n → ℂ) :
    fderiv ℝ (pev p) z v = ∑ j, (pev (MvPolynomial.pderiv (.inl j) p) z * v j +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj (v j))
theorem fderiv_pev_single (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) (j : Fin n)
    (c : ℂ) : fderiv ℝ (pev p) z (Pi.single j c) =
      pev (MvPolynomial.pderiv (.inl j) p) z * c +
        pev (MvPolynomial.pderiv (.inr j) p) z * conj c
theorem dz_pev (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    dz j (pev p) = pev (MvPolynomial.pderiv (.inl j) p)
theorem dzbar_pev (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    dzbar j (pev p) = pev (MvPolynomial.pderiv (.inr j) p)
theorem contDiff_pev (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ContDiff ℝ ∞ (pev p)
theorem eq_zero_of_pev {p : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (h : ∀ z ∈ dom (rhoBall n), pev p z = 0) : p = 0
end CH
```

### `PolyForms/BallMetric.lean`
```lean
namespace CH
variable {n : ℕ} {α : ℝ}
def rhoPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ j, MvPolynomial.X (.inl j) * MvPolynomial.X (.inr j) - 1
theorem pev_rhoPoly : (fun w ↦ (rhoBall n w : ℂ)) = pev (rhoPoly n)
theorem dzbar_rhoBall (k : Fin n) : dzbar k (fun w ↦ (rhoBall n w : ℂ)) = fun z ↦ z k
theorem isOpen_dom_rhoBall (n : ℕ) : IsOpen (dom (rhoBall n))
theorem bigB_rhoBall (z : Fin n → ℂ) : bigB (rhoBall n) z = 1
theorem density_rhoBall (f g : Form n) {z : Fin n → ℂ} (hz : z ∈ dom (rhoBall n)) :
    density (rhoBall n) α f g z = 2 ^ n * ((-rhoBall n z) ^ (α - 1) : ℝ) *
      (-rhoBall n z * ∑ J, f J z * conj (g J z) +
        ∑ J, wedge z (f · z) J * conj (wedge z (g · z) J))
theorem sum_erase_le (j : Fin n) (u : Finset (Fin n) → ℝ) (hu : ∀ J, 0 ≤ u J) :
    ∑ J : Finset (Fin n) with j ∈ J, u (J.erase j) ≤ ∑ J, u J
theorem norm_wedge_sq_le (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) (J : Finset (Fin n)) :
    ‖wedge z v J‖ ^ 2 ≤ n * ∑ j ∈ J, ‖z j‖ ^ 2 * ‖v (J.erase j)‖ ^ 2
theorem sum_norm_wedge_sq_le (z : Fin n → ℂ) (v : Finset (Fin n) → ℂ) :
    ∑ J, ‖wedge z v J‖ ^ 2 ≤ n * (∑ j, ‖z j‖ ^ 2) * ∑ J, ‖v J‖ ^ 2
end CH
```

### `PolyForms/Basic.lean`
```lean
namespace CH
variable {n q : ℕ} {α : ℝ} {f g h u : Form n}
def toForm (F : PForm n) : Form n := fun J ↦ pev (F J)
def IsPoly (f : Form n) : Prop := ∃ F : PForm n, toForm F = f
def boxBall (α : ℝ) (f : Form n) : Form n := dbar (dbarStarBall α f) + dbarStarBall α (dbar f)
theorem toForm_injective : Function.Injective (toForm (n := n))
theorem toForm_add (F G : PForm n) : toForm (F + G) = toForm F + toForm G
theorem toForm_sub (F G : PForm n) : toForm (F - G) = toForm F - toForm G
theorem toForm_smul (c : ℂ) (F : PForm n) : toForm (c • F) = c • toForm F
theorem toForm_zero : toForm (0 : PForm n) = 0
theorem lieDz_toForm (j : Fin n) (F : PForm n) :
    lieDz j (toForm F) = toForm (PForm.der (.inl j) F)
theorem dbar_toForm (F : PForm n) : dbar (toForm F) = toForm (PForm.dbarP F)
theorem dstarP_apply (F : PForm n) (J : Finset (Fin n)) : PForm.dstarP α F J =
    ∑ j ∈ Jᶜ, sgn j J • (-MvPolynomial.pderiv (.inl j) (F (insert j J)) +
      MvPolynomial.X (.inr j) * (∑ k, MvPolynomial.X (.inl k) *
        MvPolynomial.pderiv (.inl k) (F (insert j J)) +
          ((α : ℂ) + n - (#J + 1)) • F (insert j J)))
theorem dbarStarBall_toForm (F : PForm n) :
    dbarStarBall α (toForm F) = toForm (PForm.dstarP α F)
theorem boxBall_toForm (F : PForm n) : boxBall α (toForm F) = toForm (PForm.boxP α F)
theorem IsPoly.contDiff (hf : IsPoly f) (J : Finset (Fin n)) : ContDiff ℝ ∞ (f J)
theorem IsPoly.smoothUpTo (hf : IsPoly f) : SmoothUpTo (rhoBall n) f
theorem IsPoly.memL2 (hα : 0 < α) (hf : IsPoly f) : MemL2 (rhoBall n) α f
theorem IsPoly.eq_of_eqOn (hf : IsPoly f) (hg : IsPoly g)
    (h : ∀ J, EqOn (f J) (g J) (dom (rhoBall n))) : f = g
theorem IsPoly.zero : IsPoly (0 : Form n)
theorem IsPoly.add (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f + g)
theorem IsPoly.sub (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f - g)
theorem IsPoly.const_smul (c : ℂ) (hf : IsPoly f) : IsPoly (c • f)
theorem IsPoly.dbar (hf : IsPoly f) : IsPoly (dbar f)
theorem IsPoly.dbarStarBall (hf : IsPoly f) : IsPoly (dbarStarBall α f)
theorem IsPoly.boxBall (hf : IsPoly f) : IsPoly (boxBall α f)
theorem IsPoly.lieDz (hf : IsPoly f) (j : Fin n) : IsPoly (lieDz j f)
open Classical in
def polyN (α : ℝ) (f : Form n) : Form n :=
  if h : ∃ u, IsPoly u ∧ (∃ w, IsPoly w ∧ u = boxBall α w) ∧
    boxBall α (f - boxBall α u) = 0 then h.choose else 0
def polyHarm (α : ℝ) (f : Form n) : Form n := f - boxBall α (polyN α f)
def polyK (α : ℝ) (f : Form n) : Form n := dbarStarBall α (polyN α f)
def polyKstar (α : ℝ) (f : Form n) : Form n := dbar (polyN α f)
def polyProj (α : ℝ) (f : Form n) : Form n := f - dbarStarBall α (polyKstar α f)
end CH
```

### `PolyForms/Operators.lean`
```lean
namespace CH
variable {n q : ℕ} {α β : ℝ} {f g h u w : Form n}
theorem dbar_add_poly (hf : IsPoly f) (hg : IsPoly g) : dbar (f + g) = dbar f + dbar g
theorem dbar_smul_poly (c : ℂ) (hf : IsPoly f) : dbar (c • f) = c • dbar f
theorem dbar_zero_poly : dbar (0 : Form n) = 0
theorem dbar_sub_poly (hf : IsPoly f) (hg : IsPoly g) : dbar (f - g) = dbar f - dbar g
theorem dbarStarBall_add_poly (hf : IsPoly f) (hg : IsPoly g) :
    dbarStarBall α (f + g) = dbarStarBall α f + dbarStarBall α g
theorem dbarStarBall_sub_poly (hf : IsPoly f) (hg : IsPoly g) :
    dbarStarBall α (f - g) = dbarStarBall α f - dbarStarBall α g
theorem dbarStarBall_smul_poly (c : ℂ) (hf : IsPoly f) :
    dbarStarBall α (c • f) = c • dbarStarBall α f
theorem dbarStarBall_zero_poly : dbarStarBall α (0 : Form n) = 0
theorem dbarStarBall_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Form n)
    (hf : ∀ i, IsPoly (f i)) :
    dbarStarBall α (∑ i ∈ s, f i) = ∑ i ∈ s, dbarStarBall α (f i)
theorem boxBall_add_poly (hf : IsPoly f) (hg : IsPoly g) :
    boxBall α (f + g) = boxBall α f + boxBall α g
theorem boxBall_sub_poly (hf : IsPoly f) (hg : IsPoly g) :
    boxBall α (f - g) = boxBall α f - boxBall α g
theorem boxBall_smul_poly (c : ℂ) (hf : IsPoly f) : boxBall α (c • f) = c • boxBall α f
theorem boxBall_zero_poly : boxBall α (0 : Form n) = 0
theorem lieDz_add_poly (hf : IsPoly f) (hg : IsPoly g) (j : Fin n) :
    lieDz j (f + g) = lieDz j f + lieDz j g
theorem lieDz_sub_poly (hf : IsPoly f) (hg : IsPoly g) (j : Fin n) :
    lieDz j (f - g) = lieDz j f - lieDz j g
theorem dbar_dbar_of_isPoly (hf : IsPoly f) : dbar (dbar f) = 0
theorem dbarStarBall_dbarStarBall (hf : IsPoly f) :
    dbarStarBall α (dbarStarBall α f) = 0
theorem lieDz_dbar_poly (hf : IsPoly f) (j : Fin n) : lieDz j (dbar f) = dbar (lieDz j f)
theorem lieDz_dbarStarBall_poly (hf : IsPoly f) (j : Fin n) :
    lieDz j (dbarStarBall α f) = dbarStarBall (α + 1) (lieDz j f)
theorem lieDz_boxBall (hf : IsPoly f) (j : Fin n) :
    lieDz j (boxBall α f) = boxBall (α + 1) (lieDz j f)
theorem ip_dbar_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (dbar f) g = ip (rhoBall n) α f (dbarStarBall α g)
theorem isHodgeForm (hα : 0 < α) : PForm.IsHodgeForm (n := n) α
    fun F G ↦ ip (rhoBall n) α (toForm F) (toForm G)
theorem boxBall_eq_zero_iff (hα : 0 < α) (hf : IsPoly f) :
    boxBall α f = 0 ↔ (∀ J ≠ ∅, f J = 0) ∧ dbar f = 0
theorem spectral_gap (hα : 0 < α) (hu : IsPoly u) :
    α * (ip (rhoBall n) α (boxBall α u) u).re ≤
      (ip (rhoBall n) α (boxBall α u) (boxBall α u)).re
section ip
variable (hα : 0 < α)
include hα
theorem ip_add_left_poly (hf : IsPoly f) (hg : IsPoly g) (hh : IsPoly h) :
    ip (rhoBall n) α (f + g) h = ip (rhoBall n) α f h + ip (rhoBall n) α g h
theorem ip_add_right_poly (hf : IsPoly f) (hg : IsPoly g) (hh : IsPoly h) :
    ip (rhoBall n) α h (f + g) = ip (rhoBall n) α h f + ip (rhoBall n) α h g
omit hα in
theorem ip_zero_left_poly (h : Form n) : ip (rhoBall n) α 0 h = 0
omit hα in
theorem ip_zero_right_poly (h : Form n) : ip (rhoBall n) α h 0 = 0
theorem ip_self_nonneg_poly (hf : IsPoly f) : 0 ≤ (ip (rhoBall n) α f f).re
theorem ip_dbarStarBall_left (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (dbarStarBall α f) g = ip (rhoBall n) α f (dbar g)
theorem ip_boxBall_left (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (boxBall α f) g = ip (rhoBall n) α f (boxBall α g)
theorem ip_boxBall_self (hf : IsPoly f) : ip (rhoBall n) α (boxBall α f) f =
    ip (rhoBall n) α (dbar f) (dbar f) +
      ip (rhoBall n) α (dbarStarBall α f) (dbarStarBall α f)
theorem ip_add_self_of_orth (hf : IsPoly f) (hg : IsPoly g) (h0 : ip (rhoBall n) α f g = 0) :
    (ip (rhoBall n) α (f + g) (f + g)).re =
      (ip (rhoBall n) α f f).re + (ip (rhoBall n) α g g).re
end ip
theorem polyN_spec (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyN α f) ∧
    (∃ w, IsPoly w ∧ polyN α f = boxBall α w) ∧
      boxBall α (f - boxBall α (polyN α f)) = 0
theorem boxBall_eq_zero_of_boxBall_boxBall (hα : 0 < α) (hw : IsPoly w)
    (h : boxBall α (boxBall α w) = 0) : boxBall α w = 0
theorem IsPoly.polyN (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyN α f)
theorem IsPoly.polyK (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyK α f)
theorem IsPoly.polyKstar (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyKstar α f)
theorem IsPoly.polyHarm (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyHarm α f)
theorem IsPoly.polyProj (hα : 0 < α) (hf : IsPoly f) : IsPoly (polyProj α f)
theorem polyN_mem_range (hα : 0 < α) (hf : IsPoly f) :
    ∃ w, IsPoly w ∧ polyN α f = boxBall α w
theorem boxBall_polyHarm (hα : 0 < α) (hf : IsPoly f) : boxBall α (polyHarm α f) = 0
theorem boxBall_polyN_add (f : Form n) : boxBall α (polyN α f) + polyHarm α f = f
theorem polyN_unique (hα : 0 < α) (hf : IsPoly f) (hw : IsPoly w)
    (h : boxBall α (f - boxBall α (boxBall α w)) = 0) : polyN α f = boxBall α w
theorem polyN_comm (hα : 0 < α) (hβ : 0 < β) (T : Form n → Form n)
    (hT : ∀ f, IsPoly f → IsPoly (T f))
    (hadd : ∀ f g, IsPoly f → IsPoly g → T (f + g) = T f + T g)
    (hbox : ∀ f, IsPoly f → T (boxBall α f) = boxBall β (T f)) (hf : IsPoly f) :
    T (polyN α f) = polyN β (T f)
theorem polyN_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyN α (f + g) = polyN α f + polyN α g
theorem polyN_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) : polyN α (c • f) = c • polyN α f
theorem polyK_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyK α (f + g) = polyK α f + polyK α g
theorem polyK_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) : polyK α (c • f) = c • polyK α f
theorem polyKstar_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyKstar α (f + g) = polyKstar α f + polyKstar α g
theorem polyKstar_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) :
    polyKstar α (c • f) = c • polyKstar α f
theorem polyProj_add (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    polyProj α (f + g) = polyProj α f + polyProj α g
theorem polyProj_smul (hα : 0 < α) (c : ℂ) (hf : IsPoly f) :
    polyProj α (c • f) = c • polyProj α f
theorem polyHarm_apply (hα : 0 < α) (hf : IsPoly f) {J : Finset (Fin n)} (hJ : J ≠ ∅) :
    polyHarm α f J = 0
theorem dbar_polyHarm (hα : 0 < α) (hf : IsPoly f) : dbar (polyHarm α f) = 0
theorem polyN_zero (hα : 0 < α) : polyN α (0 : Form n) = 0
open Classical in
def trunc (S : ℕ → Prop) (f : Form n) : Form n := fun J ↦ if S #J then f J else 0
theorem IsPoly.trunc (S : ℕ → Prop) (hf : IsPoly f) : IsPoly (trunc S f)
theorem trunc_add (S : ℕ → Prop) (f g : Form n) :
    trunc S (f + g) = trunc S f + trunc S g
theorem dbar_trunc (S : ℕ → Prop) (f : Form n) :
    dbar (trunc (fun k ↦ S (k + 1)) f) = trunc S (dbar f)
theorem dbarStarBall_trunc (S : ℕ → Prop) (f : Form n) :
    dbarStarBall α (trunc S f) = trunc (fun k ↦ S (k + 1)) (dbarStarBall α f)
theorem boxBall_trunc (S : ℕ → Prop) (f : Form n) :
    trunc S (boxBall α f) = boxBall α (trunc S f)
theorem trunc_polyN (hα : 0 < α) (S : ℕ → Prop) (hf : IsPoly f) :
    trunc S (polyN α f) = polyN α (trunc S f)
theorem isDegree_iff_trunc : IsDegree q f ↔ trunc (· = q) f = f
theorem polyHarm_eq_zero (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) : polyHarm α f = 0
theorem polyProj_eq (f : Form n) :
    polyProj α f = dbar (polyK α f) + polyHarm α f
theorem dbar_polyK (hα : 0 < α) (hf : IsPoly f) (h0 : f ∅ = 0) :
    dbar (polyK α f) = polyProj α f
theorem dbar_polyProj (hα : 0 < α) (hf : IsPoly f) : dbar (polyProj α f) = 0
theorem dbarStarBall_polyKstar (f : Form n) :
    dbarStarBall α (polyKstar α f) = f - polyProj α f
theorem polyK_eq (hα : 0 < α) (hf : IsPoly f) : polyK α f = polyN α (dbarStarBall α f)
theorem polyKstar_eq (hα : 0 < α) (hf : IsPoly f) : polyKstar α f = polyN α (dbar f)
theorem polyProj_of_dbar_eq_zero (hα : 0 < α) (hf : IsPoly f) (h0 : dbar f = 0) :
    polyProj α f = f
theorem dbarStarBall_polyK (hα : 0 < α) (hf : IsPoly f) :
    dbarStarBall α (polyK α f) = 0
theorem polyK_homotopy (hα : 0 < α) (hf : IsPoly f) :
    dbar (polyK α f) + polyK α (dbar f) = f - polyHarm α f
theorem IsDegree.dbar_succ (hd : IsDegree q f) : IsDegree (q + 1) (dbar f)
theorem IsDegree.dbarStarBall_pred (hd : IsDegree (q + 1) f) :
    IsDegree q (dbarStarBall α f)
theorem IsDegree.polyN (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree q (polyN α f)
theorem IsDegree.polyK (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree (q + 1) f) :
    IsDegree q (polyK α f)
theorem IsDegree.polyKstar (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree (q + 1) (polyKstar α f)
theorem IsDegree.polyProj (hα : 0 < α) (hf : IsPoly f) (hd : IsDegree q f) :
    IsDegree q (polyProj α f)
theorem polyKstar_empty (α : ℝ) (f : Form n) : polyKstar α f ∅ = 0
theorem ip_polyN_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyN α f) g = ip (rhoBall n) α f (polyN α g)
theorem ip_polyK_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyK α f) g = ip (rhoBall n) α f (polyKstar α g)
theorem ip_polyProj_left (hα : 0 < α) (hf : IsPoly f) (hg : IsPoly g) :
    ip (rhoBall n) α (polyProj α f) g = ip (rhoBall n) α f (polyProj α g)
theorem norm_boxBall_polyN_add (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α f f).re =
      (ip (rhoBall n) α (boxBall α (polyN α f)) (boxBall α (polyN α f))).re +
        (ip (rhoBall n) α (polyHarm α f) (polyHarm α f)).re
theorem gap_polyN (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyN α f) (polyN α f)).re ≤
      (ip (rhoBall n) α (boxBall α (polyN α f)) (polyN α f)).re
theorem norm_dbar_polyN_add (hα : 0 < α) (hf : IsPoly f) :
    α * ((ip (rhoBall n) α (polyKstar α f) (polyKstar α f)).re +
      (ip (rhoBall n) α (polyK α f) (polyK α f)).re) ≤ (ip (rhoBall n) α f f).re
theorem norm_polyN_le (hα : 0 < α) (hf : IsPoly f) :
    α ^ 2 * (ip (rhoBall n) α (polyN α f) (polyN α f)).re ≤ (ip (rhoBall n) α f f).re
theorem norm_polyK_le (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyK α f) (polyK α f)).re ≤ (ip (rhoBall n) α f f).re
theorem norm_polyKstar_le (hα : 0 < α) (hf : IsPoly f) :
    α * (ip (rhoBall n) α (polyKstar α f) (polyKstar α f)).re ≤ (ip (rhoBall n) α f f).re
theorem norm_polyProj_le (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α (polyProj α f) (polyProj α f)).re ≤ (ip (rhoBall n) α f f).re
theorem norm_polyHarm_le (hα : 0 < α) (hf : IsPoly f) :
    (ip (rhoBall n) α (polyHarm α f) (polyHarm α f)).re ≤ (ip (rhoBall n) α f f).re
theorem lieDz_polyN (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyN α f) = polyN (α + 1) (lieDz j f)
theorem lieDz_polyK (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyK α f) = polyK (α + 1) (lieDz j f)
theorem lieDz_polyKstar (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyKstar α f) = polyKstar (α + 1) (lieDz j f)
theorem lieDz_polyHarm (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyHarm α f) = polyHarm (α + 1) (lieDz j f)
theorem lieDz_polyProj (hα : 0 < α) (hf : IsPoly f) (j : Fin n) :
    lieDz j (polyProj α f) = polyProj (α + 1) (lieDz j f)
theorem analyticAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun s ↦ A s i j) t) : AnalyticAt ℝ (fun s ↦ (A s).det) t
theorem analyticAt_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℂ}
    {t : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun s ↦ A s i j) t) (ht : (A t).det ≠ 0) (i j : ι) :
    AnalyticAt ℝ (fun s ↦ (A s)⁻¹ i j) t
def degPos (N : ℕ) : Submodule ℂ (PForm n) :=
  PForm.degLE N ⊓ LinearMap.ker (LinearMap.proj (R := ℂ)
    (φ := fun _ : Finset (Fin n) ↦ MvPolynomial (Fin n ⊕ Fin n) ℂ) ∅)
theorem mem_degPos {N : ℕ} {F : PForm n} : F ∈ degPos N ↔ F ∈ PForm.degLE N ∧ F ∅ = 0
instance (N : ℕ) : FiniteDimensional ℂ (degPos (n := n) N)
theorem boxP_apply_empty {F : PForm n} (hF : F ∅ = 0) : PForm.boxP α F ∅ = 0
def boxPos (α : ℝ) (N : ℕ) : degPos (n := n) N →ₗ[ℂ] degPos (n := n) N :=
  (PForm.boxP α).restrict fun _ h ↦
    ⟨PForm.boxP_mem_degLE α (mem_degPos.1 h).1, boxP_apply_empty (mem_degPos.1 h).2⟩
theorem boxPos_affine (α : ℝ) (N : ℕ) (F : degPos (n := n) N) : boxPos α N F =
    boxPos 0 N F + (α : ℂ) • (boxPos 1 N F - boxPos 0 N F)
theorem boxPos_injective (hα : 0 < α) (N : ℕ) :
    Function.Injective (boxPos (n := n) α N)
theorem polyN_toForm_boxPos (hα : 0 < α) (N : ℕ) (G : degPos (n := n) N) :
    polyN α (toForm (boxPos α N G).val) = toForm G.val
theorem analyticAt_dbarStarBall (f : Form n) (J : Finset (Fin n)) (z : Fin n → ℂ) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ dbarStarBall s f J z) t
theorem analyticOnNhd_polyK (hf : IsPoly f) (h0 : f ∅ = 0) (J : Finset (Fin n))
    (z : Fin n → ℂ) : AnalyticOnNhd ℝ (fun α : ℝ ↦ polyK α f J z) (Ioi 0)
end CH
```
