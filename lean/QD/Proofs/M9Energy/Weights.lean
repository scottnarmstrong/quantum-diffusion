module

public import QD.Proofs.M9Energy.Conj
public import QD.Defs.M9.Replacement
public import QD.Lib.BlockNorm
public import QD.Lib.BlockSchur
public import QD.Lib.NormSq
public import QD.Lib.CellAverage
public import QD.Lib.SiteBounds
public import QD.Lib.SmoothForm

/-!
# Conjugation of the resolvent, the two-resolvent matrix and the factors

The band approximations used in the proof of Lemma 14.11 (from the proof of
Lemma 14.10 ), in the form of bounds for the conjugates by exponential weights of `G`, `X⁺`, the transfer matrix, the
transform and `Φ`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_one_le_one {n : Type*} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le

/-- Conjugation changes a range-one input little. -/
lemma norm_cj_input_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHr : IsRangeOne H) {J θ : ℝ} (hH : ‖H‖ ≤ J)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : Λ → ℝ) (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) :
    ‖cj (fun p : Λ × Fin M => d p.1) H - H‖ ≤ 54 * J * θ := by
  have hJ : 0 ≤ J := (norm_nonneg _).trans hH
  have hK : 0 ≤ 2 * J * θ := by positivity
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun x y => if supDist x.1 y.1 ≤ 1 then 2 * J * θ else 0) _
    (by positivity) (fun x y => ?_) (fun x y => ?_) (fun x => ?_) (fun x y => ?_)
  · split_ifs
    exacts [hK, le_rfl]
  · simp only [QD.Lib.SupDist.supDist_comm x.1]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h : ((Finset.univ.filter fun y : Λ => supDist x.1 y.1 ≤ 1).card : ℝ) ≤ 27 := by
      exact_mod_cast QD.Lib.SiteBounds.card_supDist_le_one x
    exact (mul_le_mul_of_nonneg_right h hK).trans_eq (by ring)
  have e : block (cj (fun p : Λ × Fin M => d p.1) H - H) x y = ((Real.exp (d x - d y) - 1 : ℝ) : ℂ) • block H x y := by
    ext a b
    simp only [block, Matrix.sub_apply, cj_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, Real.exp_zero, abs_zero, zero_mul]
    split_ifs
    exacts [hK, le_rfl]
  by_cases hnb : IsNNBond x.1 y.1
  swap
  · rw [hHr x y hxy hnb, norm_zero, mul_zero]
    split_ifs
    exacts [hK, le_rfl]
  have h1 : supDist x.1 y.1 ≤ 1 := by
    refine Finset.sup_le fun i hi => ?_
    exact (Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _) hi).trans_eq hnb
  rw [ite_eq_left h1]
  have h2 : |d x - d y| ≤ θ := by
    refine (hd x y).trans (mul_le_of_le_one_right hθ0 ?_)
    exact_mod_cast h1
  have h3 : |Real.exp (d x - d y) - 1| ≤ 2 * θ :=
    (Real.abs_exp_sub_one_le (h2.trans hθ1)).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  exact (mul_le_mul h3 ((QD.Lib.norm_block_le H x y).trans hH) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The conjugate of the shifted resolvent. -/
lemma norm_cj_resolvent_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHr : IsRangeOne H) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s z g)) {J b θ : ℝ} (hH : ‖H‖ ≤ J) (hb : 0 < b)
    (hG : ‖shiftedResolvent H S s z g‖ ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : 108 * J * θ * b ≤ 1) (d : Λ → ℝ)
    (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) :
    ‖cj (fun p : Λ × Fin M => d p.1) (shiftedResolvent H S s z g)‖ ≤ 2 * b := by
  refine norm_cj_le_of_mul_eq_one _ (A := shiftedArg H S s z g)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)) hb hG ?_
  have e : cj (fun p : Λ × Fin M => d p.1) (shiftedArg H S s z g) - shiftedArg H S s z g =
      cj (fun p : Λ × Fin M => d p.1) H - H := by
    have h1 : cj (fun p : Λ × Fin M => d p.1) (orbDiag (M := M) (cplx S *ᵥ g)) = orbDiag (cplx S *ᵥ g) := by
      rw [orbDiag, ← Matrix.mul_one (Matrix.diagonal _), cj_diagonal_mul, cj_one]
    rw [shiftedArg, cj_sub, cj_sub, cj_smul, cj_smul, cj_one, h1]
    abel
  rw [e]
  refine (norm_cj_input_le hHr hH hθ0 hθ1 d hd).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The exponential decay of the blocks of the shifted resolvent. -/
lemma block_resolvent_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHr : IsRangeOne H) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) (hu : IsUnit (shiftedArg H S s z g)) {J b θ : ℝ} (hH : ‖H‖ ≤ J) (hb : 0 < b)
    (hG : ‖shiftedResolvent H S s z g‖ ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ : 108 * J * θ * b ≤ 1) (x y : Λ) :
    ‖block (shiftedResolvent H S s z g) x y‖ ≤ 2 * b * Real.exp (-(θ * supDist x.1 y.1)) := by
  set d : Λ → ℝ := fun v => θ * supDist v.1 y.1 with hd
  have hlip : ∀ u v : Λ, |d u - d v| ≤ θ * supDist u.1 v.1 := by
    intro u v
    have h1 := QD.Lib.Walk.supDist_triangle u.1 v.1 y.1
    have h2 := QD.Lib.Walk.supDist_triangle v.1 u.1 y.1
    rw [QD.Lib.SupDist.supDist_comm v.1 u.1] at h2
    have h3 : |(supDist u.1 y.1 : ℝ) - supDist v.1 y.1| ≤ supDist u.1 v.1 := by
      rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    simp only [hd]
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ0]
    exact mul_le_mul_of_nonneg_left h3 hθ0
  have h := norm_cj_resolvent_le hHr S s z g hu hH hb hG hθ0 hθ1 hθ d hlip
  have e : block (cj (fun p : Λ × Fin M => d p.1) (shiftedResolvent H S s z g)) x y =
      ((Real.exp (θ * supDist x.1 y.1) : ℝ) : ℂ) • block (shiftedResolvent H S s z g) x y := by
    ext a b
    simp [block, cj_apply, hd, QD.Lib.Walk.supDist_self]
  have h2 := (QD.Lib.norm_block_le _ x y).trans h
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h2

lemma twoRes_conjTranspose_apply (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes G Gᴴ x y = (((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∀ z : ℂ, z * star z = (‖z‖ : ℂ) ^ 2 := fun z => Complex.mul_conj' z
  simp only [twoRes, Matrix.conjTranspose_apply, h]
  push_cast
  rfl

lemma norm_twoRes_apply (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes G Gᴴ x y‖ = (M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 := by
  rw [twoRes_conjTranspose_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma norm_twoRes_apply_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes G Gᴴ x y‖ ≤ ‖block G x y‖ ^ 2 := by
  rw [norm_twoRes_apply]
  refine (mul_le_mul_of_nonneg_left (QD.Lib.NormSq.sum_sum_norm_sq_le (block G x y)) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_mul_le_one (a := (M : ℝ)))

lemma inv_mul_sum_fin_le {f : Fin M → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, f a ≤ C) : (M : ℝ)⁻¹ * ∑ a, f a ≤ C := by
  have h1 : ∑ a, f a ≤ M * C := (Finset.sum_le_sum fun a _ => h a).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hC (inv_mul_le_one (a := (M : ℝ)))

lemma sum_row_twoRes_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : ∑ y, ‖twoRes G Gᴴ x y‖ ≤ ‖G‖ ^ 2 := by
  simp only [norm_twoRes_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine inv_mul_sum_fin_le (sq_nonneg _) fun a => ?_
  rw [← Fintype.sum_prod_type' fun y b => ‖G (x, a) (y, b)‖ ^ 2]
  have h := QD.Lib.NormSq.sum_norm_sq_col_le Gᴴ (x, a)
  simpa only [Matrix.conjTranspose_apply, norm_star, Matrix.l2_opNorm_conjTranspose, Prod.mk.eta] using h

lemma sum_col_twoRes_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) : ∑ x, ‖twoRes G Gᴴ x y‖ ≤ ‖G‖ ^ 2 := by
  simp only [norm_twoRes_apply, ← Finset.mul_sum]
  have e : ∑ x : Λ, ∑ a : Fin M, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 =
      ∑ b : Fin M, ∑ p : Λ × Fin M, ‖G p (y, b)‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset Λ))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e]
  exact inv_mul_sum_fin_le (sq_nonneg _) fun b => QD.Lib.NormSq.sum_norm_sq_col_le G (y, b)

/-- Conjugation changes `X⁺` little. -/
lemma norm_cj_twoRes_sub_le (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {b θ₁ θ₂ R : ℝ} (hG : ‖G‖ ≤ b)
    (hdec : ∀ x y, ‖block G x y‖ ≤ 2 * b * Real.exp (-(θ₁ * supDist x.1 y.1))) (hθ₂ : 0 ≤ θ₂) (hθ : θ₂ ≤ θ₁)
    (hR : θ₂ * R ≤ 1) (hR0 : 0 ≤ R) (d : Λ → ℝ) (hd : ∀ x y : Λ, |d x - d y| ≤ θ₂ * supDist x.1 y.1) :
    ‖cj d (twoRes G Gᴴ) - twoRes G Gᴴ‖ ≤
      2 * θ₂ * R * b ^ 2 + Fintype.card Λ * ((2 * b) ^ 2 * Real.exp (-(θ₁ * R))) := by
  refine norm_cj_sub_le_of_decay d _ (fun x y => (supDist x.1 y.1 : ℝ)) hθ₂ hθ hR hR0 (sq_nonneg _) (sq_nonneg _)
    (fun _ _ => Nat.cast_nonneg _) hd (fun x y => ?_) (fun x => ?_) (fun y => ?_)
  · refine (norm_twoRes_apply_le G x y).trans ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hdec x y) 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  · exact (sum_row_twoRes_le G x).trans (pow_le_pow_left₀ (norm_nonneg _) hG 2)
  · exact (sum_col_twoRes_le G y).trans (pow_le_pow_left₀ (norm_nonneg _) hG 2)

/-- Conjugation changes the walk matrix little, and the walk matrix has norm at most one. -/
lemma norm_walk_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) : ‖cplx S‖ ≤ 1 ∧
    ∀ (d : Λ → ℝ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) →
      ‖cj d (cplx S) - cplx S‖ ≤ 2 * θ := by
  have he : ∀ x y, ‖cplx S x y‖ = S x y := fun x y => by
    simp [cplx, abs_of_nonneg (hS.nonneg x y)]
  have hrow : ∀ x, ∑ y, ‖cplx S x y‖ ≤ 1 := fun x => by simp only [he, hS.row, le_rfl]
  have hcol : ∀ y, ∑ x, ‖cplx S x y‖ ≤ 1 := fun y => by
    simp only [he, fun x => hS.symm x y, hS.row, le_rfl]
  refine ⟨QD.Lib.Schur.norm_le_of_row_col_sum _ zero_le_one hrow hcol, fun d θ hθ hθ1 hd => ?_⟩
  refine (norm_cj_sub_le_of_range d _ (fun x y => (supDist x.1 y.1 : ℝ)) (D := 1) hθ zero_le_one (by rwa [mul_one])
    hd (fun x y h => ?_) hrow hcol).trans_eq (mul_one _)
  have h0 : S x y ≠ 0 := fun h0 => h (by simp [cplx, h0])
  exact_mod_cast hS.supDist_le x y h0

/-- Conjugation changes the grid average little. -/
lemma norm_cj_cellAverage_sub_le (𝒢 : Finpartition Λ) {D θ : ℝ}
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ D) (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hθD : θ * D ≤ 1)
    (d : Λ → ℝ) (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) :
    ‖cj d (cellAverage 𝒢) - cellAverage 𝒢‖ ≤ 2 * θ * D := by
  have he : ∀ x y, ‖cellAverage 𝒢 x y‖ = QD.Lib.realAverage 𝒢 x y := fun x y => by
    rw [QD.Lib.cellAverage_eq_cplx]
    simp [cplx, abs_of_nonneg (QD.Lib.realAverage_nonneg 𝒢 x y)]
  have hrow : ∀ x, ∑ y, ‖cellAverage 𝒢 x y‖ ≤ 1 := fun x => by
    simp only [he, QD.Lib.realAverage_row_sum, le_rfl]
  have hcol : ∀ y, ∑ x, ‖cellAverage 𝒢 x y‖ ≤ 1 := fun y => by
    have h : ∀ x, cellAverage 𝒢 x y = cellAverage 𝒢 y x := fun x =>
      congrFun (congrFun (QD.Lib.cellAverage_transpose 𝒢) y) x
    simp only [h]
    exact hrow y
  refine norm_cj_sub_le_of_range d _ (fun x y => (supDist x.1 y.1 : ℝ)) hθ hD hθD hd (fun x y h => ?_) hrow hcol
  have h1 : 𝒢.part x.1 = 𝒢.part y.1 := by
    by_contra h1
    exact h (by simp [cellAverage, h1])
  refine h𝒢 _ (𝒢.part_mem.2 x.2) _ (𝒢.mem_part x.2) _ ?_
  rw [h1]
  exact 𝒢.mem_part y.2

/-- The conjugate of the transfer matrix. -/
lemma norm_cj_transfer_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) {X : Matrix Λ Λ ℂ} {τ Cf θ η : ℝ} (hτ : 0 ≤ τ)
    (hCf : 1 ≤ Cf) (hu : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hinv : ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ Cf) (hτX : ‖(τ : ℂ) • X‖ ≤ Cf) (d : Λ → ℝ)
    (hθ : 0 ≤ θ) (hθ1 : 2 * θ ≤ 1) (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1)
    (hη : τ * ‖cj d X - X‖ ≤ η) (hη1 : η ≤ 1) (hsmall : 3 * η + Cf * (2 * θ) ≤ 1 / (2 * Cf)) :
    ‖cj d (transfer S τ X)‖ ≤ 1 + 2 * Cf * (Cf + 1) := by
  obtain ⟨hS1, hSd⟩ := norm_walk_le hS
  have hSd' := hSd d θ hθ (by linarith) hd
  set L : Matrix Λ Λ ℂ := 1 - cplx S with hL
  set A := 1 + (τ : ℂ) • (X * L) with hA
  have hLd : cj d L - L = -(cj d (cplx S) - cplx S) := by
    rw [hL, cj_sub, cj_one]
    abel
  have hLn : ‖cj d L - L‖ ≤ 2 * θ := by rwa [hLd, norm_neg]
  have hL2 : ‖L‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_one_le_one (n := Λ)]
  have hcjL : ‖cj d L‖ ≤ 3 := by
    have h := norm_le_norm_add_norm_sub' (cj d L) L
    linarith
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  have hτd : ‖(τ : ℂ) • (cj d X - X)‖ ≤ η := by rwa [norm_smul, hτn]
  have hE : ‖cj d A - A‖ ≤ 1 / (2 * Cf) := by
    have key : ∀ P Q R T : Matrix Λ Λ ℂ, (1 + (τ : ℂ) • (P * Q)) - (1 + (τ : ℂ) • (R * T)) =
        ((τ : ℂ) • (P - R)) * Q + ((τ : ℂ) • R) * (Q - T) := by
      intro P Q R T
      simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
      abel
    have e : cj d A - A = ((τ : ℂ) • (cj d X - X)) * cj d L + ((τ : ℂ) • X) * (cj d L - L) := by
      rw [hA, cj_add, cj_one, cj_smul, cj_mul]
      exact key _ _ _ _
    rw [e]
    refine le_trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hsmall
    · refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact (mul_le_mul hτd hcjL (norm_nonneg _) ((norm_nonneg _).trans hτd)).trans_eq (mul_comm _ _)
    · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hτX hLn (norm_nonneg _) (by linarith))
  have hW : ‖cj d A⁻¹‖ ≤ 2 * Cf :=
    norm_cj_le_of_mul_eq_one d (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu))
      (by linarith) hinv hE
  have hcjX : ‖cj d ((τ : ℂ) • X)‖ ≤ Cf + 1 := by
    have h := norm_le_norm_add_norm_sub' (cj d ((τ : ℂ) • X)) ((τ : ℂ) • X)
    rw [cj_smul, ← smul_sub] at h
    rw [cj_smul]
    linarith
  rw [transfer, ← hL, ← hA, cj_sub, cj_one, cj_mul]
  refine (norm_sub_le _ _).trans (add_le_add norm_one_le_one ?_)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hW hcjX (norm_nonneg _) (by linarith))

/-- The conjugate of `Φ`. -/
lemma norm_cj_phi_le {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (J : ℝ) (d : Λ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : J ^ 2 * (2 * θ) ≤ 1 / 2) (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) :
    ‖cj d (phi J S)‖ ≤ 3 := by
  have hR : ‖smo J S‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    exact norm_smo_le hS J
  have hSd := (norm_walk_le hS).2 d θ hθ hθ1 hd
  have h : ‖cj d (smo J S)‖ ≤ 2 * 1 := by
    refine norm_cj_le_of_mul_eq_one d (resolvent_mul_smo hS J) one_pos hR ?_
    have e : cj d (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) - (1 + ((J ^ 2 : ℝ) : ℂ) • (1 - cplx S)) =
        -(((J ^ 2 : ℝ) : ℂ) • (cj d (cplx S) - cplx S)) := by
      rw [cj_add, cj_one, cj_smul, cj_sub, cj_one]
      module
    rw [e, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg J), mul_one]
    exact (mul_le_mul_of_nonneg_left hSd (sq_nonneg J)).trans hsmall
  rw [phi, cj_sub, cj_one]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_one_le_one (n := Λ)]

end QD.M9Energy
