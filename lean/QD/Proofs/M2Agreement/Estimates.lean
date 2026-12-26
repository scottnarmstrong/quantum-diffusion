module

public import QD.Proofs.M2Agreement.Cube

/-!
# Lemma 6.17, Steps 2 and 3: the Cauchy–Schwarz bound for the trace and the bound for the rows

proof of Lemma 6.17.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.Resolvent (blockSq)

namespace QD.M2Agreement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Cauchy–Schwarz step in the sites. -/
lemma norm_sum_le_of_weights {ν : Type*} (N : Finset ν) (ψ X : ν → ℂ) (a b P Q : ν → ℝ) {W A B : ℝ} (hW : 0 ≤ W)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (hψ : ∀ y ∈ N, ‖ψ y‖ ≤ W * (√(a y) * √(b y))) (hX : ∀ y ∈ N, ‖X y‖ ≤ √(P y) * √(Q y))
    (hbP : ∑ y ∈ N, b y * P y ≤ B) (haQ : ∑ y ∈ N, a y * Q y ≤ A) :
    ‖∑ y ∈ N, ψ y * X y‖ ≤ W * (√B * √A) := by
  have h1 : ∀ y ∈ N, ‖ψ y * X y‖ ≤ W * (√(b y * P y) * √(a y * Q y)) := by
    intro y hy
    rw [norm_mul]
    refine (mul_le_mul (hψ y hy) (hX y hy) (norm_nonneg _)
      (mul_nonneg hW (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).trans_eq ?_
    rw [Real.sqrt_mul (hb y), Real.sqrt_mul (ha y)]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hW
  refine (Real.sum_sqrt_mul_sqrt_le N (fun y => mul_nonneg (hb y) (hP y))
    (fun y => mul_nonneg (ha y) (hQ y))).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt hbP) (Real.sqrt_le_sqrt haQ) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- One row of `F` against one column of `H`, over the sites where the blocks of `F` are small. -/
lemma norm_far_sum_le (F H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (a : Fin M) (N : Finset Λ) {ε : ℝ}
    (hε : 0 ≤ ε) (hF : ∀ y ∈ N, ‖block F x y‖ ≤ ε) :
    ‖∑ y ∈ N, ∑ b : Fin M, F (x, a) (y, b) * H (y, b) (x, a)‖ ≤ (Λ.card : ℝ) * ε * ‖H‖ := by
  have h1 : ‖∑ y ∈ N, ∑ b : Fin M, F (x, a) (y, b) * H (y, b) (x, a)‖ ≤
      √(∑ q ∈ N ×ˢ Finset.univ, ‖F (x, a) q‖ ^ 2) * √(∑ q ∈ N ×ˢ Finset.univ, ‖H q (x, a)‖ ^ 2) := by
    rw [← Finset.sum_product' N Finset.univ fun y b => F (x, a) (y, b) * H (y, b) (x, a)]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h2 : ∑ q ∈ N ×ˢ Finset.univ, ‖F (x, a) q‖ ^ 2 ≤ ((Λ.card : ℝ) * ε) ^ 2 := by
    rw [Finset.sum_product]
    have h3 : ∀ y ∈ N, ∑ b : Fin M, ‖F (x, a) (y, b)‖ ^ 2 ≤ ε ^ 2 := fun y hy =>
      (QD.Lib.Approx.sum_norm_sq_row_le (block F x y) a).trans (pow_le_pow_left₀ (norm_nonneg _) (hF y hy) 2)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 : N.card ≤ Λ.card := by
      simpa using Finset.card_le_univ N
    have h5 : Λ.card ≤ Λ.card ^ 2 := Nat.le_self_pow two_ne_zero _
    exact_mod_cast h4.trans h5
  have h6 : ∑ q ∈ N ×ˢ Finset.univ, ‖H q (x, a)‖ ^ 2 ≤ ‖H‖ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans
      (QD.Lib.NormSq.sum_norm_sq_col_le H (x, a))
  refine h1.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
  · exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
  · exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The normalized trace of `F Ψ G` at `x`: the rows of `Ψ` in `N` are diagonal, the rows of `F` outside are small. -/
lemma trace_split (F Ψ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (N : Finset Λ) (ψ : Λ → ℂ)
    (hΨ : ∀ p q : Λ × Fin M, p.1 ∈ N → Ψ p q = if p = q then ψ p.1 else 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ y ∉ N, ‖block F x y‖ ≤ ε) :
    ‖siteTrace (F * Ψ * G) x - ∑ y ∈ N, ψ y * twoRes F G x y‖ ≤ (Λ.card : ℝ) * ε * (‖Ψ‖ * ‖G‖) := by
  have hrow : ∀ (a : Fin M), ∀ y ∈ N, ∀ b : Fin M, (Ψ * G) (y, b) (x, a) = ψ y * G (y, b) (x, a) := by
    intro a y hy b
    rw [Matrix.mul_apply]
    simp only [hΨ (y, b) _ hy, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsplit : siteTrace (F * Ψ * G) x - ∑ y ∈ N, ψ y * twoRes F G x y =
      (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ y ∈ Nᶜ, ∑ b : Fin M, F (x, a) (y, b) * (Ψ * G) (y, b) (x, a) := by
    have h1 : siteTrace (F * Ψ * G) x =
        (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ y : Λ, ∑ b : Fin M, F (x, a) (y, b) * (Ψ * G) (y, b) (x, a) := by
      unfold siteTrace
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    have h2 : ∑ y ∈ N, ψ y * twoRes F G x y =
        (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ y ∈ N, ∑ b : Fin M, F (x, a) (y, b) * (Ψ * G) (y, b) (x, a) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold twoRes
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hrow a y hy b]
      ring
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_sum_compl N, add_sub_cancel_left]
  have hfar : ∀ a : Fin M, ‖∑ y ∈ Nᶜ, ∑ b : Fin M, F (x, a) (y, b) * (Ψ * G) (y, b) (x, a)‖ ≤
      (Λ.card : ℝ) * ε * (‖Ψ‖ * ‖G‖) := fun a =>
    (norm_far_sum_le F (Ψ * G) x a Nᶜ hε fun y hy => hF y (Finset.mem_compl.1 hy)).trans
      (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity))
  rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast]
  have hK : 0 ≤ (Λ.card : ℝ) * ε * (‖Ψ‖ * ‖G‖) := by positivity
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simpa using hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hfar a))
    (inv_nonneg.2 hM'.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM'.ne']

/-- A row of `F` cut to columns where its blocks are small is small in operator norm. -/
lemma norm_far_row_le (F : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (N : Finset Λ) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ y ∉ N, ‖block F x y‖ ≤ ε) :
    ‖siteProj M x * F * orbDiag (fun y => if y ∈ N then 0 else 1)‖ ≤ (Λ.card : ℝ) * ε := by
  set Y := siteProj M x * F * orbDiag (fun y => if y ∈ N then 0 else 1) with hY
  have hent : ∀ u v : Λ, block Y u v = if u = x ∧ v ∉ N then block F x v else 0 := by
    intro u v
    ext a b
    simp only [hY, block, siteProj, orbDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hu : u = x <;> by_cases hv : v ∈ N <;> simp [hu, hv, block]
  refine QD.Lib.BlockSchur.norm_le_of_block_le _
    (fun u v => if (u = x ∧ v ∉ N) ∨ (v = x ∧ u ∉ N) then ε else 0) _ (by positivity) (fun u v => ?_)
    (fun u v => ?_) (fun u => ?_) fun u v => ?_
  · split_ifs
    exacts [hε, le_rfl]
  · simp only [or_comm]
  · have h1 : ∀ v ∈ Finset.univ, (if (u = x ∧ v ∉ N) ∨ (v = x ∧ u ∉ N) then ε else 0) ≤ ε := by
      intro v _
      split_ifs
      exacts [le_rfl, hε]
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  · rw [hent]
    by_cases h : u = x ∧ v ∉ N
    · rw [ite_eq_left h, ite_eq_left (Or.inl h)]
      exact hF v h.2
    · rw [ite_eq_right h, norm_zero]
      split_ifs
      exacts [hε, le_rfl]

/-- The row at `x` of `F Ψ`: the rows of `Ψ` in `N` are diagonal and small, the rows of `F` outside are small. -/
lemma norm_row_le (F Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (N : Finset Λ) (ψ : Λ → ℂ)
    (hΨ : ∀ p q : Λ × Fin M, p.1 ∈ N → Ψ p q = if p = q then ψ p.1 else 0) {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hψ : ∀ y ∈ N, ‖ψ y‖ ≤ β) (hF : ∀ y ∉ N, ‖block F x y‖ ≤ ε) :
    ‖siteProj M x * (F * Ψ)‖ ≤ ‖F‖ * β + (Λ.card : ℝ) * ε * ‖Ψ‖ := by
  set Pn : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (fun y => if y ∈ N then 1 else 0) with hPn
  set Pf : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (fun y => if y ∈ N then 0 else 1) with hPf
  have h1 : Pn + Pf = 1 := by
    rw [hPn, hPf, orbDiag, orbDiag, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext p
    split_ifs <;> simp
  have h2 : Pn * Ψ = orbDiag (fun y => if y ∈ N then ψ y else 0) := by
    ext p q
    rw [hPn, orbDiag, Matrix.diagonal_mul]
    by_cases hp : p.1 ∈ N
    · rw [ite_eq_left hp, one_mul, hΨ p q hp]
      by_cases h : p = q
      · subst h
        simp [orbDiag, hp]
      · simp [orbDiag, h]
    · rw [ite_eq_right hp, zero_mul]
      by_cases h : p = q
      · subst h
        simp [orbDiag, hp]
      · simp [orbDiag, h]
  have h3 : siteProj M x * (F * Ψ) = siteProj M x * F * (Pn * Ψ) + siteProj M x * F * Pf * Ψ := by
    rw [Matrix.mul_assoc (siteProj M x * F) Pf, ← Matrix.mul_add, ← Matrix.add_mul, h1, Matrix.one_mul,
      Matrix.mul_assoc]
  have h4 : ‖(siteProj M x : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 := by
    refine QD.Lib.OrbSiteFacts.norm_orbDiag_le (d := fun y => if y = x then 1 else 0) zero_le_one fun y => ?_
    split_ifs <;> simp
  have h5 : ‖Pn * Ψ‖ ≤ β := by
    rw [h2]
    refine QD.Lib.OrbSiteFacts.norm_orbDiag_le hβ fun y => ?_
    split_ifs with hy
    · exact hψ y hy
    · rwa [norm_zero]
  have h6 : ‖siteProj M x * F‖ ≤ ‖F‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h4)
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul h6 h5 (norm_nonneg _) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_far_row_le F x N hε hF) (norm_nonneg _))

end QD.M2Agreement
