module

public import QD.Defs.M8.Count
public import QD.Proofs.M8Transport.Sing

/-!
# Lemma 13.13, step 1: the drop of the cell quantiles

(13.36) from a minor of `G`, the minor of `G'` of order `N - p`, and (13.34).
-/

public section

open scoped Matrix

namespace QD.M8Transport

/-! ### Norm bounds -/

/-- The resolvent of a Hermitian matrix has norm at most `1 / Im z`. -/
lemma norm_resolvent_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (hu : IsUnit (H - z • (1 : Matrix ι ι ℂ))) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin (matResolvent H z) v‖ ≤ z.im⁻¹ * ‖v‖ := by
  set w := Matrix.toEuclideanLin (matResolvent H z) v with hw
  have h1 : Matrix.toEuclideanLin H w - z • w = v := by
    have h2 : (H - z • (1 : Matrix ι ι ℂ)) * matResolvent H z = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
    have h3 : (H - z • (1 : Matrix ι ι ℂ)) *ᵥ (matResolvent H z *ᵥ v.ofLp) = v.ofLp := by
      rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
    apply WithLp.ofLp_injective
    simpa only [hw, Matrix.toLpLin_apply, WithLp.ofLp_sub, WithLp.ofLp_smul] using h3
  have h4 : (inner ℂ w v).im = -(z.im * ‖w‖ ^ 2) := by
    have h5 : (inner ℂ w (Matrix.toEuclideanLin H w)).im = 0 :=
      (Matrix.isSymmetric_toEuclideanLin_iff.2 hH).im_inner_self_apply w
    rw [← h1, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, h5, zero_sub]
    simp [sq, Complex.mul_im]
  have h6 : z.im * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
    have h7 := (Complex.abs_im_le_norm (inner ℂ w v)).trans (norm_inner_le_norm w v)
    rw [h4, abs_neg, abs_of_nonneg (mul_nonneg hz.le (sq_nonneg _))] at h7
    exact h7
  rw [inv_mul_eq_div, le_div_iff₀ hz]
  rcases (norm_nonneg w).lt_or_eq with h | h
  · refine le_of_mul_le_mul_left ?_ h
    calc ‖w‖ * (‖w‖ * z.im) = z.im * ‖w‖ ^ 2 := by ring
      _ ≤ ‖w‖ * ‖v‖ := h6
  · rw [← h, zero_mul]
    exact norm_nonneg v

/-- A bound of a matrix is a bound of its submatrices along injections. -/
lemma norm_submatrix_apply_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : Matrix ι ι ℂ)
    {e e' : κ → ι} (he : Function.Injective e) (he' : Function.Injective e') {B : ℝ}
    (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ B * ‖v‖) (v : EuclideanSpace ℂ κ) :
    ‖Matrix.toEuclideanLin (G.submatrix e e') v‖ ≤ B * ‖v‖ := by
  set u : EuclideanSpace ℂ ι := WithLp.toLp 2 (Function.extend e' v.ofLp 0) with hu
  have hsum : ∀ F : ι → ℂ → ℂ, (∀ i, F i 0 = 0) → ∑ i, F i (u.ofLp i) = ∑ a, F (e' a) (v.ofLp a) := by
    intro F hF
    refine (Finset.sum_of_injOn e' he'.injOn (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun i _ hi => ?_)
      fun a _ => ?_).symm
    · have : u.ofLp i = 0 := Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        hi ⟨a, Finset.mem_coe.2 (Finset.mem_univ a), ha⟩
      rw [this, hF]
    · exact congrArg (F (e' a)) (he'.extend_apply _ _ a).symm
  have h1 : ‖u‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have := hsum (fun _ x => ((‖x‖ ^ 2 : ℝ) : ℂ)) fun _ => by simp
    exact_mod_cast this
  have h2 : ∀ a, (Matrix.toEuclideanLin (G.submatrix e e') v).ofLp a = (Matrix.toEuclideanLin G u).ofLp (e a) := by
    intro a
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact (hsum (fun i x => G (e a) i * x) fun i => mul_zero _).symm
  have h3 : ‖Matrix.toEuclideanLin (G.submatrix e e') v‖ ≤ ‖Matrix.toEuclideanLin G u‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [h2]
    refine (Finset.sum_map Finset.univ ⟨e, he⟩ fun i => ‖(Matrix.toEuclideanLin G u).ofLp i‖ ^ 2).symm.le.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  exact h3.trans (h1 ▸ hG u)

/-! ### Sums over all but `p` indices -/

/-- The sum over an injective family of all but `p` indices differs from the full sum by at most `p B`. -/
lemma sum_emb_bounds {κ : Type*} [Fintype κ] {p : ℕ} (hp : p ≤ Fintype.card κ) (f : Fin (Fintype.card κ - p) ↪ κ)
    (U : κ → ℝ) {B : ℝ} (hU : ∀ a, |U a| ≤ B) :
    (∑ a, U a) - p * B ≤ ∑ i, U (f i) ∧ ∑ i, U (f i) ≤ (∑ a, U a) + p * B := by
  classical
  set T := Finset.univ.map f with hT
  have h1 : ∑ i, U (f i) = ∑ a ∈ T, U a := (Finset.sum_map _ _ _).symm
  have h2 := Finset.sum_compl_add_sum T U
  have h3 : (Tᶜ).card = p := by
    rw [Finset.card_compl, hT, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have h4 : |∑ a ∈ Tᶜ, U a| ≤ p * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun a _ => hU a).trans_eq ?_)
    rw [h3, nsmul_eq_mul]
  rw [abs_le] at h4
  rw [h1]
  exact ⟨by linarith, by linarith⟩

/-! ### The drop -/

/-- (13.36) in logarithmic form, from a minor of `G`, a perturbation `G'` of rank `p` and (13.34). -/
lemma drop_of_minor (hX : QD.ExteriorPowerFormula.Stmt) {ι : Type*} [Fintype ι] [DecidableEq ι] {m r p : ℕ}
    (G G' : Matrix ι ι ℂ) (V₁ : Matrix ι (Fin p) ℂ) (V₂ : Matrix (Fin p) ι ℂ) (hV : G - G' = V₁ * V₂)
    (e e' : Fin m × Fin r → ι) (he : Function.Injective e) (he' : Function.Injective e') (hp : p ≤ m * r)
    {lB X : ℝ} (hG : ∀ v, ‖Matrix.toEuclideanLin G v‖ ≤ Real.exp lB * ‖v‖)
    (hdet : Real.exp (-X) ≤ ‖(G.submatrix e e').det‖) {Θ Cj B0 : ℝ} (hΘ1 : 1 ≤ Θ) (w : ι → ℂ) (ccut : ℝ)
    (U U' : Fin m → ℝ) (hU : ∀ j, |U j| ≤ B0) (hU' : ∀ j, |U' j| ≤ B0)
    (hdep : ∀ a, Θ ^ (-20 : ℝ) * Real.exp (U a.1) ≤ ‖w (e a)‖)
    (harr : ∀ a, max ccut ‖w (e' a)‖ ≤ Real.exp (U' a.1)) (hccut : 0 ≤ ccut)
    (hJ : ∀ n (f g : Fin n → Fin m × Fin r), n + p = m * r → Function.Injective f → Function.Injective g →
      ‖(G'.submatrix (e ∘ f) (e' ∘ g)).det‖ * ∏ i, ‖w (e (f i))‖ ≤
        Real.exp (Cj * Θ) * ∏ i, max ccut ‖w (e' (g i))‖) :
    (r : ℝ) * ∑ j, (U j - U' j) ≤
      Cj * Θ + 2 * p * B0 + 20 * (m * r : ℕ) * Real.log Θ + X + p * lB + (m * r : ℕ) * Real.log 2 := by
  have hcard : Fintype.card (Fin m × Fin r) = m * r := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hp' : p ≤ Fintype.card (Fin m × Fin r) := hcard ▸ hp
  have hΘ : 0 < Θ := zero_lt_one.trans_le hΘ1
  obtain ⟨f, g, hfg⟩ := exists_minor_of_rank hX (G.submatrix e e') (G'.submatrix e e') (V₁.submatrix e id)
    (V₂.submatrix id e') (by
      ext a b
      exact congrFun (congrFun hV (e a)) (e' b)) hp' (Real.exp_pos lB).le
    (norm_submatrix_apply_le G he he' hG)
  have hnp : Fintype.card (Fin m × Fin r) - p + p = m * r := by omega
  set d := ‖(G'.submatrix (e ∘ f) (e' ∘ g)).det‖ with hd
  have h1 : Real.exp (-X) ≤ Real.exp (p * lB) * 2 ^ (m * r) * d := by
    rw [Real.exp_nat_mul, ← hcard]
    exact hdet.trans hfg
  have hd0 : 0 < d := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h, mul_zero] at h1
    exact absurd h1 (not_le.2 (Real.exp_pos _))
  have h2 : -X ≤ p * lB + (m * r : ℕ) * Real.log 2 + Real.log d := by
    have h := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp, Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ two_ne_zero)) hd0.ne',
      Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ two_ne_zero), Real.log_exp, Real.log_pow] at h
  have h3 : ∏ i, Real.exp (-20 * Real.log Θ + U (f i).1) ≤ ∏ i, ‖w (e (f i))‖ := by
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    refine le_trans (le_of_eq ?_) (hdep (f i))
    rw [Real.exp_add, Real.rpow_def_of_pos hΘ, mul_comm (-20 : ℝ)]
  have h4 : ∏ i, max ccut ‖w (e' (g i))‖ ≤ ∏ i, Real.exp (U' (g i).1) :=
    Finset.prod_le_prod₀ (fun i _ => le_trans hccut (le_max_left _ _)) fun i _ => harr (g i)
  have h5 : d * ∏ i, Real.exp (-20 * Real.log Θ + U (f i).1) ≤ Real.exp (Cj * Θ) * ∏ i, Real.exp (U' (g i).1) :=
    (mul_le_mul_of_nonneg_left h3 hd0.le).trans ((hJ _ f g hnp f.injective g.injective).trans
      (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le))
  have h6 : Real.log d + ∑ i, (-20 * Real.log Θ + U (f i).1) ≤ Cj * Θ + ∑ i, U' (g i).1 := by
    have h := Real.log_le_log (mul_pos hd0 (Finset.prod_pos fun i _ => Real.exp_pos _)) h5
    rwa [← Real.exp_sum, ← Real.exp_sum, Real.log_mul hd0.ne' (Real.exp_ne_zero _), Real.log_exp,
      ← Real.exp_add, Real.log_exp] at h
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  have h7 := (sum_emb_bounds hp' f (fun a => U a.1) (B := B0) fun a => hU a.1).1
  have h8 := (sum_emb_bounds hp' g (fun a => U' a.1) (B := B0) fun a => hU' a.1).2
  have h9 : ∀ V : Fin m → ℝ, ∑ a : Fin m × Fin r, V a.1 = r * ∑ j, V j := by
    intro V
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [h9] at h7 h8
  have h10 : ((Fintype.card (Fin m × Fin r) - p : ℕ) : ℝ) ≤ ((m * r : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card (Fin m × Fin r) - p ≤ m * r)
  have h13 := mul_le_mul_of_nonneg_right h10 (Real.log_nonneg hΘ1)
  rw [Finset.sum_sub_distrib, mul_sub]
  linarith

end QD.M8Transport
