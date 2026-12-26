module

public import QD.Proofs.M2Agreement.Steps

/-!
# Lemma 6.17: the contraction (6.35) and the bounds for the rows and columns

proof of Lemma 6.17. Here `θ = J⁻¹⁸/2` and `ε` bounds the blocks of `Ĝ` at distances greater than `J³⁰/2`.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.Resolvent (blockSq blockSq_nonneg)

namespace QD.M2Agreement

variable {Λ₁ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The gain from the positive imaginary part. -/
lemma gain_le {J a : ℝ} (hJ : 1 ≤ J) (ha : a ≤ J ^ 8) : a ≤ (1 - (2 * J ^ 18)⁻¹) * ((J ^ 10)⁻¹ + a) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have h1 : (2 * J ^ 18)⁻¹ ≤ 2⁻¹ := by
    refine inv_anti₀ two_pos ?_
    have : (1 : ℝ) ≤ J ^ 18 := one_le_pow₀ hJ
    linarith
  have h2 : a * (2 * J ^ 18)⁻¹ ≤ (J ^ 10)⁻¹ * 2⁻¹ := by
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
    rw [show 2 * J ^ 18 = J ^ 8 * (J ^ 10 * 2) by ring, mul_inv, mul_inv,
      mul_inv_cancel_left₀ (pow_ne_zero _ hJ0.ne')]
  have h3 : (J ^ 10)⁻¹ * (2 * J ^ 18)⁻¹ ≤ (J ^ 10)⁻¹ * 2⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
  linear_combination h2 + h3

namespace Agree

variable {hsub : Λ₂ ⊆ Λ₁} {J : ℝ} {H₁ : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ}
  {H₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ} {S₁ : Matrix Λ₁ Λ₁ ℝ} {S₂ : Matrix Λ₂ Λ₂ ℝ} {s : ℝ} {z : ℂ}
  {g₁ : Λ₁ → ℂ} {g₂ : Λ₂ → ℂ} {𝒜 : Finset (Fin 3 → ℤ)}

/-- `|ψ_y| ≤ w_max √(a_y b_y)`. -/
lemma norm_psi_le_weight (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) (t : Λ₂) (ht : t.1 ∈ 𝒜) {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ u : Λ₂, S₂ t u ≠ 0 → ‖g₁ (incl hsub u) - g₂ u‖ ≤ W * (√(g₁ (incl hsub u)).im * √(g₂ u).im)) :
    ‖psi S₁ S₂ s z g₁ g₂ (incl hsub t)‖ ≤ W * (√((J ^ 2)⁻¹ * (S₁ *ᵥ fun y => (g₁ y).im) (incl hsub t)) *
      √((J ^ 2)⁻¹ * (S₂ *ᵥ fun y => (g₂ y).im) t)) := by
  have hJ0 := A.Jpos
  have h1 : ∀ u, 0 ≤ (g₁ (incl hsub u)).im := fun u =>
    le_trans (by positivity) (A.F₁.imLower _)
  have h2 : ∀ u, 0 ≤ (g₂ u).im := fun u => le_trans (by positivity) (A.F₂.imLower _)
  have h3 : (S₁ *ᵥ fun y => (g₁ y).im) (incl hsub t) = ∑ u, S₂ t u * (g₁ (incl hsub u)).im :=
    A.sum_walk t ht (RingHom.id ℝ) fun y => (g₁ y).im
  have h4 : (S₂ *ᵥ fun y => (g₂ y).im) t = ∑ u, S₂ t u * (g₂ u).im := rfl
  have h5 : ∑ u, S₂ t u * ‖g₁ (incl hsub u) - g₂ u‖ ≤
      W * (√(∑ u, S₂ t u * (g₁ (incl hsub u)).im) * √(∑ u, S₂ t u * (g₂ u).im)) := by
    have h6 : ∀ u ∈ Finset.univ, S₂ t u * ‖g₁ (incl hsub u) - g₂ u‖ ≤
        W * (√(S₂ t u * (g₁ (incl hsub u)).im) * √(S₂ t u * (g₂ u).im)) := by
      intro u _
      rcases eq_or_ne (S₂ t u) 0 with h0 | h0
      · simp [h0]
      refine (mul_le_mul_of_nonneg_left (h u h0) (A.nonneg₂ t u)).trans_eq ?_
      rw [Real.sqrt_mul (A.nonneg₂ t u), Real.sqrt_mul (A.nonneg₂ t u)]
      linear_combination -(W * √(g₁ (incl hsub u)).im * √(g₂ u).im) * Real.mul_self_sqrt (A.nonneg₂ t u)
    refine (Finset.sum_le_sum h6).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun u => mul_nonneg (A.nonneg₂ t u) (h1 u)) (fun u => mul_nonneg (A.nonneg₂ t u) (h2 u))) hW
  have hτ : (0 : ℝ) ≤ (J ^ 2)⁻¹ := by positivity
  refine (A.norm_psi_le t ht).trans ((mul_le_mul_of_nonneg_left h5 hτ).trans_eq ?_)
  rw [h3, h4, Real.sqrt_mul hτ, Real.sqrt_mul hτ]
  linear_combination -(W * √(∑ u, S₂ t u * (g₁ (incl hsub u)).im) * √(∑ u, S₂ t u * (g₂ u).im)) *
    Real.mul_self_sqrt hτ

/-- (6.35), with the exponential error. -/
lemma contraction (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) {ε : ℝ} (hε : 0 ≤ ε)
    (hfar : ∀ x y : Λ₁, J ^ 30 / 2 < supDist x.1 y.1 → ‖block (hatG H₁ H₂ S₂ s z g₂) x y‖ ≤ ε) (x : Λ₂)
    (hx : ∀ y ∈ Λ₁, y ∉ 𝒜 → J ^ 30 < supDist x.1 y) (W : ℝ)
    (hW : ∀ t : Λ₂, (supDist x.1 t.1 : ℝ) ≤ J ^ 30 → agreementWeight (g₁ (incl hsub t)) (g₂ t) ≤ W) :
    agreementWeight (g₁ (incl hsub x)) (g₂ x) ≤
      (1 - (2 * J ^ 18)⁻¹) * W + (Λ₁.card : ℝ) * ε * (36 * J ^ 8 * J ^ 10) * (25 * J ^ 26) := by
  have hJ0 := A.Jpos
  have hJ1 := A.J1
  have him₁ : ∀ y, (25 * J ^ 26)⁻¹ ≤ (g₁ y).im := A.F₁.imLower
  have him₂ : ∀ y, (25 * J ^ 26)⁻¹ ≤ (g₂ y).im := A.F₂.imLower
  have hp₁ : ∀ y, 0 < (g₁ y).im := fun y => lt_of_lt_of_le (by positivity) (him₁ y)
  have hp₂ : ∀ y, 0 < (g₂ y).im := fun y => lt_of_lt_of_le (by positivity) (him₂ y)
  have h30 : (2 : ℝ) ≤ J ^ 30 := A.hJ.trans (le_self_pow₀ hJ1 (by norm_num))
  have hR : ∀ t : Λ₂, 0 < √((g₁ (incl hsub t)).im * (g₂ t).im) := fun t =>
    Real.sqrt_pos.2 (mul_pos (hp₁ _) (hp₂ _))
  have hW0 : 0 ≤ W := by
    refine le_trans ?_ (hW x ?_)
    · exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    · rw [QD.Lib.Walk.supDist_self, Nat.cast_zero]
      positivity
  have hdiff : ∀ t : Λ₂, (supDist x.1 t.1 : ℝ) ≤ J ^ 30 →
      ‖g₁ (incl hsub t) - g₂ t‖ ≤ W * (√(g₁ (incl hsub t)).im * √(g₂ t).im) := by
    intro t ht
    have h := hW t ht
    unfold agreementWeight at h
    rw [div_le_iff₀ (hR t), Real.sqrt_mul (hp₁ _).le] at h
    rwa [norm_sub_rev]
  obtain ⟨hn𝒜, hnfar⟩ := A.near_spec x fun y hy h =>
    lt_of_le_of_lt (by linarith) (hx y hy h)
  set N := (nearSet J x).map ⟨incl hsub, incl_injective hsub⟩ with hN
  set θ : ℝ := (2 * J ^ 18)⁻¹ with hθ
  have hθ1 : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have : (1 : ℝ) ≤ J ^ 18 := one_le_pow₀ hJ1
      linarith
    linarith
  have hsplit := trace_split (hatG H₁ H₂ S₂ s z g₂)
    (glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁)))
    (shiftedResolvent H₁ S₁ s z g₁) (incl hsub x) N (psi S₁ S₂ s z g₁ g₂)
    (fun p q hp => by
      obtain ⟨t, ht, e⟩ := Finset.mem_map.1 hp
      refine A.diff_row p q ?_
      rw [← e]
      exact hn𝒜 t ht)
    hε (fun y hy => hfar _ _ (hnfar y hy))
  rw [hN, Finset.sum_map] at hsplit
  have hnear : ‖∑ t ∈ nearSet J x, psi S₁ S₂ s z g₁ g₂ (incl hsub t) *
      twoRes (hatG H₁ H₂ S₂ s z g₂) (shiftedResolvent H₁ S₁ s z g₁) (incl hsub x) (incl hsub t)‖ ≤
      W * (√((1 - θ) * (g₂ x).im) * √((1 - θ) * (g₁ (incl hsub x)).im)) := by
    refine norm_sum_le_of_weights (nearSet J x) _ _
      (fun t => (J ^ 2)⁻¹ * (S₁ *ᵥ fun y => (g₁ y).im) (incl hsub t))
      (fun t => (J ^ 2)⁻¹ * (S₂ *ᵥ fun y => (g₂ y).im) t)
      (fun t => blockSq (shiftedResolvent H₂ S₂ s z g₂) x t)
      (fun t => blockSq (shiftedResolvent H₁ S₁ s z g₁) (incl hsub t) (incl hsub x)) hW0
      (fun t => A.F₁.dNonneg _) (fun t => A.F₂.dNonneg _) (fun t => blockSq_nonneg _ _ _)
      (fun t => blockSq_nonneg _ _ _) (fun t ht => ?_) (fun t _ => ?_) ?_ ?_
    · refine A.norm_psi_le_weight t (hn𝒜 t ht) hW0 fun u hu => hdiff u ?_
      have h1 := QD.Lib.Walk.supDist_triangle x.1 t.1 u.1
      have h2 := A.near₂ t u hu
      have h3 : (supDist x.1 u.1 : ℝ) ≤ supDist x.1 t.1 + 1 := by
        exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
      have h4 := mem_nearSet.1 ht
      linarith
    · refine (QD.Lib.Resolvent.norm_twoRes_le _ _ _ _).trans_eq ?_
      rw [A.blockSq_hatG]
    · have h1 : ∀ t ∈ nearSet J x, (J ^ 2)⁻¹ * (S₂ *ᵥ fun y => (g₂ y).im) t *
          blockSq (shiftedResolvent H₂ S₂ s z g₂) x t ≤
          (1 - θ) * (blockSq (shiftedResolvent H₂ S₂ s z g₂) x t *
            ((J ^ 10)⁻¹ + (J ^ 2)⁻¹ * (S₂ *ᵥ fun y => (g₂ y).im) t)) := by
        intro t _
        refine (mul_le_mul_of_nonneg_right (gain_le hJ1 (A.F₂.dLe t)) (blockSq_nonneg _ _ _)).trans_eq ?_
        rw [hθ]
        ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, ← A.F₂.ward₁ x]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun t _ _ => mul_nonneg (blockSq_nonneg _ _ _) ?_) hθ1
      exact add_nonneg (by positivity) (A.F₂.dNonneg t)
    · have h1 : ∀ t ∈ nearSet J x, (J ^ 2)⁻¹ * (S₁ *ᵥ fun y => (g₁ y).im) (incl hsub t) *
          blockSq (shiftedResolvent H₁ S₁ s z g₁) (incl hsub t) (incl hsub x) ≤
          (1 - θ) * (blockSq (shiftedResolvent H₁ S₁ s z g₁) (incl hsub t) (incl hsub x) *
            ((J ^ 10)⁻¹ + (J ^ 2)⁻¹ * (S₁ *ᵥ fun y => (g₁ y).im) (incl hsub t))) := by
        intro t _
        refine (mul_le_mul_of_nonneg_right (gain_le hJ1 (A.F₁.dLe _)) (blockSq_nonneg _ _ _)).trans_eq ?_
        rw [hθ]
        ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum, ← A.F₁.ward₂ (incl hsub x)]
      refine mul_le_mul_of_nonneg_left ?_ hθ1
      refine (Finset.sum_map (nearSet J x) ⟨incl hsub, incl_injective hsub⟩ fun y =>
        blockSq (shiftedResolvent H₁ S₁ s z g₁) y (incl hsub x) *
          ((J ^ 10)⁻¹ + (J ^ 2)⁻¹ * (S₁ *ᵥ fun y' => (g₁ y').im) y)).symm.le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
        mul_nonneg (blockSq_nonneg _ _ _) (add_nonneg (by positivity) (A.F₁.dNonneg y))
  have hsq : √((1 - θ) * (g₂ x).im) * √((1 - θ) * (g₁ (incl hsub x)).im) =
      (1 - θ) * √((g₁ (incl hsub x)).im * (g₂ x).im) := by
    rw [Real.sqrt_mul hθ1, Real.sqrt_mul hθ1, Real.sqrt_mul (hp₁ _).le]
    linear_combination (√(g₁ (incl hsub x)).im * √(g₂ x).im) * Real.mul_self_sqrt hθ1
  rw [hsq] at hnear
  set far : ℝ := (Λ₁.card : ℝ) * ε * (36 * J ^ 8 * J ^ 10) with hfardef
  have hfar0 : 0 ≤ far := by positivity
  have htot : ‖g₂ x - g₁ (incl hsub x)‖ ≤
      W * ((1 - θ) * √((g₁ (incl hsub x)).im * (g₂ x).im)) + far := by
    rw [A.trace_diff x]
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hnear (hsplit.trans ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_mul A.norm_diff A.F₁.normG (norm_nonneg _) (by positivity))
      (by positivity)
  have hRlow : (25 * J ^ 26)⁻¹ ≤ √((g₁ (incl hsub x)).im * (g₂ x).im) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (him₁ _) (him₂ _) (by positivity) (hp₁ _).le
  have hfarR : far ≤ far * (25 * J ^ 26) * √((g₁ (incl hsub x)).im * (g₂ x).im) := by
    have h := mul_le_mul_of_nonneg_left hRlow (show 0 ≤ far * (25 * J ^ 26) by positivity)
    rwa [mul_inv_cancel_right₀ (by positivity : (25 * J ^ 26 : ℝ) ≠ 0)] at h
  unfold agreementWeight
  rw [div_le_iff₀ (hR x)]
  refine htot.trans ?_
  linear_combination hfarR

/-- The row and the column of `G_{Λ₁} - Ĝ_{Λ₂}` at a site far from the complement of `𝒜`. -/
lemma rows_cols (A : Agree hsub J H₁ H₂ S₁ S₂ s z g₁ g₂ 𝒜) {ε β : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hfar : ∀ x y : Λ₁, J ^ 30 / 2 < supDist x.1 y.1 → ‖block (hatG H₁ H₂ S₂ s z g₂) x y‖ ≤ ε) (x : Λ₂)
    (hx : ∀ y ∈ Λ₁, y ∉ 𝒜 → J ^ 30 / 2 < supDist x.1 y)
    (hψ : ∀ t ∈ nearSet J x, ‖psi S₁ S₂ s z g₁ g₂ (incl hsub t)‖ ≤ β) :
    matOpNorm (siteProj M (incl hsub x) *
        (shiftedResolvent H₁ S₁ s z g₁ - extendByZero (shiftedResolvent H₂ S₂ s z g₂))) ≤
      (J ^ 10 * β + (Λ₁.card : ℝ) * ε * (36 * J ^ 8)) * J ^ 10 ∧
    matOpNorm ((shiftedResolvent H₁ S₁ s z g₁ - extendByZero (shiftedResolvent H₂ S₂ s z g₂)) *
        siteProj M (incl hsub x)) ≤ (J ^ 10 * β + (Λ₁.card : ℝ) * ε * (36 * J ^ 8)) * J ^ 10 := by
  have hJ0 := A.Jpos
  obtain ⟨hn𝒜, hnfar⟩ := A.near_spec x hx
  set N := (nearSet J x).map ⟨incl hsub, incl_injective hsub⟩ with hN
  set G := shiftedResolvent H₁ S₁ s z g₁ with hG
  set E : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ := extendByZero (shiftedResolvent H₂ S₂ s z g₂) with hE
  set F := hatG H₁ H₂ S₂ s z g₂ with hF
  set Ψ := glue H₁ H₂ z (shiftD S₂ s z g₂) - (H₁ - orbDiag (shiftD S₁ s z g₁)) with hΨ
  set P : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ := siteProj M (incl hsub x) with hP
  have hNmem : ∀ y ∈ N, y.1 ∈ 𝒜 ∧ ‖psi S₁ S₂ s z g₁ g₂ y‖ ≤ β := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨hn𝒜 t ht, hψ t ht⟩
  have hFn : ‖F‖ ≤ J ^ 10 := A.glue_unit.2
  have hΨn : ‖Ψ‖ ≤ 36 * J ^ 8 := A.norm_diff
  have hGn : ‖G‖ ≤ J ^ 10 := A.F₁.normG
  have hfin : ∀ R Q : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ,
      ‖R‖ ≤ ‖F‖ * β + (Λ₁.card : ℝ) * ε * ‖Ψ‖ → ‖Q‖ ≤ J ^ 10 →
      ‖R * Q‖ ≤ (J ^ 10 * β + (Λ₁.card : ℝ) * ε * (36 * J ^ 8)) * J ^ 10 := by
    intro R Q hR hQ
    refine (norm_mul_le _ _).trans (mul_le_mul (hR.trans (add_le_add (mul_le_mul_of_nonneg_right hFn hβ)
      (mul_le_mul_of_nonneg_left hΨn (by positivity)))) hQ (norm_nonneg _) (by positivity))
  have hrow : P * (G - E) = P * (G - F) := by
    ext p q
    rw [hP, siteProj, Matrix.diagonal_mul, Matrix.diagonal_mul]
    split_ifs with h
    · rw [Matrix.sub_apply, Matrix.sub_apply, hF, hE, A.hatG_row p q (by rw [h]; exact x.2)]
    · rw [zero_mul, zero_mul]
  have hcol : (G - E) * P = (G - F) * P := by
    ext p q
    rw [hP, siteProj, Matrix.mul_diagonal, Matrix.mul_diagonal]
    split_ifs with h
    · rw [Matrix.sub_apply, Matrix.sub_apply, hF, hE, A.hatG_col p q (by rw [h]; exact x.2)]
    · rw [mul_zero, mul_zero]
  have hPH : Pᴴ = P := by
    rw [hP, siteProj, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    rw [Pi.star_apply]
    split_ifs <;> simp
  constructor
  · change ‖P * (G - E)‖ ≤ _
    rw [hrow, A.resolvent_diff.1, ← hF, ← hG, ← hΨ, ← Matrix.mul_assoc P (F * Ψ) G]
    refine hfin _ _ ?_ hGn
    exact norm_row_le F Ψ (incl hsub x) N (psi S₁ S₂ s z g₁ g₂) (fun p q hp => A.diff_row p q (hNmem _ hp).1)
      hβ hε (fun y hy => (hNmem y hy).2) (fun y hy => hfar _ _ (hnfar y hy))
  · change ‖(G - E) * P‖ ≤ _
    rw [hcol, A.resolvent_diff.2, ← hF, ← hG, ← hΨ, ← Matrix.l2_opNorm_conjTranspose]
    have h : (G * Ψ * F * P)ᴴ = P * (Fᴴ * Ψᴴ) * Gᴴ := by
      simp only [Matrix.conjTranspose_mul, hPH, Matrix.mul_assoc]
    rw [h]
    refine hfin _ _ ?_ ((Matrix.l2_opNorm_conjTranspose G).le.trans hGn)
    rw [← Matrix.l2_opNorm_conjTranspose F, ← Matrix.l2_opNorm_conjTranspose Ψ]
    refine norm_row_le Fᴴ Ψᴴ (incl hsub x) N (fun y => star (psi S₁ S₂ s z g₁ g₂ y)) (fun p q hp => ?_)
      hβ hε (fun y hy => (norm_star _).le.trans (hNmem y hy).2) (fun y hy => ?_)
    · rw [Matrix.conjTranspose_apply, hΨ, A.diff_col q p (hNmem _ hp).1]
      rcases eq_or_ne p q with rfl | h
      · simp
      · simp [h, h.symm]
    · have h1 : block Fᴴ (incl hsub x) y = (block F y (incl hsub x))ᴴ := rfl
      rw [h1, Matrix.l2_opNorm_conjTranspose]
      refine hfar _ _ ?_
      rw [QD.Lib.SupDist.supDist_comm]
      exact hnfar y hy

end Agree

end QD.M2Agreement
