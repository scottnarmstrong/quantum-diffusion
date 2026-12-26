module

public import QD.Proofs.M6Rows.Gronwall
public import QD.Proofs.M6Rows.Subtract
public import QD.Proofs.M6Rows.Kernel
public import QD.Lib.ContMoment

/-!
# Lemma 10.11: the two steps for one orientation

For a path `P` (the rows of `X⁺`, or with `P = (X⁺)ᵗ` its columns) on `[s_a, s]` and its continuation
`P̄_u = (1 - (u - s_a) P_{s_a} S)⁻¹ P_{s_a}`:
* `step_one_cont`: Step 1, `‖P_s - P̄_s‖_{2→∞}` by Gronwall (proof of Lemma 10.11), with
  `∂_u P̄ = P̄ S P̄`
  (`QD.Lib.Moment.hasDerivAt_continuation_entry`);
* `step_two_bound`: Step 2, the row of `P̄_s - K_s` from (10.42).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Rows

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The continuation solves `P̄_u - P̄_{s_a} = ∫ P̄ S P̄`, and its entries are continuous. -/
lemma continuation_integral (S : Matrix Λ Λ ℝ) (X : Matrix Λ Λ ℂ) {sa s : ℝ}
    (hunit : ∀ u ∈ Icc sa s, IsUnit (1 - ((u - sa : ℝ) : ℂ) • (X * cplx S))) :
    (∀ p q, ContinuousOn (fun u => continuation S (u - sa) X p q) (Icc sa s)) ∧
      ∀ u ∈ Icc sa s, ∀ p q, (continuation S (u - sa) X - continuation S (sa - sa) X) p q =
        ∫ v in sa..u, (continuation S (v - sa) X * cplx S * continuation S (v - sa) X) p q := by
  have hd := fun u (hu : u ∈ Icc sa s) p q => QD.Lib.Moment.hasDerivAt_continuation_entry S sa X (hunit u hu) p q
  have hc : ∀ p q, ContinuousOn (fun u => continuation S (u - sa) X p q) (Icc sa s) :=
    fun p q u hu => (hd u hu p q).continuousAt.continuousWithinAt
  refine ⟨hc, fun u hu p q => ?_⟩
  have hsub : uIcc sa u ⊆ Icc sa s := by
    rw [uIcc_of_le hu.1]
    exact Icc_subset_Icc le_rfl hu.2
  have hm := continuousOn_mul_entries hc hc (cplx S) p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hd v (hsub hv) p q)
    ((hm.mono hsub).intervalIntegrable)]
  rfl

/-- **Step 1** for one orientation. -/
lemma step_one_cont [Nonempty Λ] {S : Matrix Λ Λ ℝ} {P : ℝ → Matrix Λ Λ ℂ} {f : ℝ → Λ → Λ → ℝ}
    {sa s ε₁ c₀ B₁ B₂ : ℝ} (hss : sa ≤ s) (hSrow : ∀ y, ∑ w, ‖cplx S y w‖ ≤ 1) (hSn : ‖cplx S‖ ≤ 1)
    (hP : ∀ p q, ContinuousOn (fun u => P u p q) (Icc sa s))
    (hunit : ∀ u ∈ Icc sa s, IsUnit (1 - ((u - sa : ℝ) : ℂ) • (P sa * cplx S)))
    (hforce : ∀ u ∈ Icc sa s, ∀ p q, ‖(P u - P sa) p q - ∫ v in sa..u, (P v * cplx S * P v) p q‖ ≤ ε₁ * f u p q)
    (herr : ∀ u ∈ Icc sa s, ∀ p, √(∑ w, (ε₁ * f u p w) ^ 2) ≤ c₀) (hB₁0 : 0 ≤ B₁) (hB₂0 : 0 ≤ B₂)
    (hB₁ : ∀ u ∈ Icc sa s, ∀ p, ∑ w, ‖P u p w‖ ≤ B₁)
    (hB₂ : ∀ u ∈ Icc sa s, ‖continuation S (u - sa) (P sa)‖ ≤ B₂) (x : Λ) :
    rowNorm (P s - continuation S (s - sa) (P sa)) x ≤ c₀ * Real.exp ((B₁ + B₂) * (s - sa)) := by
  obtain ⟨hQc, hQi⟩ := continuation_integral S (P sa) hunit
  have hQa : continuation S (sa - sa) (P sa) = P sa := by
    simp [continuation]
  exact step_one (Q := fun u => continuation S (u - sa) (P sa)) (e := fun u p q => ε₁ * f u p q) hss hP hQc hSrow
    hSn hB₁0 hB₂0 hB₁ hB₂ hforce hQi hQa herr x

/-- **Step 2** for one orientation: the row of `P̄_s - K_s` by (10.42). -/
lemma step_two_bound {S : Matrix Λ Λ ℝ} (hSsum : ∀ u, ∑ y, cplx S u y = 1) (hSn : ‖cplx S‖ ≤ 1)
    {X K K' : Matrix Λ Λ ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hX : IsUnit (1 - (δ : ℂ) • (X * cplx S)))
    (hK : K' = K + (δ : ℂ) • (K * cplx S * K')) (x : Λ) {b₁ b₂ D μ b₃ b₄ : ℝ}
    (h1 : rowNorm (X - K) x ≤ b₁) (h2 : rowNorm X x ≤ b₂) (h3 : ‖continuation S δ X - K'‖ ≤ D)
    (h4 : ‖∑ u, (X - K) x u‖ ≤ μ) (h5 : rowNorm K' x ≤ b₃)
    (h6 : ∑ y, ‖((X - K) * cplx S) x y‖ * √(∑ w, ‖K' y w - K' x w‖ ^ 2) ≤ b₄) :
    rowNorm (continuation S δ X - K') x ≤ b₁ + δ * (b₂ * D) + δ * (μ * b₃ + b₄) := by
  rw [subtract (continuation_eq_add S δ X hX) hK]
  have hδn : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ]
  have hb2 : 0 ≤ b₂ := (rowNorm_nonneg _ _).trans h2
  have t2 : rowNorm (X * cplx S * (continuation S δ X - K')) x ≤ b₂ * D := by
    refine (rowNorm_mul_le_op _ _ x).trans ?_
    have := rowNorm_mul_le_op X (cplx S) x
    have h7 : rowNorm (X * cplx S) x ≤ b₂ := this.trans (by nlinarith [rowNorm_nonneg X x, norm_nonneg (cplx S)])
    exact mul_le_mul h7 h3 (norm_nonneg _) hb2
  have t3 : rowNorm ((X - K) * cplx S * K') x ≤ μ * b₃ + b₄ := by
    refine (rowNorm_mul_centred_le _ _ x).trans (add_le_add ?_ h6)
    rw [sum_mul_eq _ _ hSsum x]
    exact mul_le_mul h4 h5 (rowNorm_nonneg _ _) ((norm_nonneg _).trans h4)
  refine (rowNorm_add_le _ _ x).trans (add_le_add ((rowNorm_add_le _ _ x).trans (add_le_add h1 ?_)) ?_)
  · rw [rowNorm_smul, hδn]
    exact mul_le_mul_of_nonneg_left t2 hδ
  · rw [rowNorm_smul, hδn]
    exact mul_le_mul_of_nonneg_left t3 hδ

end QD.M6Rows
