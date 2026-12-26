module

public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.M1.WalkColumnsClaim
public import QD.Lib.HeightLength
public import QD.Lib.MomentKernel
public import QD.Lib.RowCombination
public import QD.Lib.Semicircle
public import QD.Lib.SmoothBoxes
public import QD.Lib.TransposeBasics
public import QD.Lib.Walk

/-!
# Proof of `WalkColumnsClaim`: the column lower bound and (5.15)

§5.2. Since `S 𝟙 = 𝟙`, `K_s^+ 𝟙 = (λ - s)⁻¹ 𝟙`, and `K_s^+` is symmetric, so every column sum is
`(λ - s)⁻¹ ≥ c h²`; Cauchy–Schwarz over the `≤ n³` sites gives the column lower bound. The bilinear bound splits
`X = K_s + (X - K_s)`, uses (5.12) on the reference term and `‖S‖ ≤ 1`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.WalkColumnsClaim

/-- A box whose sides have at most `n` sites has at most `n³` sites. -/
lemma card_le_cube_of_sides {lo hi : Fin 3 → ℤ} {n : ℕ} (h : ∀ i, boxSide lo hi i ≤ n) :
    ((box lo hi).card : ℝ) ≤ (n : ℝ) ^ 3 := by
  rw [QD.Lib.Smooth.card_box_eq]
  refine (Finset.prod_le_prod₀ (g := fun _ : Fin 3 => (n : ℝ)) (fun i _ => Nat.cast_nonneg _) fun i _ => ?_).trans_eq
    (by simp)
  have hi' := h i
  unfold boxSide at hi'
  exact_mod_cast (show (hi i + 1 - lo i).toNat ≤ n by omega)

theorem proof : QD.M1Walk.Stmt → QD.WalkScalarClaim.Stmt → QD.WalkColumnsClaim.Stmt := by
  intro hW hS cstar hc0 hc1 a b ha hab hb A hA C₀ hC₀
  obtain ⟨c₁, C₁, hc₁, -, hone, htwo⟩ := hS a b ha hab hb
  obtain ⟨C, c, hC, -, _, hMW⟩ := hW cstar hc0 hc1 a b ha hab hb A hA C₀ hC₀
  refine ⟨(1 + c₁⁻¹)⁻¹, C, by positivity, hC, ?_⟩
  intro Λ lo hi n hlo hΛ hside hasp cf hcf hdeg S
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  have hSt : (cplx S)ᵀ = cplx S := by
    ext x y
    exact congrArg ((↑) : ℝ → ℂ) (QD.Lib.Walk.walkMatrix_symm y x)
  refine ⟨?_, ?_⟩
  · intro E η hE hη0 hη1 s hs0 hs1 hτ m₁ m₂ K h
    have hm2 : m₂ = conj m₁ := by
      by_cases hη : 0 < η
      · have e : (⟨E, -η⟩ : ℂ) = conj (⟨E, η⟩ : ℂ) := by apply Complex.ext <;> simp
        simp only [m₁, m₂, ite_eq_left hη]
        rw [e, QD.Lib.Semicircle.scStieltjes_conj]
      · simp only [m₁, m₂, ite_eq_right hη]
    have h1 := hone E η hE hη0 hη1 true
    simp only [ite_true] at h1
    obtain ⟨him, -, hinv, -⟩ := h1
    change c₁ ≤ |m₁.im| at him
    change (‖m₁‖ ^ 2)⁻¹ = 1 + η / |m₁.im| at hinv
    have him0 : 0 < |m₁.im| := hc₁.trans_le him
    set d : ℝ := (‖m₁‖ ^ 2)⁻¹ - s with hd
    have hde : d = (1 - s) + η / |m₁.im| := by rw [hd, hinv]; ring
    have hd0 : 0 < d := by
      rw [hde]
      rcases hη0.lt_or_eq with hη | hη
      · have : 0 < η / |m₁.im| := div_pos hη him0
        linarith
      · rw [← hη, zero_div]
        linarith
    have hunit : IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) := by
      have h2 := (htwo E E η hE hE hη0 hη1 true false s hs0 hs1).2.1 cstar hc0 hc1 Λ ⟨lo, hi, hlo, hΛ⟩ cf hcf hdeg
      simp only [ite_true, Bool.false_eq_true, ite_false] at h2
      exact (h2.2.2.1 hτ).1
    have hlam : walkLambda m₁ m₂ - (s : ℂ) = (d : ℂ) := by
      rw [hm2, QD.Lib.Moment.walkLambda_conj, hd, Complex.ofReal_sub]
    have hrow : (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) *ᵥ (fun _ => (1 : ℂ)) =
        (d : ℂ) • fun _ => (1 : ℂ) := by
      have hS1 : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
        ext x
        have := congrArg ((↑) : ℝ → ℂ) (QD.Lib.Walk.walkMatrix_row_sum (cf := cf) x)
        simpa [cplx, Matrix.mulVec, dotProduct, S] using this
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS1, ← sub_smul, hlam]
    have hK1 : K *ᵥ (fun _ => (1 : ℂ)) = fun _ => (d : ℂ)⁻¹ := by
      have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0.ne'
      have h2 := congrArg (fun v => K *ᵥ v) hrow
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h2
      have hKM : K * (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
      rw [hKM, Matrix.one_mulVec] at h2
      ext x
      have h3 := congrFun h2 x
      rw [Pi.smul_apply, smul_eq_mul] at h3
      exact eq_inv_of_mul_eq_one_right h3.symm
    refine ⟨hK1, fun y => ?_⟩
    have hKt : Kᵀ = K := QD.Lib.TransposeBasics.walkKernel_transpose hSt s m₁ m₂
    have hcol : ∑ x, K x y = (d : ℂ)⁻¹ := by
      have h2 := congrFun hK1 y
      simp only [Matrix.mulVec, dotProduct, mul_one] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun x _ => congrFun (congrFun hKt y) x
    have hn1 : (1 : ℝ) ≤ n := by
      have h2 := hside 0
      have h3 : lo 0 ≤ hi 0 := hlo 0
      unfold boxSide at h2
      exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
    have hcard : √(Fintype.card Λ : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have h2 : (Fintype.card Λ : ℝ) ≤ (n : ℝ) ^ 3 := by
        rw [Fintype.card_coe, hΛ]
        exact card_le_cube_of_sides hside
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hn0.le]
      norm_num
    have hCS : d⁻¹ ≤ (n : ℝ) ^ (3 / 2 : ℝ) * √(∑ x, ‖K x y‖ ^ 2) := by
      have h2 : ‖∑ x, K x y‖ = d⁻¹ := by rw [hcol, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd0.le]
      have h3 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Λ => (1 : ℝ)) (fun x => ‖K x y‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
      rw [← h2]
      exact (norm_sum_le _ _).trans (h3.trans (mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)))
    have hlow : (1 + c₁⁻¹)⁻¹ * h ^ 2 ≤ d⁻¹ := by
      have h2 : h ^ 2 = ((1 - s) + η)⁻¹ := QD.Lib.HeightLength.heightLength_sq hτ
      rw [h2, ← mul_inv]
      refine inv_anti₀ hd0 ?_
      have h3 : η / |m₁.im| ≤ c₁⁻¹ * η := by
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hη0 hc₁ him
      have h4 : 0 ≤ c₁⁻¹ * (1 - s) := mul_nonneg (inv_nonneg.2 hc₁.le) (by linarith)
      rw [hde]
      nlinarith
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _), mul_comm (√_)]
    exact hlow.trans hCS
  · intro E₁ E₂ η hE₁ hE₂ hη0 hη1 up₁ up₂ s hs0 hs1 hτ z₁ z₂ m₁ m₂ K h hh ε hε X hX f n1 n2
    obtain ⟨-, -, hcol, -⟩ := (hMW Λ lo hi n hlo hΛ hside hasp cf hcf hdeg).2.2.2.2 E₁ E₂ η hE₁ hE₂ hη0 hη1
      up₁ up₂ s hs0 hs1 hτ hh
    have hrows : ∀ x, QD.vecNorm2 (K x) ≤ C * √h := fun x =>
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hcol x x)
    have hcols : ∀ y, QD.vecNorm2 (Kᵀ y) ≤ C * √h := fun y =>
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hcol y y)
    have hT : matOpNorm (cplx S) ≤ 1 := by
      obtain ⟨_, -, -, h2, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf0 hdeg
      exact h2
    have hDt : matOpNorm (X - K)ᵀ ≤ ε * h ^ 2 := (QD.Lib.TransposeBasics.norm_transpose_eq (X - K)).le.trans hX
    have h1 := QD.Lib.RowCombination.norm_dot_mul_le_of_rows K (X - K) (cplx S) hrows hX hT f
    have h2 := QD.Lib.RowCombination.norm_dot_mul_le_of_rows Kᵀ (X - K)ᵀ (cplx S) hcols hDt hT f
    rw [add_sub_cancel] at h1
    rw [← Matrix.transpose_add, add_sub_cancel] at h2
    exact max_le h1 h2

end QD.WalkColumnsClaim
