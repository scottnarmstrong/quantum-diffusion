module

public import QD.Proofs.M9Selection.Gauss
public import QD.Proofs.M9Selection.Truncate
public import QD.Proofs.M9Selection.Select
public import QD.Defs.Setting.Lengths

/-!
# Lemma 14.6: the correction supported on few sites

For abstract sets `T`, `T'` of matrices: if `H^Λ_s` lies in `T` with probability greater than `1/4`
and every change of an element of `T` by a range-one Hermitian matrix of norm at most `J^{-B}` lies in `T'`, then there is a
measurable range-one Hermitian `V`, supported on at most `J^{4B+100}` sites with `‖V‖ ≤ 2J`, such that `H - V ∈ T'` outside
probability `e^{-4u}`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M9Selection

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- The size bounds of the retained part of the correction: its norm and the number of sites it meets. -/
lemma size_bounds {J u B H N : ℝ} {k : ℕ} (hJ : 17 ≤ J) (hu0 : 0 ≤ u) (hu : u ≤ J) (hB : 0 ≤ B)
    (hH : H ≤ (1 + √(8 * u)) ^ 2) (hN0 : 0 ≤ N) (hN : N ^ 2 ≤ H) (hk : (k : ℝ) * (J ^ (-B) / 100) ^ 2 ≤ H) :
    N ≤ 2 * J ∧ (k : ℝ) ≤ J ^ (4 * B + 100) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h1 : H ≤ J ^ 2 := by
    have hs : √(8 * u) ^ 2 = 8 * u := Real.sq_sqrt (by positivity)
    have : (1 + √(8 * u)) ^ 2 ≤ 2 + 16 * u := by nlinarith [sq_nonneg (√(8 * u) - 1)]
    nlinarith
  refine ⟨?_, ?_⟩
  · have : N ≤ J := (pow_le_pow_iff_left₀ hN0 hJ0.le two_ne_zero).1 (hN.trans h1)
    linarith
  have hθ : 0 < J ^ (-B) := Real.rpow_pos_of_pos hJ0 _
  have e : J ^ (-B) * J ^ B = 1 := by
    rw [← Real.rpow_add hJ0, neg_add_cancel, Real.rpow_zero]
  have h2 : (k : ℝ) ≤ 10 ^ 4 * J ^ 2 * (J ^ B) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right (hk.trans h1) (by positivity : (0 : ℝ) ≤ 10 ^ 4 * (J ^ B) ^ 2)
    have e2 : (k : ℝ) * (J ^ (-B) / 100) ^ 2 * (10 ^ 4 * (J ^ B) ^ 2) = k * (J ^ (-B) * J ^ B) ^ 2 := by ring
    rw [e2, e, one_pow, mul_one] at h3
    exact h3.trans_eq (by ring)
  have h4 : (10 : ℝ) ^ 4 ≤ J ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h5 : (k : ℝ) ≤ J ^ (6 : ℕ) * (J ^ B) ^ 2 := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc (10 : ℝ) ^ 4 * J ^ 2 ≤ J ^ 4 * J ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = J ^ 6 := by ring
  refine h5.trans ?_
  have e3 : J ^ (6 : ℕ) * (J ^ B) ^ 2 = J ^ (6 + 2 * B) := by
    rw [Real.rpow_add hJ0, sq, two_mul, Real.rpow_add hJ0]
    norm_num
  rw [e3]
  exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)

lemma exists_correction (hG : QD.GaussianIsoperimetry.Stmt) (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y ≤ 1) {s : ℝ≥0} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (T T' : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (hT : ∀ H ∈ T, H.IsHermitian ∧ IsRangeOne H) {J u B : ℝ}
    (transfer : ∀ H₁ V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₁ ∈ T → V.IsHermitian → IsRangeOne V → ‖V‖ ≤ J ^ (-B) →
      H₁ + V ∈ T')
    (hJ : 17 ≤ J) (hu0 : 0 ≤ u) (huJ : u ≤ J) (hB : 0 ≤ B) (hprob : 1 / 4 < P {ω | hermitianBM S W s ω ∈ T}) :
    ∃ Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Measurable Vsel ∧
      P {ω | ¬ ((Vsel (hermitianBM S W s ω)).IsHermitian ∧ IsRangeOne (Vsel (hermitianBM S W s ω)) ∧
          hermitianBM S W s ω - Vsel (hermitianBM S W s ω) ∈ T' ∧
          ∃ A : Finset (Fin 3 → ℤ),
            (∀ x y : Λ × Fin M, Vsel (hermitianBM S W s ω) x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A) ∧
            (A.card : ℝ) ≤ J ^ (4 * B + 100) ∧ matOpNorm (Vsel (hermitianBM S W s ω)) ≤ 2 * J)} ≤
        ENNReal.ofReal (Real.exp (-4 * u)) := by
  have hJ0 : 0 < J := by linarith
  set θ : ℝ := J ^ (-B) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hJ0 _
  have hsub : ∀ X Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, IsRangeOne X → IsRangeOne Y → IsRangeOne (X - Y) := by
    intro X Y hX hY x y h h'
    have e : block (X - Y) x y = block X x y - block Y x y := rfl
    rw [e, hX x y h h', hY x y h h', sub_zero]
  set 𝒱 : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := {V | V.IsHermitian ∧ IsRangeOne V ∧
    (∃ A : Finset (Fin 3 → ℤ), (∀ x y : Λ × Fin M, V x y ≠ 0 → x.1.1 ∈ A ∧ y.1.1 ∈ A) ∧
      (A.card : ℝ) ≤ J ^ (4 * B + 100)) ∧ matOpNorm V ≤ 2 * J} with h𝒱
  have h0 : (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∈ 𝒱 := by
    refine ⟨Matrix.isHermitian_zero, fun x y _ _ => rfl, ⟨∅, fun x y h => absurd rfl h, ?_⟩, ?_⟩
    · simpa using Real.rpow_nonneg hJ0.le _
    · have : matOpNorm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by simp [matOpNorm]
      rw [this]
      positivity
  obtain ⟨Vsel, hVm, hV𝒱, hVgood⟩ := exists_selection T 𝒱 h0 hθ0
  refine ⟨Vsel, hVm, ?_⟩
  refine le_trans (measure_mono ?_) (prob_near (Λ := Λ) hG hW S hs0 T (ε := θ / 4) (by positivity) hprob hu0)
  intro ω hω hnear
  apply hω
  obtain ⟨ζ, hζ, H₁, hH₁, hlt⟩ := hnear
  set H := hermitianBM S W s ω with hHdef
  have hHn : H = noise S s (xi Λ W s ω) := hermitianBM_eq_noise S hs0 ω
  have hHh : H.IsHermitian := hHn ▸ isHermitian_noise _ _ _
  have hHr : IsRangeOne H := hHn ▸ isRangeOne_noise _ _ _
  set V₀ := noise S s ζ with hV₀
  have hV₀h : V₀.IsHermitian := isHermitian_noise _ _ _
  have hV₀r : IsRangeOne V₀ := isRangeOne_noise _ _ _
  set V₁ := keep (θ / 100) V₀ with hV₁
  have hHS : ∑ p, ∑ q, ‖V₀ p q‖ ^ 2 ≤ (1 + √(8 * u)) ^ 2 := (sum_norm_sq_noise S hS0 hS1 _ hs1 ζ).trans hζ
  have hV₁𝒱 : V₁ ∈ 𝒱 := by
    obtain ⟨A, hA, hAc⟩ := support_keep (show (0 : ℝ) ≤ θ / 100 by positivity) hV₀h
    obtain ⟨hN, hk⟩ := size_bounds hJ hu0 huJ hB hHS (norm_nonneg _) (norm_sq_keep_le (θ / 100) V₀) hAc
    exact ⟨isHermitian_keep hV₀h, isRangeOne_keep hV₀r, ⟨A, hA, hk⟩, hN⟩
  have hdisc : ‖V₀ - V₁‖ ≤ 7 * (θ / 100) := norm_sub_keep_le (by positivity) hV₀r
  have hclose : ‖H - V₁ - H₁‖ < θ / 2 := by
    have e : H - V₁ - H₁ = (H - V₀ - H₁) + (V₀ - V₁) := by abel
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    linarith
  obtain ⟨H₂, hH₂, hlt₂⟩ := hVgood H ⟨V₁, hV₁𝒱, H₁, hH₁, hclose⟩
  obtain ⟨hVh, hVr, hA, hVn⟩ := hV𝒱 H
  have h := transfer H₂ (H - Vsel H - H₂) hH₂ ((hHh.sub hVh).sub (hT H₂ hH₂).1)
    (hsub _ _ (hsub _ _ hHr hVr) (hT H₂ hH₂).2) hlt₂.le
  rw [add_sub_cancel] at h
  exact ⟨hVh, hVr, h, hA.choose, hA.choose_spec.1, hA.choose_spec.2, hVn⟩

end QD.M9Selection
