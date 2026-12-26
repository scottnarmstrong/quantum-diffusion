module

public import QD.Proofs.Rowslattice.PieceB
public import QD.Proofs.Rowslattice.RowSol
public import QD.Lib.DivTwoI

/-!
# Proposition 18.2, piece (b): the change of the coefficient `Ψ_f(x/r)` between a point and its mesh datum

proof of Proposition 18.2 ((18.16)). The coefficient `rowSolutionPair D r z₁ z₂ f u` is `0` for equal signs
and `Ψ(D, r²Δ)` for opposite signs, `Δ = (z₊ - z₋)/(2i)`. Between a pair of (18.1) and its mesh pair (same signs, real and
imaginary parts within `ρ`), `Δ` moves by at most `2ρ` and `Re(r²Δ)` is `r²` times the height, so the derivative bounds
`RowSolDeriv` (x.rows-continuum (4)) give the hypothesis `hκ` of `observed_le_of_goodSet`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.Rowslattice

lemma norm_divTwoI_sub_le (a b a' b' : ℂ) :
    ‖(a - b) / (2 * Complex.I) - (a' - b') / (2 * Complex.I)‖ ≤ (‖a - a'‖ + ‖b - b'‖) / 2 := by
  have e : (a - b) / (2 * Complex.I) - (a' - b') / (2 * Complex.I) = ((a - a') - (b - b')) / (2 * Complex.I) := by ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  gcongr
  exact norm_sub_le _ _

/-- `Δ` moves by at most the mean change of the parameters, for two opposite pairs with the same signs. -/
lemma norm_rowDelta_sub_le {z₁ z₂ z₁' z₂' : ℂ} (hs : 0 < z₁.im ↔ 0 < z₁'.im) :
    ‖rowDelta z₁ z₂ - rowDelta z₁' z₂'‖ ≤ (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖) / 2 := by
  unfold rowDelta upperParam lowerParam
  by_cases h : 0 < z₁.im
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (hs.1 h), ite_eq_left (hs.1 h)]
    exact norm_divTwoI_sub_le _ _ _ _
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (fun k => h (hs.2 k)), ite_eq_right (fun k => h (hs.2 k))]
    refine (norm_divTwoI_sub_le _ _ _ _).trans_eq ?_
    ring

/-- `Re Δ` is the mean height of an opposite pair. -/
lemma re_rowDelta {z₁ z₂ : ℂ} (h : IsOppositePair z₁ z₂) : (rowDelta z₁ z₂).re = (|z₁.im| + |z₂.im|) / 2 := by
  unfold IsOppositePair at h
  unfold rowDelta upperParam lowerParam
  by_cases h1 : 0 < z₁.im
  · have h2 : z₂.im < 0 := by
      by_contra k
      exact absurd h (not_lt.2 (mul_nonneg h1.le (not_lt.1 k)))
    rw [ite_eq_left h1, ite_eq_left h1, QD.Lib.DivTwoI.re_div_two_I, Complex.sub_im, abs_of_pos h1, abs_of_neg h2]
    ring
  · have h1' : z₁.im < 0 := by
      rcases lt_or_eq_of_le (not_lt.1 h1) with k | k
      · exact k
      · rw [k, zero_mul] at h; exact absurd h (lt_irrefl _)
    have h2 : 0 < z₂.im := by
      by_contra k
      exact absurd h (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h1'.le (not_lt.1 k)))
    rw [ite_eq_right h1, ite_eq_right h1, QD.Lib.DivTwoI.re_div_two_I, Complex.sub_im, abs_of_neg h1', abs_of_pos h2]
    ring

/-- **The coefficient moves little**: from the derivative bounds, for pairs with the same opposite-ness, both opposite ones
with `Re(r²Δ) ≥ θ`. -/
lemma norm_rowSolutionPair_sub_le {lo hi θ K r : ℝ} {f : R3 → ℝ} {u : R3} (hd : RowSolDeriv lo hi θ K f u) (hK : 0 ≤ K)
    {D D' : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hD' : D'.IsSymm) (hDl : IsLoewnerBetween lo hi D)
    (hDl' : IsLoewnerBetween lo hi D') {z₁ z₂ z₁' z₂' : ℂ} (hopp : IsOppositePair z₁ z₂ ↔ IsOppositePair z₁' z₂')
    (hθ : IsOppositePair z₁ z₂ → θ ≤ ((r : ℂ) ^ 2 * rowDelta z₁ z₂).re ∧ θ ≤ ((r : ℂ) ^ 2 * rowDelta z₁' z₂').re) :
    ‖rowSolutionPair D r z₁ z₂ f u - rowSolutionPair D' r z₁' z₂' f u‖ ≤
      K * ‖(r : ℂ) ^ 2 * rowDelta z₁ z₂ - (r : ℂ) ^ 2 * rowDelta z₁' z₂'‖ + K * matOpNorm (D - D') := by
  unfold rowSolutionPair
  by_cases h : IsOppositePair z₁ z₂
  · rw [ite_eq_left h, ite_eq_left (hopp.1 h)]
    exact norm_rowSolution_sub_le hd hD hD' hDl hDl' (hθ h).1 (hθ h).2
  · rw [ite_eq_right h, ite_eq_right (fun k => h (hopp.2 k)), sub_zero, norm_zero]
    have : 0 ≤ matOpNorm (D - D') := by unfold matOpNorm; exact norm_nonneg _
    positivity

lemma im_signedParam (up : Bool) (w : ℂ) : (M13.signedParam up w).im = if up then w.im else -w.im := by
  unfold M13.signedParam
  split_ifs <;> simp

/-- The signed mesh parameter has the sign of `z` when `w` is in the upper half-plane. -/
lemma pos_im_signedParam_iff {z w : ℂ} (hw : 0 < w.im) :
    0 < z.im ↔ 0 < (M13.signedParam (upOf z) w).im := by
  rw [im_signedParam, upOf]
  by_cases h : 0 < z.im
  · simp [h, hw]
  · simp [h, hw.le]

lemma isOppositePair_iff_signs {z₁ z₂ : ℂ} (h₁ : z₁.im ≠ 0) (h₂ : z₂.im ≠ 0) :
    IsOppositePair z₁ z₂ ↔ (0 < z₁.im ↔ ¬ 0 < z₂.im) := by
  unfold IsOppositePair
  rcases lt_or_gt_of_ne h₁ with a | a <;> rcases lt_or_gt_of_ne h₂ with c | c
  · simp [not_lt.2 a.le, not_lt.2 c.le, (mul_pos_of_neg_of_neg a c).le]
  · simp [not_lt.2 a.le, c, mul_neg_of_neg_of_pos a c]
  · simp [a, not_lt.2 c.le, mul_neg_of_pos_of_neg a c]
  · simp [a, c, (mul_pos a c).le]

/-- **The hypothesis `hκ` of piece (b)** from the derivative bounds and a bound `eD` on the change of the matrix. -/
lemma norm_kappa_sub_le {lo hi θ K r ρ eD η : ℝ} {f : R3 → ℝ} {u : R3} (hd : RowSolDeriv lo hi θ K f u) (hK : 0 ≤ K)
    {D D' : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) (hD' : D'.IsSymm) (hDl : IsLoewnerBetween lo hi D)
    (hDl' : IsLoewnerBetween lo hi D') (hDD : matOpNorm (D' - D) ≤ eD)
    {z₁ z₂ w₁ w₂ : ℂ} (hz₁ : |z₁.im| = η) (hz₂ : |z₂.im| = η) (hη : 0 < η) (hw : 0 < w₁.im) (hw' : w₁.im = w₂.im)
    (hθ : θ ≤ r ^ 2 * η) (hθ' : θ ≤ r ^ 2 * w₁.im) (h₁ : ‖z₁ - M13.signedParam (upOf z₁) w₁‖ ≤ 2 * ρ)
    (h₂ : ‖z₂ - M13.signedParam (upOf z₂) w₂‖ ≤ 2 * ρ) :
    ‖rowSolutionPair D' r (M13.signedParam (upOf z₁) w₁) (M13.signedParam (upOf z₂) w₂) f u -
        rowSolutionPair D r z₁ z₂ f u‖ ≤ K * (r ^ 2 * (2 * ρ)) + K * eD := by
  have hz₁0 : z₁.im ≠ 0 := fun k => by rw [k, abs_zero] at hz₁; exact hη.ne' hz₁.symm
  have hz₂0 : z₂.im ≠ 0 := fun k => by rw [k, abs_zero] at hz₂; exact hη.ne' hz₂.symm
  have hw₂ : 0 < w₂.im := hw' ▸ hw
  set z₁' := M13.signedParam (upOf z₁) w₁
  set z₂' := M13.signedParam (upOf z₂) w₂
  have s₁ := pos_im_signedParam_iff (z := z₁) hw
  have s₂ := pos_im_signedParam_iff (z := z₂) hw₂
  have hz₁'0 : z₁'.im ≠ 0 := by
    rw [im_signedParam]; split_ifs <;> [exact hw.ne'; exact neg_ne_zero.2 hw.ne']
  have hz₂'0 : z₂'.im ≠ 0 := by
    rw [im_signedParam]; split_ifs <;> [exact hw₂.ne'; exact neg_ne_zero.2 hw₂.ne']
  have habs₁ : |z₁'.im| = w₁.im := by
    rw [im_signedParam]; split_ifs <;> simp [abs_of_pos hw]
  have habs₂ : |z₂'.im| = w₂.im := by
    rw [im_signedParam]; split_ifs <;> simp [abs_of_pos hw₂]
  have hopp : IsOppositePair z₁' z₂' ↔ IsOppositePair z₁ z₂ := by
    rw [isOppositePair_iff_signs hz₁0 hz₂0, isOppositePair_iff_signs hz₁'0 hz₂'0, ← s₁, ← s₂]
  have hre : ∀ a b : ℂ, ((r : ℂ) ^ 2 * rowDelta a b).re = r ^ 2 * (rowDelta a b).re := fun a b => by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hk := norm_rowSolutionPair_sub_le (r := r) (u := u) hd hK hD' hD hDl' hDl hopp (fun ho => by
    have ho' := hopp.1 ho
    rw [hre, hre, re_rowDelta ho, re_rowDelta ho', habs₁, habs₂, ← hw', hz₁, hz₂]
    constructor <;> [skip; skip] <;> linarith)
  refine hk.trans ?_
  have hΔ : ‖(r : ℂ) ^ 2 * rowDelta z₁' z₂' - (r : ℂ) ^ 2 * rowDelta z₁ z₂‖ ≤ r ^ 2 * (2 * ρ) := by
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have k := norm_rowDelta_sub_le (z₂ := z₂') (z₂' := z₂) s₁.symm
    rw [norm_sub_rev z₁', norm_sub_rev z₂'] at k
    gcongr
    linarith
  have hDD' : matOpNorm (D' - D) ≤ eD := hDD
  gcongr

end QD.Rowslattice
