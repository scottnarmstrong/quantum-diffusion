module

public import QD.Statements.M11.PDecay
public import QD.Statements.M13.RowsContinuumClaim
public import QD.Proofs.RowsLeading.Facts

/-!
# Lemma 18.7: the parameters of opposite signs and the continuum solution (proof of Lemma 18.7)

The upper parameter `z₊`, `Δ = (z₊ - z₋)/(2i)`, and `ū = v_*Ψ_f` (Proposition 16.2, x.rows-continuum (3)).
-/

public section

open scoped Matrix ContDiff ComplexConjugate

namespace QD.RowsLeading

/-- For opposite signs: the representative `a` of the upper parameter `z₊` and `b` of the lower one `z₋`. -/
lemma opposite_params {n : Type*} (G : ℂ → Matrix n n ℂ) {z₁ z₂ w₁ w₂ : ℂ} {η : ℝ} (hη : 0 < η)
    (hi1 : z₁.im = η) (hi2 : z₂.im = η) (up₁ up₂ : Bool) (hne : up₁ ≠ up₂)
    (hw₁ : w₁ = M13.signedParam up₁ z₁) (hw₂ : w₂ = M13.signedParam up₂ z₂)
    (Gb₁ Gb₂ Dif : Matrix n n ℂ) (hG1 : Gb₁ = if up₁ then G z₁ else (G z₁)ᴴ)
    (hG2 : Gb₂ = if up₂ then G z₂ else (G z₂)ᴴ) (hDif : Dif = if up₁ then Gb₁ - Gb₂ else Gb₂ - Gb₁) :
    ∃ a b : ℂ, (a = z₁ ∧ b = z₂ ∨ a = z₂ ∧ b = z₁) ∧ Dif = G a - (G b)ᴴ ∧
      (Gb₂ = G a ∧ Gb₁ = (G b)ᴴ ∨ Gb₂ = (G b)ᴴ ∧ Gb₁ = G a) ∧
      rowDelta w₁ w₂ = (a - conj b) / (2 * Complex.I) ∧ IsOppositePair w₁ w₂ ∧
      (if up₁ then (w₁ - w₂) / (2 * Complex.I) else (w₂ - w₁) / (2 * Complex.I)) =
        (a - conj b) / (2 * Complex.I) := by
  have h1 : 0 < z₁.im := hi1 ▸ hη
  have h2 : 0 < z₂.im := hi2 ▸ hη
  cases up₁ <;> cases up₂
  · exact absurd rfl hne
  · have ew1 : w₁ = conj z₁ := hw₁
    have ew2 : w₂ = z₂ := hw₂
    have hneg : ¬ 0 < (conj z₁).im := by
      rw [Complex.conj_im]
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte] at hG1 hG2 hDif ⊢
    refine ⟨z₂, z₁, Or.inr ⟨rfl, rfl⟩, by rw [hDif, hG1, hG2], Or.inl ⟨hG2, hG1⟩, ?_, ?_, ?_⟩
    · rw [ew1, ew2, rowDelta, upperParam, lowerParam, ite_eq_right hneg, ite_eq_right hneg]
    · rw [IsOppositePair, ew1, ew2, Complex.conj_im, neg_mul]
      exact neg_neg_of_pos (mul_pos h1 h2)
    · rw [ew1, ew2]
  · have ew1 : w₁ = z₁ := hw₁
    have ew2 : w₂ = conj z₂ := hw₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hG1 hG2 hDif ⊢
    refine ⟨z₁, z₂, Or.inl ⟨rfl, rfl⟩, by rw [hDif, hG1, hG2], Or.inr ⟨hG2, hG1⟩, ?_, ?_, ?_⟩
    · rw [ew1, ew2, rowDelta, upperParam, lowerParam, ite_eq_left h1, ite_eq_left h1]
    · rw [IsOppositePair, ew1, ew2, Complex.conj_im, mul_neg]
      exact neg_neg_of_pos (mul_pos h1 h2)
    · rw [ew1, ew2]
  · exact absurd rfl hne

/-- For equal signs the pair is not opposite. -/
lemma not_opposite_of_eq {z₁ z₂ : ℂ} (h1 : 0 < z₁.im) (h2 : 0 < z₂.im) (up : Bool) :
    ¬ IsOppositePair (M13.signedParam up z₁) (M13.signedParam up z₂) := by
  unfold IsOppositePair
  rw [not_lt]
  cases up
  · change 0 ≤ (conj z₁).im * (conj z₂).im
    rw [Complex.conj_im, Complex.conj_im, neg_mul_neg]
    exact (mul_pos h1 h2).le
  · exact (mul_pos h1 h2).le

/-- `Re Δ = η` and `|Δ| ≤ 2 J^{ν₁} r^{-2}` (proof of Lemma 18.7 "Since `|Δ| ≤ 2J^{ν₁}r^{-2}`"). -/
lemma gap_bounds {a b : ℂ} {E η r J ν₁ : ℝ} (hη : 0 < η) (ha : a.im = η) (hb : b.im = η) (hr : 0 < r)
    (hηhi : r ^ 2 * η ≤ J ^ ν₁) (hab : r ^ 2 * (|a.re - E| + |b.re - E|) ≤ 2 * J ^ ν₁) :
    ((a - conj b) / (2 * Complex.I)).re = η ∧ ‖(a - conj b) / (2 * Complex.I)‖ ≤ 2 * J ^ ν₁ * (r ^ 2)⁻¹ := by
  have e : (a - conj b) / (2 * Complex.I) = ⟨(a.im + b.im) / 2, (b.re - a.re) / 2⟩ := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hre : ((a - conj b) / (2 * Complex.I)).re = η := by
    rw [e]
    change (a.im + b.im) / 2 = η
    rw [ha, hb]
    ring
  refine ⟨hre, ?_⟩
  have h1 := Complex.norm_le_abs_re_add_abs_im ((a - conj b) / (2 * Complex.I))
  have h2 : |((a - conj b) / (2 * Complex.I)).im| ≤ (|a.re - E| + |b.re - E|) / 2 := by
    rw [e]
    change |(b.re - a.re) / 2| ≤ _
    rw [abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    have h3 := abs_sub_le b.re E a.re
    rw [abs_sub_comm E] at h3
    linarith
  rw [hre, abs_of_pos hη] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr 2)]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 η)) (sq_nonneg r)
  linear_combination h4 + hηhi + (1 / 2 : ℝ) * hab

/-- **The decaying solution is `v_*Ψ_f`** (proof of Lemma 18.7 "Using `ū = v_*Ψ_f`"): Proposition 16.2 gives it and
x.rows-continuum (3)
identifies it. -/
lemma continuum_solution (pdecay : QD.PDecay.Stmt) (cont : QD.RowsContinuumClaim.Stmt)
    {A D : Matrix (Fin 3) (Fin 3) ℝ} {ρ v lo hi K : ℝ} (hA : A.IsSymm) (hApd : A.PosDef) (hρ : 0 < ρ) (hv : 0 < v)
    (hD : D = diffusionMatrixOf v ρ A) (hlo : 0 < lo) (hDl : IsLoewnerBetween lo hi D)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ Metric.closedBall 0 K)
    (hfd : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) {κ : ℂ} (hκ : 0 < κ.re) :
    ∃ ub, IsDecayingSolution A ρ (κ / (v : ℂ)) (fun x => (f x : ℂ)) ub ∧
      ∀ x, ub x = (v : ℂ) * rowSolution D κ f x := by
  have hζ : 0 < (κ / (v : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos hκ hv
  obtain ⟨_, _, hP⟩ := pdecay 0
  obtain ⟨ub, hub, -⟩ := (hP A ρ K hA hApd hρ _ (isTestFunctionWithin_ofReal hf hfs hfd)).1 _ hζ
  have hk : 0 ≤ ρ / (2 * v) := div_nonneg hρ.le (mul_nonneg zero_le_two hv.le)
  have hAl : IsLoewnerBetween (lo * (ρ / (2 * v))) (hi * (ρ / (2 * v))) A := by
    intro ξ
    have e1 : dotProduct ξ (D *ᵥ ξ) = 2 * v / ρ * dotProduct ξ (A *ᵥ ξ) := by
      rw [hD, diffusionMatrixOf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have e2 : ρ / (2 * v) * (2 * v / ρ * dotProduct ξ (A *ᵥ ξ)) = dotProduct ξ (A *ᵥ ξ) := by
      have := hv.ne'
      have := hρ.ne'
      field_simp
    have h1 := hDl ξ
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1.1 hk
    have h3 := mul_le_mul_of_nonneg_left h1.2 hk
    rw [e2] at h2 h3
    exact ⟨le_of_eq_of_le (by ring) h2, le_of_le_of_eq h3 (by ring)⟩
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 K) ((subset_tsupport f).trans hfs)
  refine ⟨ub, hub, ?_⟩
  have h := cont.2.2.1 A _ _ ρ v κ hA (mul_pos hlo (div_pos hρ (mul_pos two_pos hv))) hAl hρ hv hκ f hf hcs ub hub
  rwa [← hD] at h

end QD.RowsLeading
