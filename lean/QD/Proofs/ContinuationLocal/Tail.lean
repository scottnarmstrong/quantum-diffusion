module

public import QD.Proofs.ContinuationLocal.Bounds
public import QD.Proofs.ContinuationLocal.Misc
public import QD.Proofs.ContinuationLocal.Inverses

/-!
# Lemma 11.3: the inputs of Steps 3-4 at one parameter

The scales (`J ≤ 2h₀`, `R ≤ h₀`, `R^{10} ≤ 2h₀`), the block bounds of Step 3 at one parameter (the block test, exponential
conjugation) and the size of the Jacobian of the repeated trace equation (proof of Lemma 11.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.Lib.FContinuationShared (heightLength_sq_inv)

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The exponential block bound of `M7aExpConjClaim`, with its constant `c`. -/
def ExpBound (cE : ℝ) : Prop :=
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, IsRangeOne H →
    ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ),
    IsUnit (shiftedArg H S s z g) → ∀ {b₁ b₂ : ℝ}, 0 ≤ b₁ → 0 < b₂ → M4.OffDiagonalBound b₁ H →
    ‖shiftedResolvent H S s z g‖ ≤ b₂ → ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    (G' = shiftedResolvent H S s z g ∨ G' = (shiftedResolvent H S s z g)ᴴ) → ∀ x y : Λ,
    ‖block G' x y‖ ≤ 2 * b₂ * Real.exp (-(cE * supDist x.1 y.1) / (1 + b₁ ^ 2 * b₂))

/-- The scales. -/
theorem scale_facts {J ν₀ Hl τI s sJ h₀ : ℝ} {n M : ℕ} (hJH : 2 * Hl ≤ J) (hHl8 : 8 ≤ Hl) (hJτ : τI⁻¹ + 1 ≤ J)
    (hτI : 0 < τI) (hν0 : 0 < ν₀) (hν : ν₀ ≤ 10 ^ (-16 : ℝ)) (hMR : max (M : ℝ) (Real.log (n + M)) ≤ J ^ ν₀)
    (hJh : J / 2 ≤ h₀) (hss : sJ ≤ s) (hsJ1 : 1 - sJ = J ^ (-2 : ℝ)) :
    Hl ≤ h₀ ∧ J ≤ 2 * h₀ ∧ 1 ≤ J ^ ν₀ ∧ J ^ ν₀ ≤ h₀ ∧ (J ^ ν₀) ^ 10 ≤ 2 * h₀ ∧ (M : ℝ) ≤ h₀ ∧
      Real.log (n + M) ≤ J ^ ν₀ ∧ 1 - s ≤ τI := by
  have hJ1 : 1 ≤ J := by linarith
  have hJp : 0 < J := by linarith
  have hR1 : 1 ≤ J ^ ν₀ := Real.one_le_rpow hJ1 hν0.le
  have hR10 : (J ^ ν₀) ^ 10 ≤ J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJp.le]
    have h1 : (10 : ℝ) ^ (-16 : ℝ) ≤ 10 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : ν₀ ≤ 1 / 10 := hν.trans (h1.trans (by norm_num))
    calc J ^ (ν₀ * ((10 : ℕ) : ℝ)) ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by push_cast; linarith)
      _ = J := Real.rpow_one J
  have hRx : J ^ ν₀ ≤ h₀ := by
    have h1 : (J ^ ν₀) ^ 2 ≤ (J ^ ν₀) ^ 10 := pow_le_pow_right₀ hR1 (by norm_num)
    have h2 : J ≤ (J / 2) ^ 2 := by
      have e : (J / 2) ^ 2 = J * (J / 4) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ J / 4 by linarith) hJp.le
      linarith
    have := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ((h1.trans hR10).trans h2)
    linarith
  have hτs : 1 - s ≤ τI := by
    have h1 : J ^ (-2 : ℝ) ≤ J⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J⁻¹ ≤ τI := by
      rw [inv_le_comm₀ hJp hτI]
      linarith
    linarith
  exact ⟨by linarith, by linarith, hR1, hRx, by linarith, ((le_max_left _ _).trans hMR).trans hRx,
    (le_max_right _ _).trans hMR, hτs⟩

/-- The polynomial block bounds of the first approximation, from the block tests at the two parameters. -/
theorem near_exists {S : Matrix Λ Λ ℝ} {g₀₁ g₀₂ : Λ → ℂ} {G₀₁ G₀₂ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ}
    {J η s sIn sFin Cd h₀ : ℝ} {qStar : ℕ} {further : List (ℕ × ℝ)}
    (hT₁ : M4.ContinuationTests 1 S g₀₁ G₀₁ G₁ n J η s sIn sFin qStar Cd further)
    (hT₂ : M4.ContinuationTests 1 S g₀₂ G₀₂ G₂ n J η s sIn sFin qStar Cd further)
    (hCd : 100 ≤ Cd) (hJ1 : 1 ≤ J) (hJx : J ≤ 2 * h₀) (hh1 : 1 ≤ heightLength (1 - s) η)
    (hhs : heightLength (1 - s) η ≤ 2 * h₀) (hJs : heightLength (1 - timeOf J) η ≤ heightLength (1 - s) η)
    (hJs0 : 0 ≤ heightLength (1 - timeOf J) η) :
    ∃ b hd : ℝ, 0 ≤ b ∧ b ≤ 2 * h₀ ∧ 0 < hd ∧ hd ≤ 2 * h₀ * (Cd + (2 * h₀) ^ (1 / 10 ^ 8 : ℝ)) ∧
      ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G' = G₁ ∨ G' = G₂ᴴ) → ∀ y z : Λ, 0 < supDist y.1 z.1 →
        ‖block G' y z‖ ≤ b * (hd / supDist y.1 z.1) ^ qStar := by
  have hJp : 0 < J := by linarith
  have hhpos : 0 < heightLength (1 - s) η := by linarith
  have hd0 : 0 < M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) := by
    unfold M3.familyLength
    exact mul_pos hhpos (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  refine ⟨M4.bCont J (heightLength (1 - s) η),
    M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η), ?_, ?_, hd0, ?_,
    ?_⟩
  · unfold M4.bCont
    exact mul_nonneg (Real.rpow_nonneg hJp.le _) (Real.rpow_nonneg hhpos.le _)
  · unfold M4.bCont
    have h1 : J ^ (1 / 10 ^ 4 : ℝ) ≤ J := by
      calc J ^ (1 / 10 ^ 4 : ℝ) ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
        _ = J := Real.rpow_one J
    have h2 : heightLength (1 - s) η ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num)
    have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg hhpos.le _) hJp.le
    linarith
  · unfold M3.familyLength M3.baseLengthExp
    have h1 : (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hJs0 hhpos.le) ((div_le_one hhpos).2 hJs) (by norm_num)
    have h2 : J ^ (1 / 10 ^ 8 : ℝ) ≤ (2 * h₀) ^ (1 / 10 ^ 8 : ℝ) := Real.rpow_le_rpow hJp.le hJx (by norm_num)
    have h5 : 0 ≤ (2 * h₀) ^ (1 / 10 ^ 8 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h3 : J ^ (1 / 10 ^ 8 : ℝ) * (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ (1 / 4 : ℝ) ≤
        (2 * h₀) ^ (1 / 10 ^ 8 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hJp.le (1 / 10 ^ 8 : ℝ))
      linarith
    have h4 : max Cd (J ^ (1 / 10 ^ 8 : ℝ) * (heightLength (1 - timeOf J) η / heightLength (1 - s) η) ^ (1 / 4 : ℝ))
        ≤ Cd + (2 * h₀) ^ (1 / 10 ^ 8 : ℝ) := max_le (by linarith) (by linarith)
    exact mul_le_mul hhs h4 ((le_max_left _ _).trans' (by linarith)) (by linarith)
  · rintro G' (rfl | rfl) y z hyz
    · exact block_le_of_test hT₁ hd0 (Or.inl rfl) y z hyz
    · exact block_le_of_test hT₂ hd0 (Or.inr rfl) y z hyz

/-- The size of a resolvent and its exponential block bound. -/
theorem res_facts {cE : ℝ} (hblk : ExpBound cE) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian)
    (hr : IsRangeOne H) {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x, ∑ y, S x y = 1) {s η R h₀ : ℝ} {z : ℂ}
    {g : Λ → ℂ} (hu : IsUnit (shiftedArg H S s z g)) (hR1 : 1 ≤ R) (hRx : R ≤ h₀) (hz : z.im = η) (hη : 0 ≤ η)
    (hs : 0 ≤ 1 - s) (hpos : 0 < 1 - s + η) (hg : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im) (hoff : M4.OffDiagonalBound R H)
    (hhs : heightLength (1 - s) η ≤ 2 * h₀) :
    ‖shiftedResolvent H S s z g‖ ≤ 4 * h₀ ^ 4 ∧ 0 < R ^ 2 * heightLength (1 - s) η ^ 2 ∧
      R ^ 2 * heightLength (1 - s) η ^ 2 ≤ 4 * R ^ 2 * h₀ ^ 2 ∧
      ∀ G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        (G' = shiftedResolvent H S s z g ∨ G' = (shiftedResolvent H S s z g)ᴴ) → ∀ x y : Λ,
        ‖block G' x y‖ ≤ 2 * (R ^ 2 * heightLength (1 - s) η ^ 2) *
          Real.exp (-(cE * supDist x.1 y.1) / (1 + R ^ 2 * (R ^ 2 * heightLength (1 - s) η ^ 2))) := by
  have e2 : heightLength (1 - s) η ^ 2 = (1 - s + η)⁻¹ := by
    rw [← heightLength_sq_inv hpos, inv_inv]
  have hh0 : 0 < heightLength (1 - s) η := Real.rpow_pos_of_pos hpos _
  have h1 := norm_shifted_le_R hH hS0 hS1 hu hR1 hz hη hs hpos hg
  rw [← e2] at h1
  have hR0 : 0 < R := by linarith
  have h3 := pow_le_pow_left₀ hh0.le hhs 2
  have h2 := pow_le_pow_left₀ hR0.le hRx 2
  refine ⟨h1.trans ?_, by positivity, ?_, fun G' hG' x y => hblk Λ M hr S s z g hu hR0.le (by positivity) hoff h1 G' hG' x y⟩
  · calc R ^ 2 * heightLength (1 - s) η ^ 2 ≤ h₀ ^ 2 * (2 * h₀) ^ 2 :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = 4 * h₀ ^ 4 := by ring
  · have := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
    linarith

/-- The Jacobian of the repeated trace equation, from (e) of `M7aInversesClaim`. -/
theorem jac_bound {X K : Matrix Λ Λ ℂ} {S : Matrix Λ Λ ℝ} (hSn : ‖cplx S‖ ≤ 1) {s η ε₂ C : ℝ} (hK : matOpNorm K ≤ C)
    (hX : matOpNorm (X - K) ≤ ε₂ * heightLength (1 - s) η ^ 2) (hh : 0 < heightLength (1 - s) η) (hε1 : ε₂ ≤ 1)
    (hs0 : 0 ≤ 1 - s) (hs1 : 1 - s ≤ 1) (hτh : (1 - s) * heightLength (1 - s) η ^ 2 ≤ 1) (hC : 0 ≤ C)
    (hJe : (heightLength (1 - s) η ^ 2)⁻¹ * matOpNorm (X - K) ≤ ε₂ →
      IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) ∧ matOpNorm (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))⁻¹ ≤ 2) :
    InvBound (2 * C + 5) (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) := by
  have hX' : (heightLength (1 - s) η ^ 2)⁻¹ * matOpNorm (X - K) ≤ ε₂ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hu, hinv⟩ := hJe hX'
  exact ⟨hu, (norm_jac_le hSn hK hh hX' hε1 hs0 hs1 hτh).trans (by linarith), hinv.trans (by linarith)⟩

end QD.ContinuationLocal
