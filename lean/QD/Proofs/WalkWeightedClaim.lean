module

public import QD.Statements.M1.M1Oscillation
public import QD.Statements.M1.M1Walk
public import QD.Statements.M1.WalkWeightedClaim
public import QD.Lib.RowCombination
public import QD.Lib.SupDist

/-!
# Proof of `WalkWeightedClaim`: (5.18)

§5.3. Subtract the row at `x` from every row:
`∑_y u_y e_yᵗ K = (∑_y u_y) e_xᵗ K + ∑_y u_y (e_y - e_x)ᵗ K`; bound the first term by (5.12) (Lemma 5.5) and the
others by (5.16) (Lemma 5.6).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.WalkWeightedClaim

theorem proof : QD.M1Oscillation.Stmt → QD.M1Walk.Stmt → QD.WalkWeightedClaim.Stmt := by
  intro hO hW cstar hc0 hc1 A hA
  obtain ⟨ϑ, hϑ0, hϑ, hO⟩ := hO cstar hc0 hc1 A hA
  refine ⟨ϑ, hϑ0, hϑ, ?_⟩
  intro a b ha hab hb C₀ hC₀
  obtain ⟨C₁, hC₁, hO⟩ := hO a b ha hab hb C₀ hC₀
  obtain ⟨C₂, c, -, -, _, hMW⟩ := hW cstar hc0 hc1 a b ha hab hb A hA C₀ hC₀
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro Λ lo hi n hlo hΛ hside hasp cf hcf hdeg E η hE hη0 hη1 s hs0 hs1 hτ S m₁ m₂ K h hh x u
  have hcol : ∀ y z : Λ, √(∑ w, ‖K w y‖ ^ 2) + √(∑ w, ‖K z w‖ ^ 2) ≤ C₂ * √h := by
    have h1 := (hMW Λ lo hi n hlo hΛ hside hasp cf hcf hdeg).2.2.2.2 E E η hE hE hη0 hη1 true false s hs0 hs1 hτ
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1
    exact fun y z => (h1 hh).2.2.1 z y
  have hosc := hO Λ lo hi n hlo hΛ hside hasp cf hcf hdeg E η hE hη0 hη1 s hs0 hs1 hτ hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hτ _
  have hx : QD.vecNorm2 (K x) ≤ max C₁ C₂ * √h :=
    ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hcol x x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hy : ∀ y, QD.vecNorm2 (K y - K x) ≤
      max C₁ C₂ * √h * (h ^ (-ϑ) * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ) := by
    intro y
    have h1 : QD.vecNorm2 (K y - K x) ≤ C₁ * √h * min 1 (((1 + (supDist y.1 x.1 : ℝ)) / h) ^ ϑ) := hosc y x
    have h2 : ((1 + (supDist x.1 y.1 : ℝ)) / h) ^ ϑ = h ^ (-ϑ) * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ := by
      rw [Real.div_rpow (by positivity) hh0.le, Real.rpow_neg hh0.le, div_eq_inv_mul]
    rw [QD.Lib.SupDist.supDist_comm y.1] at h1
    rw [← h2]
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      (min_le_right _ _) (le_min zero_le_one (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (le_max_of_le_left hC₁.le) (Real.sqrt_nonneg _)))
  have hdec : (fun w => ∑ y, u y * K y w) = (∑ y, u y) • K x + ∑ y, u y • (K y - K x) := by
    ext w
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  change QD.vecNorm2 (fun w => ∑ y, u y * K y w) ≤ _
  rw [hdec]
  refine (QD.Lib.L1Shells.vecNorm2_add_le _ _).trans ?_
  rw [QD.Lib.L1Shells.vecNorm2_smul]
  have h3 : QD.vecNorm2 (∑ y, u y • (K y - K x)) ≤
      max C₁ C₂ * √h * (h ^ (-ϑ) * ∑ y, ‖u y‖ * (1 + (supDist x.1 y.1 : ℝ)) ^ ϑ) := by
    refine (QD.Lib.RowCombination.vecNorm2_combination_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    exact (mul_le_mul_of_nonneg_left (hy y) (norm_nonneg _)).trans_eq (by ring)
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) h3).trans_eq ?_
  ring

end QD.WalkWeightedClaim
