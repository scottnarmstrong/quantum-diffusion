module

public import QD.Statements.M9.M9ProfileproductClaim
public import QD.Lib.Walk

/-!
# Proof of claim `M9ProfileproductClaim` (proof of Lemma 14.17)

The longer of the two distances `|x - u|, |u - y|` is at least half of `|x - y|`, and the profile at half the distance is at most
`2^{1/2} 2^{q/2}` times the profile at the full distance.
-/

public section

namespace QD.M9ProfileproductClaim

/-- The profile is nonnegative. -/
lemma profile_nonneg' {Cpr q J : ℝ} (hK : 0 ≤ Cpr * q * J) (x y : Fin 3 → ℤ) : 0 ≤ profile Cpr q J x y := by
  have hd : (0 : ℝ) ≤ supDist x y := Nat.cast_nonneg _
  unfold profile
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by have := div_nonneg hd hK; linarith) _)

/-- If `|x - y| ≤ 2 |a - b|` then `p_J(a,b) ≤ 2^{1/2} 2^{q/2} p_J(x,y)`. -/
lemma profile_le_of_dist_le_two {Cpr q J : ℝ} (hK : 0 ≤ Cpr * q * J) (hq : 0 ≤ q) {a b x y : Fin 3 → ℤ}
    (h : (supDist x y : ℝ) ≤ 2 * supDist a b) :
    profile Cpr q J a b ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2) * profile Cpr q J x y := by
  set D : ℝ := (supDist x y : ℝ)
  set d : ℝ := (supDist a b : ℝ)
  set K : ℝ := Cpr * q * J
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hdK : 0 ≤ d / K := div_nonneg hd hK
  have hDK : D / K ≤ 2 * (d / K) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hK
  have h1 : (2 * (1 + d)) ^ (-(1 / 2 : ℝ)) ≤ (1 + D) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h2 : (2 * (1 + d / K)) ^ (-(q / 2)) ≤ (1 + D / K) ^ (-(q / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [div_nonneg hD hK]) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_neg (by norm_num)] at h1
  rw [Real.mul_rpow (by norm_num) (by linarith), Real.rpow_neg (by norm_num)] at h2
  have e1 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have e2 : (0 : ℝ) < (2 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have f1 : (1 + d) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + D) ^ (-(1 / 2 : ℝ)) := by
    rw [← inv_mul_le_iff₀ e1]; exact h1
  have f2 : (1 + d / K) ^ (-(q / 2)) ≤ (2 : ℝ) ^ (q / 2) * (1 + D / K) ^ (-(q / 2)) := by
    rw [← inv_mul_le_iff₀ e2]; exact h2
  have g1 : 0 ≤ (1 + d / K) ^ (-(q / 2)) := Real.rpow_nonneg (by linarith) _
  have g2 : 0 ≤ (1 + D) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  change (1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / K) ^ (-(q / 2)) ≤
    (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2) * ((1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / K) ^ (-(q / 2)))
  calc (1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / K) ^ (-(q / 2))
      ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 + D) ^ (-(1 / 2 : ℝ))) * ((2 : ℝ) ^ (q / 2) * (1 + D / K) ^ (-(q / 2))) :=
        mul_le_mul f1 f2 g1 (mul_nonneg e1.le g2)
    _ = _ := by ring

theorem proof : QD.M9ProfileproductClaim.Stmt := by
  intro Cpr q hC hq
  refine ⟨(2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2), fun J hJ x u y => ?_⟩
  have hK : 0 ≤ Cpr * q * J := mul_nonneg (mul_nonneg hC.le hq) hJ.le
  have tri : (supDist x y : ℝ) ≤ supDist x u + supDist u y := by
    exact_mod_cast QD.Lib.Walk.supDist_triangle x u y
  have pxu := profile_nonneg' hK x u
  have puy := profile_nonneg' hK u y
  have pxy := profile_nonneg' hK x y
  have hc : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  rcases le_total (supDist u y : ℝ) (supDist x u) with hle | hle
  · have hb := profile_le_of_dist_le_two hK hq (a := x) (b := u) (x := x) (y := y) (by linarith)
    calc profile Cpr q J x u * profile Cpr q J u y
        ≤ (2 ^ (1 / 2 : ℝ) * 2 ^ (q / 2) * profile Cpr q J x y) * profile Cpr q J u y :=
          mul_le_mul_of_nonneg_right hb puy
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (show profile Cpr q J u y ≤ profile Cpr q J x u + profile Cpr q J u y by
            linarith) (mul_nonneg hc pxy)
          linarith
  · have hb := profile_le_of_dist_le_two hK hq (a := u) (b := y) (x := x) (y := y) (by linarith)
    calc profile Cpr q J x u * profile Cpr q J u y
        ≤ profile Cpr q J x u * (2 ^ (1 / 2 : ℝ) * 2 ^ (q / 2) * profile Cpr q J x y) :=
          mul_le_mul_of_nonneg_left hb pxu
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (show profile Cpr q J x u ≤ profile Cpr q J x u + profile Cpr q J u y by
            linarith) (mul_nonneg hc pxy)
          linarith

end QD.M9ProfileproductClaim
