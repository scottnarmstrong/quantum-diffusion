module

public import QD.Statements.M5.M5Groups
public import QD.Proofs.M5Groups.Induction
public import QD.Proofs.M5Groups.Logs

/-!
# Proof of Lemma 9.6: inverse moments of polynomials of groups of Gaussians

Following proof of Lemma 9.6, with Carbery–Wright (`QD.CarberyWright.Stmt`) as the hypothesis:

1. `QD.M5Groups.lintegral_rpow_neg_le_one`: one group, `𝔼|P|^{-a} ≤ K₁ (𝔼|P|²)^{-a/2}` for `deg P ≤ 2` (Carbery–Wright for
   the real or imaginary part of larger second moment, then the layer-cake formula).
2. `QD.M5Groups.exists_decomp`: the second moment in the first group is `∑ j |p_j|²` for polynomials `p_j` of the other
   groups (diagonalizing the Gram matrix of the monomials of the first group).
3. `QD.M5Groups.lintegral_rpow_neg_le_groups`: induction on the groups with convexity of `u ↦ u^{-a/2}`.
4. `QD.M5Groups.log_bounds`: the logarithmic moments by Jensen (`log x ≤ x - 1`) for `|p|²` and for `|p|^{-a}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace QD.M5Groups

theorem proof : QD.CarberyWright.Stmt → QD.M5Groups.Stmt := by
  intro h a ha0 ha
  have ha' : a < 1 / 2 := by linarith
  have hK1 : 1 ≤ oneConst h a := one_le_oneConst h ha'
  have hlogK : 0 ≤ Real.log (oneConst h a) := Real.log_nonneg hK1
  have hCa : Real.log (oneConst h a) / a ≤ oneConst h a + Real.log (oneConst h a) / a + 1 := by linarith
  refine ⟨oneConst h a + Real.log (oneConst h a) / a + 1, by positivity, ?_⟩
  intro κ _ _ q grp p hp hdeg
  have hbound := lintegral_rpow_neg_le_groups h ha0 ha' grp Finset.univ p hdeg (fun _ _ _ _ => by simp)
  rw [Finset.card_univ, Fintype.card_fin] at hbound
  have hpos := gaussPolyNorm_pos hp
  have hnorm : gaussPolyNorm p = ENNReal.ofReal (m2 p) ^ (1 / 2 : ℝ) := by
    rw [gaussPolyNorm]
    congr 1
    exact lintegral_enorm_sq_eq p
  have hm2pos : 0 < m2 p := by
    by_contra h0
    push Not at h0
    rw [hnorm, le_antisymm h0 (m2_nonneg p), ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at hpos
    exact lt_irrefl _ hpos
  have hreal : (gaussPolyNorm p).toReal = √(m2 p) := by
    rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (m2_nonneg p) (by norm_num), ENNReal.toReal_ofReal (by positivity),
      Real.sqrt_eq_rpow]
  have hlogs := log_bounds ha0 hm2pos (pow_pos (by linarith) q) hbound
  refine ⟨hpos, gaussPolyNorm_lt_top p, ?_, hlogs.1, ?_, ?_⟩
  · refine hbound.trans ?_
    rw [hnorm, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * -a = -(a / 2) by ring]
    gcongr
    linarith [div_nonneg hlogK ha0.le]
  · rw [hreal]
    refine le_trans ?_ hlogs.2.1
    rw [Real.log_pow, mul_div_assoc]
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  · rw [hreal]
    exact hlogs.2.2

end QD.M5Groups
