module

public import QD.Proofs.PResponse.Large
public import QD.Lib.LengthLarge
public import QD.Lib.RpowEventually

/-!
# Proposition 17.1: the conditions on `J` for all large `M`

`JFacts`: the finitely many size conditions on the length `J` used by the constants (each of the form `K J^a ≤ J^b`, `a < b`,
or a logarithmic or exponential comparison); `ev_jfacts`: they hold at every level `J = J_j` once `M` is large.
-/

@[expose] public section

open Filter

namespace QD.PResponse

/-- The size conditions on `J`. -/
def JFacts (J J₀ ν νh v₀ c C12 cE kk lo hi Aκ Am q B ν₀ X : ℝ) : Prop :=
  18 ≤ J ∧ J₀ ≤ J ∧ 3 / 2 * J ^ (2 * ν) ≤ J ^ (0.005 : ℝ) ∧ 3 / (2 * v₀) * J ^ ν ≤ J ^ νh ∧
    J ^ (-10 : ℝ) ≤ (lo + 2) / 2 ∧ J ^ (-10 : ℝ) ≤ (2 - hi) / 2 ∧ 3 / v₀ * J ^ (-698 : ℝ) ≤ J ^ (-c) ∧
    4 * C12 * J ^ (-5 : ℝ) ≤ J ^ (0 : ℝ) ∧ 4 * cE * J ^ (-(3 * c)) ≤ J ^ (0 : ℝ) ∧ 4 * kk * J ^ (-2 : ℝ) ≤ J ^ (0 : ℝ) ∧
    J ^ (-399 : ℝ) ≤ Aκ - Am ∧ J ^ (-399 : ℝ) ≤ √q ∧
    16 * (J ^ (-399 : ℝ) / (2 * √q)) * J ^ (2 : ℝ) * kk ≤ 1 / 2 ∧
    Real.log 3 + 800 * B * Real.log J ≤ J ^ ν₀ ∧ J ^ (200 * B * X) * Real.exp (-(J ^ (0.00003 : ℝ))) ≤ 1

lemma ev_le_of_mul {K a : ℝ} (hK : 0 < K) (ha : a < 0) : ∀ᶠ J : ℝ in atTop, J ^ a ≤ K := by
  filter_upwards [QD.Lib.RpowEventually.eventually_const_mul_rpow_lt K⁻¹ ha one_pos, eventually_gt_atTop 0]
    with J hJ hJ0
  have := mul_le_mul_of_nonneg_left hJ.le hK.le
  rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul, mul_one] at this

theorem ev_jfacts {B : ℝ} (hB : 1 ≤ B) (J₀ : ℝ) {ν νh v₀ c C12 cE kk lo hi Aκ Am q ν₀ X : ℝ} (hν5 : 2 * ν < 0.005)
    (hνh : ν < νh) (hc : 0 < c) (hc698 : c < 698) (hlo : -2 < lo) (hhi : hi < 2) (hAm : Am < Aκ) (hq : 0 < q)
    (hν₀ : 0 < ν₀) :
    ∀ᶠ M : ℕ in atTop, ∀ j, JFacts (lengthJ M B j) J₀ ν νh v₀ c C12 cE kk lo hi Aκ Am q B ν₀ X := by
  refine QD.Lib.LengthLarge.eventually_forall_lengthJ
    (P := fun J => JFacts J J₀ ν νh v₀ c C12 cE kk lo hi Aκ Am q B ν₀ X) hB ?_
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have ev_mul_rpow_le : ∀ (K : ℝ) {a b : ℝ}, a < b → ∀ᶠ J : ℝ in atTop, K * J ^ a ≤ J ^ b := fun K a b h =>
    (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow K h one_pos).mono fun x hx => by
      rw [one_mul] at hx; exact hx.le
  have h13 : ∀ᶠ J : ℝ in atTop, 16 * (J ^ (-399 : ℝ) / (2 * √q)) * J ^ (2 : ℝ) * kk ≤ 1 / 2 := by
    filter_upwards [ev_mul_rpow_le (2 * (16 / (2 * √q) * kk)) (by norm_num : (-397 : ℝ) < 0), eventually_gt_atTop 0]
      with J hJ hJ0
    rw [Real.rpow_zero] at hJ
    have e : 16 * (J ^ (-399 : ℝ) / (2 * √q)) * J ^ (2 : ℝ) * kk = 16 / (2 * √q) * kk * (J ^ (-399 : ℝ) * J ^ (2 : ℝ)) := by
      ring
    rw [e, ← Real.rpow_add hJ0]
    norm_num at hJ ⊢
    linarith
  have h14 : ∀ᶠ J : ℝ in atTop, Real.log 3 + 800 * B * Real.log J ≤ J ^ ν₀ := by
    filter_upwards [QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (Real.log 3 + 800 * B) hν₀,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with J hJ hl
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith
  have h5 := ev_le_of_mul (K := (lo + 2) / 2) (by linarith) (by norm_num : (-10 : ℝ) < 0)
  have h6 := ev_le_of_mul (K := (2 - hi) / 2) (by linarith) (by norm_num : (-10 : ℝ) < 0)
  have h11 := ev_le_of_mul (K := Aκ - Am) (by linarith) (by norm_num : (-399 : ℝ) < 0)
  have h12 := ev_le_of_mul (K := √q) hsq (by norm_num : (-399 : ℝ) < 0)
  filter_upwards [eventually_ge_atTop 18, eventually_ge_atTop J₀,
    ev_mul_rpow_le (3 / 2) (by linarith : 2 * ν < 0.005), ev_mul_rpow_le (3 / (2 * v₀)) hνh, h5, h6,
    ev_mul_rpow_le (3 / v₀) (by linarith : (-698 : ℝ) < -c), ev_mul_rpow_le (4 * C12) (by norm_num : (-5 : ℝ) < 0),
    ev_mul_rpow_le (4 * cE) (by linarith : -(3 * c) < 0), ev_mul_rpow_le (4 * kk) (by norm_num : (-2 : ℝ) < 0), h11, h12,
    h13, h14, ev_rpow_mul_exp_le (200 * B * X)] with J f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩

end QD.PResponse
