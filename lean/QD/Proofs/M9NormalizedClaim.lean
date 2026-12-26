module

public import QD.Statements.M9.M9NormalizedClaim
public import QD.Statements.M1.WalkScalarClaim
import QD.Lib.BulkInterval
import QD.Lib.SchurComplement
import QD.Lib.Semicircle

/-!
# Proof of `M9NormalizedClaim` (§14.3)

`E_* + iη_* = z_*/√s_J` with `z_* = E + iJ^{-10} + J^{-2} msc(E + iJ^{-10})` and `msc` bounded in the bulk (`WalkScalarClaim`,
on an interval slightly larger than `I_sym`, which contains `I_j` for large `M`). The series defining the enlargement of `I_j`
converges for every `B > 1` by Bernoulli's inequality.
-/

public section

open Filter
open scoped Matrix

namespace QD.M9NormalizedClaim

/-- Bernoulli: `J_{j+1+i}^{-2} ≤ exp(-2M^{0.9}) exp(-2M^{0.9}(B-1))^{i+1}` for `B ≥ 1`. -/
private lemma lengthJ_sq_le {M : ℕ} {B : ℝ} (hB : 1 ≤ B) (j i : ℕ) :
    lengthJ M B (j + 1 + i) ^ (-2 : ℝ) ≤
      Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp) * Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1)) ^ (i + 1) := by
  have hm : 0 ≤ (M : ℝ) ^ Numbers.lengthExp := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hbern : 1 + ((i + 1 : ℕ) : ℝ) * (B - 1) ≤ B ^ (j + 1 + i) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ B - 1 by linarith) (i + 1)
    rw [add_sub_cancel] at h1
    exact h1.trans (pow_le_pow_right₀ hB (by omega))
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, ← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linear_combination 2 * (mul_le_mul_of_nonneg_left hbern hm)

private lemma summable_lengthJ_sq {M : ℕ} {B : ℝ} (hB : 1 ≤ B) (j : ℕ)
    (hr : Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1)) ≤ 1 / 2) :
    Summable (fun i : ℕ => lengthJ M B (j + 1 + i) ^ (-2 : ℝ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1))).le
    (hr.trans_lt (by norm_num))
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg ?_ _) (fun i => lengthJ_sq_le hB j i)
    (((summable_nat_add_iff 1).2 hg).mul_left _)
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
  exact (Real.exp_pos _).le

/-- The enlargement of `I_j` is at most `C_bulk exp(-2M^{0.9})` for large `M`, for every `B > 1`. -/
private lemma bulkEnlargement_le_exp {M : ℕ} {B Cbulk : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ Cbulk) (j : ℕ)
    (hr : Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1)) ≤ 1 / 2) :
    bulkEnlargement M B Cbulk j ≤ Cbulk * Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp) := by
  set u := Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp) with hu
  set r := Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1)) with hr'
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := hr.trans_lt (by norm_num)
  have hg : Summable (fun i : ℕ => u * r ^ (i + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0 hr1)).mul_left u
  refine mul_le_mul_of_nonneg_left
    (((summable_lengthJ_sq hB j hr).tsum_le_tsum (fun i => lengthJ_sq_le hB j i) hg).trans ?_) hC
  have hsum : ∑' i : ℕ, r ^ (i + 1) ≤ 1 := by
    simp only [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsum

/-- The enlargement at an earlier level `i < j` exceeds that at level `j` by at least `C_bulk J_j^{-2}`. -/
private lemma bulkEnlargement_add_le {M : ℕ} {B Cbulk : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ Cbulk) {i j : ℕ} (hij : i < j)
    (hr : Real.exp (-2 * (M : ℝ) ^ Numbers.lengthExp * (B - 1)) ≤ 1 / 2) :
    bulkEnlargement M B Cbulk j + Cbulk * lengthJ M B j ^ (-2 : ℝ) ≤ bulkEnlargement M B Cbulk i := by
  have hsplit := (summable_lengthJ_sq hB i hr).sum_add_tsum_nat_add (j - i)
  have htail : (∑' n : ℕ, lengthJ M B (i + 1 + (n + (j - i))) ^ (-2 : ℝ)) =
      ∑' n : ℕ, lengthJ M B (j + 1 + n) ^ (-2 : ℝ) :=
    tsum_congr fun n => by rw [show i + 1 + (n + (j - i)) = j + 1 + n by omega]
  have hterm : lengthJ M B j ^ (-2 : ℝ) ≤ ∑ n ∈ Finset.range (j - i), lengthJ M B (i + 1 + n) ^ (-2 : ℝ) := by
    have h := Finset.single_le_sum (f := fun n => lengthJ M B (i + 1 + n) ^ (-2 : ℝ))
      (s := Finset.range (j - i)) (fun n _ => Real.rpow_nonneg (by
        rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
        exact (Real.exp_pos _).le) _) (Finset.mem_range.2 (show j - i - 1 < j - i by omega))
    rwa [show i + 1 + (j - i - 1) = j by omega] at h
  rw [bulkEnlargement, bulkEnlargement, ← mul_add, ← hsplit, htail, add_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- The real and imaginary parts of `z_*/√s_J` for `msc = m`, `‖m‖ ≤ 1`, `c ≤ Im m`. -/
private lemma shift_bounds {J E c : ℝ} {m : ℂ} (hJ : 1 ≤ J) (hτ : J ^ (-2 : ℝ) ≤ 1 / 2) (hE : |E| ≤ 2) (hm : ‖m‖ ≤ 1)
    (hc : 0 ≤ c) (hcm : c ≤ m.im)
    (hw : scalarShift J E = (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) + ((J ^ (-2 : ℝ) : ℝ) : ℂ) * m) :
    |(normalizedShift J E).re - E| ≤ 6 * J ^ (-2 : ℝ) ∧ c * J ^ (-2 : ℝ) ≤ (normalizedShift J E).im ∧
      (normalizedShift J E).im ≤ 4 * J ^ (-2 : ℝ) := by
  have hτ0 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h100 : 0 ≤ J ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h10 : J ^ (-10 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by norm_num)
  set s := √(timeOf J) with hs
  have ht0 : 0 ≤ timeOf J := by
    unfold timeOf
    linarith
  have hs2 : s ^ 2 = 1 - J ^ (-2 : ℝ) := Real.sq_sqrt ht0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by nlinarith
  have hshalf : 1 / 2 ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have hre : (normalizedShift J E).re = (E + J ^ (-2 : ℝ) * m.re) / s := by
    rw [normalizedShift, Complex.div_ofReal_re, hw, ← hs]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero,
      Complex.re_ofReal_mul]
  have him : (normalizedShift J E).im = (J ^ (-10 : ℝ) + J ^ (-2 : ℝ) * m.im) / s := by
    rw [normalizedShift, Complex.div_ofReal_im, hw, ← hs]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add,
      Complex.im_ofReal_mul]
  have hmre : |m.re| ≤ 1 := (Complex.abs_re_le_norm m).trans hm
  have hmim : m.im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm m).trans hm)
  refine ⟨?_, ?_, ?_⟩
  · have hnum : |E * (1 - s) + J ^ (-2 : ℝ) * m.re| ≤ 3 * J ^ (-2 : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      have h1 : |E * (1 - s)| ≤ 2 * J ^ (-2 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - s by linarith)]
        exact mul_le_mul hE (by nlinarith) (by linarith) zero_le_two
      have h2 : |J ^ (-2 : ℝ) * m.re| ≤ J ^ (-2 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hτ0]
        exact mul_le_of_le_one_right hτ0 hmre
      linarith
    have heq : (E + J ^ (-2 : ℝ) * m.re) / s - E = (E * (1 - s) + J ^ (-2 : ℝ) * m.re) / s := by
      field_simp
      ring
    rw [hre, heq, abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
    nlinarith
  · rw [him, le_div_iff₀ hspos]
    have h1 : c * J ^ (-2 : ℝ) * s ≤ c * J ^ (-2 : ℝ) := mul_le_of_le_one_right (mul_nonneg hc hτ0) hs1
    nlinarith [mul_le_mul_of_nonneg_left hcm hτ0]
  · rw [him, div_le_iff₀ hspos]
    nlinarith [mul_le_mul_of_nonneg_left hmim hτ0]

/-- `G⁰ = s^{-1/2} (s^{-1/2} H - z_*/√s)⁻¹`. -/
private lemma resolvent_rescale {J E : ℝ} (hs : 0 < √(timeOf J)) (hw : 0 < (scalarShift J E).im)
    {Λ : Finset (Fin 3 → ℤ)} {M' : ℕ} {H : Matrix (Λ × Fin M') (Λ × Fin M') ℂ} (hH : H.IsHermitian) :
    scalarResolvent J E H = (((√(timeOf J))⁻¹ : ℝ) : ℂ) •
      matResolvent ((((√(timeOf J))⁻¹ : ℝ) : ℂ) • H) (normalizedShift J E) := by
  set k : ℂ := (((√(timeOf J))⁻¹ : ℝ) : ℂ) with hk
  have hk0 : k ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hs.ne')
  have : Invertible k := invertibleOfNonzero hk0
  have hA : IsUnit (H - scalarShift J E • (1 : Matrix (Λ × Fin M') (Λ × Fin M') ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hH hw)
  have hz : normalizedShift J E = k * scalarShift J E := by
    rw [normalizedShift, hk, Complex.ofReal_inv, div_eq_inv_mul]
  have hsub : k • H - normalizedShift J E • (1 : Matrix (Λ × Fin M') (Λ × Fin M') ℂ) =
      k • (H - scalarShift J E • 1) := by
    rw [hz, smul_sub, smul_smul]
  rw [scalarResolvent, matResolvent, matResolvent, hsub, Matrix.inv_smul _ k hA, smul_smul, mul_invOf_self, one_smul]

/-- **`M9NormalizedClaim`** (§14.3). -/
theorem proof : QD.WalkScalarClaim.Stmt → QD.M9NormalizedClaim.Stmt := by
  intro hwalk a b ha hab hb
  set A : ℝ := max |a| |b| with hAdef
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hAmem : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set A' : ℝ := 3 / 2 + A / 4 with hA'
  have hA'2 : A' < 2 := by linarith
  obtain ⟨c, _, hc, _, hone, _⟩ := hwalk (-A') A' (by linarith) (by linarith) hA'2
  refine ⟨6, c, 4, hc, fun Cbulk hC B hB => ?_⟩
  have hC0 : 0 ≤ Cbulk := by linarith
  have hm : Tendsto (fun M : ℕ => (M : ℝ) ^ Numbers.lengthExp) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [Numbers.lengthExp])).comp tendsto_natCast_atTop_atTop
  have hm2 : Tendsto (fun M : ℕ => -2 * (M : ℝ) ^ Numbers.lengthExp) atTop atBot :=
    hm.const_mul_atTop_of_neg (by norm_num)
  have hu := Real.tendsto_exp_atBot.comp hm2
  have hr := Real.tendsto_exp_atBot.comp (hm2.atBot_mul_const (show 0 < B - 1 by linarith))
  have hδ : 0 < min (1 / 2) ((2 - A) / (4 * (Cbulk + 1))) :=
    lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((hu.eventually_le_const hδ).and (hr.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨M₀, fun M hM j _ => ?_⟩
  intro J E hE z
  obtain ⟨hu', hr'⟩ := hM₀ M hM
  simp only [Function.comp_apply] at hu' hr'
  have hJdef : J = lengthJ M B j := rfl
  have hJ1 : 1 ≤ J := (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans
    (QD.Lib.BulkInterval.lengthJ_zero_le hB.le j)
  have hτ : J ^ (-2 : ℝ) ≤ 1 / 2 := by
    refine le_trans ?_ (hu'.trans (min_le_left _ _))
    rw [show (-2 : ℝ) * (M : ℝ) ^ Numbers.lengthExp = (M : ℝ) ^ Numbers.lengthExp * (-2) by ring, Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (QD.Lib.BulkInterval.lengthJ_zero_le hB.le j) (by norm_num)
  have henl : bulkEnlargement M B Cbulk j ≤ (2 - A) / 4 := by
    refine (bulkEnlargement_le_exp hB.le hC0 j hr').trans ?_
    have h1 := (le_div_iff₀ (show 0 < 4 * (Cbulk + 1) by linarith)).1 (hu'.trans (min_le_right _ _))
    have h2 := (Real.exp_pos (-2 * (M : ℝ) ^ Numbers.lengthExp)).le
    linarith
  have hEA : |E| ≤ A' := by
    have h := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hAmem hE
    linarith
  set η : ℝ := J ^ (-10 : ℝ) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h := hone E η (abs_le.1 hEA) hη0.le hη1 true
  simp only [↓reduceIte, hη0] at h
  obtain ⟨hcm, _, _, hm1⟩ := h
  have hmpos : 0 < (scStieltjes ⟨E, η⟩).im :=
    (QD.Lib.Semicircle.param_root (hEA.trans_lt hA'2) hη0.le true ⟨E, η⟩ (scStieltjes ⟨E, η⟩) rfl
      (by simp only [hη0, ↓reduceIte])).2.2.2
  rw [abs_of_pos hmpos] at hcm
  have hpt : (E : ℂ) + Complex.I * ((η : ℝ) : ℂ) = ⟨E, η⟩ := by
    rw [mul_comm]
    exact (Complex.mk_eq_add_mul_I E η).symm
  have hw : scalarShift J E = (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) +
      ((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes ⟨E, η⟩ := by
    rw [scalarShift, ← hη, hpt]
  obtain ⟨hre, hlow, hup⟩ := shift_bounds hJ1 hτ (hEA.trans hA'2.le) hm1 hc.le hcm hw
  have hτ0 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hre' : |z.re - E| ≤ Cbulk * J ^ (-2 : ℝ) := hre.trans (mul_le_mul_of_nonneg_right hC hτ0)
  refine ⟨hre', hlow, hup, fun i hi => ?_, fun Λ M' H hH => ?_⟩
  · have hstep := bulkEnlargement_add_le hB.le hC0 hi hr'
    rw [← hJdef] at hstep
    obtain ⟨h1, h2⟩ := hE
    obtain ⟨h3, h4⟩ := abs_le.1 hre'
    exact ⟨by linarith, by linarith⟩
  · have hs : 0 < √(timeOf J) := Real.sqrt_pos.2 (by
      unfold timeOf
      linarith)
    have hwim : 0 < (scalarShift J E).im := by
      rw [hw]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add,
        Complex.im_ofReal_mul]
      exact add_pos_of_pos_of_nonneg hη0 (mul_nonneg hτ0 hmpos.le)
    exact resolvent_rescale hs hwim hH

end QD.M9NormalizedClaim
