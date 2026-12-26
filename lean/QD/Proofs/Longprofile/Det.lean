module

public import QD.Defs.M4.Setting
public import QD.Proofs.Longprofile.Estimates
public import QD.Lib.HeightStart

/-!
# The deterministic profile bound of Proposition 11.6

On a path on which the branches exist, the initial crude bound, the block changes and the block tests give (11.17)
at every time with `h ≥ J^40` (proof of Proposition 11.6).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace QD.Longprofile

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The time at which the length equals `r`, for `h(s_J) ≤ r < h(s₂)` (proof of Proposition 11.6, "the earlier time of
length `r'`"). -/
lemma exists_time_of_length {J η r : ℝ} {sJ s₂ : ℝ≥0} (hJ0 : 0 < J) (hsJ : (sJ : ℝ) = timeOf J) (hη : 0 ≤ η)
    (hpos : 0 < 1 - (s₂ : ℝ) + η) (hJr : J ≤ r) (hr : r < heightLength (1 - s₂) η) :
    ∃ s : ℝ≥0, sJ ≤ s ∧ s ≤ s₂ ∧ heightLength (1 - s) η = r := by
  have hr0 : 0 < r := hJ0.trans_le hJr
  set t : ℝ := 1 + η - (r ^ 2)⁻¹ with ht
  have hJ2 : J ^ (-2 : ℝ) = (J ^ 2)⁻¹ := by
    rw [Real.rpow_neg hJ0.le, Real.rpow_two]
  have h1 : (sJ : ℝ) ≤ t := by
    have : (r ^ 2)⁻¹ ≤ (J ^ 2)⁻¹ := inv_anti₀ (pow_pos hJ0 _) (pow_le_pow_left₀ hJ0.le hJr 2)
    rw [hsJ, timeOf, hJ2, ht]
    linarith
  have h2 : t ≤ s₂ := by
    have h3 : r ^ 2 < (1 - (s₂ : ℝ) + η)⁻¹ := by
      rw [← Lib.HeightLength.heightLength_sq hpos]
      exact pow_lt_pow_left₀ hr hr0.le two_ne_zero
    have := (lt_inv_comm₀ (pow_pos hr0 _) hpos).1 h3
    rw [ht]
    linarith
  have h0 : 0 ≤ t := sJ.2.trans h1
  refine ⟨t.toNNReal, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact h1
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; exact h2
  · rw [Real.coe_toNNReal _ h0, heightLength, show 1 - t + η = (r ^ 2)⁻¹ by rw [ht]; ring,
      Real.inv_rpow (sq_nonneg r), Real.rpow_neg (sq_nonneg r), inv_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le]

/-- (11.17) on one path: the branches `g` exist, `g₀` is the initial one, `R ≤ J` bounds the initial crude bound,
and the block changes and the tests of the further family `(q, C_fam)` hold. -/
theorem profile_bound {S : Matrix Λ Λ ℝ} {U : List ℂ} {n qStar q₀ q₁ q : ℕ} {Cpr J η Cd Cf R : ℝ} {sJ sF : ℝ≥0}
    {further : List (ℕ × ℝ)} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (g₀ : ℂ → Λ → ℂ)
    (hCpr : 1 ≤ Cpr) (hq₁ : 1 ≤ q₁) (hqq : q₁ + 2 ≤ 2 * q) (hF : (q, Cf) ∈ further) (hCf : 1 ≤ Cf) (hJ2 : 2 ≤ J)
    (hJbig : 2 * Cf ^ q * 2 ^ (q₁ + 1) ≤ J) (hη : 0 ≤ η) (hsJ : (sJ : ℝ) = timeOf J)
    (hpos : ∀ s : ℝ≥0, s ≤ sF → 0 < 1 - (s : ℝ) + η) (hR : R ≤ J)
    (hex : ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H s) S s z g)
    (h₀ : ∀ z ∈ U, M4.IsStabilityBranch (H sJ) S sJ z (g₀ z))
    (hcrude : ∀ z ∈ U, ∀ x y : Λ,
      matOpNorm (block (shiftedResolvent (H sJ) S sJ z (g₀ z)) x y) ≤ R * profile Cpr q₀ J x.1 y.1)
    (hR0 : 0 ≤ R)
    (hblock : ∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
      (∀ z ∈ U, M4.IsStabilityBranch (H s₁) S s₁ z (g₁ z)) →
      (∀ z ∈ U, M4.IsStabilityBranch (H s₂) S s₂ z (g₂ z)) → ∀ z ∈ U, ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z) - shiftedResolvent (H s₁) S s₁ z (g₁ z)) x y) ≤
          J ^ (0.00004 : ℝ) * heightLength (1 - s₁) η ^ (-(1 / 2 : ℝ)) ∧
        matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z) - shiftedResolvent (H s₁) S s₁ z (g₁ z)) x y) ≤
          J ^ (-(1 / 4 : ℝ)))
    (htest : ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch (H s) S s z (gs z)) →
      ∀ z ∈ U, M4.ContinuationTests 1 S (g₀ z) (shiftedResolvent (H sJ) S sJ z (g₀ z))
        (shiftedResolvent (H s) S s z (gs z)) n J η s sJ sF qStar Cd further)
    {s₂ : ℝ≥0} (hs : sJ ≤ s₂) (hsF : s₂ ≤ sF) (g₂ : ℂ → Λ → ℂ)
    (h₂ : ∀ z ∈ U, M4.IsStabilityBranch (H s₂) S s₂ z (g₂ z)) {z : ℂ} (hz : z ∈ U) (x y : Λ)
    (hh : J ^ (40 : ℕ) ≤ heightLength (1 - s₂) η) :
    matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z)) x y) ≤
      J ^ (25 : ℕ) * profile Cpr q₁ (heightLength (1 - s₂) η) x.1 y.1 := by
  have hJ1 : (1 : ℝ) ≤ J := one_le_two.trans hJ2
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  set h := heightLength (1 - s₂) η with hhdef
  set r : ℝ := (supDist x.1 y.1 : ℝ) with hrdef
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hh0 : 0 < h := (pow_pos hJ0 _).trans_le hh
  have hJ40 : J ≤ J ^ (40 : ℕ) := le_self_pow₀ hJ1 (by norm_num)
  have hh1 : 1 ≤ h := hJ1.trans (hJ40.trans hh)
  have hCq : 1 ≤ Cpr * q₁ := one_le_mul_of_one_le_of_one_le hCpr (by exact_mod_cast hq₁)
  have hc0 : 0 ≤ Cpr * q₁ * h := mul_nonneg (zero_le_one.trans hCq) hh0.le
  have hrc : r / (Cpr * q₁ * h) ≤ r / h :=
    div_le_div_of_nonneg_left hr0 hh0 (le_mul_of_one_le_left hh0.le hCq)
  set P := profile Cpr q₁ h x.1 y.1 with hPdef
  set K : ℝ := 2 ^ (q₁ + 1) with hK
  have hCq1 : (1 : ℝ) ≤ Cf ^ q := one_le_pow₀ hCf
  have hP : 0 ≤ P := by
    rw [hPdef, profile]
    have : 0 ≤ r / (Cpr * q₁ * h) := div_nonneg hr0 hc0
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  -- it suffices to reach `J^21 P` up to the constant
  have hfin : ∀ X : ℝ, X ≤ 2 * Cf ^ q * K * (J ^ (21 : ℕ) * P) → X ≤ J ^ (25 : ℕ) * P := by
    intro X hX
    refine hX.trans ((mul_le_mul_of_nonneg_right hJbig (mul_nonneg (pow_nonneg hJ0.le _) hP)).trans ?_)
    rw [← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hJ1 (by norm_num)) hP
  have he : J ^ (1 / 10 ^ 4 : ℝ) ≤ J := by
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
    norm_num
  have h21 : J ≤ J ^ (21 : ℕ) := le_self_pow₀ hJ1 (by norm_num)
  have hJh : heightLength (1 - timeOf J) η ≤ J := QD.Lib.heightLength_start_le hJ0 hη
  have hJh0 : 0 ≤ heightLength (1 - timeOf J) η := by
    refine Real.rpow_nonneg ?_ _
    have : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
    rw [timeOf]
    linarith
  -- the block test at a time with length `h' ≥ J^40`
  have htst : ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ U, M4.IsStabilityBranch (H s) S s z (gs z)) →
      J ^ (40 : ℕ) ≤ heightLength (1 - s) η → 0 < supDist x.1 y.1 →
      matOpNorm (block (shiftedResolvent (H s) S s z (gs z)) x y) ≤
        J ^ (1 / 10 ^ 4 : ℝ) * (heightLength (1 - s) η ^ (-(1 / 2 : ℝ)) *
          (Cf * heightLength (1 - s) η / r) ^ q) := by
    intro s h1 h2 gs hgs h40 hd
    rw [← mul_assoc]
    exact block_test_bound (htest s h1 h2 gs hgs z hz) hF hJ1 hCf h40 hJh0 hJh x y hd
  rcases le_or_gt h r with hfar | hnear
  · -- `r ≥ h`
    have hrpos : 0 < supDist x.1 y.1 := Nat.cast_pos.1 (hh0.trans_le hfar)
    refine hfin _ ((htst s₂ hs hsF g₂ h₂ hh hrpos).trans ?_)
    have hu : 1 ≤ r / h := (one_le_div hh0).2 hfar
    have h1 := far_bound (q₁ := q₁) (zero_le_one.trans hCf) hh0 hfar hqq
    have h2 := profile_lower (Cpr := Cpr) (q := q₁) (h := h) (u := r / h) (v := r) x.1 y.1 hc0
      (hh0.trans_le hfar) (one_pos.trans_le hu) (by rw [← hrdef]; linarith) (by rw [← hrdef]; linarith)
    calc _ ≤ J * (Cf ^ q * (K * P)) :=
          mul_le_mul he (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (mul_nonneg (Real.rpow_nonneg hh0.le _)
              (pow_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans hCf) hh0.le) hr0) _)) hJ0.le
      _ = 1 * Cf ^ q * K * (J * P) := by ring
      _ ≤ 2 * Cf ^ q * K * (J ^ (21 : ℕ) * P) := by gcongr; exact one_le_two
  have hsJF : sJ ≤ sF := hs.trans hsF
  have hu1 : 1 + r / (Cpr * q₁ * h) ≤ 2 * 1 := by
    have : r / h ≤ 1 := (div_le_one hh0).2 hnear.le
    linarith
  rcases le_or_gt (J ^ (40 : ℕ)) r with hmid | hsmall
  · -- `J^40 ≤ r < h`: the test at the earlier time of length `r`, then the increment
    have hr1 : 1 ≤ r := hJ1.trans (hJ40.trans hmid)
    have hrpos : 0 < supDist x.1 y.1 := Nat.cast_pos.1 (one_pos.trans_le hr1)
    obtain ⟨s, h1, h2, h3⟩ := exists_time_of_length hJ0 hsJ hη (hpos s₂ hsF) (hJ40.trans hmid) hnear
    choose! gs hgs using hex s h1 (h2.trans hsF)
    have hA := htst s h1 (h2.trans hsF) gs hgs (h3.symm ▸ hmid) hrpos
    rw [h3, mul_div_assoc, div_self (one_pos.trans_le hr1).ne', mul_one] at hA
    have hB := (hblock s s₂ h1 h2 hsF gs g₂ hgs h₂ z hz x y).1
    rw [h3] at hB
    have htri : matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z)) x y) ≤
        matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z) - shiftedResolvent (H s) S s z (gs z)) x y) +
          matOpNorm (block (shiftedResolvent (H s) S s z (gs z)) x y) := by
      exact norm_le_norm_sub_add (block (shiftedResolvent (H s₂) S s₂ z (g₂ z)) x y)
        (block (shiftedResolvent (H s) S s z (gs z)) x y)
    refine hfin _ (htri.trans ((add_le_add hB hA).trans ?_))
    have hP' := profile_lower (Cpr := Cpr) (q := q₁) (h := h) (u := 1) (v := r) x.1 y.1 hc0
      (one_pos.trans_le hr1) one_pos (by rw [← hrdef]; linarith) hu1
    rw [Real.one_rpow, mul_one] at hP'
    have hE : J ^ (0.00004 : ℝ) ≤ J := by
      refine (Real.rpow_le_rpow_of_exponent_le hJ1 ?_).trans_eq (Real.rpow_one J)
      norm_num
    set w := r ^ (-(1 / 2 : ℝ)) with hw
    have hw0 : 0 ≤ w := Real.rpow_nonneg hr0 _
    calc J ^ (0.00004 : ℝ) * w + J ^ (1 / 10 ^ 4 : ℝ) * (w * Cf ^ q)
        ≤ J * (w * Cf ^ q) + J * (w * Cf ^ q) := by
          gcongr
          exact le_mul_of_one_le_right hw0 hCq1
      _ = 2 * Cf ^ q * (J * w) := by ring
      _ ≤ 2 * Cf ^ q * (J ^ (21 : ℕ) * (K * P)) := by gcongr
      _ = 2 * Cf ^ q * K * (J ^ (21 : ℕ) * P) := by ring
  · -- `r < J^40`: the initial bound and the increment
    choose! gs hgs using hex sJ le_rfl hsJF
    have hA : matOpNorm (block (shiftedResolvent (H sJ) S sJ z (g₀ z)) x y) ≤ J := by
      refine (hcrude z hz x y).trans ((mul_le_of_le_one_right hR0 ?_).trans hR)
      exact Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr) (Nat.cast_nonneg _) hJ0.le _ _
    have hB := (hblock sJ s₂ le_rfl hs hsF g₀ g₂ h₀ h₂ z hz x y).2
    have hE : J ^ (-(1 / 4 : ℝ)) ≤ J :=
      (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)).trans hJ1
    have htri : matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z)) x y) ≤
        matOpNorm (block (shiftedResolvent (H s₂) S s₂ z (g₂ z) - shiftedResolvent (H sJ) S sJ z (g₀ z)) x y) +
          matOpNorm (block (shiftedResolvent (H sJ) S sJ z (g₀ z)) x y) := by
      exact norm_le_norm_sub_add (block (shiftedResolvent (H s₂) S s₂ z (g₂ z)) x y)
        (block (shiftedResolvent (H sJ) S sJ z (g₀ z)) x y)
    refine hfin _ (htri.trans ((add_le_add (hB.trans hE) hA).trans ?_))
    have hv0 : (0 : ℝ) < J ^ (40 : ℕ) := pow_pos hJ0 _
    have hP' := profile_lower (Cpr := Cpr) (q := q₁) (h := h) (u := 1) (v := J ^ (40 : ℕ)) x.1 y.1 hc0
      hv0 one_pos (by rw [← hrdef]; linarith [one_le_pow₀ (n := 40) hJ1]) hu1
    have hv : (J ^ (40 : ℕ)) ^ (-(1 / 2 : ℝ)) = (J ^ (20 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hv0.le, ← Real.sqrt_eq_rpow, show J ^ (40 : ℕ) = (J ^ (20 : ℕ)) ^ 2 by rw [← pow_mul],
        Real.sqrt_sq (pow_nonneg hJ0.le _)]
    rw [Real.one_rpow, mul_one, hv, inv_le_iff_one_le_mul₀' (pow_pos hJ0 _)] at hP'
    calc J + J = 2 * J * 1 := by ring
      _ ≤ 2 * J * (J ^ (20 : ℕ) * (K * P)) := by gcongr
      _ = 2 * 1 * K * (J ^ (21 : ℕ) * P) := by ring
      _ ≤ 2 * Cf ^ q * K * (J ^ (21 : ℕ) * P) := by gcongr

end QD.Longprofile
