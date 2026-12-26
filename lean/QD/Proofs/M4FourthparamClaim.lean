module

public import QD.Statements.M4.M4FourthparamClaim

/-!
# Claim `M4FourthparamClaim`: proof

Source: §8.4.
-/

public section

open scoped Matrix ComplexOrder NNReal

namespace QD.M4FourthparamClaim

private lemma unit_dot {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (hψ : M3.IsUnitVec ψ) :
    star ψ ⬝ᵥ ψ = 1 := by
  have h1 : star ψ ⬝ᵥ ψ = ((M3.euclidNormSq ψ : ℝ) : ℂ) := by
    simp only [dotProduct, M3.euclidNormSq, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h1, hψ, Complex.ofReal_one]

private lemma quad_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (R : ℝ)
    (hlo : (A - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (hhi : (((R : ℝ) : ℂ) • 1 - A).PosSemidef)
    (ψ : ι → ℂ) (hψ : M3.IsUnitVec ψ) :
    R⁻¹ ≤ (star ψ ⬝ᵥ (A *ᵥ ψ)).re ∧ (star ψ ⬝ᵥ (A *ᵥ ψ)).re ≤ R := by
  have h1 := hlo.re_dotProduct_nonneg ψ
  have h2 := hhi.re_dotProduct_nonneg ψ
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, unit_dot ψ hψ, smul_eq_mul, mul_one, map_sub, RCLike.re_to_complex,
    Complex.ofReal_re] at h1 h2
  constructor <;> linarith

/-- The continuation: `𝗐^{1/2} ≤ υh ≤ R³𝗐^{1/2}`. -/
private lemma cont_sandwich (R hd h U : ℝ) (hR : 1 ≤ R) (hh : 0 < h)
    (hlo : R⁻¹ ≤ U) (hhi : U ≤ R) :
    √(M4.wCont hd U) ≤ M4.upsilonCont R hd h * h ∧
      M4.upsilonCont R hd h * h ≤ R ^ 3 * √(M4.wCont hd U) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hU : 0 ≤ U := le_trans (inv_nonneg.2 hR0.le) hlo
  have hw : √(M4.wCont hd U) = √hd * U := by
    rw [M4.wCont, Real.sqrt_mul' _ (sq_nonneg U), Real.sqrt_sq hU]
  have hu : M4.upsilonCont R hd h * h = R ^ 2 * √hd := by
    rw [M4.upsilonCont, ← Real.sqrt_eq_rpow, inv_mul_cancel_right₀ hh.ne']
  rw [hw, hu]
  have hs := Real.sqrt_nonneg hd
  have hRU : 1 ≤ R * U := by
    have := mul_le_mul_of_nonneg_left hlo hR0.le
    rwa [mul_inv_cancel₀ hR0.ne'] at this
  constructor
  · have : U ≤ R ^ 2 := le_trans hhi (le_self_pow₀ hR two_ne_zero)
    rw [mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_left this hs
  · calc R ^ 2 * √hd = R ^ 2 * √hd * 1 := (mul_one _).symm
      _ ≤ R ^ 2 * √hd * (R * U) := mul_le_mul_of_nonneg_left hRU (by positivity)
      _ = R ^ 3 * (√hd * U) := by ring

/-- The jumps: `𝗐^{1/2} = υh`. -/
private lemma jump_sandwich (R L h : ℝ) (hR : 1 ≤ R) (hL : 0 < L) (hh : 0 < h) :
    √(M4.wJump L h) ≤ M4.upsilonJump L * h ∧
      M4.upsilonJump L * h ≤ R ^ 3 * √(M4.wJump L h) := by
  have hw : √(M4.wJump L h) = M4.upsilonJump L * h := by
    rw [M4.wJump, M4.upsilonJump, Real.sqrt_mul' _ (sq_nonneg h), Real.sqrt_sq hh.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    norm_num
  rw [hw]
  have h0 : 0 ≤ M4.upsilonJump L * h :=
    mul_nonneg (Real.rpow_nonneg hL.le _) hh.le
  exact ⟨le_rfl, le_mul_of_one_le_left h0 (one_le_pow₀ hR)⟩

private lemma jump_ratio (L : ℝ) (hL : 1 ≤ L) :
    M4.upsilonJump L ≤ M4.bJump L ∧
      M4.upsilonJump L / M4.bJump L = L ^ (-(3 / 100 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  refine ⟨Real.rpow_le_rpow_of_exponent_le hL (by norm_num), ?_⟩
  rw [M4.upsilonJump, M4.bJump, ← Real.rpow_sub hL0]
  norm_num

private lemma cont_ratio (R Cd J h hJ : ℝ) (hJ1 : 1 ≤ J) (hCd : 1 ≤ Cd) (hh : 0 < h)
    (hJ0 : 0 ≤ hJ) (hle : hJ ≤ h) :
    M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J h hJ) h / M4.bCont J h ≤
      R ^ 2 * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ) := by
  have hJpos : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hCd0 : 0 ≤ Cd := le_trans zero_le_one hCd
  set m : ℝ := max Cd (J ^ M3.baseLengthExp * (hJ / h) ^ (1 / 4 : ℝ)) with hm
  have hm0 : 0 ≤ m := le_trans hCd0 (le_max_left _ _)
  have ha : (0 : ℝ) ≤ M3.baseLengthExp := by rw [M3.baseLengthExp]; positivity
  have hJa : 1 ≤ J ^ M3.baseLengthExp := Real.one_le_rpow hJ1 ha
  have hmle : m ≤ Cd * J ^ M3.baseLengthExp := by
    refine max_le (le_mul_of_one_le_right hCd0 hJa) ?_
    have h1 : (hJ / h) ^ (1 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hJ0 hh.le) ((div_le_one hh).2 hle) (by norm_num)
    calc J ^ M3.baseLengthExp * (hJ / h) ^ (1 / 4 : ℝ)
        ≤ J ^ M3.baseLengthExp * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Cd * J ^ M3.baseLengthExp := by
          rw [mul_one]; exact le_mul_of_one_le_left (by positivity) hCd
  have heq : M4.upsilonCont R (M3.familyLength Cd M3.baseLengthExp J h hJ) h / M4.bCont J h =
      R ^ 2 * m ^ (1 / 2 : ℝ) * J ^ (-(1 / 10 ^ 4) : ℝ) := by
    rw [M4.upsilonCont, M4.bCont, M3.familyLength, ← hm, Real.mul_rpow hh.le hm0,
      Real.rpow_neg hh.le, Real.rpow_neg hJpos.le, ← Real.sqrt_eq_rpow h]
    have hs : 0 < √h := Real.sqrt_pos.2 hh
    have hsq : √h * √h = h := Real.mul_self_sqrt hh.le
    have hJp : 0 < J ^ (1 / 10 ^ 4 : ℝ) := Real.rpow_pos_of_pos hJpos _
    field_simp
    rw [Real.sq_sqrt hh.le]
    ring
  rw [heq]
  have h2 : m ^ (1 / 2 : ℝ) ≤ Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 : ℝ) := by
    refine le_trans (Real.rpow_le_rpow hm0 hmle (by norm_num)) (le_of_eq ?_)
    rw [Real.mul_rpow hCd0 (by positivity), ← Real.rpow_mul hJpos.le, M3.baseLengthExp]
    congr 2
    ring
  rw [sub_eq_add_neg, Real.rpow_add hJpos]
  calc R ^ 2 * m ^ (1 / 2 : ℝ) * J ^ (-(1 / 10 ^ 4) : ℝ)
      ≤ R ^ 2 * (Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 : ℝ)) * J ^ (-(1 / 10 ^ 4) : ℝ) := by
        gcongr
    _ = _ := by ring

private lemma cont_small (Cd J ν₀ : ℝ) (hJ1 : 1 ≤ J) (hCd : 1 ≤ Cd) (hν : ν₀ ≤ 1 / 10 ^ 16)
    (hbig : Cd ^ (10000 : ℕ) ≤ J) :
    (J ^ ν₀) ^ 2 * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ) ≤ 1 := by
  have hJpos : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hCd0 : 0 ≤ Cd := le_trans zero_le_one hCd
  have h1 : Cd ^ (1 / 2 : ℝ) ≤ J ^ (1 / 20000 : ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg hCd0 _) hbig (show (0 : ℝ) ≤ 1 / 20000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCd0] at h
    refine le_trans (le_of_eq ?_) h
    norm_num
  have h2 : (J ^ ν₀) ^ 2 = J ^ (ν₀ * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJpos.le, Nat.cast_ofNat]
  rw [h2]
  calc J ^ (ν₀ * 2) * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ)
      ≤ J ^ (ν₀ * 2) * J ^ (1 / 20000 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ) := by
        gcongr
    _ = J ^ (ν₀ * 2 + 1 / 20000 + (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4)) := by
        rw [Real.rpow_add hJpos, Real.rpow_add hJpos]
    _ ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos hJ1 ?_
        norm_num at hν ⊢
        linarith

theorem proof : QD.M4FourthparamClaim.Stmt := by
  intro cstar _ _ a b _ _ _ qpol qstar Cd fo
  refine ⟨max 2 (Cd ^ (10000 : ℕ)), le_max_left _ _, ?_⟩
  intro ν₀ hν0 hν L hL n Λ _ c _ _ M _ E η _ hη _ s₀ sIn sFin s _ _ _ hsFin _ hsIn hsle H₀ H' g₀ g
    _ _ _ _ cont J fc qmax further _ hcont _ S z R G₀ G hf h hJ hdf hd wf bf bb υ U hbasic
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := le_trans one_le_two hL2
  have hR : 1 ≤ R := Real.one_le_rpow hL1 hν0.le
  have hh1 : 1 ≤ h := by
    have := hbasic.2.1
    linarith
  have hh : 0 < h := lt_of_lt_of_le one_pos hh1
  have hU : ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ → R⁻¹ ≤ U x₀ ψ ∧ U x₀ ψ ≤ R := by
    intro x₀ ψ hψ
    obtain ⟨h1, h2, _⟩ := hbasic.2.2 x₀
    exact quad_bounds _ R h1 h2 ψ hψ
  cases cont
  · have hr := jump_ratio L hL1
    refine ⟨fun x₀ ψ _ => jump_sandwich R L h hR (lt_of_lt_of_le one_pos hL1) hh, hr.1,
      fun _ => hr.2, fun hc => (Bool.false_ne_true hc).elim⟩
  · obtain ⟨hLJ, hJs, _, _, _, _, hCd, _⟩ := hcont rfl
    have hJ1 : 1 ≤ J := hLJ ▸ hL1
    have hJpos : 0 < J := lt_of_lt_of_le one_pos hJ1
    have hbig : Cd ^ (10000 : ℕ) ≤ J := hLJ ▸ le_trans (le_max_right _ _) hL
    have hτ : 1 - timeOf J = J ^ (-2 : ℝ) := by rw [timeOf]; ring
    have hbase : 0 < 1 - s + η := by
      have h0 : 0 ≤ 1 - s + η := by linarith
      refine lt_of_le_of_ne h0 fun heq => ?_
      have : h = 0 := by
        change (1 - s + η) ^ (-(1 / 2) : ℝ) = 0
        rw [← heq, Real.zero_rpow (by norm_num)]
      linarith
    have hhJ0 : 0 ≤ hJ := by
      change 0 ≤ (1 - timeOf J + η) ^ (-(1 / 2) : ℝ)
      rw [hτ]
      exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hJpos.le _) hη) _
    have hle : hJ ≤ h := by
      change (1 - timeOf J + η) ^ (-(1 / 2) : ℝ) ≤ (1 - s + η) ^ (-(1 / 2) : ℝ)
      refine Real.rpow_le_rpow_of_nonpos hbase ?_ (by norm_num)
      linarith
    have hratio : υ / bb ≤ R ^ 2 * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ) :=
      cont_ratio R Cd J h hJ hJ1 hCd hh hhJ0 hle
    have hsmall : R ^ 2 * Cd ^ (1 / 2 : ℝ) * J ^ (1 / 10 ^ 8 / 2 - 1 / 10 ^ 4 : ℝ) ≤ 1 := by
      have hRJ : R = J ^ ν₀ := by rw [← hLJ]; rfl
      rw [hRJ]
      exact cont_small Cd J ν₀ hJ1 hCd hν hbig
    have hbb : 0 < bb :=
      mul_pos (Real.rpow_pos_of_pos hJpos _) (Real.rpow_pos_of_pos hh _)
    refine ⟨fun x₀ ψ hψ => ?_, ?_, fun hc => (Bool.false_ne_true hc.symm).elim, fun _ => hratio⟩
    · exact cont_sandwich R hd h (U x₀ ψ) hR hh (hU x₀ ψ hψ).1 (hU x₀ ψ hψ).2
    · exact (div_le_one hbb).1 (le_trans hratio hsmall)

end QD.M4FourthparamClaim
