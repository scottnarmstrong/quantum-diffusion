module

public import QD.Defs.M9.Event
public import QD.Lib.BlockNorm
public import QD.Lib.CrudeMono
public import QD.Lib.ExcessLipschitz
public import QD.Lib.ImaginaryTools
public import QD.Lib.MatImPart
public import QD.Lib.ProfileAnti
public import QD.Lib.ProfileBounds
public import QD.Lib.SiteFacts

/-!
# The crude bounds and the excesses at the nearby parameters (Lemma 14.23)
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Mixed

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The exponent bookkeeping of the crude bounds. -/
lemma crude_powers {J ν : ℝ} (hJ : 2 ≤ J) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (h2 : 2 ≤ J ^ (ν / 4)) :
    J ^ (ν / 2) + J ^ (-5 : ℝ) ≤ J ^ (3 * ν / 4) ∧ J ^ (-(3 * ν / 4)) + J ^ (-5 : ℝ) ≤ J ^ (-(ν / 2)) := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h5 : J ^ (-5 : ℝ) ≤ 1 / 2 := by
    have h : J ^ (-5 : ℝ) ≤ J ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    rw [Real.rpow_neg_one] at h
    exact h.trans (by rw [one_div]; exact inv_anti₀ two_pos hJ)
  have hhalf : 1 ≤ J ^ (ν / 2) := Real.one_le_rpow hJ1 (by linarith)
  constructor
  · have e : J ^ (3 * ν / 4) = J ^ (ν / 2) * J ^ (ν / 4) := by
      rw [← Real.rpow_add hJ0]
      congr 1
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ J ^ (ν / 2) by linarith)
    linarith
  · have e : J ^ (-(ν / 2)) = J ^ (-(3 * ν / 4)) * J ^ (ν / 4) := by
      rw [← Real.rpow_add hJ0]
      congr 1
      ring
    have h6 : J ^ (-5 : ℝ) ≤ J ^ (-(3 * ν / 4)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hJ0.le (-(3 * ν / 4)))
    linarith

/-- **The crude bounds at a nearby parameter.** -/
lemma crude_near {Cpr q q' J ν γ C : ℝ} {H' G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hC : 0 < Cpr) (hq : 0 < q)
    (hqq : q ≤ q') (hJ : 2 ≤ J) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (h2 : 2 ≤ J ^ (ν / 4)) (hγ : γ ≤ ν / 4)
    (hCJ : |C| ≤ J ^ (ν / 2)) (h : CrudeBoundsCore Cpr q J (J ^ (ν / 2)) H' G)
    (hd : matOpNorm (G' - G) ≤ J ^ (-5 : ℝ))
    (hb : ∀ x y : Λ, matOpNorm (block G' x y) ≤ C * J ^ γ * profile Cpr q' J x.1 y.1) :
    CrudeBoundsCore Cpr q J (J ^ (3 * ν / 4)) H' G' := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  obtain ⟨p1, p2⟩ := crude_powers hJ hν0 hν1 h2
  obtain ⟨c1, c2, -⟩ := h
  have hmono : J ^ (ν / 2) ≤ J ^ (3 * ν / 4) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
  have h5 : 0 < J ^ (-5 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  refine ⟨c1.trans hmono, fun x => ?_, fun x y => ?_⟩
  · set D := matImPart (block G' x x) - matImPart (block G x x) with hD
    have hDh : D.IsHermitian :=
      (QD.Lib.ImaginaryTools.isHermitian_matImPart _).sub (QD.Lib.ImaginaryTools.isHermitian_matImPart _)
    have hDn : ‖D‖ ≤ J ^ (-5 : ℝ) := by
      have e : D = matImPart (block (G' - G) x x) := by
        have e1 : block (G' - G) x x = block G' x x - block G x x := rfl
        rw [hD, e1]
        simp only [matImPart, Matrix.conjTranspose_sub]
        rw [← smul_sub]
        congr 1
        abel
      rw [e]
      exact (QD.Lib.MatImPart.norm_matImPart_le _).trans ((QD.Lib.norm_block_le _ x x).trans hd)
    obtain ⟨hlo, hhi⟩ := QD.Lib.CrudeMono.posSemidef_of_norm_le hDh h5 hDn
    have hD' : matImPart (block G' x x) = matImPart (block G x x) + D := by
      rw [hD]
      abel
    obtain ⟨d1, d2⟩ := c2 x
    have hI : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
    have slack : ∀ u : ℝ, 0 ≤ u → ((u : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := fun u hu =>
      hI.smul (by exact_mod_cast hu)
    constructor
    · rw [← Real.rpow_neg hJ0.le] at d1 ⊢
      set a := J ^ (-(ν / 2)) with ha
      set b := J ^ (-(3 * ν / 4)) with hb'
      set e5 := J ^ (-5 : ℝ) with he5
      have e : matImPart (block G' x x) - (b : ℂ) • 1 =
          (matImPart (block G x x) - (a : ℂ) • 1) + ((e5 : ℂ) • 1 + D) + ((a - b - e5 : ℝ) : ℂ) • 1 := by
        rw [hD']
        push_cast
        module
      rw [e]
      exact (d1.add hhi).add (slack _ (by linarith))
    · set a := J ^ (ν / 2) with ha
      set b := J ^ (3 * ν / 4) with hb'
      set e5 := J ^ (-5 : ℝ) with he5
      have e : (b : ℂ) • 1 - matImPart (block G' x x) =
          ((a : ℂ) • 1 - matImPart (block G x x)) + ((e5 : ℂ) • 1 - D) + ((b - a - e5 : ℝ) : ℂ) • 1 := by
        rw [hD']
        push_cast
        module
      rw [e]
      exact (d2.add hlo).add (slack _ (by linarith))
  · refine (hb x y).trans ?_
    have hp : profile Cpr q' J x.1 y.1 ≤ profile Cpr q J x.1 y.1 := QD.Lib.ProfileAnti.profile_anti hC hJ0 hq hqq _ _
    have hp0 : 0 ≤ profile Cpr q' J x.1 y.1 := by
      unfold profile
      have hd0 : (0 : ℝ) ≤ supDist x.1 y.1 := Nat.cast_nonneg _
      have hq' : 0 < q' := hq.trans_le hqq
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hd0 (by positivity))) _)
    have hcoef : C * J ^ γ ≤ J ^ (3 * ν / 4) := by
      have e : J ^ (3 * ν / 4) = J ^ (ν / 2) * J ^ (ν / 4) := by
        rw [← Real.rpow_add hJ0]
        congr 1
        ring
      rw [e]
      exact mul_le_mul ((le_abs_self C).trans hCJ) (Real.rpow_le_rpow_of_exponent_le hJ1 hγ)
        (Real.rpow_nonneg hJ0.le _) (Real.rpow_nonneg hJ0.le _)
    exact mul_le_mul hcoef hp hp0 (Real.rpow_nonneg hJ0.le _)

/-- **The excesses at a nearby parameter.** -/
lemma excess_near (hM : 1 ≤ M) {J ν Cemp a b : ℝ} {G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g g' : Λ → ℂ}
    (hJ : 2 ≤ J) (hν1 : ν ≤ 1)
    (hg : ∀ x, g x = siteTrace G x)
    (hbounds : ∀ x, (matImPart (block G x x) - (((J ^ (ν / 2))⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((J ^ (ν / 2) : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef)
    (hg' : ∀ x, g' x = siteTrace G' x)
    (hbounds' : ∀ x, (matImPart (block G' x x) - (((J ^ (3 * ν / 4))⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((J ^ (3 * ν / 4) : ℝ) : ℂ) • 1 - matImPart (block G' x x)).PosSemidef)
    (hG : matOpNorm (G' - G) ≤ J ^ (-5 : ℝ)) (hgg : ∀ x, ‖g' x - g x‖ ≤ J ^ (-7 : ℝ))
    {Q : Finset (Fin 3 → ℤ)} (h : ExcessesAtMost Cemp a Q G g) (hab : a + J ^ (-4 : ℝ) ≤ b) :
    ExcessesAtMost Cemp b Q G' g' := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h4 : 0 ≤ J ^ (-4 : ℝ) := Real.rpow_nonneg hJ0.le _
  have step : ∀ {f f' : Λ → ℝ}, excessNorm Q Cemp f ≤ a → (∀ x, |f' x - f x| ≤ J ^ (-4 : ℝ)) →
      excessNorm Q Cemp f' ≤ b := by
    intro f f' h1 h2
    have := (abs_le.1 (QD.Lib.ExcessLipschitz.abs_excessNorm_sub_le Q Cemp h4 h2)).2
    linarith
  refine ⟨step h.1 fun x => ?_, step h.2 fun x => ?_⟩
  · have e1 : block (G' - G) x x = block G' x x - block G x x := rfl
    change |‖block G' x x‖ - ‖block G x x‖| ≤ _
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← e1]
    exact (QD.Lib.norm_block_le _ x x).trans (hG.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)))
  · obtain ⟨hlo, -⟩ := QD.Lib.SiteFacts.im_g_bounds hM hg hbounds x
    obtain ⟨hlo', -⟩ := QD.Lib.SiteFacts.im_g_bounds hM hg' hbounds' x
    have hu : 0 < (J ^ (ν / 2))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hJ0 _)
    have hv : 0 < (J ^ (3 * ν / 4))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hJ0 _)
    have hy : 0 < (g x).im := hu.trans_le hlo
    have hy' : 0 < (g' x).im := hv.trans_le hlo'
    have i1 : ((g x).im)⁻¹ ≤ J ^ (ν / 2) := inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hJ0 _) hlo
    have i2 : ((g' x).im)⁻¹ ≤ J ^ (3 * ν / 4) := inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hJ0 _) hlo'
    have hdiff : |(g' x).im - (g x).im| ≤ J ^ (-7 : ℝ) := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hgg x)
    have e : ((g' x).im)⁻¹ - ((g x).im)⁻¹ = ((g' x).im)⁻¹ * ((g x).im)⁻¹ * ((g x).im - (g' x).im) := by
      field_simp
    have hprod : ((g' x).im)⁻¹ * ((g x).im)⁻¹ ≤ J ^ (3 : ℝ) := by
      refine (mul_le_mul i2 i1 (inv_nonneg.2 hy.le) (Real.rpow_nonneg hJ0.le _)).trans ?_
      rw [← Real.rpow_add hJ0]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    change |((g' x).im)⁻¹ - ((g x).im)⁻¹| ≤ _
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hy'.le) (inv_nonneg.2 hy.le)), abs_sub_comm]
    refine (mul_le_mul hprod hdiff (abs_nonneg _) (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
    rw [← Real.rpow_add hJ0]
    norm_num

end QD.M9Mixed
