module

public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.M9.M9ChangeformsClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Proofs.M9ChangeformsClaim.Perturb
public import QD.Lib.FContinuationShared
public import QD.Lib.MscLipschitz
public import QD.Lib.VStarConj

/-!
# Claim `M9ChangeformsClaim` (changes of the forms under a change of parameter)

§14.13. The smallness `c₀` of the cell root mean square gives `‖T⁰ - 1‖ ≤ 1/8`; the trace fields and
the Lipschitz bound of `msc` give `‖T' - T⁰‖ = O(J^{-7})`; the factor of (14.36) is then bounded and the changes of `𝓕`, `𝒞`
and `𝒰` follow by perturbation (`Perturb.lean`).

The two inputs `MscEquationClaim` and `WalkScalarClaim` are not used: the library facts on the semicircle transform and on the
walk
matrix suffice.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9ChangeformsClaim

variable {Λ : Finset (Fin 3 → ℤ)}

lemma rpow_neg_nat {J : ℝ} (hJ : 0 ≤ J) (k : ℕ) : J ^ (-(k : ℝ)) = J⁻¹ ^ k := by
  rw [Real.rpow_neg hJ, Real.rpow_natCast, inv_pow]

/-- A cell mean is bounded by one plus the square of the cell root mean square. -/
lemma norm_cellAverage_mulVec_le_of_sq (𝒢 : Finpartition Λ) {w : Λ → ℂ} {b : ℝ}
    (hw : ∀ Q ∈ 𝒢.parts, boxMean Q (fun y => ‖w y‖ ^ 2) ≤ b) (x : Λ) : ‖(cellAverage 𝒢 *ᵥ w) x‖ ≤ 1 + b := by
  have hmean : ∑ y, QD.Lib.realAverage 𝒢 x y * ‖w y‖ ^ 2 = boxMean (𝒢.part x.1) (fun y => ‖w y‖ ^ 2) := by
    rw [boxMean, Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : 𝒢.part x.1 = 𝒢.part y.1 ↔ y.1 ∈ 𝒢.part x.1 :=
      eq_comm.trans (QD.Lib.GridTerm.part_eq_iff_mem_part 𝒢 x y)
    unfold QD.Lib.realAverage
    by_cases hy : y.1 ∈ 𝒢.part x.1
    · rw [ite_eq_left (h.2 hy), ite_eq_left hy, inv_mul_eq_div]
    · rw [ite_eq_right (mt h.1 hy), ite_eq_right hy, zero_mul, zero_div]
  have hterm : ∀ y, ‖cplx (QD.Lib.realAverage 𝒢) x y * w y‖ ≤
      QD.Lib.realAverage 𝒢 x y + QD.Lib.realAverage 𝒢 x y * ‖w y‖ ^ 2 := by
    intro y
    have h0 := QD.Lib.realAverage_nonneg 𝒢 x y
    have h1 : ‖w y‖ ≤ 1 + ‖w y‖ ^ 2 := by nlinarith [sq_nonneg (‖w y‖ - 1), norm_nonneg (w y)]
    rw [norm_mul, cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg h0]
    refine (mul_le_mul_of_nonneg_left h1 h0).trans_eq ?_
    ring
  rw [QD.Lib.cellAverage_eq_cplx 𝒢]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => hterm y).trans ?_)
  rw [Finset.sum_add_distrib, QD.Lib.realAverage_row_sum, hmean]
  exact add_le_add le_rfl (hw _ (𝒢.part_mem.2 x.2))

/-- The change of a transform `1 + a · diag(w) 𝒬` under changes of the coefficient and of the field. -/
lemma norm_transform_change_le {𝒬 : Matrix Λ Λ ℂ} (h𝒬 : ‖𝒬‖ ≤ 1) {a a' : ℂ} {w w' : Λ → ℂ} {α β δ r : ℝ}
    (ha' : ‖a'‖ ≤ α) (ha : ‖a' - a‖ ≤ β) (hδ : 0 ≤ δ) (hw : ∀ x, ‖w' x - w x‖ ≤ δ)
    (hN : ‖Matrix.diagonal w * 𝒬‖ ≤ r) :
    ‖(1 + a' • (Matrix.diagonal w' * 𝒬)) - (1 + a • (Matrix.diagonal w * 𝒬))‖ ≤ α * δ + β * r := by
  have e : (1 + a' • (Matrix.diagonal w' * 𝒬)) - (1 + a • (Matrix.diagonal w * 𝒬)) =
      a' • (Matrix.diagonal (fun x => w' x - w x) * 𝒬) + (a' - a) • (Matrix.diagonal w * 𝒬) := by
    rw [← Matrix.diagonal_sub, Matrix.sub_mul]
    module
  have hd : ‖Matrix.diagonal (fun x => w' x - w x) * 𝒬‖ ≤ δ := by
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul (QD.Lib.norm_diagonal_le hδ hw) h𝒬 (norm_nonneg _) hδ).trans_eq (mul_one _)
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul ha' hd (norm_nonneg _) ((norm_nonneg _).trans ha')
  · rw [norm_smul]
    exact mul_le_mul ha hN (norm_nonneg _) ((norm_nonneg _).trans ha)

/-- The scalar coefficient `τ/(Δ + τv_*)` of the transform against its value `1/v_*` at the real energy, and `α_τ`. -/
lemma coefficient_bounds {τ κ v₀ : ℝ} {Δ vs : ℂ} {d e : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hΔ : 0 ≤ Δ.re)
    (hvs : κ ≤ vs.re) (hv₀ : κ ≤ v₀) (hd : ‖Δ‖ ≤ d) (he : ‖vs - v₀‖ ≤ e) :
    ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / κ ∧ ‖(τ : ℂ) / (Δ + τ * vs) - (v₀ : ℂ)⁻¹‖ ≤ (e + d / τ) / κ ^ 2 ∧
      ‖alphaTau τ Δ vs‖ ≤ d / τ / κ := by
  have hden : τ * κ ≤ ‖Δ + τ * vs‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hvs hτ.le).trans (le_add_of_nonneg_left hΔ)
  have hτκ : 0 < τ * κ := mul_pos hτ hκ
  have hne : Δ + τ * vs ≠ 0 := norm_pos_iff.1 (hτκ.trans_le hden)
  have hv0pos : 0 < v₀ := hκ.trans_le hv₀
  have hv0 : (v₀ : ℂ) ≠ 0 := by exact_mod_cast hv0pos.ne'
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, hτn, div_le_div_iff₀ (hτκ.trans_le hden) hκ, one_mul]
    exact hden
  · have h : (τ : ℂ) / (Δ + τ * vs) - (v₀ : ℂ)⁻¹ = -((τ : ℂ) * (vs - v₀) + Δ) / ((Δ + τ * vs) * v₀) := by
      field_simp
      ring
    have hnum : ‖-((τ : ℂ) * (vs - v₀) + Δ)‖ ≤ τ * e + d := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans (add_le_add ?_ hd)
      rw [norm_mul, hτn]
      exact mul_le_mul_of_nonneg_left he hτ.le
    have hbot : τ * κ * κ ≤ ‖(Δ + τ * vs) * (v₀ : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0pos.le]
      exact mul_le_mul hden hv₀ hκ.le (norm_nonneg _)
    rw [h, norm_div]
    refine (div_le_div₀ (by positivity) hnum (mul_pos hτκ hκ) hbot).trans_eq ?_
    field_simp
  · rw [alphaTau, norm_div]
    refine (div_le_div₀ hd0 hd hτκ hden).trans_eq ?_
    field_simp

/-- The trace field `v = (g₁ - conj g₂)/(2i)` of a pair near `g` is near `Im g`. -/
lemma norm_traceGap_sub_im_le {a b c : ℂ} {δ : ℝ} (h₁ : ‖a - c‖ ≤ δ) (h₂ : ‖b - c‖ ≤ δ) :
    ‖(a - conj b) / (2 * Complex.I) - ((c.im : ℝ) : ℂ)‖ ≤ δ := by
  have e : (a - conj b) / (2 * Complex.I) - ((c.im : ℝ) : ℂ) = ((a - c) - conj (b - c)) / (2 * Complex.I) := by
    rw [← QD.Lib.RealTEq.sub_conj_div c, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

/-- **Claim `M9ChangeformsClaim`** (§14.13). -/
theorem proof : QD.MscEquationClaim.Stmt → QD.WalkScalarClaim.Stmt → QD.M9ChangeformsClaim.Stmt := by
  intro _ _ cstar hc0 _ Eb Cpar Cfac hEb0 hEb
  set A : ℝ := (Eb + 2) / 2 with hAdef
  have hA : A < 2 := by rw [hAdef]; linarith
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  set κ : ℝ := √((4 - A ^ 2) / 64) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : κ ^ 2 = (4 - A ^ 2) / 64 := Real.sq_sqrt (by positivity)
  have hκ4 : κ ≤ 1 / 4 := by nlinarith
  have hκA : κ ≤ √(4 - A ^ 2) / 2 := by
    have h1 : √(4 - A ^ 2) ^ 2 = 4 - A ^ 2 := Real.sq_sqrt h4A.le
    have h2 := Real.sqrt_nonneg (4 - A ^ 2)
    nlinarith
  set P : ℝ := |Cpar| with hPdef
  have hP : 0 ≤ P := abs_nonneg _
  set K : ℝ := |Cfac| with hKdef
  have hK : 0 ≤ K := abs_nonneg _
  set L : ℝ := P / (2 * κ) with hLdef
  have hL : 0 ≤ L := div_nonneg hP (by positivity)
  set CT : ℝ := (1 + L) / κ + (L + P) / κ with hCT
  have hCT0 : 0 ≤ CT := by positivity
  set C₁ : ℝ := 5 * (K + 2 * K ^ 3) + (4 * (1 + K * K) + 64) * CT with hC1
  set C₂ : ℝ := P / κ * (1 + (3 + L) / κ) with hC2
  refine ⟨κ / 16, max C₁ C₂, max 1 (max (2 * P / (2 - Eb)) (max P (16 * CT))), by positivity, ?_⟩
  intro J hJ Λ n _ c hc hdeg M H 𝒢 _ E z₁ z₂ g g₁ g₂ hE him1 himeq hz1 hz2 S s τ 𝒬 _ _ _ G X' T' hg hrms hX hfac hpair
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hJ
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  have hJa : 2 * P / (2 - Eb) ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJb : P ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  have hJc : 16 * CT ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJ))
  set q : ℝ := J⁻¹ with hqdef
  have hq0 : 0 < q := inv_pos.2 hJ0
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hJ1
  have hqpow : ∀ {i j : ℕ}, i ≤ j → q ^ j ≤ q ^ i := fun h => pow_le_pow_of_le_one hq0.le hq1 h
  have hq_le : ∀ k : ℕ, 1 ≤ k → q ^ k ≤ q := fun k hk => (hqpow hk).trans_eq (pow_one q)
  have hrpow : ∀ k : ℕ, J ^ (-(k : ℝ)) = q ^ k := rpow_neg_nat hJ0.le
  have e2 : J ^ (-2 : ℝ) = q ^ 2 := by exact_mod_cast hrpow 2
  have e5 : J ^ (-5 : ℝ) = q ^ 5 := by exact_mod_cast hrpow 5
  have e6 : J ^ (-6 : ℝ) = q ^ 6 := by exact_mod_cast hrpow 6
  have e7 : J ^ (-7 : ℝ) = q ^ 7 := by exact_mod_cast hrpow 7
  have e8 : J ^ (-8 : ℝ) = q ^ 8 := by exact_mod_cast hrpow 8
  have e10 : J ^ (-10 : ℝ) = q ^ 10 := by exact_mod_cast hrpow 10
  have hτq : τ = q ^ 2 := e2
  have hτ0 : 0 < τ := by rw [hτq]; positivity
  have hτ1 : τ ≤ 1 := by rw [hτq]; exact pow_le_one₀ hq0.le hq1
  have hst : 1 - s = τ := sub_sub_cancel _ _
  have hs1 : s < 1 := by linarith
  -- the two parameters lie in the bulk window
  have hPq : P * q ≤ min 1 ((2 - Eb) / 2) := by
    rw [hqdef, ← div_eq_mul_inv, div_le_iff₀ hJ0, min_mul_of_nonneg _ _ hJ0.le, one_mul]
    refine le_min hJb ?_
    have h := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 - Eb)).1 hJa
    linarith
  have hP10 : P * q ^ 10 ≤ min 1 ((2 - Eb) / 2) :=
    (mul_le_mul_of_nonneg_left (hq_le 10 (by norm_num)) hP).trans hPq
  have hnear : ∀ z : ℂ, ‖z - E‖ ≤ Cpar * J ^ (-10 : ℝ) → ‖z - E‖ ≤ P * q ^ 10 := by
    intro z hz
    rw [e10] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hn1 := hnear z₁ hz1
  have hn2 := hnear z₂ hz2
  have hre : ∀ z : ℂ, ‖z - E‖ ≤ P * q ^ 10 → |z.re| ≤ A := by
    intro z hz
    have h1 : |z.re - E| ≤ ‖z - E‖ := by simpa using Complex.abs_re_le_norm (z - E)
    have h2 := h1.trans (hz.trans (hP10.trans (min_le_right _ _)))
    have h3 := abs_sub_abs_le_abs_sub z.re E
    rw [hAdef]
    linarith
  have hEA : |E| ≤ A := hE.trans (by rw [hAdef]; linarith)
  set η : ℝ := z₁.im with hηdef
  have hη1 : η ≤ 1 := by
    have h1 : |(z₁ - E).im| ≤ ‖z₁ - E‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact (le_abs_self _).trans (h1.trans (hn1.trans (hP10.trans (min_le_left _ _))))
  have himz2 : 0 < z₂.im := himeq ▸ him1
  have hz1eq : (⟨z₁.re, η⟩ : ℂ) = z₁ := rfl
  have hz2eq : (⟨z₂.re, η⟩ : ℂ) = z₂ := Complex.ext rfl himeq
  -- the semicircle values
  set m₁ : ℂ := scStieltjes z₁ with hm1
  set m₂ : ℂ := scStieltjes z₂ with hm2
  set mE : ℂ := mscBoundary E with hmE
  have hmv1 : QD.Lib.Moment.mval z₁.re η = m₁ := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left him1, hz1eq]
  have hmv2 : QD.Lib.Moment.mval z₂.re η = m₂ := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_left him1, hz2eq]
  have hmv0 : QD.Lib.Moment.mval E 0 = mE := by
    rw [QD.Lib.Moment.mval_eq, ite_eq_right (lt_irrefl _)]
  have hlip : ∀ z : ℂ, z.im = η → ‖z - E‖ ≤ P * q ^ 10 → ‖QD.Lib.Moment.mval z.re η - mE‖ ≤ L * q ^ 10 := by
    intro z hzim hz
    have h := QD.Lib.MscLipschitz.norm_mval_sub_le (A := A) (E := z.re) (η := η) (E' := E) (η' := 0) (hre z hz) hEA hA
      him1.le hη1 le_rfl zero_le_one
    have e : (⟨z.re, η⟩ : ℂ) - ⟨E, 0⟩ = z - E := by
      rw [show (⟨z.re, η⟩ : ℂ) = z from Complex.ext rfl hzim.symm]
      rfl
    rw [hmv0, e, ← hκdef] at h
    refine h.trans ((div_le_div_of_nonneg_right hz (by positivity)).trans_eq ?_)
    rw [hLdef]
    ring
  have hL1 : ‖m₁ - mE‖ ≤ L * q ^ 10 := hmv1 ▸ hlip z₁ rfl hn1
  have hL2 : ‖m₂ - mE‖ ≤ L * q ^ 10 := hmv2 ▸ hlip z₂ himeq.symm hn2
  obtain ⟨k1, n1⟩ := QD.Lib.PairBounds.msc_bounds (hre z₁ hn1) hA him1.le hη1 m₁
    (by rw [ite_eq_left him1, hz1eq])
  obtain ⟨k2, n2⟩ := QD.Lib.PairBounds.msc_bounds (hre z₂ hn2) hA him1.le hη1 m₂
    (by rw [ite_eq_left him1, hz2eq])
  obtain ⟨k0, -⟩ := QD.Lib.PairBounds.msc_bounds (η := 0) hEA hA le_rfl zero_le_one mE
    (by rw [ite_eq_right (lt_irrefl _)])
  rw [← hκdef] at k1 k2 k0
  have hspec := QD.Lib.PairBounds.spec_bounds (E₁ := z₁.re) (E₂ := z₂.re) (η := η) (c₀ := κ) k1 k2 n1 n2 him1.le
  rw [hz1eq, hz2eq] at hspec
  obtain ⟨hΔre, hvsre, -⟩ := hspec
  set Δ : ℂ := specGap z₁ (conj z₂) with hΔdef
  set vs : ℂ := vStarPair m₁ (conj m₂) with hvsdef
  set v₀ : ℝ := vStarReal E with hv0def
  have hv₀ : κ ≤ v₀ := k0
  have hΔn : ‖Δ‖ ≤ P * q ^ 10 := by
    have e : Δ = ((z₁ - E) - conj (z₂ - E)) / (2 * Complex.I) := by
      rw [hΔdef, specGap, map_sub, Complex.conj_ofReal]
      ring
    rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  have hvsn : ‖vs - (v₀ : ℂ)‖ ≤ L * q ^ 10 := by
    have e : vs - (v₀ : ℂ) = ((m₁ - mE) - conj (m₂ - mE)) / (2 * Complex.I) := by
      have h0 : (v₀ : ℂ) = (mE - conj mE) / (2 * Complex.I) := (QD.Lib.RealTEq.sub_conj_div mE).symm
      rw [hvsdef, vStarPair, h0, map_sub]
      ring
    rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith
  obtain ⟨ha1, haa, hα⟩ := coefficient_bounds hτ0 hκ hΔre hvsre hv₀ hΔn hvsn
  have hdτ : P * q ^ 10 / τ = P * q ^ 8 := by
    rw [hτq, div_eq_iff (pow_ne_zero 2 hq0.ne')]
    ring
  rw [hdτ] at haa hα
  -- the two transforms
  set v : Λ → ℂ := traceGap g₁ (fun x => conj (g₂ x)) with hvdef
  set w₀ : Λ → ℂ := fun x => (((g x).im : ℝ) : ℂ) - (v₀ : ℂ) with hw0
  set w : Λ → ℂ := fun x => v x - vs with hw
  have h𝒬 : ‖𝒬‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  have hcell : ∀ Q ∈ 𝒢.parts, boxMean Q (fun y => ‖w₀ y‖ ^ 2) ≤ (κ / 16) ^ 2 := fun Q hQ =>
    QD.Lib.InputchangeShared.boxMean_sub_im_le (hrms Q hQ)
  have hN : ‖Matrix.diagonal w₀ * 𝒬‖ ≤ κ / 16 :=
    QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 w₀ (by positivity) hcell
  have hww : ∀ x, ‖w x - w₀ x‖ ≤ q ^ 7 + L * q ^ 10 := by
    intro x
    have e : w x - w₀ x = (v x - (((g x).im : ℝ) : ℂ)) - (vs - (v₀ : ℂ)) := by
      simp only [hw, hw0]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hvsn)
    exact norm_traceGap_sub_im_le (e7 ▸ (hg x).1) (e7 ▸ (hg x).2)
  have hT0 : realT 𝒬 s E g = 1 + (v₀ : ℂ)⁻¹ • (Matrix.diagonal w₀ * 𝒬) := by
    have hcoef : (τ : ℂ) / (0 + (τ : ℂ) * (v₀ : ℂ)) = (v₀ : ℂ)⁻¹ := by
      rw [zero_add, div_mul_eq_div_div, div_self (by exact_mod_cast hτ0.ne'), one_div]
    rw [QD.Lib.RealTEq.realT_eq, hst, transformT, ← hv0def, hcoef]
  have hT' : T' = 1 + ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal w * 𝒬) := by
    change transformT 𝒬 (1 - s) Δ (vStarPair m₁ (scStieltjes (conj z₂))) v = _
    rw [QD.Lib.Semicircle.scStieltjes_conj, ← hm2, hst, transformT]
  have hT01 : ‖realT 𝒬 s E g - 1‖ ≤ 1 / 16 := by
    have h := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 (A := A) (r := κ / 16) hs1 hEA hA (by positivity) hrms
    refine h.trans ?_
    rw [div_le_iff₀ (hκ.trans_le hκA)]
    linarith
  have hqL : L * q ^ 10 ≤ L * q ^ 7 := mul_le_mul_of_nonneg_left (hqpow (by norm_num)) hL
  have hδ : q ^ 7 + L * q ^ 10 ≤ (1 + L) * q ^ 7 := by linarith
  have hdT : ‖T' - realT 𝒬 s E g‖ ≤ CT * q ^ 7 := by
    rw [hT', hT0]
    refine (norm_transform_change_le h𝒬 ha1 haa (by positivity) hww hN).trans ?_
    have h8 : L * q ^ 10 + P * q ^ 8 ≤ (L + P) * q ^ 7 := by
      have := mul_le_mul_of_nonneg_left (hqpow (show 7 ≤ 8 by norm_num)) hP
      linarith
    have h1 : 1 / κ * (q ^ 7 + L * q ^ 10) ≤ (1 + L) / κ * q ^ 7 := by
      refine (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq ?_
      ring
    have h2 : (L * q ^ 10 + P * q ^ 8) / κ ^ 2 * (κ / 16) ≤ (L + P) / κ * q ^ 7 := by
      have e : (L * q ^ 10 + P * q ^ 8) / κ ^ 2 * (κ / 16) = (L * q ^ 10 + P * q ^ 8) / κ / 16 := by
        field_simp
      have h0 : 0 ≤ (L * q ^ 10 + P * q ^ 8) / κ := by positivity
      have h3 := div_le_div_of_nonneg_right h8 hκ.le
      have e' : (L + P) * q ^ 7 / κ = (L + P) / κ * q ^ 7 := by ring
      rw [e]
      linarith
    rw [hCT, add_mul]
    exact add_le_add h1 h2
  have hCTq : CT * q ^ 7 ≤ 1 / 16 := by
    refine (mul_le_mul_of_nonneg_left (hq_le 7 (by norm_num)) hCT0).trans ?_
    rw [hqdef, ← div_eq_mul_inv, div_le_iff₀ hJ0]
    linarith
  have hT08 : ‖realT 𝒬 s E g - 1‖ ≤ 1 / 8 := hT01.trans (by norm_num)
  have hT'8 : ‖T' - 1‖ ≤ 1 / 8 := by
    have h := norm_sub_le_norm_sub_add_norm_sub T' (realT 𝒬 s E g) 1
    linarith
  -- the walk matrix and the factor bounds
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hcnn hdeg
  change ‖cplx S‖ ≤ 1 at hS
  have h1S : ‖1 - cplx S‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := QD.Lib.Approx.norm_one_le (n := Λ)
    linarith
  set X : Matrix Λ Λ ℂ := twoRes G Gᴴ with hXdef
  obtain ⟨⟨-, hτX, hu, hi⟩, -⟩ := hfac
  obtain ⟨-, hτX', hu', hi'⟩ := hpair
  have hCK : Cfac ≤ K := le_abs_self _
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hτd : ‖(τ : ℂ) • (X' - X)‖ ≤ q ^ 7 := by
    rw [norm_smul, hτn, hτq]
    refine (mul_le_mul_of_nonneg_left (e5 ▸ hX) (by positivity)).trans_eq ?_
    ring
  have hF := norm_transfer_change_le S τ h1S (hτX.trans hCK) hτd hu hu' (hi.trans hCK) (hi'.trans hCK)
  have hFn := norm_transfer_le_of_factors S τ (hτX.trans hCK) (hi.trans hCK)
  have hFn' := norm_transfer_le_of_factors S τ (hτX'.trans hCK) (hi'.trans hCK)
  have hC := norm_comparison_change_le (formP_near_one hT08).2 (formP_near_one hT'8).2 hFn hFn' hdT hF
  have hU := norm_formU_change_le hS hτ0 hT08 hT'8 hdT
  have hrC : realC S 𝒬 s E g G = comparisonC (realT 𝒬 s E g) (transfer S τ X) := by rw [realC, hst]
  have hrU : realU S 𝒬 s E g = formU S τ (realT 𝒬 s E g) := by rw [realU, hst]
  constructor
  · change ‖transfer S τ X' - transfer S τ X‖ + ‖comparisonC T' (transfer S τ X') - realC S 𝒬 s E g G‖ +
      ‖formU S τ T' - realU S 𝒬 s E g‖ ≤ _
    rw [hrC, hrU, e6]
    refine (add_le_add (add_le_add hF hC) hU).trans ?_
    have e : (K + 2 * K ^ 3) * q ^ 7 + (4 * (1 + K * K) * (CT * q ^ 7) + 4 * ((K + 2 * K ^ 3) * q ^ 7)) +
        64 * (CT * q ^ 7) = C₁ * q ^ 7 := by
      rw [hC1]
      ring
    rw [e]
    exact mul_le_mul (le_max_left _ _) (hqpow (by norm_num)) (by positivity)
      (le_trans (by positivity) (le_max_left C₁ C₂))
  · -- the compensating diagonal
    have hdiag : ∀ x, ‖(T'ᵀ *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 1 + (3 + L) / κ := by
      intro x
      have e : T'ᵀ *ᵥ (fun _ => (1 : ℂ)) =
          (fun _ => 1) + ((τ : ℂ) / (Δ + τ * vs)) • (cellAverage 𝒢 *ᵥ w) := by
        have h1 : (Matrix.diagonal w)ᵀ *ᵥ (fun _ : Λ => (1 : ℂ)) = w := by
          funext y
          rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, mul_one]
        rw [hT', Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1,
          QD.Lib.cellAverage_transpose]
      have hsplit : cellAverage 𝒢 *ᵥ w = cellAverage 𝒢 *ᵥ w₀ + cellAverage 𝒢 *ᵥ (w - w₀) := by
        rw [← Matrix.mulVec_add, add_sub_cancel]
      have h0 := norm_cellAverage_mulVec_le_of_sq 𝒢 hcell x
      have hq7 : q ^ 7 + L * q ^ 10 ≤ 1 + L :=
        add_le_add (pow_le_one₀ hq0.le hq1) (mul_le_of_le_one_right hL (pow_le_one₀ hq0.le hq1))
      have h1 := QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 (w := w - w₀) (b := 1 + L)
        (fun y => (hww y).trans hq7) x
      have hsum : ‖(cellAverage 𝒢 *ᵥ w) x‖ ≤ 3 + L := by
        rw [hsplit, Pi.add_apply]
        refine (norm_add_le _ _).trans ?_
        have : (κ / 16) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        linarith
      rw [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul]
      refine add_le_add le_rfl ((mul_le_mul ha1 hsum (norm_nonneg _) (by positivity)).trans_eq ?_)
      ring
    have hD : ‖Matrix.diagonal (T'ᵀ *ᵥ fun _ => (1 : ℂ))‖ ≤ 1 + (3 + L) / κ :=
      QD.Lib.norm_diagonal_le (by positivity) hdiag
    change ‖alphaTau τ Δ (vStarPair m₁ (scStieltjes (conj z₂))) • Matrix.diagonal (T'ᵀ *ᵥ fun _ => (1 : ℂ))‖ ≤ _
    rw [QD.Lib.Semicircle.scStieltjes_conj, ← hm2, ← hvsdef, norm_smul, e8]
    refine (mul_le_mul hα hD (norm_nonneg _) (by positivity)).trans ?_
    have e : P * q ^ 8 / κ * (1 + (3 + L) / κ) = C₂ * q ^ 8 := by
      rw [hC2]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QD.M9ChangeformsClaim
