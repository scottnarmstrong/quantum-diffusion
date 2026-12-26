module

public import QD.Proofs.M9Energy.Weights
public import QD.Lib.MatrixBasics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The entries of `𝒞⁰ - Φ` far from the diagonal

The band approximation used in the proof of Lemma 14.11: on the real event of
Lemma 14.10(i), for `J` large, the entries of `𝒞⁰ - Φ` at distances at least `J^{10}` are at most `n^{-30}`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Filter Topology

open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conditions on the length `J` for the band approximation. -/
structure Large (Cf Cg v0 J : ℝ) : Prop where
  one : 1 ≤ J
  slope : 108 ≤ J ^ 5
  grid : Cg ≤ J ^ 8
  far : Real.log 4 + 9 / 2 * Real.log J + 3 * J ^ (1 / 4 : ℝ) ≤ √J / 108
  inv : 9 * (√J)⁻¹ + 2 * Cf * (J ^ 9)⁻¹ ≤ 1 / (2 * Cf)
  three : 3 ≤ √J
  two : 2 ≤ J ^ 9
  transform : (J ^ 3 / v0 + 1) * (2 * (J ^ 9)⁻¹ * (Cg * J)) ≤ 1
  smooth : J ^ 2 * (2 * (J ^ 9)⁻¹) ≤ 1 / 2
  last : Real.log ((Cf + 1) ^ 2 * (1 + 2 * Cf * (Cf + 1)) + 3) + 30 * J ^ (1 / 4 : ℝ) ≤ J

lemma norm_cj_transform_le {J v0 Cg : ℝ} (hv0 : 0 < v0) (hCg : 0 ≤ Cg) (hJ : 0 ≤ J) (𝒢 : Finpartition Λ)
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Cg * J) {vs : ℝ} (hvs : v0 ≤ vs) (v : Λ → ℝ)
    (hv : ∀ x, |v x| ≤ J ^ 3) (d : Λ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hθD : θ * (Cg * J) ≤ 1)
    (hsmall : (J ^ 3 / v0 + 1) * (2 * θ * (Cg * J)) ≤ 1)
    (hd : ∀ x y : Λ, |d x - d y| ≤ θ * supDist x.1 y.1) :
    let T := 1 + Matrix.diagonal (fun x => ((v x / vs - 1 : ℝ) : ℂ)) * cellAverage 𝒢
    ‖cj d T - T‖ ≤ 1 := by
  intro T
  have hQ := norm_cj_cellAverage_sub_le 𝒢 h𝒢 hθ (mul_nonneg hCg hJ) hθD d hd
  have hdiag : ‖Matrix.diagonal (fun x => ((v x / vs - 1 : ℝ) : ℂ))‖ ≤ J ^ 3 / v0 + 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ abs_one.le)
    rw [abs_div, abs_of_pos (hv0.trans_le hvs)]
    exact div_le_div₀ (by positivity) (hv x) hv0 hvs
  have e : cj d T - T = Matrix.diagonal (fun x => ((v x / vs - 1 : ℝ) : ℂ)) * (cj d (cellAverage 𝒢) - cellAverage 𝒢) := by
    simp only [T, cj_add, cj_one, cj_diagonal_mul, Matrix.mul_sub]
    abel
  rw [e]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hdiag hQ (norm_nonneg _) (by positivity)).trans hsmall)

/-- The far entries of `X⁺` conjugated: `τ‖e^{d} X e^{-d} - X‖` is small. -/
lemma tau_norm_cj_twoRes_le {J : ℝ} (hJ : 1 ≤ J) (hslope : 108 ≤ J ^ 5)
    (hfar : Real.log 4 + 9 / 2 * Real.log J + 3 * J ^ (1 / 4 : ℝ) ≤ √J / 108)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG : ‖G‖ ≤ J ^ 3)
    (hdec : ∀ x y, ‖block G x y‖ ≤ 2 * J ^ 3 * Real.exp (-((108 * J ^ 4)⁻¹ * supDist x.1 y.1)))
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card Λ ≤ n ^ 3) (hlog : Real.log n ≤ J ^ (1 / 4 : ℝ)) (d : Λ → ℝ)
    (hd : ∀ x y : Λ, |d x - d y| ≤ (J ^ 9)⁻¹ * supDist x.1 y.1) :
    tauOf J * ‖cj d (twoRes G Gᴴ) - twoRes G Gᴴ‖ ≤ 3 * (√J)⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have hr : 0 < √J := Real.sqrt_pos.2 hJ0
  have hr2 : √J ^ 2 = J := Real.sq_sqrt hJ0.le
  have hτ : tauOf J = (J ^ 2)⁻¹ := by rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  have hθ : (J ^ 9)⁻¹ ≤ (108 * J ^ 4)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have : J ^ 9 = J ^ 5 * J ^ 4 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hslope (by positivity)
  have hR : (J ^ 9)⁻¹ * (J ^ 4 * √J) ≤ 1 := by
    rw [inv_mul_le_one₀ (by positivity)]
    have h1 : √J ≤ J ^ 5 := by
      refine le_trans ?_ (le_self_pow₀ hJ (by norm_num))
      exact Real.sqrt_le_iff.2 ⟨hJ0.le, by nlinarith⟩
    calc J ^ 4 * √J ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = J ^ 9 := by ring
  have h := norm_cj_twoRes_sub_le G (b := J ^ 3) (θ₁ := (108 * J ^ 4)⁻¹) (θ₂ := (J ^ 9)⁻¹) (R := J ^ 4 * √J) hG hdec
    (by positivity) hθ hR (by positivity) d hd
  have hexp : (108 * J ^ 4)⁻¹ * (J ^ 4 * √J) = √J / 108 := by field_simp
  rw [hexp] at h
  have hfar' : 4 * J ^ 4 * √J * (n : ℝ) ^ 3 * Real.exp (-(√J / 108)) ≤ 1 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have e1 : 4 * J ^ 4 * √J * (n : ℝ) ^ 3 =
        Real.exp (Real.log 4 + 9 / 2 * Real.log J + 3 * Real.log n) := by
      have e2 : J ^ 4 * √J = Real.exp (9 / 2 * Real.log J) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hJ0, Real.rpow_def_of_pos hJ0]
        norm_num [mul_comm]
      have e3 : (n : ℝ) ^ 3 = Real.exp (3 * Real.log n) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), ← e2, ← e3]
      ring
    rw [e1, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hcard' : (Fintype.card Λ : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hcard
  have hfin : (J ^ 2)⁻¹ * (Fintype.card Λ * ((2 * J ^ 3) ^ 2 * Real.exp (-(√J / 108)))) ≤ (√J)⁻¹ := by
    have e : (J ^ 2)⁻¹ * ((n : ℝ) ^ 3 * ((2 * J ^ 3) ^ 2 * Real.exp (-(√J / 108)))) =
        (√J)⁻¹ * (4 * J ^ 4 * √J * (n : ℝ) ^ 3 * Real.exp (-(√J / 108))) := by
      field_simp
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard' (by positivity)) (by positivity)) ?_
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hfar'
  have hnear : (J ^ 2)⁻¹ * (2 * (J ^ 9)⁻¹ * (J ^ 4 * √J) * (J ^ 3) ^ 2) = 2 * (√J)⁻¹ := by
    field_simp
    rw [hr2]
  rw [hτ]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_add, hnear]
  linarith

/-- On the real event, the entries of `𝒞⁰ - Φ` at distances at least `J^{10}` are at most `n^{-30}`. -/
lemma far_entry_le {Cf Cg v0 J : ℝ} (hCf : 1 ≤ Cf) (hCg : 0 ≤ Cg) (hv0 : 0 < v0) (hL : Large Cf Cg v0 J)
    {S : Matrix Λ Λ ℝ} (hS : IsWalk S) (𝒢 : Finpartition Λ)
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Cg * J) {E : ℝ} (hE : v0 ≤ √(4 - E ^ 2) / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} (hHr : IsRangeOne H) (hH : ‖H‖ ≤ J)
    (hu : IsUnit (shiftedArg H S (timeOf J) E g))
    (hg : ∀ x, g x = siteTrace (shiftedResolvent H S (timeOf J) E g) x)
    (hG : ‖shiftedResolvent H S (timeOf J) E g‖ ≤ J ^ 3)
    (hfac : TransferFactorBounds S (tauOf J) Cf (realT (cellAverage 𝒢) (timeOf J) E g)
      (twoRes (shiftedResolvent H S (timeOf J) E g) (shiftedResolvent H S (timeOf J) E g)ᴴ))
    {n : ℕ} (hn : 0 < n) (hcard : Fintype.card Λ ≤ n ^ 3) (hlog : Real.log n ≤ J ^ (1 / 4 : ℝ))
    (x y : Λ) (hxy : J ^ 10 ≤ (supDist x.1 y.1 : ℝ)) :
    ‖(realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) E g) - phi J S) x y‖ ≤
      ((n : ℝ) ^ 30)⁻¹ := by
  set G := shiftedResolvent H S (timeOf J) E g with hGdef
  have hJ1 := hL.one
  have hJ0 : 0 < J := by linarith
  have hr : 0 < √J := Real.sqrt_pos.2 hJ0
  have hτ : tauOf J = (J ^ 2)⁻¹ := by rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
  have hτ' : 1 - timeOf J = tauOf J := by
    rw [timeOf, tauOf]
    ring
  have hτ0 : 0 < tauOf J := by rw [hτ]; positivity
  have hs : timeOf J < 1 := by linarith
  have hvs : 0 < √(4 - E ^ 2) / 2 := hv0.trans_le hE
  set θ : ℝ := (J ^ 9)⁻¹ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have h2θ : 2 * θ ≤ 1 := by
    rw [hθ, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hL.two
  set d : Λ → ℝ := fun v => θ * supDist v.1 y.1 with hd
  have hlip : ∀ u v : Λ, |d u - d v| ≤ θ * supDist u.1 v.1 := by
    intro u v
    have h1 := QD.Lib.Walk.supDist_triangle u.1 v.1 y.1
    have h2 := QD.Lib.Walk.supDist_triangle v.1 u.1 y.1
    rw [QD.Lib.SupDist.supDist_comm v.1 u.1] at h2
    have h3 : |(supDist u.1 y.1 : ℝ) - supDist v.1 y.1| ≤ supDist u.1 v.1 := by
      rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    simp only [hd]
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ0]
    exact mul_le_mul_of_nonneg_left h3 hθ0
  have hlip' : ∀ u v : Λ, |(-d u) - (-d v)| ≤ θ * supDist u.1 v.1 := fun u v => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip u v
  -- the resolvent and `X⁺`
  have hdec : ∀ u v : Λ, ‖block G u v‖ ≤ 2 * J ^ 3 * Real.exp (-((108 * J ^ 4)⁻¹ * supDist u.1 v.1)) := by
    refine block_resolvent_le hHr S (timeOf J) E g hu hH (by positivity) hG (by positivity) ?_ ?_
    · refine inv_le_one_of_one_le₀ ?_
      have : 1 ≤ J ^ 4 := one_le_pow₀ hJ1
      linarith
    · exact le_of_eq (by field_simp)
  have hX := tau_norm_cj_twoRes_le hJ1 hL.slope hL.far G hG hdec hn hcard hlog d hlip
  obtain ⟨hTn, hτX, hunit, hinv⟩ := hfac
  have hη1 : 3 * (√J)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hr]
    exact hL.three
  have hF : ‖cj d (transfer S (tauOf J) (twoRes G Gᴴ))‖ ≤ 1 + 2 * Cf * (Cf + 1) := by
    refine norm_cj_transfer_le hS hτ0.le hCf hunit hinv hτX d hθ0 h2θ hlip hX hη1 ?_
    refine le_trans (le_of_eq ?_) hL.inv
    rw [hθ]
    ring
  -- the transform
  set T := realT (cellAverage 𝒢) (timeOf J) E g with hT
  have hTeq := realT_eq (cellAverage 𝒢) hs hvs g
  rw [← hT] at hTeq
  have hv : ∀ u, |(g u).im| ≤ J ^ 3 := fun u => by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [hg]
    exact (QD.Lib.SiteBounds.norm_siteTrace_le _ _).trans hG
  have hθD : θ * (Cg * J) ≤ 1 := by
    rw [hθ, inv_mul_le_one₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hL.grid hJ0.le).trans_eq (by ring)
  have hTc : ∀ e : Λ → ℝ, (∀ u v : Λ, |e u - e v| ≤ θ * supDist u.1 v.1) → ‖cj e T‖ ≤ Cf + 1 := by
    intro e he
    have h := norm_cj_transform_le hv0 hCg hJ0.le 𝒢 h𝒢 hE (fun u => (g u).im) hv e hθ0 hθD hL.transform he
    rw [← hTeq] at h
    have h' := norm_le_norm_add_norm_sub' (cj e T) T
    have hTn' : ‖T‖ ≤ Cf := hTn
    linarith
  have hC : ‖cj d (realC S (cellAverage 𝒢) (timeOf J) E g G)‖ ≤ (Cf + 1) ^ 2 * (1 + 2 * Cf * (Cf + 1)) := by
    rw [realC, comparisonC, hτ', ← hT, cj_mul, cj_mul, cj_transpose]
    have h1 : ‖(cj (fun u => -d u) T)ᵀ‖ ≤ Cf + 1 :=
      (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (hTc _ hlip')
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul (mul_le_mul h1 hF (norm_nonneg _) (by linarith)) (hTc d hlip) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hP : ‖cj d (phi J S)‖ ≤ 3 :=
    norm_cj_phi_le hS J d hθ0 (by linarith) hL.smooth hlip
  set K : ℝ := (Cf + 1) ^ 2 * (1 + 2 * Cf * (Cf + 1)) + 3 with hK
  have hK0 : 0 < K := by positivity
  have hY : ‖cj d (realC S (cellAverage 𝒢) (timeOf J) E g G - phi J S)‖ ≤ K := by
    rw [cj_sub]
    exact (norm_sub_le _ _).trans (add_le_add hC hP)
  have he := (QD.Lib.Walk.norm_entry_le_norm _ x y).trans hY
  rw [cj_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at he
  have hdxy : J ≤ d x - d y := by
    have h1 : d y = 0 := by simp [hd, QD.Lib.Walk.supDist_self]
    rw [h1, sub_zero]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hxy hθ0)
    rw [hθ]
    field_simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbig : K * (n : ℝ) ^ 30 ≤ Real.exp J := by
    have e : K * (n : ℝ) ^ 30 = Real.exp (Real.log K + 30 * Real.log n) := by
      have e3 : (n : ℝ) ^ 30 = Real.exp (30 * Real.log n) := by
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
      rw [Real.exp_add, Real.exp_log hK0, ← e3]
    rw [e, Real.exp_le_exp]
    have := hL.last
    rw [← hK] at this
    linarith
  have h2 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hdxy) (norm_nonneg _)).trans he
  rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hK0
  rw [mul_one, mul_left_comm, mul_comm (‖_‖)]
  exact (mul_le_mul_of_nonneg_right hbig (norm_nonneg _)).trans h2

lemma tendsto_inv_pow_atTop {k : ℕ} (hk : k ≠ 0) : Tendsto (fun J : ℝ => (J ^ k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)

lemma tendsto_rpow_quarter_div {b : ℝ} (hb : 1 / 4 < b) :
    Tendsto (fun J : ℝ => J ^ (1 / 4 : ℝ) / J ^ b) atTop (𝓝 0) := by
  refine (tendsto_rpow_neg_atTop (sub_pos.2 hb)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [neg_sub, Real.rpow_sub hJ]

lemma eventually_far : ∀ᶠ J : ℝ in atTop,
    Real.log 4 + 9 / 2 * Real.log J + 3 * J ^ (1 / 4 : ℝ) ≤ √J / 108 := by
  have h1 : Tendsto (fun J : ℝ => Real.log 4 * (J ^ (1 / 2 : ℝ))⁻¹ + 9 / 2 * (Real.log J / J ^ (1 / 2 : ℝ)) +
      3 * (J ^ (1 / 4 : ℝ) / J ^ (1 / 2 : ℝ))) atTop (𝓝 (Real.log 4 * 0 + 9 / 2 * 0 + 3 * 0)) :=
    (((tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))).const_mul _).add
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul _)).add
      ((tendsto_rpow_quarter_div (by norm_num)).const_mul _)
  simp only [mul_zero, add_zero] at h1
  filter_upwards [h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 108), eventually_gt_atTop 0] with J h hJ
  have hr : 0 < J ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hJ _
  have e : Real.log 4 * (J ^ (1 / 2 : ℝ))⁻¹ + 9 / 2 * (Real.log J / J ^ (1 / 2 : ℝ)) +
      3 * (J ^ (1 / 4 : ℝ) / J ^ (1 / 2 : ℝ)) =
      (Real.log 4 + 9 / 2 * Real.log J + 3 * J ^ (1 / 4 : ℝ)) / J ^ (1 / 2 : ℝ) := by ring
  rw [e, div_le_iff₀ hr] at h
  rw [Real.sqrt_eq_rpow]
  linarith

lemma eventually_last (c : ℝ) : ∀ᶠ J : ℝ in atTop, c + 30 * J ^ (1 / 4 : ℝ) ≤ J := by
  have h1 : Tendsto (fun J : ℝ => c * J⁻¹ + 30 * (J ^ (1 / 4 : ℝ) / J ^ (1 : ℝ))) atTop (𝓝 (c * 0 + 30 * 0)) :=
    (tendsto_inv_atTop_zero.const_mul _).add ((tendsto_rpow_quarter_div (by norm_num)).const_mul _)
  simp only [mul_zero, add_zero, Real.rpow_one] at h1
  filter_upwards [h1.eventually_le_const one_pos, eventually_gt_atTop 0] with J h hJ
  have e : c * J⁻¹ + 30 * (J ^ (1 / 4 : ℝ) / J) = (c + 30 * J ^ (1 / 4 : ℝ)) / J := by ring
  rwa [e, div_le_one hJ] at h

lemma eventually_large {Cf : ℝ} (hCf : 1 ≤ Cf) (Cg v0 : ℝ) : ∀ᶠ J : ℝ in atTop, Large Cf Cg v0 J := by
  have h9 := tendsto_inv_pow_atTop (k := 9) (by norm_num)
  have hinv : ∀ᶠ J : ℝ in atTop, 9 * (√J)⁻¹ + 2 * Cf * (J ^ 9)⁻¹ ≤ 1 / (2 * Cf) := by
    have h := ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 9).add (h9.const_mul (2 * Cf))
    simp only [mul_zero, add_zero] at h
    exact h.eventually_le_const (by positivity)
  have htr : ∀ᶠ J : ℝ in atTop, (J ^ 3 / v0 + 1) * (2 * (J ^ 9)⁻¹ * (Cg * J)) ≤ 1 := by
    have h := ((tendsto_inv_pow_atTop (k := 5) (by norm_num)).const_mul (2 * Cg / v0)).add
      ((tendsto_inv_pow_atTop (k := 8) (by norm_num)).const_mul (2 * Cg))
    simp only [mul_zero, add_zero] at h
    filter_upwards [h.eventually_le_const one_pos, eventually_gt_atTop 0] with J h hJ
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hsm : ∀ᶠ J : ℝ in atTop, J ^ 2 * (2 * (J ^ 9)⁻¹) ≤ 1 / 2 := by
    have h := (tendsto_inv_pow_atTop (k := 7) (by norm_num)).const_mul 2
    simp only [mul_zero] at h
    filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0] with J h hJ
    refine le_trans (le_of_eq ?_) h
    field_simp
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)).eventually_ge_atTop 108,
    (tendsto_pow_atTop (α := ℝ) (n := 8) (by norm_num)).eventually_ge_atTop Cg,
    eventually_far, hinv, Real.tendsto_sqrt_atTop.eventually_ge_atTop 3,
    (tendsto_pow_atTop (α := ℝ) (n := 9) (by norm_num)).eventually_ge_atTop 2, htr, hsm,
    eventually_last (Real.log ((Cf + 1) ^ 2 * (1 + 2 * Cf * (Cf + 1)) + 3))]
    with J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end QD.M9Energy
