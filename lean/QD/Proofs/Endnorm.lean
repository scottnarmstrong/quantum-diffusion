module

public import QD.Statements.M1.M1Inverse
public import QD.Statements.M9.Endnorm
public import QD.Lib.BulkInterval
public import QD.Lib.CubeBox
public import QD.Lib.HeightLength
public import QD.Lib.MomentKernel
public import QD.Lib.SiteFacts
public import QD.Lib.WalkKernelReal
public import QD.Lib.WalkKernelSame

/-!
# Lemma 14.2 (End-norm bound) 

* `endnorm_bound`: the first assertion, (5.5) of Lemma 5.4 with `|Λ| = n³` and `n³ + 1 ≤ (n+1)³`.
* `ratio_le`: the crude bounds give `max v / min v ≤ R²`.
* `strict_bound`: at one parameter, `‖τX⁺⁺S‖ ≤ 1/2` from the distance to the same-sign reference, then the first assertion.
* `eventually_length`, `ceil_logb_bound`: the conditions "`J` large", with `J^{3ν₀/2} log(n+1) ≤ C B³ J^{3ν₀/2} log J`.
* `bulkEnlargement_le` (`QD.Lib.BulkInterval`): the enlargement of the bulk interval vanishes as `J₀ → ∞`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

open Filter Topology QD.Lib.BulkInterval

namespace QD.Endnorm

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `log₂(|Λ| + 1) ≤ 3 log₂(n + 1)` on a cube of side `n`. -/
lemma logb_card_le {n : ℕ} (h : IsCubeOfSide Λ n) :
    Real.logb 2 ((Fintype.card Λ : ℝ) + 1) ≤ 3 * Real.logb 2 ((n : ℝ) + 1) := by
  have h3 : Real.logb 2 (((n : ℝ) + 1) ^ 3) = 3 * Real.logb 2 ((n : ℝ) + 1) := by
    rw [Real.logb_pow]
    norm_num
  rw [← h3, QD.Lib.SiteFacts.card_of_isCubeOfSide h]
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  nlinarith

/-- A nonempty cube has positive side. -/
lemma one_le_side [Nonempty Λ] {n : ℕ} (h : IsCubeOfSide Λ n) : 1 ≤ n := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := QD.Lib.SiteFacts.card_of_isCubeOfSide h
  have h2 : 0 < Fintype.card Λ := Fintype.card_pos
  subst h0
  omega

/-- **The first assertion** of Lemma 14.2. -/
lemma endnorm_bound (hm : QD.M1Inverse.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {E η : ℝ} (hη : 0 ≤ η) {g : Λ → ℂ}
    (hg : (0 < η ∧ IsUpperSolution H' (walkMatrix c Λ) s ⟨E, η⟩ g) ∨
      (η = 0 ∧ IsPositiveBranch H' (walkMatrix c Λ) s E g))
    (hY : matOpNorm (((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) * cplx (walkMatrix c Λ))) ≤ 1 / 2) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
      (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) * cplx (walkMatrix c Λ))) ∧
    ∀ ϱ : ℝ, (∀ x y, (g x).im ≤ ϱ * (g y).im) →
      normInfInf (1 - ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g)
        (shiftedResolvent H' (walkMatrix c Λ) s ⟨E, η⟩ g) * cplx (walkMatrix c Λ)))⁻¹ ≤
        1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * ϱ := by
  obtain ⟨hU, hv, hb⟩ := hm cstar hc0 hc1 Λ (QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube (one_le_side hcube)) c hc hdeg
    M hM H' hH s hs0 hs1 E η hη g hg hY
  refine ⟨hU, fun ϱ hϱ => ?_⟩
  have hϱ1 : 1 ≤ ϱ := by
    obtain ⟨x⟩ := ‹Nonempty Λ›
    exact (le_mul_iff_one_le_left (hv x)).1 (hϱ x x)
  refine Finset.sup'_le _ _ fun x _ => ((hb ϱ hϱ).1 x).trans ?_
  have hceil : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) ≤ (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) := by
    exact_mod_cast Int.ceil_mono (logb_card_le hcube)
  have := mul_le_mul_of_nonneg_right hceil (zero_le_one.trans hϱ1)
  linarith

/-- The crude bounds `R⁻¹ ≤ Im G_{xx} ≤ R` give `max v / min v ≤ R²`. -/
lemma ratio_le (hM : 1 ≤ M) {R ϱ : ℝ} (hR : 0 < R) (hϱ : R * R ≤ ϱ) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : Λ → ℂ} (hg : ∀ x, g x = siteTrace G x)
    (hb : ∀ x, (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef) (x y : Λ) :
    (g x).im ≤ ϱ * (g y).im := by
  have hx := (QD.Lib.SiteFacts.im_g_bounds hM hg hb x).2
  have hy := (QD.Lib.SiteFacts.im_g_bounds hM hg hb y).1
  have h1 : R * R * R⁻¹ ≤ ϱ * (g y).im :=
    mul_le_mul hϱ hy (inv_nonneg.2 hR.le) ((mul_nonneg hR.le hR.le).trans hϱ)
  rw [mul_inv_cancel_right₀ hR.ne'] at h1
  exact hx.trans h1

/-- **One parameter of the second assertion**: from the distance to the same-sign reference `K`, the bound on `K`, the ratio
of `v` and "`J` large", the strict bound `‖(Id - τX⁺⁺S)⁻¹‖_{∞→∞} < J^{0.001}`. -/
lemma strict_bound (hm : QD.M1Inverse.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    [Nonempty Λ] (hcube : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) {J : ℝ} (hJ : 1 ≤ J) {E η : ℝ}
    (hη : 0 ≤ η) {g : Λ → ℂ}
    (hg : (0 < η ∧ IsUpperSolution H' (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ g) ∨
      (η = 0 ∧ IsPositiveBranch H' (walkMatrix c Λ) (timeOf J) E g))
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : G = shiftedResolvent H' (walkMatrix c Λ) (timeOf J) ⟨E, η⟩ g)
    {K : Matrix Λ Λ ℂ} (hX : tauOf J * ‖twoRes G G - K‖ ≤ 1 / 4) (hK : tauOf J * ‖K‖ ≤ 1 / 4) {ϱ : ℝ}
    (hv : ∀ x y, (g x).im ≤ ϱ * (g y).im)
    (hnum : 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * ϱ < J ^ (0.001 : ℝ)) :
    IsUnit (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) ∧
      normInfInf (1 - ((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ)))⁻¹ < J ^ (0.001 : ℝ) := by
  have hτ : 0 ≤ tauOf J := Real.rpow_nonneg (zero_le_one.trans hJ) _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  have hs : 1 - timeOf J = tauOf J := by
    unfold timeOf tauOf
    ring
  have hs0 : 0 ≤ timeOf J := by linarith
  have hs1 : timeOf J ≤ 1 := by linarith
  have hS := QD.Lib.Moment.norm_cplx_walkMatrix_le (Λ := Λ) (fun x j => hc0.le.trans (hc x j)) hdeg
  have hY : ‖((tauOf J : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have h1 : ‖twoRes G G * cplx (walkMatrix c Λ)‖ ≤ ‖K‖ + ‖twoRes G G - K‖ :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans (norm_le_insert' _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    linarith
  subst hG
  rw [← hs] at hY ⊢
  have h := endnorm_bound hm hc0 hc1 hcube hc hdeg hM hH hs0 hs1 hη hg hY
  exact ⟨h.1, (h.2 ϱ hv).trans_lt hnum⟩

/-- The conditions "`J` large" of the second assertion. -/
lemma eventually_length (C Cbulk K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ J : ℝ in atTop, 2 ≤ J ∧ J ^ (-2 : ℝ) * C ≤ 1 / 4 ∧ J ^ (-2 : ℝ) ≤ 1 / 2 ∧ J ^ (-10 : ℝ) ≤ δ ∧
      Cbulk * (2 * J ^ (-2 : ℝ)) ≤ δ ∧ 5 + K * Real.log J < J ^ (0.0005 : ℝ) := by
  have h2 : Tendsto (fun J : ℝ => J ^ (-2 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop two_pos
  have h10 : Tendsto (fun J : ℝ => J ^ (-10 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have hlog : Tendsto (fun J : ℝ => 5 * J ^ (-(0.0005 : ℝ)) + K * (Real.log J / J ^ (0.0005 : ℝ))) atTop
      (𝓝 (5 * 0 + K * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num)).const_mul 5).add
      ((isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero.const_mul K)
  have hC := (h2.mul_const C).eventually_le_const (u := 1 / 4) (by norm_num)
  have hb := ((h2.const_mul 2).const_mul Cbulk).eventually_le_const (u := δ) (by simpa using hδ)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hC, h2.eventually_le_const (u := 1 / 2) (by norm_num),
    h10.eventually_le_const hδ, hb, hlog.eventually_lt_const (u := 1) (by norm_num)] with J hJ h1 h3 h4 h5 h6
  refine ⟨hJ, h1, h3, h4, h5, ?_⟩
  have hJ0 : 0 < J := by linarith
  have hp : 0 < J ^ (0.0005 : ℝ) := Real.rpow_pos_of_pos hJ0 _
  rw [Real.rpow_neg hJ0.le] at h6
  have e : 5 * (J ^ (0.0005 : ℝ))⁻¹ + K * (Real.log J / J ^ (0.0005 : ℝ)) =
      (5 + K * Real.log J) / J ^ (0.0005 : ℝ) := by ring
  rwa [e, div_lt_one hp] at h6

/-- `1 + ⌈3 log₂(n+1)⌉ J^{3ν₀/2} < J^{0.001}` for `n ≤ J^{B³}` and `J` large. -/
lemma ceil_logb_bound {B ν J : ℝ} {n : ℕ} (hB : 0 ≤ B) (hν : 0 ≤ ν) (hν1 : ν ≤ 10 ^ (-16 : ℤ)) (hJ : 1 ≤ J)
    (hn : (n : ℝ) ≤ J ^ (B ^ 3)) (h : 5 + 3 * B ^ 3 / Real.log 2 * Real.log J < J ^ (0.0005 : ℝ)) :
    1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * J ^ (3 * ν / 2) < J ^ (0.001 : ℝ) := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hpow : 1 ≤ J ^ (B ^ 3) := Real.one_le_rpow hJ (pow_nonneg hB 3)
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ 1 + B ^ 3 * (Real.log J / Real.log 2) := by
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show (n : ℝ) + 1 ≤ 2 * J ^ (B ^ 3) by linarith)).trans_eq ?_
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
      Real.logb_rpow_eq_mul_logb_of_pos hJ0, Real.log_div_log]
  have hceil : (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) ≤ 4 + 3 * B ^ 3 / Real.log 2 * Real.log J := by
    have h1 := Int.ceil_lt_add_one (3 * Real.logb 2 ((n : ℝ) + 1))
    have e : 3 * B ^ 3 / Real.log 2 * Real.log J = 3 * (B ^ 3 * (Real.log J / Real.log 2)) := by ring
    linarith
  have h1 : 1 ≤ J ^ (3 * ν / 2) := Real.one_le_rpow hJ (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hceil (zero_le_one.trans h1)
  calc 1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * J ^ (3 * ν / 2)
      ≤ (5 + 3 * B ^ 3 / Real.log 2 * Real.log J) * J ^ (3 * ν / 2) := by linarith
    _ < J ^ (0.0005 : ℝ) * J ^ (3 * ν / 2) := mul_lt_mul_of_pos_right h (zero_lt_one.trans_le h1)
    _ = J ^ (0.0005 + 3 * ν / 2) := (Real.rpow_add hJ0 _ _).symm
    _ ≤ J ^ (0.001 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hJ ?_
      norm_num at hν1 ⊢
      linarith

/-- **Lemma 14.2**, from Lemma 5.4. -/
theorem proof : QD.M1Inverse.Stmt → QD.Endnorm.Stmt := by
  intro hm
  refine ⟨?_, ?_⟩
  · intro cstar hc0 hc1 n Λ _ hcube c hc hdeg M hM H' hH s hs0 hs1 E η hη g hg S G Y hY
    exact endnorm_bound hm hc0 hc1 hcube hc hdeg hM hH hs0 hs1 hη hg hY
  intro a b ha hab hb cstar hc0 hc1
  refine ⟨0, 0, fun Cpr Cbulk _ hCbulk => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, ?_⟩⟩
  intro p hp _ _ _ _ _ _ Cemp _ _ _ _ CG
  obtain ⟨hν0, hν1, -, hb3, -, -, -, -, -, -, -, -, hBmax, -, -⟩ := hp
  have hB : 2 ≤ p.B := by
    have h1 : 1000 * p.b₃ < p.B := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hBmax
    have h2 : (1 : ℝ) ≤ 26000 * 10 ^ 16 := by norm_num
    linarith
  set A : ℝ := max |a| |b| with hAdef
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hAI : ∀ x ∈ Set.Icc a b, |x| ≤ A := fun x hx => abs_le_max_abs_abs hx.1 hx.2
  set A' : ℝ := (14 + A) / 8 with hA'def
  have hA' : A' < 2 := by
    rw [hA'def]
    linarith
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (eventually_length (256 / (4 - A' ^ 2)) Cbulk
    (3 * p.B ^ 3 / Real.log 2) (δ := (2 - A) / 8) (by linarith))
  have hsame : Tendsto (fun M : ℕ => (M : ℝ) ^ (-Numbers.sameSignExp)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [Numbers.sameSignExp])).comp tendsto_natCast_atTop_atTop
  have hlen : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ Numbers.lengthExp)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num [Numbers.lengthExp])).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    ((hsame.eventually_le_const (u := 1 / 4) (by norm_num)).and
      (((hsame.const_mul CG).eventually_le_const (u := 1 / 4) (by norm_num)).and (hlen.eventually_ge_atTop J₁))))
  refine ⟨M₀, fun M hMM c hc hdeg j Λ _ n E 𝒢 Z hd => ?_⟩
  intro S J s τ aerr eerr H' g gZ hH _ hbr hreg hup hgood
  obtain ⟨hM, hsm, hsmCG, hJ₁M⟩ := hM₀ M hMM
  obtain ⟨hcube, -, hnJ, hE, -, -, ηZ, -, hηZ, hZ⟩ := hd
  have hJ0J : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J := lengthJ_zero_le (by linarith) j
  obtain ⟨hJ2, hJC, hJhalf, hJ10, -, hJlog⟩ := hJ₁ J (hJ₁M.trans hJ0J)
  obtain ⟨-, -, hJ0half, -, hJ0bulk, -⟩ := hJ₁ _ hJ₁M
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hEA : |E| ≤ 1 + A / 2 + (2 - A) / 8 := by
    refine (abs_le_of_mem_intervalJ hab hAI hE).trans ?_
    have := (bulkEnlargement_le hB hCbulk j hJ0half).trans hJ0bulk
    linarith
  have hEA' : |E| ≤ A' := by
    rw [hA'def]
    linarith
  have hC : J ^ (-2 : ℝ) * (8 / (4 - A' ^ 2)) ≤ 1 / 4 := by
    have h4 : 0 < 4 - A' ^ 2 := by
      have : 0 ≤ A' := by
        rw [hA'def]
        linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) h4.le)
      (Real.rpow_nonneg hJ0.le _)).trans hJC
  have hnum := ceil_logb_bound (n := n) (by linarith) hν0.le hν1 hJ1 hnJ hJlog
  have hcf : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hs1 : s ≤ 1 := by
    have : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg hJ0.le _
    change 1 - J ^ (-2 : ℝ) ≤ 1
    linarith
  have hshalf : 1 / 2 ≤ s := by
    change 1 / 2 ≤ 1 - J ^ (-2 : ℝ)
    linarith
  refine ⟨?_, fun z hz => ?_⟩
  · obtain ⟨⟨hcr, hss, -⟩, -⟩ := hreg
    have hK := QD.Lib.WalkKernelReal.norm_walkKernel_real_le (Λ := Λ) hEA' hA' hcf hdeg (t := s)
      (by linarith) hs1
    have hR : 0 < J ^ (p.ν₀ / 2) := Real.rpow_pos_of_pos hJ0 _
    have hRR : J ^ (p.ν₀ / 2) * J ^ (p.ν₀ / 2) ≤ J ^ (3 * p.ν₀ / 2) := by
      rw [← Real.rpow_add hJ0]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    exact strict_bound hm hc0 hc1 hcube hc hdeg hM hH hJ1 le_rfl (Or.inr ⟨rfl, hbr⟩) rfl (hss.trans hsm)
      ((mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hJ0.le _)).trans hC)
      (ratio_le hM hR hRR hbr.2.1.2 hcr.2.1) hnum
  · obtain ⟨hcr, -, hss, -⟩ := hgood
    have hz' := hup z hz
    have hzim : z.im ≤ 1 := by
      rw [(hZ z hz).1]
      exact hηZ.trans (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num [Numbers.paramExp]))
    have hzre : |z.re| ≤ A' := by
      have h1 : |z.re - E| ≤ (2 - A) / 8 := (hZ z hz).2.trans hJ10
      have h2 := abs_sub_abs_le_abs_sub z.re E
      rw [hA'def]
      linarith
    have hK := QD.Lib.WalkKernelSame.norm_walkKernel_same_le (Λ := Λ) hA' hzre hz'.1 hzim hcf hdeg hshalf hs1
    have hR : 0 < J ^ (3 * p.ν₀ / 4) := Real.rpow_pos_of_pos hJ0 _
    have hRR : J ^ (3 * p.ν₀ / 4) * J ^ (3 * p.ν₀ / 4) ≤ J ^ (3 * p.ν₀ / 2) := by
      rw [← Real.rpow_add hJ0]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have hτη : 0 < tauOf J + z.im := add_pos (Real.rpow_pos_of_pos hJ0 _) hz'.1
    have hh : heightLength (tauOf J) z.im ^ (-2 : ℝ) = tauOf J + z.im := by
      rw [heightLength, ← Real.rpow_mul hτη.le]
      norm_num
    have hsame' := (hss z hz z hz).2
    rw [sameSignError, hh] at hsame'
    have hX := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz'.1.le) (norm_nonneg _)).trans
      (hsame'.trans hsmCG)
    exact strict_bound hm hc0 hc1 hcube hc hdeg hM hH hJ1 hz'.1.le (E := z.re) (Or.inl ⟨hz'.1, hz'⟩) rfl hX
      ((mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hJ0.le _)).trans hJC)
      (ratio_le hM hR hRR hz'.2.1.2 (hcr z hz).2.1) hnum

end QD.Endnorm
