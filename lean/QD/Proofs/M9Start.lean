module

public import QD.Statements.M8.Box
public import QD.Statements.M9.M9Start
public import QD.Statements.M9.M9Earlier
public import QD.Statements.M9.M9NormalizedClaim
public import QD.Statements.M9.M9ProfilefactorClaim
public import QD.Proofs.M9Start.Short
public import QD.Proofs.M9Start.Long
public import QD.Proofs.M9Start.Level
public import QD.Lib.M8ParamMk

/-!
# Lemma 14.4: the initial estimate of the count (small-orbital case)

Paper: statement, choice of `J_-` §14.3.

With `L = ℓ_in`, `s_L = 1 - L^{-2}` and the parameters `z_k = √s_fin E_* + i η_k`, the estimate is a union over `k ≤ j_fin`
(`prob_not_initial`) together with the crude norm bound `‖H_{s_L}‖ ≤ R` (`norm_small`). Three ranges of `L`:

* `L ≥ J₀^{b₃}`: Lemma 14.3 at the level `J_- = J_i ≤ L^{1/b₃}` of `M9PrecedingClaim`, on a grid of level `ℓ_{J_-}`;
* `M^{b b₃} ≤ L < J₀^{b₃}`: Proposition 10.3 at `L₀ = M^b`, run forward to `s_L` by Proposition 11.6, on the singleton
  grid;
* `L < M^{b b₃}`: Proposition 10.3 at `s_L` itself and the diagonal bounds of Proposition 10.1, on the singleton grid.

The inputs Proposition 13.2 and `M9ProfilefactorClaim` are not used.
-/

public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.M9Start

/-- The bounds on the parameters (14.3) used here. -/
lemma parameter_bounds {p : M9.Params} (hp : p.Admissible) (hq : ∃ k : ℕ, p.qStar = k) :
    1 ≤ p.b₁ ∧ 1 ≤ p.b ∧ 90 ≤ p.b₃ ∧ 2 ≤ p.B ∧ 300 * 10 ^ 9 * p.b₁ * p.b₃ < p.B := by
  obtain ⟨hν0, hν16, hb, hb3, hq13, hb0, hb4, hb5, -, -, -, -, hB, -, -⟩ := hp
  have hν1 : p.ν₀ ≤ 1 := hν16.trans (by norm_num)
  have hb1 : 1 ≤ p.b := by
    refine le_trans ?_ hb.le
    rw [one_le_div hν0]
    exact hν1.trans (by norm_num)
  have hb30 : 90 ≤ p.b₃ := le_trans (by norm_num) hb3.le
  have hq0 : 0 ≤ p.q₀ := by
    obtain ⟨k, hk⟩ := hq
    have : 0 ≤ max p.qStar p.m := le_trans (hk ▸ Nat.cast_nonneg k) (le_max_left _ _)
    have h1 : (0 : ℝ) ≤ 10 ^ 13 * (1 + max p.qStar p.m) := by positivity
    linarith
  have hBs : 1 ≤ p.Bs := by
    unfold M9.Params.Bs M9.Params.B₀
    linarith
  have h4 : 1 ≤ p.b₄ := by linarith
  have h5 : 1 ≤ p.b₅ := by linarith
  have h0 : 1 ≤ p.b₀ := by linarith
  have h1 : 1 ≤ p.b₁ := by
    unfold M9.Params.b₁
    exact one_le_mul_of_one_le_of_one_le h0 h5
  have hB' := (le_max_left _ _).trans_lt hB
  refine ⟨h1, hb1, hb30, ?_, hB'⟩
  have h2 : 90 ≤ p.b₁ * p.b₃ := by
    have := mul_le_mul h1 hb30 (by norm_num) (by linarith)
    linarith
  nlinarith only [h2, hB']

/-- **Lemma 14.4**. -/
theorem proof : QD.M9Earlier.Stmt → QD.Box.Stmt → QD.Initial.Stmt → QD.Longprofile.Stmt → QD.Short.Stmt →
    QD.M9NormalizedClaim.Stmt → QD.M9PrecedingClaim.Stmt → QD.M9ProfilefactorClaim.Stmt → QD.M9Start.Stmt := by
  intro hE _ hI hLP hSh hN hPre _ a b ha hab hb cstar hc0 hc1
  obtain ⟨CpE, CbE, h1⟩ := hE a b ha hab hb cstar hc0 hc1
  obtain ⟨CbN, _c₁, _C₁, -, hN'⟩ := hN a b ha hab hb
  obtain ⟨β, hβa, hββ, hβb, hbulk⟩ := exists_bulk ha hab hb
  obtain ⟨CpS, hCpS, hshort⟩ := short_slot hI hSh hβa hββ hβb hc0 hc1
  obtain ⟨CpL, -, hlong⟩ := long_slot hI hLP hβa hββ hβb hc0 hc1
  refine ⟨max CpE (max CpS CpL), max (max CbE CbN) 0, fun Cpr Cbulk hCpr hCb => ?_⟩
  simp only [max_le_iff] at hCpr hCb
  obtain ⟨hCprE, hCprS, hCprL⟩ := hCpr
  obtain ⟨⟨hCbE, hCbN⟩, hCb0⟩ := hCb
  have hCpr0 : 0 < Cpr := lt_of_lt_of_le one_pos (hCpS.trans hCprS)
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h2⟩ := h1 Cpr Cbulk hCprE hCbE
  refine ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀,
    fun p hp hqS hm hq₀ hqm hνle hγle Cemp hCemp hqq hqm' hm0 CG => ?_⟩
  obtain ⟨D₀min, h3⟩ := h2 p hp hqS hm hq₀ hqm hνle hγle Cemp hCemp hqq hqm' hm0 CG
  refine ⟨max D₀min 1, fun D₀ hD₀ Ca Ce Ccnt cbox hC _ μ₀ hμ qin hqin => ⟨6, ?_⟩⟩
  rw [max_le_iff] at hD₀
  obtain ⟨hb₁, hbb, hb₃, hB2, hBb⟩ := parameter_bounds hp hqS
  have hν0 : 0 < p.ν₀ := hp.1
  have hν16 : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact hp.2.1
  have hbν : 10 ^ (3 : ℕ) / p.ν₀ < p.b := hp.2.2.1
  have hb₃' : 26000 * 10 ^ 16 < p.b₃ := hp.2.2.2.1
  have hb0 : 0 < p.b := by linarith
  have he : 0 < p.b * p.b₃ := mul_pos hb0 (by linarith)
  have hK : (0 : ℝ) < 10 ^ 9 * p.b₂ := by
    unfold M9.Params.b₂
    have h1 : 0 < p.b₁ := by linarith
    have h2 : 0 < p.B := by linarith
    positivity
  obtain ⟨N1, h4⟩ := h3 D₀ hD₀.1 Ca Ce (min μ₀ (1 / 4)) (lt_min hμ (by norm_num)) qin hqin
  obtain ⟨N2, h5⟩ := exists_level hPre hb₁ hb₃ hBb hC
  obtain ⟨N3, h6⟩ := norm_small hK
  obtain ⟨N4, h7⟩ := hshort Cpr hCprS (p.b * p.b₃) he qin hqin μ₀ hμ
  obtain ⟨N5, h8⟩ := hlong Cpr hCprL p.ν₀ hν0 hν16 p.b p.b₃ hbν hb₃' qin hqin μ₀ hμ
  obtain ⟨N6, h9⟩ := log_side (b := p.b * p.b₃ / 0.9) hK
  obtain ⟨N7, h10⟩ := log_side (b := p.b₃) hK
  obtain ⟨N8, h11⟩ := hN' Cbulk hCbN p.B (by linarith)
  obtain ⟨N9, h12⟩ := hbulk Cbulk hCb0
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max (max N5 N6) (max N7 N8)) (max N9 4)), ?_⟩
  intro M hM c hcl hcd Ω mΩ P ℱ W hW j hj hIH J Θ E hE' hsmall ℓ hℓ1 hℓ2 ℓin Λ' hΛ' Λobs hsub hobs
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, ⟨⟨hN5, hN6⟩, hN7, hN8⟩, hN9, hN10⟩ := hM
  have hN2' : 2 ≤ M := by omega
  have hΘ : 0 ≤ Θ := by
    refine mul_nonneg hC.le (Real.log_nonneg ?_)
    change 1 ≤ lengthJ M p.B j
    exact (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (QD.Lib.BulkInterval.lengthJ_zero_le (by linarith) j)
  have hS : Scale M (10 ^ 9 * p.b₂) ℓ ℓin (M8.sideLength ℓ) := scale_of_small hN2' hΘ hsmall hb₁ hℓ1 hℓ2
  have hLΘ : ℓin ≤ Θ := ellIn_le hN2' hΘ hsmall
  have hnobs : 4 * ℓin ≤ (M8.nObs M Θ cbox : ℝ) := four_mul_le_nObs hΘ hsmall hS.two
  obtain ⟨-, -, -, hmem, -⟩ := h11 M hN8 j hj E hE'
  set Es : ℝ := (normalizedShift J E).re with hEs
  have hEβ : |Es| ≤ β := h12 M hN9 p.B hB2 Es (hmem 0 (by omega))
  set L : ℝ := ℓin with hLdef
  set n : ℕ := M8.sideLength ℓ with hn
  have hL2 : 2 ≤ L := hS.two
  have hL0 : 0 < L := by linarith
  have hℓ4 := hS.four_le_ell
  have hℓ0 : 0 < ℓ := by linarith
  have hs0 : 0 ≤ M8.startTime L := by
    unfold M8.startTime
    exact sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hs1 : M8.startTime L ≤ 1 := by
    unfold M8.startTime
    exact sub_le_self _ (Real.rpow_nonneg hL0.le _)
  have hnorm := h6 M hN3 n ℓ L hS Λ' hΛ' c (fun x i => hc0.le.trans (hcl x i)) hcd Ω mΩ P ℱ W hW
    (M8.startTime L).toNNReal (Real.toNNReal_le_one.2 hs1)
  have hx : M8.finTime ℓ ≤ 1 := by
    unfold M8.finTime
    exact sub_le_self _ (Real.rpow_nonneg hℓ0.le _)
  have heta : ∀ k ≤ M8.jFin ℓ L, (n : ℝ) ^ (-2 : ℝ) ≤ M8.eta ℓ k ∧ M8.eta ℓ k ≤ 2 * L ^ (-10 : ℝ) := by
    intro k hk
    have h := eta_bounds hℓ0 hL0.le hS.inv_sq_ell_le hk
    exact ⟨hS.inv_sq_side_le.trans h.1, h.2⟩
  by_cases hlev : lengthJ M p.B 0 ^ p.b₃ ≤ L
  · obtain ⟨i, hij, hJ2, hJb, h90, hB3⟩ := h5 M hN2 j hj n ℓ L hS hLΘ hlev
    set Ji : ℝ := lengthJ M p.B i with hJi
    obtain ⟨hJL, hJsq, hJ40⟩ := level_bounds hJ2 hb₃ hJb
    have hℓJ0 : 0 < ellOf Ji := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)
    have hℓJ : (ellOf Ji : ℝ) ≤ 2 * L := by
      have h1 : Ji ^ (0.6 : ℝ) ≤ Ji := by
        conv_rhs => rw [← Real.rpow_one Ji]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (ellOf Ji : ℝ) < Ji ^ (0.6 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
      linarith
    have hℓJn : ellOf Ji ≤ n := by
      have h1 : 2 * L ≤ (n : ℝ) := by
        have h2 : ℓ ≤ ℓ ^ (100 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one ℓ]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h3 := hS.self_le_ell
        have h4 : 2 * L ≤ ℓ := by
          have h5 : L ^ (2 : ℝ) ≤ L ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_two, sq] at h5
          exact (mul_le_mul_of_nonneg_right hL2 hL0.le).trans (h5.trans hS.le_ell)
        exact h4.trans (h2.trans hS.le_side)
      exact_mod_cast hℓJ.trans h1
    obtain ⟨𝒢, h𝒢, hcells⟩ := exists_grid hΛ' hℓJ0 hℓJn
    refine ⟨𝒢, fun Q hQ => ⟨(hcells Q hQ).1, fun x hx y hy => ?_⟩, ?_⟩
    · have h1 : (supDist x y : ℝ) ≤ 3 * ellOf Ji := by exact_mod_cast (hcells Q hQ).2 x hx y hy
      linarith
    refine prob_not_initial P _ _ Λobs _ hℓ4 (by linarith) hnorm fun k hk => ?_
    rw [QD.Lib.M8ParamMk.param_eq_mk]
    obtain ⟨hη1, hη2⟩ := heta k hk
    set η : ℝ := M8.eta ℓ k
    have hη0 : 0 ≤ η := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hη1
    have hE'' := (sqrt_mul_mem (β := β) (x := M8.finTime ℓ) (hmem i hij) hx hEβ).1
    have hηJ : η ≤ Ji ^ (-10 : ℝ) := hη2.trans (two_mul_rpow_le_of_sq hJ2 hJsq)
    have hearly := h4 M hN1 c hcl hcd Ω mΩ P ℱ W hW j hj hIH i hij Λ' n hΛ' h90 hB3 _ hE'' η hη1 hηJ 𝒢 h𝒢
    refine (measure_mono ?_).trans (hearly.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω hConcl
      refine hω ?_
      have htime : timeOf Ji ≤ M8.startTime L :=
        sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by linarith) hJL (by norm_num)) _
      obtain ⟨hex, hall⟩ := hConcl (M8.startTime L) htime hs1
      have h25 := pow_le_radius (by linarith : 1 ≤ Ji) hb₃' hJb
      have hJR : Ji ≤ M8.radius L := by
        refine le_trans ?_ h25
        conv_lhs => rw [← Real.rpow_one Ji]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hobs1 : 1 ≤ M8.nObs M Θ cbox := by
        have : (1 : ℝ) ≤ (M8.nObs M Θ cbox : ℝ) := by linarith
        exact_mod_cast this
      exact slot_of_level hCpr0 (by linarith) (min_le_left _ _) (min_le_right _ _) (by linarith) hJ40 hL2 hJR h25
        hη0 hη2 hsub (cube_sides hobs hobs1 (by linarith)) hex hall
    · have h1 : (n : ℝ) ^ (-D₀) ≤ ℓ ^ (-(100 : ℝ)) := by
        refine le_trans (Real.rpow_le_rpow_of_exponent_le ?_ (neg_le_neg hD₀.2)) hS.inv_side_le
        exact_mod_cast Nat.cast_pos.1 hS.side_pos
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (mul_rpow_le hℓ4 (by norm_num))
  · refine ⟨M6.singletonGrid Λ', fun Q hQ => ⟨(singletonGrid_cells Q hQ).1, fun x hx y hy => ?_⟩, ?_⟩
    · rw [(singletonGrid_cells Q hQ).2 x hx y hy, Nat.cast_zero]
      positivity
    refine prob_not_initial P _ _ Λobs _ hℓ4 (by linarith) hnorm fun k hk => ?_
    rw [QD.Lib.M8ParamMk.param_eq_mk]
    obtain ⟨hη1, hη2⟩ := heta k hk
    have hE'' := (sqrt_mul_mem (β := β) (x := M8.finTime ℓ) (hmem 0 (by omega)) hx hEβ).2
    have hN1' : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hM0 : (0 : ℝ) < M := by linarith
    by_cases hlen : (M : ℝ) ^ (p.b * p.b₃) ≤ L
    · have hlog : Real.log L ≤ p.b₃ * (M : ℝ) ^ (0.9 : ℝ) := by
        have h1 := Real.log_le_log hL0 (not_le.1 hlev).le
        rwa [QD.Lib.BulkInterval.lengthJ_eq_exp, pow_zero, mul_one, ← Real.exp_mul, Real.log_exp, mul_comm] at h1
      exact h8 M hN5 n _ ℓ L hS hlen (h10 M hN7 n ℓ L hS hlog) Λ' hΛ' c hcl hcd _ _ hE'' hη1 hη2 Ω mΩ P ℱ W hW Λobs
    · have hlog : Real.log L ≤ p.b * p.b₃ / 0.9 * (M : ℝ) ^ (0.9 : ℝ) := by
        have h1 := Real.log_le_log hL0 (not_le.1 hlen).le
        rw [Real.log_rpow hM0] at h1
        have h2 := Real.log_le_rpow_div hM0.le (show (0 : ℝ) < 0.9 by norm_num)
        refine h1.trans ((mul_le_mul_of_nonneg_left h2 he.le).trans_eq ?_)
        ring
      exact h7 M hN4 n _ ℓ L hS (not_le.1 hlen).le (h9 M hN6 n ℓ L hS hlog) Λ' hΛ' c hcl hcd _ _ hE'' hη1 hη2 Ω mΩ P ℱ W
        hW Λobs

end QD.M9Start
