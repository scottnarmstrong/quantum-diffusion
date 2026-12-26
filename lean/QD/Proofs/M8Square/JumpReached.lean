module

public import QD.Proofs.M8Square.JumpAt
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8Weight
public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.M4.Orbitalbounds
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.M8Lengths
public import QD.Lib.HeightLength
public import QD.Lib.UpperUniqueHermitian
public import QD.Lib.BlockTools
public import QD.Lib.PersistShared

/-!
# Lemma 13.10, Step 2 at a reached correction ((13.29) along the comparison path)

proof of Lemma 13.10. At a correction time `t` whose right side is reached (`M8.IsReachedRight`), along one sample
path that follows the rule of the corrections (`M8.IsCorrectionRule`): the right value of the comparison path is the left value
`H_l` plus the truncated correction of the drift integral (`QD.Lib.M8Path.comparisonPath_of_isCorrectionTime`), and the clauses of
the stop hold at `H_l` (`M8.UnstoppedLeft`, part of `IsReachedRight`). Then
* `QD.M8Jump.Stmt` at `u = 1` gives `‖Ψ_j^{-1/2} ΔG Ψ_j^{-1/2}‖ ≤ ℓ_in^{-1000}` ((13.17));
* `QD.M8Weight.Stmt` at order zero gives `‖Ψ_j^{-1/2} G Ψ_j^{-1/2}‖ ≤ ℓ_in²` ((13.13));
* `QD.M8BasicClaim.Stmt` gives the basic bounds, hence (8.7) (`QD.Lib.M8Shared.mthree`, Proposition 8.8) at order zero at
  the parameters `j ≤ i ≤ j_fin` and so (13.12) (`boxjump_of_sizes`), and Lemma 8.12 the Ward identity with
  `D ≥ (2R h_i²)⁻¹` (`ward_at`).
The upper solutions are unique (`QD.Lib.UpperUniqueHermitian`), so the resolvents of the rule are those of the statement.

`jump_at` (with the constants in the order of `QD.M8Square.Stmt`): `|Δ√b_j| ≤ ℓ_in^{-1000} 𝓑` and `‖Δq_i(j)‖₂ ≤ ℓ_in^{-900} h_j 𝓑`
with `𝓑 = ℓ_in^{12} n_obs^{3/2} + 4R ∑_{j ≤ i ≤ j_fin} √(b_i)`, `b_i` at the left value.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Filter QD.Lib.M8Shared

namespace QD.M8Square

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The times of a correction in `[s₀, s_fin]`, for `28 ≤ ℓ_in < ℓ`. -/
lemma times_facts {ℓ ℓin t : ℝ} (h28 : 28 ≤ ℓin) (hlt : ℓin < ℓ) (ht0 : M8.startTime ℓin ≤ t)
    (ht1 : t ≤ M8.finTime ℓ) :
    1 / 2 ≤ M8.startTime ℓin ∧ M8.startTime ℓin < M8.finTime ℓ ∧ M8.finTime ℓ < 1 ∧ 0 < 1 - t ∧
      1 - t ≤ ℓin ^ (-2 : ℝ) := by
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hLm : ℓin ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two, one_div]
    refine inv_anti₀ two_pos (le_trans ?_ (le_self_pow₀ hL1 two_ne_zero))
    linarith
  have h1 : ℓ ^ (-2 : ℝ) < ℓin ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_neg hL0 hlt (by norm_num)
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  unfold M8.startTime M8.finTime at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The lengths `h_i = (1 - t + η_i)^{-1/2}` at a correction: `h_i ≤ h_j` for `i ≥ j`, and `h_j ≥ 1`. -/
lemma heights_facts {ℓ ℓin t : ℝ} (hL1 : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hτ0 : 0 < 1 - t)
    (hτL : 1 - t ≤ ℓin ^ (-2 : ℝ)) (hL3 : 3 * ℓin ^ (-2 : ℝ) ≤ 1) {j : ℕ} (hj : j ≤ M8.jFin ℓ ℓin) :
    (∀ i, 0 < heightLength (1 - t) (M8.eta ℓ i)) ∧ 1 ≤ heightLength (1 - t) (M8.eta ℓ j) ∧
      ∀ i, j ≤ i → heightLength (1 - t) (M8.eta ℓ i) ≤ heightLength (1 - t) (M8.eta ℓ j) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hη0 : ∀ i, 0 < M8.eta ℓ i := fun i => mul_pos (by positivity) (Real.rpow_pos_of_pos hℓ0 _)
  refine ⟨fun i => Real.rpow_pos_of_pos (add_pos hτ0 (hη0 i)) _, ?_, fun i hi => ?_⟩
  · have hηj := eta_le hL1 hLℓ hj
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (add_pos hτ0 (hη0 j)) (by linarith) (by norm_num)
  · have hji : M8.eta ℓ j ≤ M8.eta ℓ i := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (Real.rpow_nonneg hℓ0.le _)
    exact Real.rpow_le_rpow_of_nonpos (add_pos hτ0 (hη0 j)) (by linarith) (by norm_num)

/-- The count of the parameters `j ≤ i ≤ j_fin`. -/
lemma card_Icc_le {ℓ ℓin Cvol : ℝ} (hL1 : 1 ≤ ℓin) (hC : 0 < Cvol) (hℓ0 : 0 < ℓ) (hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol) (j : ℕ) :
    ((Finset.Icc j (M8.jFin ℓ ℓin)).card : ℝ) ≤ (2 * Cvol + 2) * ℓin := by
  have h1 := (jFin_facts hL1 hC.le hℓ0 hℓ2).1
  have h2 : ((Finset.Icc j (M8.jFin ℓ ℓin)).card : ℝ) ≤ M8.jFin ℓ ℓin + 1 := by
    rw [Nat.card_Icc]
    exact_mod_cast Nat.sub_le _ _
  have hlog := Real.log_le_self (by linarith : (0 : ℝ) ≤ ℓin)
  nlinarith

/-- The numbers of the setting at a correction time `t ∈ [s₀, s_fin]` and a parameter `j ≤ j_fin`. -/
lemma setting_numbers {b₁ b₂ cbox Θ ℓ Cvol t : ℝ} {qpol qStar qin : ℕ} (hM1 : 1 ≤ M)
    (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ) (h28 : 28 ≤ M8.ellIn M Θ) (hCvol : 0 < Cvol)
    (hqpol : 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol)
    (hord : M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin)
    (hΛ : IsCubeOfSide Λ (M8.sideLength ℓ)) (hst : M8.startTime (M8.ellIn M Θ) ≤ t) (hts : t ≤ M8.finTime ℓ)
    {j : ℕ} (hj : j ≤ M8.jFin ℓ (M8.ellIn M Θ)) :
    1 ≤ M8.ellIn M Θ ∧ M8.ellIn M Θ ≤ ℓ ∧ 1 ≤ ℓ ∧ 1 / 2 ≤ M8.startTime (M8.ellIn M Θ) ∧
      M8.startTime (M8.ellIn M Θ) < M8.finTime ℓ ∧ M8.finTime ℓ < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ i, 0 < heightLength (1 - t) (M8.eta ℓ i)) ∧ 1 ≤ heightLength (1 - t) (M8.eta ℓ j) ∧
      (∀ i, j ≤ i → heightLength (1 - t) (M8.eta ℓ i) ≤ heightLength (1 - t) (M8.eta ℓ j)) ∧
      ((M : ℝ) * (Λ.card : ℝ)) ^ (1 / (2 * (qpol : ℝ))) ≤ M8.ellIn M Θ ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qpol ∧
      ((Finset.Icc j (M8.jFin ℓ (M8.ellIn M Θ))).card : ℝ) ≤ (2 * Cvol + 2) * M8.ellIn M Θ ∧
      0 ≤ M8.radius (M8.ellIn M Θ) ∧ M8.radius (M8.ellIn M Θ) ≤ M8.ellIn M Θ ^ (1 / 4 : ℝ) ∧
      M8.radius (M8.ellIn M Θ) ≤ M8.ellIn M Θ := by
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL0 : 0 < M8.ellIn M Θ := by linarith
  have hL1 : 1 ≤ M8.ellIn M Θ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlt : M8.ellIn M Θ < ℓ := ellIn_lt hM1 hset h28
  obtain ⟨hs₀, hsF, hsF1, hτ0, hτL⟩ := times_facts h28 hlt hst hts
  have hL3 : 3 * M8.ellIn M Θ ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  obtain ⟨hhpos, hh1, hhj⟩ := heights_facts hL1 hLℓ hτ0 hτL hL3 hj
  have hΘ0 : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hset.2.2.2.1
  have hord1 : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by linarith [hord.1]
  have hℓ2 : ℓ ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by
    have : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
    nlinarith [sq_nonneg (M : ℝ)]
  have hqpol0 : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
  have hqpol1 : 1 ≤ qpol := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hqpol0
  have hR0 : 0 ≤ M8.radius (M8.ellIn M Θ) := Real.rpow_nonneg hL0.le _
  have hRs : M8.radius (M8.ellIn M Θ) ≤ M8.ellIn M Θ ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h14 : M8.ellIn M Θ ^ (1 / 4 : ℝ) ≤ M8.ellIn M Θ := by
    conv_rhs => rw [← Real.rpow_one (M8.ellIn M Θ)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  exact ⟨hL1, hLℓ, hℓ1, hs₀, hsF, hsF1, by linarith, by linarith, hhpos, hh1, hhj,
    card_pow_le (Λ := Λ) hΛ hM1 hL1 hCvol hqpol hord1, hqpol1, card_Icc_le hL1 hCvol hℓ0 hℓ2 j, hR0, hRs,
    hRs.trans h14⟩

/-- **(13.29) at a reached correction** (`QD.M8Jump.Stmt` at `u = 1`, `QD.M8Weight.Stmt`, `QD.M8BasicClaim.Stmt`,
Lemma 8.12, Proposition 8.8), along one sample path that follows the rule, for any upper solutions at the two sides. -/
theorem jump_at (hJump : QD.M8Jump.Stmt) (hWeight : QD.M8Weight.Stmt) (hBasic : QD.M8BasicClaim.Stmt)
    (hWard : QD.Ward.Stmt) (orb : QD.Orbitalbounds.Stmt) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
    ∀ Cpr : ℝ, 1 ≤ Cpr →
    ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
    ∃ μJ : ℝ, 0 < μJ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μJ →
    ∃ μ₀J : ℝ, 0 < μ₀J ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀J →
    ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
    ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
    ∃ qJ : ℕ, ∀ qStar : ℕ, qJ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
    ∀ Cgrid : ℝ, 0 < Cgrid →
    ∃ MJ : ℝ, ∀ M : ℕ, MJ ≤ M →
    ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
    ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
    ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
    M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    ∀ (Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ),
      (∀ u, (Hhat u).IsHermitian ∧ IsRangeOne (Hhat u)) → (∀ u, (Hdot u).IsHermitian ∧ IsRangeOne (Hdot u)) →
      M8.IsCorrectionRule (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar c₁ C₁
        Hhat Hdot Ytilde g₀ →
    ∀ t : ℝ, M8.IsCorrectionTime ℓ (M8.ellIn M Θ) t → M8.startTime (M8.ellIn M Θ) ≤ t → t ≤ M8.finTime ℓ →
      M8.IsReachedRight (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar Hhat Ytilde
        g₀ t →
    ∀ j, j ≤ M8.jFin ℓ (M8.ellIn M Θ) → ∀ (gl : ℕ → Λ → ℂ) (gr : Λ → ℂ),
      (∀ i, i ≤ M8.jFin ℓ (M8.ellIn M Θ) → IsUpperSolution (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t)
        (walkMatrix c Λ) t (M8.param E ℓ i) (gl i)) →
      IsUpperSolution (M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) gr →
      let Gl : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun i =>
        shiftedResolvent (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ i)
          (gl i)
      let Gr := shiftedResolvent (M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t
        (M8.param E ℓ j) gr
      let B := M8.ellIn M Θ ^ 12 * (M8.nObs M Θ cbox : ℝ) ^ (3 / 2 : ℝ) + 2 * (2 * M8.radius (M8.ellIn M Θ)) *
        ∑ i ∈ Finset.Icc j (M8.jFin ℓ (M8.ellIn M Θ)), √(M8.boxdataMass Λobs (Gl i))
      |√(M8.boxdataMass Λobs Gr) - √(M8.boxdataMass Λobs (Gl j))| ≤ M8.ellIn M Θ ^ (-1000 : ℝ) * B ∧
        √(∑ x, ‖M8.boxdataQ₁ Λobs Gr x - M8.boxdataQ₁ Λobs (Gl j) x‖ ^ 2) ≤
          M8.ellIn M Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) * B ∧
        √(∑ x, ‖M8.boxdataQ₂ Λobs Gr x - M8.boxdataQ₂ Λobs (Gl j) x‖ ^ 2) ≤
          M8.ellIn M Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) * B := by
  intro cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ1, hμ1, -, hJ1⟩ := hJump cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ2, hμ2, -, hW1⟩ := hWeight cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ3, hμ3, -, hB1⟩ := hBasic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨min μ1 (min μ2 μ3), lt_min hμ1 (lt_min hμ2 hμ3), fun μ hμ0 hμ => ?_⟩
  obtain ⟨ν1, hν1, -, hJ2⟩ := hJ1 μ hμ0 (hμ.trans (min_le_left _ _))
  obtain ⟨ν2, hν2, -, hW2⟩ := hW1 μ hμ0 (hμ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ν3, hν3, -, hB2⟩ := hB1 μ hμ0 (hμ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min ν1 (min ν2 ν3), lt_min hν1 (lt_min hν2 hν3), fun μ₀ hμ₀0 hμ₀ b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol
    hqpol => ?_⟩
  obtain ⟨q1, hJ3⟩ := hJ2 μ₀ hμ₀0 (hμ₀.trans (min_le_left _ _)) b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨q2, hW3⟩ := hW2 μ₀ hμ₀0 (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))) b₁ b₂ hb₁ hb₁₂ Cvol
    hCvol qpol hqpol
  obtain ⟨q3, hB3⟩ := hB2 μ₀ hμ₀0 (hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))) b₁ b₂ hb₁ hb₁₂ Cvol
    hCvol qpol hqpol
  refine ⟨max q1 (max q2 (max q3 1)), fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M1, hJ4⟩ := hJ3 qStar ((le_max_left _ _).trans hq) qin cbox hcbox Cgrid hCgrid
  obtain ⟨M2, hW4⟩ := hW3 qStar (((le_max_left _ _).trans (le_max_right _ _)).trans hq) qin cbox hcbox Cgrid hCgrid
  obtain ⟨Cw, -, MB, hB4⟩ := hB3 qStar ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hq) qin cbox hcbox Cgrid hCgrid
  have hqs1 : 1 ≤ qStar := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hq
  obtain ⟨L₀, horb⟩ := mthree orb hc0 hc12 ha hab hb qpol qStar
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((large_length Cvol).and ((eventually_ge_atTop L₀).and
    ((eventually_ge_atTop (1600 * (2 * Cvol + 2) ^ 4)).and (eventually_ge_atTop (28 : ℝ)))))
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁ |>.and
      (eventually_ge_atTop 1))
  refine ⟨max M1 (max M2 (max MB N₀)), fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
    Hhat Hdot Ytilde g₀ hHhat hHdot hrule t hct hst hts hreach j hj gl gr hgl hgr => ?_⟩
  intro Gl Gr B
  have hM1 : 1 ≤ M := (hN₀ M (by exact_mod_cast le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hM)))).2
  have hML := (hN₀ M (by exact_mod_cast le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hM)))).1
  obtain ⟨⟨h2L, -, -, -⟩, hL₀, h1600, h28⟩ := hL₁ _ (le_trans hML (QD.Lib.M8Lengths.ellIn_bounds hM1 hset).1)
  obtain ⟨hL1, hLℓ, hℓ1, hs₀, hsF, hsF1, ht0, ht1, hhpos, hh1, hhj, hpow, hqpol1, hcard, hR0, hRs, hRL⟩ :=
    setting_numbers hM1 hset h28 hCvol hqpol hord hΛ hst hts hj
  have hM0 : 0 < M := hM1
  have hMJ : M1 ≤ (M : ℝ) := le_of_max_le_left hM
  have hMW : M2 ≤ (M : ℝ) := le_of_max_le_left (le_of_max_le_right hM)
  have hMB : MB ≤ (M : ℝ) := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hM))
  have hcf0 : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hYh : ∀ s, M8.IsCorrectionTime ℓ (M8.ellIn M Θ) s → (Ytilde s).IsHermitian :=
    fun s hs => QD.Lib.M8Stretch.isHermitian_Ytilde hrule hs
  have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft (ℓ := ℓ) hL1 (fun u => (hHhat u).1) hYh t
  have hzim : ∀ i, (M8.param E ℓ i).im = M8.eta ℓ i := fun i => by simp [M8.param]
  have hT1 : 1 ≤ heightLength (1 - t) 0 :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hγ := (QD.Lib.jumpDenominators_facts (qstar := qStar) hL1 le_rfl hT1).2.1
  have hqm : qStar ≤ M8.qMax qStar (M8.correctionsFrom ℓ (M8.ellIn M Θ) t) := Nat.le_add_right _ _
  have hqpol0 : (0 : ℝ) < qpol := by exact_mod_cast hqpol1
  have hB5 := hB4 M hMB Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord _ (hHhat _).1 (hHhat _).2
    hreach.1.1 g₀ hreach.1.2.1 t hst hts _ _ hHl hreach.2
  have hpar : ∀ i ∈ Finset.Icc j (M8.jFin ℓ (M8.ellIn M Θ)),
      (‖orbDisplaceNorm (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar) 0 (Gl i)‖ ≤
          28 * M8.radius (M8.ellIn M Θ) * M8.ellIn M Θ ^ (1 / 10 ^ 4 : ℝ) * heightLength (1 - t) (M8.eta ℓ i) ^ 2 ∧
        ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar)
            0 (Gl i)‖ ≤ 5 * M8.radius (M8.ellIn M Θ) ^ 2 * heightLength (1 - t) (M8.eta ℓ i) ∧
          ‖orbDisplaceNorm (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar) 0 (Gl i) *
            siteProj M x‖ ≤ 5 * M8.radius (M8.ellIn M Θ) ^ 2 * heightLength (1 - t) (M8.eta ℓ i)) ∧
      (matImPart (Gl i) = (Gl i)ᴴ * orbDiag (fun x => ((M8.eta ℓ i + (1 - t) *
          (walkMatrix c Λ *ᵥ fun y => (gl i y).im) x : ℝ) : ℂ)) * Gl i ∧
        matImPart (Gl i) = Gl i * orbDiag (fun x => ((M8.eta ℓ i + (1 - t) *
          (walkMatrix c Λ *ᵥ fun y => (gl i y).im) x : ℝ) : ℂ)) * (Gl i)ᴴ ∧
        ∀ x, (2 * M8.radius (M8.ellIn M Θ) * heightLength (1 - t) (M8.eta ℓ i) ^ 2)⁻¹ ≤
          M8.eta ℓ i + (1 - t) * (walkMatrix c Λ *ᵥ fun y => (gl i y).im) x) := by
    intro i hi
    have hi' : i ≤ M8.jFin ℓ (M8.ellIn M Θ) := (Finset.mem_Icc.1 hi).2
    have hbb := (hB5 i hi' (gl i) (hgl i hi')).1
    obtain ⟨g', hg', hcl⟩ := hreach.2 i hi'
    obtain rfl : g' = gl i := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hHl hcf0 hdeg ht0 ht1 hg' (hgl i hi')
    obtain ⟨-, -, -, -, htests, -⟩ := hcl
    have hzre := param_re_mem hE hsF1.le i
    have hη1 : (M8.param E ℓ i).im ≤ 1 := by rw [hzim]; exact eta_le_one hℓ1 h28 hi'
    have hη0 : 0 ≤ (M8.param E ℓ i).im := (hgl i hi').1.le
    rw [← hzim] at hbb
    refine ⟨?_, ?_⟩
    · have hm := horb _ hL₀ _ Λ hΛ c hc hdeg M hM0 _ hzre hη0 hη1 _ _ t hs₀ hsF hsF1 hst hts _ _ _ _ (hHhat _).1 hHl
        (hreach.1.2.1 i hi') (hgl i hi') hqpol0 hpow hqs1 _ hqm hbb (jumpTests_of_strict htests) 0
        (by rw [show multiIndexAbs (0 : Fin 3 → ℕ) = 0 from Finset.sum_const_zero]; exact Nat.zero_le _)
      rw [hzim] at hm
      exact hm
    · have hz : (⟨(M8.param E ℓ i).re, (M8.param E ℓ i).im⟩ : ℂ) = M8.param E ℓ i := Complex.eta _
      have hw := ward_at hWard hc0 hc12 (lt_min ha (by norm_num)) (min_le_max.trans (max_le_max hab le_rfl))
        (max_lt hb (by norm_num)) hΛ hc hdeg hM1 hzre hη0 hη1 h2L hs₀ hsF hsF1 hst hts (hHhat _).1 hHl
        (by rw [hz]; exact hreach.1.2.1 i hi') (by rw [hz]; exact hgl i hi') hqpol1 hpow hqs1 hqm (by rw [hz]; exact hbb)
      rw [hz, hzim] at hw
      exact hw
  -- (13.13) at order zero (Lemma 13.5)
  have hN := (hW4 M hMW Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord _ (hHhat _).1 (hHhat _).2
    hreach.1.1 g₀ hreach.1.2.1 t hct hst hts _ hHl hreach.2 Gl gl (fun i hi => ⟨hgl i hi, rfl⟩) j hj).2.2.2.1
  rw [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero hγ] at hN
  -- (13.17) at `u = 1` (Lemma 13.7), with the resolvents of the rule
  obtain ⟨Gu, N, Bx, assign, xQ, hG, hbox, hYt⟩ := (hrule t hct).1 hreach
  choose! gs hgs hGs using hG
  have hGu : ∀ i, i ≤ M8.jFin ℓ (M8.ellIn M Θ) → Gu i = Gl i := fun i hi => by
    rw [hGs i hi, QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hHl hcf0 hdeg ht0 ht1 (hgs i hi) (hgl i hi)]
  have hJ5 := (hJ4 M hMJ Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord _ (hHhat _).1 (hHhat _).2
    hreach.1.1 g₀ hreach.1.2.1 t hct hst hts _ hHl hreach.2 Gu gs (fun i hi => ⟨hgs i hi, hGs i hi⟩)
    (M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ (M8.ellIn M Θ) t) t)
    (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hHdot u).1) _ _)
    (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hHdot u).2) _ _) N Bx assign xQ hbox j hj 1 zero_le_one
    le_rfl).1
  have hpath : M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t =
      M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t + ((1 : ℝ) : ℂ) • Ytilde t := by
    rw [QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL1 hct]
    simp
  have hgr' := hgr
  rw [hpath, hYt] at hgr'
  have hK := (hJ5 gr hgr').2
  have hW : M8.weightFrom j (M8.jFin ℓ (M8.ellIn M Θ)) (M8.ellIn M Θ)
      (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar) (fun j => heightLength (1 - t) (M8.eta ℓ j))
      Gu = M8.weightFrom j (M8.jFin ℓ (M8.ellIn M Θ)) (M8.ellIn M Θ)
      (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar) (fun j => heightLength (1 - t) (M8.eta ℓ j))
      Gl := weightMatrix_congr _ _ _ _ _ fun i hi => hGu i (Finset.mem_Icc.1 hi).2
  have hGr : Gr = shiftedResolvent (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t + ((1 : ℝ) : ℂ) •
      Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) gr := by
    simp only [Gr, hpath]
  beta_reduce at hK
  rw [hW, hGu j hj] at hK
  rw [← hYt, ← hGr] at hK
  exact boxjump_of_sizes Λobs hM0 j _ h2L (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _)) (Nat.cast_nonneg _)
    (by rw [QD.Lib.PersistShared.card_cube hΛobs]; push_cast; exact le_rfl) hγ hhpos hR0 hRL hRs (by linarith)
    h1600 hh1 (fun i hi => hhj i (Finset.mem_Icc.1 hi).1) hcard Gl (fun _ => Gr) _
    (fun i hi => (hpar i hi).2.2.2) (fun i hi => (hpar i hi).2.1) (fun i hi => (hpar i hi).2.2.1)
    (fun i hi => (hpar i hi).1) hK hN

end QD.M8Square
