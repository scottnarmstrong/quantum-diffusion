module

public import QD.Statements.M12.DMIdentifyClaim
public import QD.Statements.M10.PCut
public import QD.Statements.M11.PDecay
public import QD.Statements.M12.PResponse
public import QD.Statements.M12.M12rangeClaim
public import QD.Proofs.DMIdentifyClaim.DecayLimit
public import QD.Proofs.DMIdentifyClaim.Transfer
public import QD.Lib.DMIdentifyShared
public import QD.Lib.L1Prefix
public import QD.Lib.DMGood
public import QD.Lib.BrownianProd
public import QD.Lib.M9CellsShared

/-!
# Claim `DMIdentifyClaim`: the limit pair of Proposition 17.2 is the pair of Proposition 3.6

proof of Proposition 17.2 (second assertion of Proposition 3.6 in the proof of Proposition 17.2/Proposition 3.6).

Map of the paper's argument onto the inputs (all four are used):

* "fix `f_1, f_2 ∈ C^∞_c`, let `r → ∞` and take a length `J` whose window contains `r`": the window `J_j^{200} ≤ r ≤ J_j^{200B}`
  of Proposition 17.1 (`J_{j+1} = J_j^B`, `QD.Lib.LagPowers.tendsto_lengthJ`, `QD.Lib.BoundaryLevels.lengthJ_mono`); "for large `r`
  the
  tests are admissible": `IsTestFunctionWithin (J^ν)` for large `j`.
* `(a_J, ρ_J) → (a, ρ)`: the hypothesis `IsCoeffLimit` (with a choice of upper solutions, which exists by choice); the range
  (17.13) from `M12rangeClaim` passes to the limit, so `a ≻ 0` and `ρ ≥ 1/2` (first two clauses of `AreLimitCoefficients`).
* "`z_1 = E + ir^{-2}`, `z_2 = E - ir^{-2}` in (17.4)": Proposition 17.1 (first line, mixed pair, `k = 0`, `D = 1`, `L = ∅`) on
  the product space `Cond × Ω₁` of `QD.Lib.BrownianProd`, outside an event of probability `≤ C_D r^{-1}`; there
  `ζ = r²Δ/v_* = 1/v_*` and `X_1(z, z̄)_{xy} = ‖G_1(z)_{xy}‖²_HS / M`.
* "replacing both resolvents by the infinite-volume ones gives an error tending to zero in probability, as in Step 2": (15.1) of
  Proposition 15.1 at `η = r^{-2}`, a cube of side `n = ⌈r⁴⌉` centred near `0`, the columns `e_{y,o}` with `y` in the support of
  the test
  (distance `≥ n/2 - O(r)` to the complement), outside an event of probability `≤ n^{-1}`; the error is
  `O(r^{61} exp(-c r))` (`b_n ≤ 6(|C_D| + 1) r`, cruder than the paper's `√log r` and enough).
* "By (17.6) the multipliers converge … dominated convergence … Plancherel": the decaying solutions themselves, through
  Proposition 16.2 (`k = 0`): uniqueness, and the derivative in the matrix along segments in the range, which makes
  `ρ_J ∫ f_2 ū_J → ρ ∫ f_2 ū` (after scaling `(a, ρ) ↦ (a/ρ, 1)`).
* "the infinite-volume pairing converges in probability" on every probability space with (H): the infinite-volume pairing is a
  measurable function of `H` on the good matrices (`QD.Lib.ResolventLimit`), almost surely good (`QD.Lib.GoodAe`, from Proposition
  15.1),
  and the bound is transferred from the Brownian realization by `QD.Lib.AnnealedTransfer.measure_not_mem_le`.
* `IsDiffusionMatrix`: by definition, from `AreLimitCoefficients`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate Matrix

namespace QD.DMIdentifyClaim

open QD.Lib.L1Prefix

/-- `(z, z̄)` with `z = E + ir^{-2}` is a mixed pair of (17.2). -/
lemma isM12Pair_conj {J r ν E : ℝ} (hJ : 1 ≤ J) (hν : 0 < ν) (hr : 0 < r) :
    IsM12Pair J r ν E ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)
      (conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)) := by
  refine ⟨E, E, (r ^ 2)⁻¹, rfl, ?_, ?_, ?_, ?_⟩
  · rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [sub_self, abs_zero, add_zero]
    positivity
  · rw [mul_inv_cancel₀ (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hJ (neg_nonpos.2 hν.le)
  · rw [mul_inv_cancel₀ (by positivity)]
    exact Real.one_le_rpow hJ hν.le

/-- At `z₁ = E + ir^{-2}`, `z₂ = z̄₁` the parameter `ζ = r²Δ/v` of (17.4) is `1/v`. -/
lemma zeta_eq {r E v : ℝ} (hr : 0 < r) :
    ((r ^ 2 : ℝ) : ℂ) * (if 0 < ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).im then
        ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I - conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)) /
          (2 * Complex.I)
      else (conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) - ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)) /
          (2 * Complex.I)) / (v : ℂ) = (v : ℂ)⁻¹ := by
  have him : 0 < ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).im := by
    have h : ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).im = (r ^ 2)⁻¹ := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
      ring
    rw [h]
    positivity
  rw [ite_eq_left_iff.2 (fun h => absurd him h), map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp
  ring

end QD.DMIdentifyClaim

open QD.DMIdentifyClaim QD.Lib.L1Prefix QD.Lib.DMIdentifyShared in
/-- **Claim `DMIdentifyClaim`** (proof of Proposition 17.2): the limit pair of the coefficients is the pair of
Proposition 3.6, so `(2v_*/ρ_M) a_M` is the diffusion matrix `𝒟_M`. -/
theorem QD.DMIdentifyClaim.proof : QD.PCut.Stmt → QD.PDecay.Stmt → QD.PResponse.Stmt → QD.M12rangeClaim.Stmt →
    QD.DMIdentifyClaim.Stmt := by
  intro hPC hPD hResp hRange cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨⟨v₀, hv₀, hv⟩, hR1⟩ := hRange cstar hc0 hc1 lo hi hlo hle hhi
  have h1 : L1 _ := hR1
  have h2 : L1 _ := hResp cstar hc0 hc1 lo hi hlo hle hhi
  apply L1.mono (h1.and h2)
  intro p hp hq hQ
  obtain ⟨hRg, hRs⟩ := hQ
  intro μ Rdep hμ
  have : IsProbabilityMeasure μ := hμ.1
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hq).2.2.2.1
  obtain ⟨Mg, hg⟩ := hRg μ Rdep hμ
  obtain ⟨cR, hcR, νm, hνm, hR⟩ := hRs μ Rdep hμ
  obtain ⟨CR, hR⟩ := hR νm hνm le_rfl
  obtain ⟨Mr, CDr, hR⟩ := hR 0 1 one_pos
  refine ⟨max (max Mg Mr) 1, fun M hM E hE a ρ hlim Ω _ P _ cH H hmap hHc Φ hΦ => ?_⟩
  have hMg : Mg ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMr : Mr ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  -- the coefficients along the lengths and their limit
  choose sol hsol using fun j => QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf (lengthJ M p.B j))
    (auxParam E (lengthJ M p.B j))
  obtain ⟨hex, hconv⟩ := hlim sol hsol
  choose A hA using hex
  obtain ⟨hAa, hρ⟩ := hconv A hA
  have hrng : ∀ j, InCoeffRange cstar (massJ (inputLaw μ) (sol j) E (lengthJ M p.B j)) (A j) :=
    fun j => hg M hMg E hE j (sol j) (hsol j) (A j) (hA j)
  obtain ⟨has, hapd, hρ0⟩ := posDef_of_inCoeffRange hc0 (inCoeffRange_of_tendsto hAa hρ hrng)
  have hAj := fun j => posDef_of_inCoeffRange hc0 (hrng j)
  have hALC : AreLimitCoefficients P Φ E a ρ := by
    refine ⟨hapd, hρ0, fun f₁ f₂ hf₁ hs₁ hf₂ hs₂ u hu => ?_⟩
    obtain ⟨K₁, hK₁0, hK₁⟩ := exists_test hf₁ hs₁
    obtain ⟨K₂, -, hK₂⟩ := exists_test hf₂ hs₂
    have hK0 : 0 ≤ max K₁ K₂ := hK₁0.trans (le_max_left _ _)
    have hf₁K := IsTestFunctionWithin.mono' hK₁ (le_max_left K₁ K₂)
    have hf₂K := IsTestFunctionWithin.mono' hK₂ (le_max_right K₁ K₂)
    have hvpos : 0 < vStarReal E := hv₀.trans_le (hv E hE).1
    have hζ : 0 < ((vStarReal E : ℂ)⁻¹).re := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re]
      positivity
    obtain ⟨Ck, Nk, hdec⟩ := hPD 0
    have hub : ∀ j, ∃ ub, IsDecayingSolution (A j) (massJ (inputLaw μ) (sol j) E (lengthJ M p.B j))
        ((vStarReal E : ℂ)⁻¹) f₁ ub := fun j =>
      ((hdec (A j) _ (max K₁ K₂) (hAj j).1 (hAj j).2.1 (hAj j).2.2 f₁ hf₁K).1 _ hζ).exists
    choose ub hub using hub
    have hmass := tendsto_mass_integral hPD hK0 hf₁K hf₂.continuous hs₂ hζ hAa hρ hAj ⟨has, hapd, hρ0⟩ hub hu
    -- the Brownian realization and the transfer
    obtain ⟨Ω₁, mΩ₁, P₁, ℱ₁, W₁, ℱ, hW₁, -, hWp, hfst⟩ :=
      QD.Lib.BrownianProd.exists_brownian_prod_of μ (LatticeDirection M)
    obtain ⟨err, herr, hT⟩ := transfer_bound hPC hc0 hc1 hμ.2.2.2.2.2.2 hM1 hW₁ hK0 hf₁K hf₂K
    have : IsProbabilityMeasure P₁ := hW₁.1
    have hmapfst : (μ.prod P₁).map Prod.fst = μ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine tendstoInMeasure_iff_dist.2 fun ε hε => ?_
    set L : ℂ := (ρ : ℂ) * ∫ x, f₂ x * u x with hL
    -- the level threshold
    have hJt : Tendsto (fun j => lengthJ M p.B j) atTop atTop :=
      (QD.Lib.LagPowers.tendsto_lengthJ (B := p.B) hM1 (by linarith) 0).congr fun i => by rw [zero_add]
    have hev : ∀ᶠ j in atTop, 1 ≤ lengthJ M p.B j ∧ max K₁ K₂ ≤ lengthJ M p.B j ^ νm ∧
        CR * lengthJ M p.B j ^ (-cR) < ε / 3 ∧
        dist ((massJ (inputLaw μ) (sol j) E (lengthJ M p.B j) : ℂ) * ∫ x, f₂ x * ub j x) L < ε / 3 := by
      refine (hJt.eventually (eventually_ge_atTop 1)).and
        (((tendsto_rpow_atTop hνm).comp hJt).eventually (eventually_ge_atTop _) |>.and
          ((((tendsto_rpow_neg_atTop hcR).comp hJt).const_mul CR).eventually (gt_mem_nhds ?_) |>.and
            (hmass.eventually (Metric.ball_mem_nhds L (by positivity)))))
      rw [mul_zero]
      positivity
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
    -- the scale threshold
    have hevr : ∀ᶠ r : ℝ in atTop, lengthJ M p.B j₀ ^ (200 : ℝ) ≤ r ∧ 1 ≤ r ∧ max K₁ K₂ * r + 1 ≤ r ^ 4 / 4 ∧
        err r < ε / 3 := by
      have h5 : ∀ᶠ r : ℝ in atTop, max K₁ K₂ * r + 1 ≤ r ^ 4 / 4 := by
        filter_upwards [eventually_ge_atTop (max 1 (4 * (max K₁ K₂ + 1)))] with r hr
        have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
        have hr4 : 4 * (max K₁ K₂ + 1) ≤ r := (le_max_right _ _).trans hr
        have h3 : r ≤ r ^ 3 := le_self_pow₀ hr1 (by norm_num)
        have h7 : r * (max K₁ K₂ + 1) ≤ r * (r ^ 3 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h8 : r ^ 4 / 4 = r * (r ^ 3 / 4) := by ring
        rw [h8]
        linarith
      have h6 : ∀ᶠ r : ℝ in atTop, err r < ε / 3 := herr.eventually (gt_mem_nhds (by positivity))
      exact (eventually_ge_atTop _).and ((eventually_ge_atTop 1).and (h5.and h6))
    have hbound : Tendsto (fun r : ℝ => ENNReal.ofReal (CDr * r ^ (-1 : ℝ)) + ENNReal.ofReal (r ^ (-1 : ℝ)))
        atTop (𝓝 0) := by
      have h1 := tendsto_rpow_neg_atTop (zero_lt_one' ℝ)
      have h2 := ENNReal.tendsto_ofReal (h1.const_mul CDr)
      have h3 := ENNReal.tendsto_ofReal h1
      rw [mul_zero, ENNReal.ofReal_zero] at h2
      rw [ENNReal.ofReal_zero] at h3
      simpa using h2.add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hevr] with r ⟨hrJ, hr1, hrK, hrerr⟩
    have hr0 : 0 < r := one_pos.trans_le hr1
    obtain ⟨j, hjj, hw1, hw2⟩ := exists_window hM1 hB j₀ hrJ
    obtain ⟨hJ1, hKJ, hCJ, hdist⟩ := hj₀ j hjj
    have hresp := hR M hMr E hE j r (corner ⌈r ^ 4⌉₊) hw1 hw2 (isCubeCenteredNear_corner _) (sol j) (hsol j) (A j)
      (hA j) ∅ (by rw [Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg hr0.le _)
      (fun zz hzz => absurd hzz (Finset.notMem_empty zz)) (Cond × Ω₁) inferInstance (μ.prod P₁) ℱ
      (fun i t q => W₁ i t q.2) Prod.fst hWp hfst hmapfst
    obtain ⟨Rset, hRset, hgoodR⟩ := exists_set_of_measure_le hresp
    refine hT r hr1 hrK E L ε Rset _ hRset (fun q hq => ?_) Ω P cH H hHc hmap Φ hΦ
    obtain ⟨⟨g, hg⟩, hall⟩ := hgoodR q hq
    have hub' : IsDecayingSolution (A j) (massJ (inputLaw μ) (sol j) E (lengthJ M p.B j))
        (((r ^ 2 : ℝ) : ℂ) * (if 0 < ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I).im then
          ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I - conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)) /
            (2 * Complex.I)
        else (conj ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I) - ((E : ℂ) + (((r ^ 2)⁻¹ : ℝ) : ℂ) * Complex.I)) /
            (2 * Complex.I)) / (vStarReal E : ℂ)) f₁ (ub j) := by
      rw [zeta_eq hr0]
      exact hub j
    have hpair := isM12Pair_conj (E := E) hJ1 hνm hr0
    have hY := (((hall g hg).1 _ _ (Or.inl (Or.inl hpair)) f₁ f₂ (IsTestFunctionWithin.mono' hf₁K hKJ)
      (IsTestFunctionWithin.mono' hf₂K hKJ)).1
      (Or.inl hpair) (ub j) hub').1
    rw [dist_eq_norm] at hdist
    refine lt_of_le_of_lt (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
      ((massJ (inputLaw μ) (sol j) E (lengthJ M p.B j) : ℂ) * ∫ x, f₂ x * ub j x) L) le_rfl) ?_
    refine lt_of_le_of_lt (add_le_add (add_le_add hY le_rfl) le_rfl) ?_
    linarith
  exact ⟨hALC, a, ρ, hALC, rfl⟩
