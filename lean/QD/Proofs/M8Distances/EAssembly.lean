module

public import QD.Proofs.M8Distances.EStrict
public import QD.Proofs.M8Distances.HatCont
public import QD.Proofs.M8Distances.UnionBound
public import QD.Proofs.M8Distances.CorrM8
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.M8Lengths
public import QD.Lib.M8Shared
public import QD.Lib.CubeBox

/-!
# Lemma 13.8, the assembly: the assembly (§13.4)

**`distances_of_C`**: `QD.M8Distances.Stmt` from Step 3's conclusion `CIntervalBound` `StrictRight` and Proposition 5.1.
Constants: `C_dist` of D; `μ_max = min(μ_max^D, μ_max^C)`; `μ₀max` of D; `C_m` of D, `q*₀ = max(q*₀^D, q*₀^C(C_m))`; `C` of D;
`M₀ = max(M₀^D, M₀^C, M₀(ℓ_in ≥ 28), 1)`. At given data, the bad set lies in `N ∪ B_C ∪ B_D`: `N` the `P'`-null set where `Ĥ` is
not continuous (`ae_continuous_hat`), `B_C` the union of the events of Step 3 (`measure_union_intervals_le`, `≤ ε/5`), `B_D` the
event of D (`≤ ε/5`); off these, `sample_all_good` gives the bounds at every reached side.

`assembly_setting_facts`: the deterministic facts of the setting used by `sample_all_good`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The facts of the setting: the cube is a box, the parameters lie in the upper half plane with `|Re z_j| < 2`, `1 ≤ ℓ_in ≤ ℓ`,
`0 ≤ s₀`, `s_fin < 1`. -/
lemma assembly_setting_facts {a b b₁ b₂ cbox Θ ℓ E : ℝ} (ha : -2 < a) (hb : b < 2) (hM : 1 ≤ M)
    (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ) (h28 : 28 ≤ M8.ellIn M Θ) (hE : E ∈ Set.Icc a b)
    (hcube : IsCubeOfSide Λ (M8.sideLength ℓ)) :
    IsBox Λ ∧ (∀ j, 0 < (M8.param E ℓ j).im) ∧ (∀ j, |(M8.param E ℓ j).re| < 2) ∧ 1 ≤ M8.ellIn M Θ ∧
      M8.ellIn M Θ ≤ ℓ ∧ 0 ≤ M8.startTime (M8.ellIn M Θ) ∧ M8.finTime ℓ < 1 := by
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM hset
  have hℓ0 : 0 < ℓ := by linarith
  have hsF : M8.finTime ℓ < 1 := by
    have := Real.rpow_pos_of_pos hℓ0 (-2 : ℝ)
    unfold M8.finTime
    linarith
  have hn : 1 ≤ M8.sideLength ℓ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)).ne'
  refine ⟨QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube hn, fun j => ?_, fun j => ?_, by linarith, hLℓ,
    QD.Lib.M8Stretch.startTime_nonneg (by linarith), hsF⟩
  · have e : (M8.param E ℓ j).im = M8.eta ℓ j := by simp [M8.param]
    rw [e, M8.eta]
    positivity
  · have hm := QD.Lib.M8Shared.param_re_mem hE hsF.le j
    refine abs_lt.2 ⟨lt_of_lt_of_le ?_ hm.1, lt_of_le_of_lt hm.2 ?_⟩
    · exact lt_min ha (by norm_num)
    · exact max_lt hb (by norm_num)

/-- **Assembly: Lemma 13.8 from Step 3 (`CIntervalBound`) and the strict-bounds step
(`StrictRight`).** -/
theorem distances_of_C (hC : CIntervalBound) (hD : StrictRight) (hstab : QD.Stability.Stmt) : QD.M8Distances.Stmt := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μC, hμC, hCμ⟩ := hC cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨Cdist, hCd, μD, hμD, hμD16, hDμ⟩ := hD cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨Cdist, by linarith, min μD μC, lt_min hμD hμC, (min_le_left _ _).trans hμD16, fun μ hμ hμle => ?_⟩
  obtain ⟨μ₀max, h0, h1, hDμ₀⟩ := hDμ μ hμ (hμle.trans (min_le_left _ _))
  refine ⟨μ₀max, h0, h1, fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨Cm, qD, hDq⟩ := hDμ₀ μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  obtain ⟨qC, hCq⟩ := hCμ μ hμ (hμle.trans (min_le_right _ _)) μ₀ hμ₀ (hμ₀le.trans_lt h1) b₁ b₂ hb₁ hb₁₂ Cvol hCvol
    qpol hqpol Cm
  refine ⟨max qD qC, fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨C, hC0, hDε⟩ := hDq qStar (le_of_max_le_left hq) qin cbox hcbox Cgrid hCgrid
  refine ⟨C, hC0, fun ε hε => ?_⟩
  obtain ⟨MD, hDM⟩ := hDε ε hε
  obtain ⟨MC, hCM⟩ := hCq qStar (le_of_max_le_right hq) qin cbox hcbox Cgrid hCgrid ε hε
  obtain ⟨MF, hMF⟩ := exists_M0_ellIn 28
  refine ⟨max (max MD MC) (max MF 1), fun M hM Θ ℓ hset hk E hE Λ _ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hMD : MD ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMC : MC ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMF' : MF ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨hbox, hz, hre, hL1, hLℓ, hs0, hsFin⟩ :=
    assembly_setting_facts ha hb hM1 hset (hMF M hMF' b₁ b₂ cbox Θ ℓ hset) hE hcube
  intro S 𝒬 ℓin s₀ sFin jfin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule P' Hhat RL RR
    Reached Hside G0
  obtain ⟨B, hB, hBstep⟩ := hDM M hMD Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW
    sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule
  set K := Cdist * μ₀ + C * ℓin ^ (-0.014 : ℝ) with hK
  have hKμ : μ₀ ≤ K := by
    have h1 : μ₀ ≤ Cdist * μ₀ := le_mul_of_one_le_left hμ₀.le hCd
    have h2 : 0 ≤ C * ℓin ^ (-0.014 : ℝ) := mul_nonneg hC0.le (Real.rpow_nonneg (by linarith) _)
    linarith
  have hCev := hCM M hMC Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ W hW sF hsF F hF hPF
    ℱ' What Hdot hlaw g₀ Ytilde hYm hrule K
  set N : Set Ω := {ω | ¬ Continuous (Hhat ω)} with hN
  have hN0 : P' N = 0 := ae_iff.1 (ae_continuous_hat hlaw)
  set A : ℝ → ℝ → ℕ → ℝ → Set Ω := fun c' c'' j s' => {ω | ∃ t, c' ≤ t ∧ t < c'' ∧ RL ω t ∧
      EarlierGood S 𝒬 E ℓ ℓin K (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) t ∧
      ¬ IntervalConcl S 𝒬 ℓin (kCorr ℓ ℓin) (M8.param E ℓ j) c' t s'
        (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) c') (M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) t)} with hA
  set Cb : Set Ω := {ω | ∃ c' c'', IsCorrectionInterval ℓ ℓin c' c'' ∧ ∃ j ≤ jfin, ∃ s' ∈ meshHorizons ℓ ℓin Cm,
      c' ≤ s' ∧ ω ∈ A c' c'' j s'} with hCb
  have hCU : P' Cb ≤ ENNReal.ofReal (ε / 5) :=
    measure_union_intervals_le P' hL1 Cm jfin hε.le A fun c' c'' hcc j hj s' hs' hcs => hCev c' c'' hcc j hj s' hs' hcs
  have hfin : P' N + P' Cb + P' B ≤ ENNReal.ofReal ε := by
    rw [hN0, zero_add]
    refine (add_le_add hCU hB).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine le_trans (measure_mono (t := N ∪ Cb ∪ B) ?_) (le_trans ?_ hfin)
  · intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hωN, hωC⟩, hωB⟩ := hnot
    have hcont : Continuous (Hhat ω) := not_not.1 hωN
    have hCS : CSample S 𝒬 E ℓ ℓin K Cm (RL ω) (RR ω) (Hhat ω) (Ytilde ω) (G0 ω) := by
      intro c' c'' hcc j hj s' hs' hcs t ht1 ht2 hRL hEG
      by_contra hI
      exact hωC ⟨c', c'', hcc, j, hj, s', hs', hcs, t, ht1, ht2, hRL, hEG, hI⟩
    have hall := sample_all_good (Hh := Hhat ω) (Yt := Ytilde ω) (g₀ := g₀ ω) (K := K) hstab hc0 hc1 hbox hc hdeg
      (by omega) hz hre hL1 hLℓ hcont (fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω)
      (fun s hs => QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs) hs0 hsFin hKμ (hBstep ω hωB hcont hCS)
    obtain ⟨t, ht0, ht1, side, hreach, j, hj, g, hg, hbad⟩ := hω
    cases side
    · exact hbad ((hall t ht0 ht1).1 hreach j hj g hg)
    · exact hbad ((hall t ht0 ht1).2 hreach j hj g hg)
  · exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)

end QD.M8Distances
