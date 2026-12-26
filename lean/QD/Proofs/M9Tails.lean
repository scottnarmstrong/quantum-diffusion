module

public import QD.Proofs.M9Tails.TailsConcrete
public import QD.Proofs.M9Tails.DispConcrete
public import QD.Proofs.M9Tails.Rest
public import QD.Proofs.M9Tails.Params
public import QD.Lib.TailsBasics
public import QD.Statements.M9.M9Tails
public import QD.Statements.M9.M9Corrected
public import QD.Statements.M9.M9Removal
public import QD.Statements.M7.Longprofile
public import QD.Statements.M9.M9MultiplierClaim
public import QD.Statements.M9.M9ProfilefactorClaim

/-!
# Lemma 14.18

`QD.M9Tails.proof` from Lemma 14.17 and `M9MultiplierClaim`.
* The block tails of `G` beyond `J^{1+γ₄/10}` at every precision `n^{-N}` (`QD.M9Tails.tails_bound`,
  `M9Tails/TailsConcrete.lean`), through the support series and the trial series.
* The displacement errors, `≤ ε + δ/2 ≤ δ` (`QD.M9Tails.disp_bound`, `M9Tails/DispConcrete.lean`), with `M9MultiplierClaim`.
* (G2) on boxes of side `ℓ_J` (`QD.M9Tails.g2_concrete`, `M9Tails/G2Concrete.lean`): Minkowski in `L²` and `L^{1000}` with the
  pointwise error `min(J^{γ₁}, 2J^{2γ₁}‖G_{xx} - G̃_{xx}‖)`; no pointwise lower bound on `Im g̃` is needed.
* The invertibility of `1 + τX⁺(1 - S)` and (14.34) (`QD.M9Tails.rest_conclusions`, `M9Tails/Rest.lean`): perturbation
  from (14.35) (`QD.Lib.RefInverse`) and the bounds of `QD.Lib.FormChange` (moved from
  `M9ChangeformsClaim`), with `‖T - 1‖ ≤ 1/8` from the cell root mean squares and `‖T - T̃‖ ≤ J^{-0.4+γ₁}/v`.
* Constants: `C_tl = max(C_cor, 0) + 212/v + 2192` with `v = √(4 - β²)/2`, `[-β, β] ⊃ I_j`; `ε₀ = min(ε₀^{rem}, 1/48)`,
  `ε₁ = δ/2`.
Unused inputs: `QD.M9Corrected.Stmt` (its conclusions are the hypothesis `CorrEv`), `QD.Longprofile.Stmt` (the profile of
order `q₁` comes with `CorrEv`), `QD.M9ProfilefactorClaim.Stmt`.
-/

@[expose] public section

open Filter
open scoped Matrix ComplexConjugate

namespace QD.M9Tails

theorem proof : QD.M9Corrected.Stmt → QD.M9Removal.Stmt → QD.Longprofile.Stmt → QD.M9MultiplierClaim.Stmt →
    QD.M9ProfilefactorClaim.Stmt → QD.M9Tails.Stmt := by
  intro _ hR _ hmult _ a b ha hab hb cstar hc0 hc12
  obtain ⟨Cpr₀, Cbulk₀, hR1⟩ := hR a b ha hab hb cstar hc0 hc12
  obtain ⟨β, hβ0, hβ2, hbulk⟩ := bulk_abs_le ha hab hb
  refine ⟨max Cpr₀ 1, max Cbulk₀ 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₀max, γ₂max, hν, hγ₂, Cemp₀, qStar₀, m₀, hR2⟩ :=
    hR1 Cpr Cbulk (le_of_max_le_left hCpr) (le_of_max_le_left hCbulk)
  refine ⟨ν₀max, γ₂max, hν, hγ₂, fun x y z => max (Cemp₀ x y z) 0, qStar₀, m₀, ?_⟩
  intro p hp hqS hmN hq0N hqmN hνp hγp Cemp hCemp hqs1 hqs2 hm0 Ccor
  obtain ⟨ε₀R, q₁₀R, hε₀R, hR4⟩ :=
    hR2 p hp hqS hmN hq0N hqmN hνp hγp Cemp (le_of_max_le_left hCemp) hqs1 hqs2 hm0 Ccor
  have hCemp0 : 0 ≤ Cemp := le_of_max_le_right hCemp
  have hCpr1 : 1 ≤ Cpr := le_of_max_le_right hCpr
  have hCbulk0 : 0 ≤ Cbulk := le_of_max_le_right hCbulk
  obtain ⟨hB2, hB81, hBs, hσ, hγ1, hγ1', hγ4, hγ4', hqm⟩ := params_facts hp hqS
  have hB0 : 0 < p.B := by linarith only [hB2]
  have hB1 : 1 ≤ p.B := by linarith only [hB2]
  have hγ1k : p.γ₁ ≤ 1 / 1000 := by linarith only [hγ1']
  set v := √(4 - β ^ 2) / 2 with hvdef
  have hv0 : 0 < v := by
    have : 0 < 4 - β ^ 2 := by nlinarith only [hβ0, hβ2]
    positivity
  refine ⟨max Ccor 0 + 212 / v + 2192, min ε₀R (1 / 48), lt_min hε₀R (by norm_num), fun N => ?_⟩
  obtain ⟨q₁₀T, hT⟩ := tails_bound (N := N) hB0 hBs hσ hγ1 hγ1k hγ4 hqm hCpr1
  obtain ⟨q₁₀D, hD⟩ := disp_bound hmult hB0 hBs hσ hγ1 hγ1k hγ4 hγ4' hqm hCpr1 hB81
  refine ⟨max q₁₀R (max q₁₀T q₁₀D), fun δ hδ => ⟨δ / 2, by positivity, ?_⟩⟩
  intro ε hε hεε₀ hεε₁ q₁ hq₁ Ca Ce
  have hqR : q₁₀R ≤ q₁ := le_of_max_le_left hq₁
  have hqT : q₁₀T ≤ q₁ := (le_max_left _ _).trans (le_of_max_le_right hq₁)
  have hqD : q₁₀D ≤ q₁ := (le_max_right _ _).trans (le_of_max_le_right hq₁)
  obtain ⟨M₀R, hR5⟩ := hR4 ε hε (hεε₀.trans (min_le_left _ _)) q₁ hqR Ca Ce
  obtain ⟨J₀T, hJT⟩ := hT q₁ hqT
  obtain ⟨J₀D, hJD⟩ := hD q₁ hqD δ hδ
  have hv16 : 0 < v / 16 / 2 := by positivity
  have hJev : ∀ᶠ J : ℝ in atTop, J₀T ≤ J ∧ J₀D ≤ J ∧ 1 ≤ J ∧ 2 * J ^ (-0.0001 : ℝ) ≤ v / 16 ∧
      J ^ (-1 / 2 + p.γ₁) ≤ 1 / 48 ∧ Ccor * J ^ (-0.1 : ℝ) ≤ v / 32 := by
    filter_upwards [eventually_ge_atTop J₀T, eventually_ge_atTop J₀D, eventually_ge_atTop 1,
      QD.Lib.TailsBasics.eventually_mul_rpow_neg_le 1 (p := 0.0001) (μ := v / 16 / 2) (by norm_num) hv16,
      QD.Lib.TailsBasics.eventually_mul_rpow_neg_le 1 (p := 1 / 2 - p.γ₁) (μ := 1 / 48) (by linarith only [hγ1'])
        (by norm_num),
      QD.Lib.TailsBasics.eventually_mul_rpow_neg_le Ccor (p := 0.1) (μ := v / 32) (by norm_num) (by positivity)]
      with J h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, by linarith only [h4], ?_, h6⟩
    rw [one_mul, show -(1 / 2 - p.γ₁) = -1 / 2 + p.γ₁ by ring] at h5
    exact h5
  have hMev : ∀ᶠ M : ℕ in atTop, M₀R ≤ M ∧ 1 ≤ M ∧
      (∀ j, J₀T ≤ lengthJ M p.B j ∧ J₀D ≤ lengthJ M p.B j ∧ 1 ≤ lengthJ M p.B j ∧
        2 * lengthJ M p.B j ^ (-0.0001 : ℝ) ≤ v / 16 ∧ lengthJ M p.B j ^ (-1 / 2 + p.γ₁) ≤ 1 / 48 ∧
        Ccor * lengthJ M p.B j ^ (-0.1 : ℝ) ≤ v / 32) ∧
      (∀ j, errorBoundA M p.B Ca j ≤ v / 32) ∧
      (∀ B : ℝ, 2 ≤ B → ∀ (j : ℕ) (E : ℝ), E ∈ intervalJ (Set.Icc a b) M B Cbulk j → |E| ≤ β) :=
    (eventually_ge_atTop M₀R).and ((eventually_ge_atTop 1).and
      ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 hJev).and
        ((QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB2 Ca (by positivity)).and
          (hbulk Cbulk hCbulk0))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hMev
  refine ⟨M₀, fun M hM c hcs hdeg j hj Λ hΛ E hE 𝒢 h𝒢 => ?_⟩
  obtain ⟨hMR, hM1, hlev, herr, hbE⟩ := hM₀ M hM
  have hRm := hR5 M hMR c hcs hdeg j hj Λ hΛ E hE 𝒢 h𝒢
  intro S J Jm s τ 𝒬 m CorrEv DirEv H V gt hH hH1 hDir hCorr nfull hn1 hn2 g hgpos
  obtain ⟨-, hRg⟩ := hRm H V gt hH hH1 hDir hCorr
  obtain ⟨hGb, hGim, hdiag, hXd, -, -⟩ := hRg g hgpos
  obtain ⟨hVs, hgtpos, -, -, -, hXt, -, hdisp, hprof, hboxes⟩ := hCorr
  have hc : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcs x j)
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  obtain ⟨hJT', hJD', hJ1, hs1, hs2, -⟩ := hlev j
  obtain ⟨-, -, hJm1, -, -, hJm6⟩ := hlev (j - 1)
  have hJJ : J = Jm ^ p.B := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rfl
  have hJmJ : Jm ≤ J := by
    rw [hJJ]
    exact Real.self_le_rpow_of_one_le hJm1 hB1
  have hEβ : |E| ≤ β := hbE p.B hB2 j E hE
  have hg := hgpos.2.1.2
  have hgt := hgtpos.2.1.2
  have hA := hgpos.2.1.1
  have hAt := hgtpos.2.1.1
  have ha : errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ) ≤ v / 16 := by
    have := herr (j - 1)
    linarith only [this, hJm6]
  obtain ⟨hG2, hu, hforms⟩ := rest_conclusions (Ctl := max Ccor 0 + 212 / v + 2192) hM1 hc hdeg hJ1 (by linarith only [hJm1]) hJmJ hγ1.le hγ1' hβ2 hEβ
    hCemp0 hs1 hs2 ((hεε₀.trans (min_le_right _ _))) ha
    (by rw [← hvdef]; linarith only [le_max_right Ccor 0])
    h𝒢 hg hgt hGb hGim hdiag hXd hXt hboxes
  refine ⟨hJT J hJT' Jm hJJ hJm1 hΛ nfull hn1 hn2 H V S (E : ℂ) g gt hS hVs hA hAt hprof hGb hg hgt hdiag,
    fun k => ?_, QD.Lib.RegularG2Mono.regularG2_mono hG2 ?_, hu, hforms⟩
  · have h := hJD J hJD' Jm hJJ hJm1 hΛ H V S (E : ℂ) g gt hS hVs hA hAt hprof hGb hg hgt hdiag hXd
      (walkKernel S s m (conj m)) ε k (hdisp k)
    have h' : displacementError τ 0 k (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ)
        (walkKernel S s m (conj m)) ≤ ε + δ / 2 := h
    linarith only [h', hεε₁]
  · have hJm0 : 0 ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_nonneg (by linarith only [hJm1]) _
    have hJ0 : 0 ≤ J ^ (-0.0001 : ℝ) := Real.rpow_nonneg (by linarith only [hJ1]) _
    have hCtl : 0 ≤ 212 / v := by positivity
    have h1 : Ccor * Jm ^ (-0.1 : ℝ) ≤ (max Ccor 0 + 212 / v + 2192) * Jm ^ (-0.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [le_max_left Ccor 0, hCtl]) hJm0
    have h2 : 2 * J ^ (-0.0001 : ℝ) ≤ (max Ccor 0 + 212 / v + 2192) * J ^ (-0.0001 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [le_max_right Ccor 0, hCtl]) hJ0
    linarith only [h1, h2]

end QD.M9Tails
