module

public import QD.Proofs.M8RankClaim.Energy
public import QD.Proofs.M8RankClaim.Times
public import QD.Proofs.M8RankClaim.Meas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# `M8RankClaim`: the energy bound and Markov's inequality

§13.3. With `Y'_{s'} = ∫_{s_prev}^{s'} Ḣ`, the bound `∑_{s'} ℓ_in^{20040} M h̃(s')² ‖Y'_{s'}‖²_HS`
of the ranks ((13.15)) is at most `3ℓ_in^{20042} ∫_0^{s_fin} M‖Ḣ‖²_HS` (Cauchy-Schwarz, `h̃(s')²(s' - s_prev) ≤ 3ℓ_in²`,
disjoint intervals), and Markov's inequality with `E'∫M‖Ḣ‖²_HS ≤ C_lawΘ` ((13.9)) bounds its tail.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8RankClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {ℓ ℓin : ℝ}

lemma rpow_20042 (hL0 : 0 < ℓin) : ℓin ^ (20042 : ℝ) = ℓin ^ (20040 : ℝ) * ℓin ^ 2 := by
  rw [show (20042 : ℝ) = 20040 + 2 by norm_num, Real.rpow_add hL0, Real.rpow_two]

/-- One correction: `ℓ_in^{20040} M h̃² ‖Y'‖²_HS ≤ 3ℓ_in^{20042} ∫_{s_prev}^{s'} M‖Ḣ‖²_HS`. -/
lemma term_le (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (Hd : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {s : ℝ}
    (hs : M8.IsCorrectionTime ℓ ℓin s) :
    ENNReal.ofReal (ℓin ^ (20040 : ℝ) * M * heightLength (1 - s) 0 ^ 2 *
        hsNorm (M8.driftIncrement Hd (M8.prevCorrectionTime ℓ ℓin s) s) ^ 2) ≤
      ENNReal.ofReal (3 * ℓin ^ (20042 : ℝ)) *
        ∫⁻ u in Set.Ioc (M8.prevCorrectionTime ℓ ℓin s) s, ENNReal.ofReal (M * hsNorm (Hd u) ^ 2) := by
  have hL0 : 0 < ℓin := by linarith
  have hs0 : 0 ≤ s := nonneg_of_ct hL hLℓ hs
  have hp := prev_le (ℓ := ℓ) (ℓin := ℓin) hs0
  have hc := coeff_le hL hLℓ hs
  have hA : 0 ≤ ℓin ^ (20040 : ℝ) := by positivity
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set h2 := heightLength (1 - s) 0 ^ 2 with hh2
  set p := M8.prevCorrectionTime ℓ ℓin s with hpdef
  have h20 : 0 ≤ h2 := sq_nonneg _
  have key : ℓin ^ (20040 : ℝ) * h2 * M * (s - p) ≤ 3 * ℓin ^ (20042 : ℝ) * M := by
    rw [rpow_20042 hL0]
    have := mul_le_mul_of_nonneg_left hc hA
    have := mul_le_mul_of_nonneg_right this hM
    nlinarith
  have hCS := hsNorm_driftIncrement_sq_le Hd hp
  simp_rw [ENNReal.ofReal_mul hM]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ℓin ^ (20040 : ℝ) * M * h2),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ℓin ^ (20040 : ℝ) * M), ENNReal.ofReal_mul hA]
  calc ENNReal.ofReal (ℓin ^ (20040 : ℝ)) * ENNReal.ofReal M * ENNReal.ofReal h2 *
        ENNReal.ofReal (hsNorm (M8.driftIncrement Hd p s) ^ 2)
      ≤ ENNReal.ofReal (ℓin ^ (20040 : ℝ)) * ENNReal.ofReal M * ENNReal.ofReal h2 *
        (ENNReal.ofReal (s - p) * ∫⁻ u in Set.Ioc p s, ENNReal.ofReal (hsNorm (Hd u) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (ℓin ^ (20040 : ℝ) * h2 * M * (s - p)) *
        ∫⁻ u in Set.Ioc p s, ENNReal.ofReal (hsNorm (Hd u) ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA]
        ring
    _ ≤ ENNReal.ofReal (3 * ℓin ^ (20042 : ℝ) * M) *
        ∫⁻ u in Set.Ioc p s, ENNReal.ofReal (hsNorm (Hd u) ^ 2) := by gcongr
    _ = ENNReal.ofReal (3 * ℓin ^ (20042 : ℝ)) * (ENNReal.ofReal M *
        ∫⁻ u in Set.Ioc p s, ENNReal.ofReal (hsNorm (Hd u) ^ 2)) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- All corrections: the bound of the ranks is at most `3ℓ_in^{20042} ∫_0^{s_fin} M‖Ḣ‖²_HS`. -/
lemma sum_le_energy (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (Hd : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (T : Finset ℝ)
    (hT : ∀ s ∈ T, M8.IsCorrectionTime ℓ ℓin s) :
    ∑ s ∈ T, ENNReal.ofReal (ℓin ^ (20040 : ℝ) * M * heightLength (1 - s) 0 ^ 2 *
        hsNorm (M8.driftIncrement Hd (M8.prevCorrectionTime ℓ ℓin s) s) ^ 2) ≤
      ENNReal.ofReal (3 * ℓin ^ (20042 : ℝ)) *
        ∫⁻ u in Set.Icc 0 (M8.finTime ℓ), ENNReal.ofReal (M * hsNorm (Hd u) ^ 2) := by
  refine (Finset.sum_le_sum fun s hs => term_le hL hLℓ Hd (hT s hs)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact sum_lintegral_Ioc_le hL hLℓ T hT _

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- Markov's inequality for an almost everywhere measurable `Z ≤ K X` with `E X ≤ B`. -/
lemma markov {P' : Measure Ω} {Z X : Ω → ℝ≥0∞} {K B ε : ℝ} (hZ : AEMeasurable Z P') (hK : 0 ≤ K) (hε : 0 < ε)
    (hZX : ∀ ω, Z ω ≤ ENNReal.ofReal K * X ω) (hX : ∫⁻ ω, X ω ∂P' ≤ ENNReal.ofReal B) :
    P' {ω | ENNReal.ofReal ε ≤ Z ω} ≤ ENNReal.ofReal (K * B / ε) := by
  calc P' {ω | ENNReal.ofReal ε ≤ Z ω} ≤ (∫⁻ ω, Z ω ∂P') / ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div hZ (by simpa using hε) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal B / ENNReal.ofReal ε := by
        gcongr
        calc ∫⁻ ω, Z ω ∂P' ≤ ∫⁻ ω, ENNReal.ofReal K * X ω ∂P' := lintegral_mono hZX
          _ = ENNReal.ofReal K * ∫⁻ ω, X ω ∂P' := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (K * B / ε) := by rw [← ENNReal.ofReal_mul hK, ENNReal.ofReal_div_of_pos hε]

/-- The bound of the ranks is almost everywhere measurable. -/
lemma aemeasurable_bound {P P' : Measure Ω} {ℱ ℱ' : MeasureTheory.Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ}
    {W What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sF : ℝ≥0}
    (hW : IsBrownianFamily P ℱ W) (hlaw : M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF) (hsF : (sF : ℝ) = M8.finTime ℓ)
    (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (T : Finset ℝ) (hT : ∀ s ∈ T, M8.IsCorrectionTime ℓ ℓin s) (c : ℝ → ℝ) :
    AEMeasurable (fun ω => ∑ s ∈ T, ENNReal.ofReal (c s *
      hsNorm (M8.driftIncrement (fun u => Hdot u ω) (M8.prevCorrectionTime ℓ ℓin s) s) ^ 2)) P' := by
  refine Finset.aemeasurable_fun_sum _ fun s hs => ?_
  have hs0 : 0 ≤ s := nonneg_of_ct hL hLℓ (hT s hs)
  have hm : Measurable fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => ENNReal.ofReal (c s * hsNorm A ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_hsNorm.pow 2)).measurable
  refine hm.comp_aemeasurable (aemeasurable_driftIncrement hW hlaw (prev_nonneg s) (prev_le hs0) ?_)
  rw [hsF]
  exact QD.Lib.M8GoodSet.le_finTime (by linarith) hLℓ (hT s hs)

end QD.M8RankClaim
