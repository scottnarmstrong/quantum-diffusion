module

public import QD.Statements.Background.FollmerDrift
public import QD.Statements.Background.BrownianFamilyExists
public import QD.Proofs.FollmerDrift.Family

/-!
# Föllmer's drift for an endpoint event (`FollmerDrift`)

The drift is `β_i(s) = ∂_i log h(s, X, W_s)` for `s < T` (`betaK`), `h` the heat extension of `1_K`.
Under `P[|A]`, `Ŵ = W - ∫ β` is a Brownian family for `ℱ` (`isBrownianFamily_hatW`, from Föllmer's
theorem for the endpoint tilt, frozen at each time); the energy is at most `2 log (1 / P(A))`
(`energy_le`, from `energy = 2 KL` and Jensen). The hypothesis `QD.BrownianFamilyExists.Stmt` is not
used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.FollmerDrift

theorem proof : QD.BrownianFamilyExists.Stmt → QD.FollmerDrift.Stmt := by
  intro _ Ω mΩ P ℱ κ _ W hW hc α _ X hX T K hK hA
  have := hW.1
  have hAm : MeasurableSet (setA K T X W) := ℱ.le T _ (measurableSet_setA hK hW hX le_rfl)
  refine ⟨betaK K T X W, fun i => isStronglyProgressive_betaK hK hW hc hX i, fun i t ω htT => ?_, ?_,
    isBrownianFamily_hatW hK hW hc hX hA, ?_⟩
  · rw [betaK, driftK_of_le htT.le]
    rfl
  · filter_upwards [ae_cond_mem hAm, cond_absolutelyContinuous.ae_le (ae_locInt hK hW hc hX)]
      with ω h1 h2 i t
    exact h2 h1 i t
  · change ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2))
        ∂(cond P (setA K T X W)) ≤ ENNReal.ofReal (2 * Real.log (P (setA K T X W)).toReal⁻¹)
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT | hT
    · rw [← hT, NNReal.coe_zero, Set.Ioc_self]
      simp
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    have hA' : P (setA K T X W) ≠ 0 := hA
    set p := (P (setA K T X W)).toReal with hp_def
    have hPA : P (setA K T X W) = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hp : 0 < p := ENNReal.toReal_pos hA' (measure_ne_top _ _)
    calc (P (setA K T X W))⁻¹ * ∫⁻ ω in setA K T X W, (∫⁻ s in Set.Ioc (0 : ℝ) T,
          ∑ i, ENNReal.ofReal (betaK K T X W i s.toNNReal ω ^ 2)) ∂P
        ≤ (P (setA K T X W))⁻¹ * ENNReal.ofReal (2 * Real.negMulLog p) := by
          gcongr
          exact energy_le hK hW hc hX hT
      _ = ENNReal.ofReal (2 * Real.log p⁻¹) := by
          rw [hPA, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le)]
          congr 1
          rw [Real.negMulLog, Real.log_inv]
          field_simp

end QD.FollmerDrift
