module

public import QD.Statements.M9.M9Directions
public import QD.Statements.M9.Levelcount
public import QD.Statements.M9.M9CountstepClaim
public import QD.Lib.DirectionsCore

/-!
# Lemma 14.9: bounds in every orbital direction

The threshold `c_rad ≤ γ/(10^7 (C+1)(N_*+1))` is positive, with `C` the constant of Proposition 9.2. The count at each site is
that of `M9CountstepClaim` with `k_* = 3`; `QD.Lib.DirectionsCore.exists_prob_le` does the rest. The input Proposition 14.1 is
not
used.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9Directions

/-- **Lemma 14.9**, from the inputs it uses. -/
theorem proof_core : QD.M5Directions.Stmt → QD.M9CountstepClaim.Stmt → QD.CauchyInterlacing.Stmt →
    QD.M9Directions.Stmt := by
  intro h5 hcount hI a b ha hab hb cstar hcs hcs12
  obtain ⟨Cpr₀, Cbulk₀, H⟩ := hcount a b ha hab hb cstar hcs hcs12
  obtain ⟨C, hC, hdir⟩ := QD.Lib.DirectionsCore.exists_prob_le h5 hI hcs hcs12
  refine ⟨Cpr₀, max Cbulk₀ 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCbulk0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCbulk
  obtain ⟨ν0, γ2, hν0, hγ2, Cemp₀, qStar₀, m₀, H⟩ := H Cpr Cbulk hCpr ((le_max_left _ _).trans hCbulk)
  refine ⟨ν0, γ2, hν0, hγ2, Cemp₀, qStar₀, m₀, fun p hp h1 h2 h3 h4 h6 h7 Cemp hCemp hq hqm hm => ?_⟩
  obtain ⟨NS, H⟩ := H p hp h1 h2 h3 h4 h6 h7 Cemp hCemp hq hqm hm
  have hγ : 0 < p.γ := div_pos hp.2.2.2.2.2.2.2.2.2.1 (by norm_num)
  have hB : 2 ≤ p.B := by
    have h3 : 26000 * 10 ^ 16 < p.b₃ := hp.2.2.2.1
    have h13 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h13
    linarith
  refine ⟨fun k => max (NS k) 1, fun N => p.γ / (10 ^ 7 * (C + 1) * (N + 1)), fun N => by positivity, fun CG => ?_⟩
  obtain ⟨D0, H⟩ := H CG
  refine ⟨D0, fun D₀ hD₀ Ca Ce cp hcp hk hν hN hrad => ?_⟩
  obtain ⟨M₁, H⟩ := H D₀ hD₀ Ca Ce cp hcp (by rw [hk]; exact (le_max_left _ _).trans hN)
  obtain ⟨M₂, hdir⟩ := hdir a b Cbulk p.B p.γ cp.νStar cp.cRad cp.D₁ cp.NStar ha hab hb hCbulk0 hB hγ hcp.2.1 hν
    hcp.2.2.1.le hrad (lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hN))
  refine ⟨p.γ / 8000, by positivity, max M₁ M₂, fun M hM j hj c hc hdeg Ω mΩ P ℱ W hW hIH => ?_⟩
  intro J Λ hΛ E hE
  obtain ⟨o, rfl⟩ := hΛ
  obtain ⟨h80, -, h100⟩ := QD.Lib.DirectionsCore.prescribedSide_bounds
    ((QD.Lib.BoundaryLevels.lengthJ_mono (M := M) (show 1 ≤ p.B by linarith)).2 j)
  refine hdir M ((le_max_right _ _).trans hM) j c hc hdeg Ω mΩ P ℱ W hW o E hE fun x => ?_
  have h := (H M ((le_max_left _ _).trans hM) j hj c hc hdeg Ω mΩ P ℱ W hW hIH (cube o _) _ ⟨o, rfl⟩ h80 h100 x.1 x.2 E
    hE).1
  rw [hk] at h
  exact h

/-- **Lemma 14.9**. Proposition 14.1 is unused. -/
theorem proof : QD.M5Directions.Stmt → QD.Levelcount.Stmt → QD.M9CountstepClaim.Stmt → QD.CauchyInterlacing.Stmt →
    QD.M9Directions.Stmt :=
  fun h5 _ hcount hI => proof_core h5 hcount hI

end QD.M9Directions
