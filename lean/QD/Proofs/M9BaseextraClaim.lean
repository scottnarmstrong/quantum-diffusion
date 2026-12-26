module

public import QD.Proofs.M9BaseextraClaim.Bounds
public import QD.Statements.M9.M9BaseextraClaim
public import QD.Statements.M1.M1Recover
public import QD.Statements.M9.M9Locality
public import QD.Statements.M9.M9Smoothing
public import QD.Statements.M6.Initial
public import QD.Statements.M7.Propagation

/-!
# Claim `M9BaseextraClaim`: the facts established inside the proof of Lemma 14.21

The run of Lemma 14.21 (`QD.Lib.M9BaseCore.run`: Proposition 12.4 at `J₀` with
`M7bEveryJ0Claim`, at `J_- = J₀^{1/B}`, and Proposition 11.6 from `J_-` to `J₀`) is taken with far blocks of an order
`q₁ ≥ q_mid` large enough for the tails at radius `J₀^{1+γ₄/10}` with precision `n^{-N}`; on its event the block bounds hold
with the constant `C_base = 2`, chosen before `N` (`QD.M9BaseextraClaim.bounds_of_events`).

Inputs not used: Lemma 5.13, Lemma 14.10, Lemma 14.12, Proposition 10.3, Proposition 11.1 (in Lemma 14.21 the first and
third serve (14.38), which this claim does not contain; the event of Proposition 11.6 contains that of
Proposition 11.1, and the bounds of Proposition 10.3 and Lemma 14.10 needed here come from Proposition 12.4 at `J_-`).
-/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9BaseextraClaim

/-- **Claim `M9BaseextraClaim`**, proof of Lemma 14.21. -/
theorem proof : QD.M1Recover.Stmt → QD.M9Locality.Stmt → QD.M9Smoothing.Stmt → QD.Everylength.Stmt →
    QD.Initial.Stmt → QD.Longprofile.Stmt → QD.Propagation.Stmt → QD.M7bEveryJ0Claim.Stmt → QD.M9BaseextraClaim.Stmt := by
  intro _ _ _ hEv _ hLp _ hJ0 a b ha hab hb cstar hc0 hc12
  obtain ⟨Cpr₀, hrun⟩ := QD.Lib.M9BaseCore.run hEv hLp hJ0 ha hab hb hc0 hc12
  refine ⟨max Cpr₀ 1, 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨Cemp₀, qStar₀, hrun⟩ := hrun Cpr (le_of_max_le_left hCpr)
  have hCpr1 : 1 ≤ Cpr := le_of_max_le_right hCpr
  refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => Cemp₀, qStar₀, fun _ => 0,
    fun p hp hqS _ hq0 hqMid _ _ Cemp hCemp hqStar _ _ => ?_⟩
  obtain ⟨hB25, hBν, hν8, hB1, hqM0, hγ4⟩ := params_facts hp hqS
  obtain ⟨kM, hkM⟩ := hqMid
  refine ⟨2, two_pos, 0, fun N hN Draw δ hδ => ?_⟩
  -- the order of the far blocks
  obtain ⟨q₁, hq₁1, hq₁M, hq₁big⟩ : ∃ q₁ : ℕ, 1 ≤ q₁ ∧ p.qMid ≤ q₁ ∧
      2 * (p.B ^ 3 * (N + 3) + 26) ≤ p.γ₄ / 10 * q₁ := by
    refine ⟨max kM ⌈2 * (p.B ^ 3 * (N + 3) + 26) / (p.γ₄ / 10)⌉₊ + 1, Nat.le_add_left 1 _, ?_, ?_⟩
    · rw [hkM]
      exact_mod_cast (le_max_left _ _).trans (Nat.le_add_right _ 1)
    · rw [← div_le_iff₀' (by positivity)]
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (le_max_right _ _).trans (Nat.le_add_right _ 1)
  obtain ⟨C, -, hrun⟩ := hrun p hp hqS hq0 Cemp hCemp hqStar q₁ hq₁1
  obtain ⟨M₀, hM₀⟩ := hrun Cbulk hCbulk Draw 1 δ ((Cpr * q₁) ^ ((q₁ : ℝ) / 2)) one_pos hδ
  refine ⟨M₀, fun M hM c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat => ?_⟩
  obtain ⟨Jm, 𝒢', hJ, hJm1, hKJm, h2, hP⟩ := hM₀ M hM c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat
  obtain ⟨hcube, hn90, hnB, -⟩ := hdat
  have hJ1 : 1 ≤ lengthJ M p.B 0 := by
    rw [hJ]
    exact Real.one_le_rpow hJm1 (by linarith)
  have hJmJ : Jm ≤ lengthJ M p.B 0 := by
    rw [hJ]
    have := Real.rpow_le_rpow_of_exponent_le hJm1 hB1
    rwa [Real.rpow_one] at this
  have hn1' : (1 : ℝ) ≤ n := by
    refine hJ1.trans ((le_of_eq (Real.rpow_one _).symm).trans ((Real.rpow_le_rpow_of_exponent_le hJ1
      (by norm_num : (1 : ℝ) ≤ 90)).trans ?_))
    rwa [Numbers.minSideExp] at hn90
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hcard : Fintype.card Λ = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide hcube
  have : Nonempty Λ := Fintype.card_pos_iff.1 (by rw [hcard]; exact pow_pos hn1 3)
  dsimp only
  refine le_trans (measure_mono ?_) hP
  intro ω hω hev
  obtain ⟨hG, hGm, hMv⟩ := hev
  exact hω <| bounds_of_events hcard hn1 hCpr1 hJ hJm1 hB1 h2 hν8 hB25 hBν hqM0 hq₁M hq₁1 hN hnB (hKJm.trans hJmJ) hq₁big
    hG hGm hMv

end QD.M9BaseextraClaim
