module

public import QD.Statements.M8.M8Init
public import QD.Statements.M8.M8Jump
public import QD.Statements.M4.Persist
public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.M8.M8LawClaim
public import QD.Proofs.M8PersistClaim.TestsSample
public import QD.Proofs.M8PersistClaim.TestsCover
public import QD.Proofs.M8PersistClaim.Dist
public import QD.Lib.InitialMeasurable
public import QD.Lib.CubeBox

/-!
# The strict tests at the reached sides (§13.5)

"Apply Proposition 8.11 at `s_in = s₀+`, with the original initial weights and the filtration of (13.8). ... the
orbital tests hold with factor `3/4`." For each `j ≤ j_fin`, Proposition 8.11 is applied under `P' = P[|F]` with `ℱ'`, `Ŵ`,
`z = z_j`, `L = ℓ_in`, `ν₀ = 10⁻¹⁶`, `ε₂ = μ`, `C_w = 1`, `C_cor = 6 C_vol + 9`, `s_in = s₀`, the corrections `T` in
`(s₀, s_fin]` and the input of `TestsInput` (the comparison path on the initialized event `A`); its hypotheses are
`isOrbitalSetting_of`, `jumpSystem_of`, `ae_tendsto_preInput`, `persistP2_of`, `persistP3_sample` and `tests_start_all`.
A failing strict test at a reached side is, outside the null set where `Ĥ` is discontinuous, one of the exceptions of these
`j_fin + 1` applications (`pbad_of_badTests`), whose total probability is `≤ (j_fin + 1) e^{-ℓ_in^{4·10⁻⁵}} ≤ ε`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type}

/-- The tests with factor `1/8` at `s_in` at every sample: off `A` the data are those of `ω' ∈ A`. -/
lemma tests_start_all {S : Matrix Λ Λ ℝ} {z : ℂ} {A : Set Ω} {ℓ ℓin s₀ : ℝ}
    {Hc Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω' : Ω} (hω' : ω' ∈ A) {sIn : ℝ≥0} (hsIn : (sIn : ℝ) = s₀)
    {qpol qstar q : ℕ} {L : ℝ}
    (h : ∀ ω ∈ A, M4.JumpTests (1 / 8) S (QD.Lib.BranchSel.branchSel S s₀ z (Hc ω s₀))
      (shiftedResolvent (Hc ω s₀) S s₀ z (QD.Lib.BranchSel.branchSel S s₀ z (Hc ω s₀)))
      (shiftedResolvent (M8.comparisonPath ℓ ℓin (Hc ω) (Y ω) s₀) S s₀ z
        (QD.Lib.BranchSel.branchSel S s₀ z (M8.comparisonPath ℓ ℓin (Hc ω) (Y ω) s₀))) L z.im s₀ qpol qstar q)
    (ω : Ω) :
    M4.JumpTests (1 / 8) S (QD.Lib.BranchSel.branchSel S s₀ z (initInput A s₀ Hc ω' ω))
      (shiftedResolvent (initInput A s₀ Hc ω' ω) S s₀ z (QD.Lib.BranchSel.branchSel S s₀ z (initInput A s₀ Hc ω' ω)))
      (shiftedResolvent (inputPath A ℓ ℓin s₀ Hc Y ω' sIn ω) S sIn z
        (QD.Lib.BranchSel.branchSel S sIn z (inputPath A ℓ ℓin s₀ Hc Y ω' sIn ω))) L z.im sIn qpol qstar q := by
  by_cases hA : ω ∈ A
  · rw [initInput_of_mem hA, inputPath_of_mem hA, hsIn]
    exact h ω hA
  · rw [initInput_of_not_mem hA, inputPath_of_not_mem hA, hsIn, sub_self, add_zero]
    exact h ω' hω'

/-- `R = ℓ_in^{10⁻¹⁶}` satisfies `0 < R`, `R ≤ ℓ_in` and `R² ≤ ℓ_in`. -/
lemma radius_facts {L : ℝ} (hL : 1 ≤ L) : 0 < M8.radius L ∧ M8.radius L ≤ L ∧ M8.radius L ^ 2 ≤ L := by
  have h0 : 0 < M8.radius L := Real.rpow_pos_of_pos (by linarith) _
  have hs : M8.radius L ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow, M8.radius]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hsL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  refine ⟨h0, hs.trans hsL, ?_⟩
  calc M8.radius L ^ 2 ≤ Real.sqrt L ^ 2 := pow_le_pow_left₀ h0.le hs 2
    _ = L := Real.sq_sqrt (by linarith)

/-- The times of §13: `1/2 ≤ s₀ < s_fin < 1` for `256 ≤ ℓ_in < ℓ`. -/
lemma time_facts {ℓ ℓin : ℝ} (hL : 256 ≤ ℓin) (hlt : ℓin < ℓ) :
    1 / 2 ≤ M8.startTime ℓin ∧ M8.startTime ℓin < M8.finTime ℓ ∧ M8.finTime ℓ < 1 := by
  have hL0 : (0 : ℝ) < ℓin := by linarith
  have h1 : ℓin ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : ℓ ^ (-2 : ℝ) < ℓin ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_neg hL0 hlt (by norm_num)
  have h3 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨?_, ?_, ?_⟩ <;> simp only [M8.startTime, M8.finTime] <;> linarith

end QD.M8PersistClaim
