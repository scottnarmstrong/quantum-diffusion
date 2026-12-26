module

public import QD.Proofs.Propagation.BadPersist
public import QD.Proofs.Propagation.BadExit

/-!
# Proposition 11.1, Step 3: the tests with `3/4` up to the common stop

Source: ("The common stop `σ` is no later than the exit time of Definition 8.10 for either upper
parameter ... Thus we can use the persistence up to `σ`"). Along a continuous path whose state stays in the set of the stop up
to `σ`, the exit of Proposition 8.11 is not before `σ` (`le_exitTime_of_mem`, with the bulk margin `δ = bulkC B`); off the event
of
Proposition 8.11 (`PersistOK`) the tests hold with the factor `3/4` at every time up to `σ` (`tests_of_persistOK`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0}

/-- **The tests with the factor `3/4` up to the common stop.** -/
theorem tests_of_persistOK (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {R' ε₂ εd : ℝ}
    (hε : 2 * ε₂ < bulkC B) {qStar : ℕ} {Cd : ℝ} (hCd : 0 < Cd) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, 0 < F.2) {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHc : Continuous H) {σ : ℝ≥0}
    (hJσ : sJ ≤ σ) (hσF : σ ≤ sF)
    (hF : ∀ u, sJ ≤ u → u ≤ σ → pathState sJ u H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢)
    {z : ℂ} (hz : z ∈ U) (hok : PersistOK (walkMatrix c Λ) n J (J ^ ν₀) ε₂ η z sJ sF qStar Cd further H) :
    ∀ u : ℝ≥0, sJ ≤ u → u ≤ σ →
      M4.ContinuationTests (3 / 4) (walkMatrix c Λ) (branchOf (walkMatrix c Λ) (H sJ) sJ z)
        (resOf (walkMatrix c Λ) (H sJ) sJ z) (resOf (walkMatrix c Λ) (H u) u z) n J η u sJ sF qStar Cd further := by
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have hU : ∀ z ∈ U, z.re ^ 2 ≤ 4 ∧ 1 / 2 + bulkC B ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖ :=
    fun z hz => ⟨(sq_lt_four_of_abs_le (hst.re_abs_le z hz)).le, half_add_bulkC_le (hst.re_abs_le z hz)⟩
  have hle := le_exitTime_of_mem hy hst hM hR (bulkC_pos B) hε hU hHc hJσ hσF hF hz hCd hfur hok
  intro u hu1 hu2
  exact hok u hu1 ((NNReal.coe_le_coe.2 hu2).trans hle)

end QD.Propagation
