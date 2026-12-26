module

public import QD.Proofs.M6Relative.SharedPath

/-!
# Lemma 10.7 (generic, for `C°` and `𝒞`): closed conditions along the shared path (§10.2, proof of Lemma 10.7)

`shared_path` gives the closed set `F = closure (okSet …)` and a `Setup` whose constants `C`, `c` are not exposed. The parts read
the bounds `‖J‖ ≤ C`, `‖G‖ ≤ Ch²` of `M6ToStopClaim` with their own `C` (chosen before the stopping constants, so that it may
enter `A = 20 + C` of Lemma 7.10): `normCond S T C len`, closed (`isClosed_normCond`). `PathData.mem_of_subset`: a closed
set containing `F` holds at the unknowns of the path at every time up to `σ`, with `Setup.Base`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bounds `‖J‖ ≤ C` and `‖G‖ ≤ C len²` of `M6ToStopClaim` on the unknowns `(t, v, g, G, J)`. -/
def normCond (T C : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ ‖p.2.2.2.2‖ ≤ C ∧ ‖p.2.2.2.1‖ ≤ C * len p.1 ^ 2}

lemma isClosed_normCond (T C : ℝ) {len : ℝ → ℝ} (hlen : Continuous len) :
    IsClosed (normCond (Λ := Λ) (M := M) T C len) := by
  have ht : Continuous fun p : Unknowns Λ M => p.1 := continuous_fst
  have hG : Continuous fun p : Unknowns Λ M => p.2.2.2.1 := continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))
  have hJ : Continuous fun p : Unknowns Λ M => p.2.2.2.2 := continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))
  exact (isClosed_Icc.preimage ht).inter ((isClosed_le hJ.norm continuous_const).inter
    (isClosed_le hG.norm (continuous_const.mul ((hlen.comp ht).pow 2))))

/-- A closed set containing `F` holds along the path up to `σ`, together with the basic conditions. -/
lemma PathData.mem_of_subset {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {gp : ℝ≥0 → Ω → Λ → ℂ} {Live : ℝ≥0 → Ω → Prop} {D : Setup Λ M}
    {F X : Set (Unknowns Λ M)} (Dp : PathData P ℱ W gp Live D F) (hX : F ⊆ X) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ Dp.σ ω → (u : ℝ) ≤ D.T ∧ ∃ G J,
      D.Base u (input D.S (coords W u ω)) (Dp.gs u ω) G J ∧ ((u : ℝ), coords W u ω, Dp.gs u ω, G, J) ∈ X := by
  filter_upwards [Dp.ae] with ω hω u hu
  have hg := hω.2.2 u hu
  obtain ⟨G, J, hB, hF⟩ := Dp.sol u ω hg
  exact ⟨hg.1.2, G, J, hB, hX hF⟩

end QD.M6Relative
