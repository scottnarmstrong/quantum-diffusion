module

public import QD.Proofs.M8Distances.SegDeriv

/-!
# Lemma 13.8: the upper solutions along the insertion segment (proof of Lemma 13.8)

`segment_solutions`: under `StableAt` (Proposition 5.1), for Hermitian `H`, `Y` and an upper solution `g⁻` of `H`, there are
upper
solutions `g u` of `H + uY` for every real `u` with `g 0 = g⁻` (uniqueness at `u = 0`), and any upper solution of `H + uY`
equals `g u`.
-/

@[expose] public section

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The upper solutions along the insertion segment.** -/
lemma segment_solutions {S : Matrix Λ Λ ℝ} {t : ℝ} {z : ℂ} (hst : StableAt (M := M) S t z)
    {H Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hY : Y.IsHermitian) {gl : Λ → ℂ}
    (hgl : IsUpperSolution H S t z gl) :
    ∃ g : ℝ → Λ → ℂ, (∀ u : ℝ, IsUpperSolution (H + (u : ℂ) • Y) S t z (g u)) ∧ g 0 = gl ∧
      ∀ (u : ℝ) (g' : Λ → ℂ), IsUpperSolution (H + (u : ℂ) • Y) S t z g' → g' = g u := by
  have hHu : ∀ u : ℝ, (H + (u : ℂ) • Y).IsHermitian := fun u => hH.add (isHermitian_real_smul hY u)
  let g : ℝ → Λ → ℂ := fun u => ((hst _ (hHu u)).1.exists).choose
  have hg : ∀ u : ℝ, IsUpperSolution (H + (u : ℂ) • Y) S t z (g u) := fun u => ((hst _ (hHu u)).1.exists).choose_spec
  have huniq : ∀ (u : ℝ) (g' : Λ → ℂ), IsUpperSolution (H + (u : ℂ) • Y) S t z g' → g' = g u :=
    fun u g' h' => (hst _ (hHu u)).1.unique h' (hg u)
  refine ⟨g, hg, (huniq 0 gl ?_).symm, huniq⟩
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hgl

end QD.M8Distances
