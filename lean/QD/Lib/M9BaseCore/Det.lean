module

public import QD.Defs.M6.Initial

/-!
# The real event at a length `J` (from Lemma 14.21)

§14.15: the conclusions of Proposition 12.4 at a real energy.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal

namespace QD.Lib.M9BaseCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conclusions of Proposition 12.4 at a real energy, as a property of the input `H` at the time `s_J`.
-/
def GoodReal (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ J μ : ℝ) (𝒢 : Finpartition Λ) (E : ℝ)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H ∧
    ∀ g : Λ → ℂ, IsPositiveBranch H S (timeOf J) E g →
      (∀ x, ‖g x - mscBoundary E‖ ≤ μ) ∧
      (∀ i : Fin 3, displacementError (tauOf J) 0 i
          (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ)
          (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) < 1 / 5) ∧
      ∀ x y, matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x y) ≤ J ^ (ν₀ / 2) * profile Cpr q₀ J x.1 y.1

end QD.Lib.M9BaseCore
