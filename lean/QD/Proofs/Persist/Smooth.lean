module

public import QD.Defs.M3.Columns
public import QD.Defs.M2.Displacement
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic

/-!
# Persistence: the fourth-power and column tests are smooth jointly in the resolvent and the parameters

Proposition 8.11. Itô's formula with parameters known at `s_in` (`QD.Persist.test_ito`) needs the
test `φ(Z, p)` to be `C²` jointly. The fourth-power test `∑ₓ pₓ²` with parameter `ψ` and the column test
`∑ₓ Wₓ p^{[k]}ₓ` with parameters `(W, ψ)` are polynomials in the real and imaginary parts of the entries.
-/

public section

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}

/-- The squared Euclidean norm of a smooth vector is smooth. -/
lemma contDiff_euclidNormSq {ι : Type*} [Fintype ι] {v : F → ι → ℂ} (hv : ∀ i, ContDiff ℝ n fun q => v q i) :
    ContDiff ℝ n fun q => M3.euclidNormSq (v q) := by
  unfold M3.euclidNormSq
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (hv i)

/-- A column weight with smooth coefficients and a smooth vector is smooth. -/
lemma contDiff_columnWeight_of {Z : F → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ψ : F → Fin M → ℂ}
    (hZ : ∀ i j, ContDiff ℝ n fun q => Z q i j) (hψ : ∀ j, ContDiff ℝ n fun q => ψ q j) (x₀ x : Λ) :
    ContDiff ℝ n fun q => M3.columnWeight (Z q) x₀ (ψ q) x := by
  unfold M3.columnWeight
  refine contDiff_euclidNormSq fun i => ?_
  simp only [Matrix.mulVec, dotProduct, block]
  exact ContDiff.sum fun j _ => (hZ _ _).mul (hψ j)

/-- **The fourth-power test is smooth** in the entries and the vector. -/
lemma contDiff_fourthTest (x₀ : Λ) :
    ContDiff ℝ n fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Fin M → ℂ) =>
      ∑ x, M3.columnWeight (Matrix.of q.1) x₀ q.2 x ^ 2 := by
  refine ContDiff.sum fun x _ => (contDiff_columnWeight_of (fun i j => ?_) (fun j => ?_) x₀ x).pow 2
  · exact (contDiff_apply_apply ℝ ℂ i j).comp contDiff_fst
  · exact (contDiff_apply ℝ ℂ j).comp contDiff_snd

/-- **The column test is smooth** in the entries, the weights and the vector. -/
lemma contDiff_columnTest (k : Fin 3 → ℕ) (x₀ : Λ) :
    ContDiff ℝ n fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ → ℝ) × (Fin M → ℂ)) =>
      ∑ x, q.2.1 x * M3.columnWeight (orbDisplace k (Matrix.of q.1)) x₀ q.2.2 x := by
  refine ContDiff.sum fun x _ => ((contDiff_apply ℝ ℝ x).comp (contDiff_fst.comp contDiff_snd)).mul
    (contDiff_columnWeight_of (fun i j => ?_) (fun j => ?_) x₀ x)
  · simp only [orbDisplace, Matrix.of_apply]
    exact contDiff_const.mul ((contDiff_apply_apply ℝ ℂ i j).comp contDiff_fst)
  · exact (contDiff_apply ℝ ℂ j).comp (contDiff_snd.comp contDiff_snd)

end QD.Persist
