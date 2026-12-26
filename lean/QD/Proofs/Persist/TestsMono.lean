module

public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Lib.FourthTools
public import QD.Lib.SchattenNorm

/-!
# Persistence: the tests are monotone in the factor of their right sides

Proposition 8.11. The left sides of the tests are nonnegative (with `S Im g_{s₀} ≥ 0`), so the
tests with right sides multiplied by `θ > 0` imply those with any larger factor; in particular the hypothesis at `s_in` (`1/8`)
gives the conclusion (`3/4`) at `s_in`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma le_mul_of_le_mul {X B θ θ' : ℝ} (hX : 0 ≤ X) (hθ : 0 < θ) (hθθ' : θ ≤ θ') (h : X ≤ θ * B) : X ≤ θ' * B := by
  have hB : 0 ≤ B := by
    by_contra hB
    push Not at hB
    nlinarith
  nlinarith

lemma matOpNorm_nonneg' {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : 0 ≤ matOpNorm A := by
  rw [show matOpNorm A = ‖A‖ from (Matrix.cstar_norm_def A).symm]
  exact norm_nonneg _

/-- **The tests are monotone in `θ`.** -/
lemma orbitalTestsAt_mono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ ≤ θ') {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    (hw : ∀ x, 0 ≤ M4.weightField S g₀ x) {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {h b f : ℝ} {w : ℝ → ℝ}
    {qpol : ℕ} {𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))} {𝒦 : Set (Finset (Fin 3 → ℤ))}
    (hT : M4.OrbitalTestsAt θ S g₀ G₀ G h b f w qpol 𝒯 𝒦) : M4.OrbitalTestsAt θ' S g₀ G₀ G h b f w qpol 𝒯 𝒦 := by
  intro G' hG'
  obtain ⟨h1, h2⟩ := hT G' hG'
  refine ⟨fun x₀ ψ hψ => ⟨?_, fun p hp => ?_⟩, fun p hp => ⟨fun x y => ?_, fun Λ' hΛ' => ?_⟩⟩
  · exact le_mul_of_le_mul (Finset.sum_nonneg fun x _ => sq_nonneg _) hθ hθθ' ((h1 x₀ ψ hψ).1)
  · exact le_mul_of_le_mul (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (QD.Lib.columnWeight_nonneg _ _ _ _)) hθ
      hθθ' ((h1 x₀ ψ hψ).2 p hp)
  · exact le_mul_of_le_mul (matOpNorm_nonneg' _) hθ hθθ' ((h2 p hp).1 x y)
  · exact le_mul_of_le_mul (le_max_of_le_left (QD.Lib.SchattenNorm.schattenNorm_nonneg _ _)) hθ hθθ'
      ((h2 p hp).2 Λ' hΛ')

lemma continuationTests_mono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ ≤ θ') {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    (hw : ∀ x, 0 ≤ M4.weightField S g₀ x) {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {n : ℕ} {J η s sIn sFin : ℝ}
    {qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (hT : M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin qstar Cd further) :
    M4.ContinuationTests θ' S g₀ G₀ G n J η s sIn sFin qstar Cd further :=
  orbitalTestsAt_mono hθ hθθ' hw hT

lemma jumpTests_mono {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ ≤ θ') {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ}
    (hw : ∀ x, 0 ≤ M4.weightField S g₀ x) {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η s : ℝ} {qpol qstar qmax : ℕ}
    (hT : M4.JumpTests θ S g₀ G₀ G L η s qpol qstar qmax) : M4.JumpTests θ' S g₀ G₀ G L η s qpol qstar qmax :=
  orbitalTestsAt_mono hθ hθθ' hw hT

/-- The weights `S Im g_{s₀}` are nonnegative on the branch, for a walk matrix with nonnegative entries. -/
lemma weightField_nonneg_of_branch {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {s : ℝ} {z : ℂ} {g₀ : Λ → ℂ} (h : M4.IsStabilityBranch H S s z g₀) (x : Λ) : 0 ≤ M4.weightField S g₀ x := by
  rcases h with h | ⟨-, h⟩
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (h.2.2 y)
  · exact (h.2.2.1 x).le

end QD.Persist
