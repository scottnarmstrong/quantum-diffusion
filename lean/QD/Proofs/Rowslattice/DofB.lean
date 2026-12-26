module

public import QD.Proofs.Rowslattice.DiffE
public import QD.Lib.DMGood

/-!
# Proposition 18.2: the matrices `𝒟_{M,J}(E)` exist and move little in the energy

proof of Proposition 18.2 (Step 3, "(17.6) and (17.7) of Proposition 17.2"). From the limit coefficients `(a_M, ρ_M)`
of Proposition 17.2:
* `exists_isDiffusionMatrixJ`: for every choice of upper solutions at a level `j`, a matrix with `IsDiffusionMatrixJ` exists
  (the coefficient matrices `a_{J_j}` exist for every sequence of choices, `IsCoeffLimit`; the choice at `j` is completed by
  arbitrary choices at the other levels, `QD.Lib.DMGood.exists_upperSolutionChoice`);
* `matOpNorm_diffusionMatrixJ_sub_le`: two such matrices at energies `E, E'` differ by at most the two (17.6) errors plus the
  change of `(2v_*/ρ_M) a_M` between `E` and `E'` (`matOpNorm_diffusionMatrixOf_sub_le`, (17.7), `abs_vStarReal_sub_le`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace QD.Rowslattice

/-- **The matrix `𝒟_{M,J}(E)` exists** for every choice of upper solutions at the level `j`. -/
lemma exists_isDiffusionMatrixJ {μ : MeasureTheory.Measure Cond} {M : ℕ} {B E : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hlim : IsCoeffLimit μ M B E a ρ) (j : ℕ) {sol : UpperSolMap M}
    (hsol : IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol) :
    ∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μ) sol E (lengthJ M B j) D := by
  classical
  let seq : ℕ → UpperSolMap M := fun k => if k = j then sol else
    (QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf (lengthJ M B k)) (auxParam E (lengthJ M B k))).choose
  have hseq : ∀ k, IsUpperSolutionChoice (timeOf (lengthJ M B k)) (auxParam E (lengthJ M B k)) (seq k) := by
    intro k
    by_cases hk : k = j
    · subst hk
      simp only [seq]
      exact hsol
    · simp only [seq, hk]
      exact (QD.Lib.DMGood.exists_upperSolutionChoice M _ _).choose_spec
  obtain ⟨A, hA⟩ := (hlim seq hseq).1 j
  have e : seq j = sol := by simp only [seq, ite_true]
  rw [e] at hA
  exact ⟨_, A, hA, rfl⟩

/-- **Two matrices `𝒟_{M,J}` at nearby energies are close**: `e₀` bounds the two (17.6) errors against
`(2v_*/ρ_M) a_M`, `eₑ` the change of `(a_M, ρ_M)` ((17.7)), `ρ_M ≥ ρlo`, `‖a_M‖ ≤ K_a`, `4 - E² ≥ m`. -/
lemma matOpNorm_diffusionMatrixJ_sub_le {E E' ρ ρ' ρlo Ka m e₀ eₑ : ℝ} {a a' D D' : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : matOpNorm (D - diffusionMatrixOf (vStarReal E) ρ a) ≤ e₀)
    (hD' : matOpNorm (D' - diffusionMatrixOf (vStarReal E') ρ' a') ≤ e₀)
    (hen : matOpNorm (a' - a) + |ρ' - ρ| ≤ eₑ) (hlo : 0 < ρlo) (hρ : ρlo ≤ ρ) (hρ' : ρlo ≤ ρ') (ha : matOpNorm a ≤ Ka)
    (hm : 0 < m) (hE : m ≤ 4 - E ^ 2) (hE' : m ≤ 4 - E' ^ 2) :
    matOpNorm (D' - D) ≤ e₀ + e₀ + (2 / ρlo * eₑ + 2 * Ka * (|E' - E| / √m / ρlo + eₑ / ρlo ^ 2)) := by
  have k := matOpNorm_diffusionMatrixOf_sub_le (v := vStarReal E') (v' := vStarReal E) (a := a') (a' := a) hlo hρ' hρ
    (abs_vStarReal_le_one _) ha
  have hv := abs_vStarReal_sub_le hm hE' hE
  have nn : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ matOpNorm X := fun X => by unfold matOpNorm; exact norm_nonneg _
  have hKa : 0 ≤ Ka := (nn a).trans ha
  have ha' : matOpNorm (a' - a) ≤ eₑ := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hen
  have hρd : |ρ' - ρ| ≤ eₑ := le_trans (le_add_of_nonneg_left (nn _)) hen
  have k' : matOpNorm (diffusionMatrixOf (vStarReal E') ρ' a' - diffusionMatrixOf (vStarReal E) ρ a) ≤
      2 / ρlo * eₑ + 2 * Ka * (|E' - E| / √m / ρlo + eₑ / ρlo ^ 2) := by
    refine k.trans ?_
    have h1 : 2 * 1 / ρlo * matOpNorm (a' - a) ≤ 2 / ρlo * eₑ := by
      rw [mul_one]; gcongr
    have h2 : |vStarReal E' - vStarReal E| / ρlo + 1 * |ρ' - ρ| / ρlo ^ 2 ≤ |E' - E| / √m / ρlo + eₑ / ρlo ^ 2 := by
      rw [one_mul]; gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Ka)
    linarith
  rw [matOpNorm_eq_norm_real] at hD hD' k' ⊢
  have e : D' - D = (D' - diffusionMatrixOf (vStarReal E') ρ' a') -
      (D - diffusionMatrixOf (vStarReal E) ρ a) +
      (diffusionMatrixOf (vStarReal E') ρ' a' - diffusionMatrixOf (vStarReal E) ρ a) := by abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hD' hD)) k')

end QD.Rowslattice
