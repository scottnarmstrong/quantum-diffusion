module

public import QD.Defs.M12.Coefficients
public import QD.Lib.CoeffLimitTools
public import QD.Lib.DMGood

/-!
# Proposition 3.6: bounds at every length pass to the limit pair

For a pair `(a_M, ρ_M)` with `IsCoeffLimit` (the pair of Proposition 17.2), the coefficients `(a_J, ρ_J)` converge to it
along one
sequence of upper solution choices (such choices exist). So bounds holding for every `(a_J, ρ_J)` hold for `(a_M, ρ_M)`:
symmetry and `ρ ≥ 1/2` from the range (17.13), and the bound `C M^{-0.38}` (proof of Proposition 17.2, "Passing to the
limit also
in (16.4)").
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QD.Coefficients

variable {μ : Measure Cond} {M : ℕ} {B E : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}

/-- A coefficient limit is reached along one sequence of upper solution choices. -/
lemma exists_seq_of_coeffLimit (hlim : IsCoeffLimit μ M B E a ρ) :
    ∃ (sol : ℕ → UpperSolMap M) (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ j, IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) (sol j)) ∧
      (∀ j, IsCoeffMatrixJ (inputLaw μ) (sol j) E (lengthJ M B j) (A j)) ∧
      Tendsto A atTop (𝓝 a) ∧ Tendsto (fun j => massJ (inputLaw μ) (sol j) E (lengthJ M B j)) atTop (𝓝 ρ) := by
  choose sol hsol using fun j : ℕ =>
    QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j))
  obtain ⟨hex, hconv⟩ := hlim sol hsol
  choose A hA using hex
  exact ⟨sol, A, hsol, hA, hconv A hA⟩

/-- The limit pair is symmetric with positive mass when every `(ρ_J, a_J)` lies in the range (17.13). -/
lemma symm_pos_of_coeffLimit {cstar : ℝ} (hlim : IsCoeffLimit μ M B E a ρ)
    (hr : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        InCoeffRange cstar (massJ (inputLaw μ) sol E (lengthJ M B j)) A) :
    a.IsSymm ∧ 0 < ρ := by
  obtain ⟨sol, A, hsol, hA, hAt, hmt⟩ := exists_seq_of_coeffLimit hlim
  refine ⟨QD.Lib.CoeffLimitTools.isSymm_of_tendsto hAt fun j => (hr j _ (hsol j) _ (hA j)).2.2.1, ?_⟩
  have h : 1 / 2 ≤ ρ := ge_of_tendsto' hmt fun j => (hr j _ (hsol j) _ (hA j)).1
  linarith only [h]

/-- A bound on `‖a_J - Ā‖ + |ρ_J - 1|` at every length holds for the limit pair. -/
lemma bound_of_coeffLimit {Ā : Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ} (hlim : IsCoeffLimit μ M B E a ρ)
    (hb : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        matOpNorm (A - Ā) + |massJ (inputLaw μ) sol E (lengthJ M B j) - 1| ≤ K) :
    matOpNorm (a - Ā) + |ρ - 1| ≤ K := by
  obtain ⟨sol, A, hsol, hA, hAt, hmt⟩ := exists_seq_of_coeffLimit hlim
  have hc : Tendsto (fun j => matOpNorm (A j - Ā) + |massJ (inputLaw μ) (sol j) E (lengthJ M B j) - 1|) atTop
      (𝓝 (matOpNorm (a - Ā) + |ρ - 1|)) :=
    ((QD.Lib.CoeffLimitTools.continuous_matOpNorm'.tendsto _).comp (hAt.sub_const Ā)).add (hmt.sub_const 1).abs
  exact le_of_tendsto' hc fun j => hb j _ (hsol j) _ (hA j)

end QD.Coefficients
