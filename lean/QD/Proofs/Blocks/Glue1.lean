module

public import QD.Defs.M13.Level
public import QD.Lib.DMGood
public import QD.Lib.AhomExistence
public import QD.Lib.AhomEnergy

/-!
# Proposition 21.1, glue: levels, the symmetric interval, `GoodDM` on the law

Every large `r` has a level `j` (`J_j^{200} ≤ r < J_j^{200B}`), so the `∀ j, IsLevelOf …` assertion of Proposition 21.4
applies;
`[a, b] ⊂ I_sym(I₀)`, the energies of Proposition 16.1; and `GoodDM (𝒟_M(E))` from Proposition 16.1 with the homogenized
matrix of the law.
-/

@[expose] public section

open MeasureTheory QD.Lib.DMGood

namespace QD.Blocks

lemma lengthJ_eq_exp (M : ℕ) (B : ℝ) (j : ℕ) :
    lengthJ M B j = Real.exp (B ^ j * (M : ℝ) ^ Numbers.lengthExp) := by
  induction j with
  | zero => simp [lengthJ]
  | succ k ih =>
    rw [lengthJ, ih, ← Real.exp_mul, pow_succ]
    ring_nf

/-- Every `r ≥ J₀^{200}` has a level (`M ≥ 1`, `B > 1`). -/
lemma exists_isLevelOf {M : ℕ} {B r : ℝ} (hM : 1 ≤ M) (hB : 1 < B) (hr : lengthJ M B 0 ^ (200 : ℝ) ≤ r) :
    ∃ j : ℕ, IsLevelOf M B r j := by
  have hpow : ∀ j, lengthJ M B j ^ (200 * B) = lengthJ M B (j + 1) ^ (200 : ℝ) := by
    intro j
    have h0 : 0 ≤ lengthJ M B j := by rw [lengthJ_eq_exp]; exact (Real.exp_pos _).le
    rw [lengthJ, ← Real.rpow_mul h0, mul_comm]
  have hM0 : 0 < (M : ℝ) ^ Numbers.lengthExp := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
  have hex : ∃ j, r < lengthJ M B (j + 1) ^ (200 : ℝ) := by
    obtain ⟨j, hj⟩ := (tendsto_pow_atTop_atTop_of_one_lt hB).eventually_gt_atTop
      (Real.log (max r 1) / (200 * (M : ℝ) ^ Numbers.lengthExp)) |>.exists
    refine ⟨j, ?_⟩
    have h1 : B ^ j ≤ B ^ (j + 1) := pow_le_pow_right₀ hB.le (Nat.le_succ j)
    rw [lengthJ_eq_exp, ← Real.exp_mul]
    calc r ≤ max r 1 := le_max_left _ _
      _ = Real.exp (Real.log (max r 1)) := (Real.exp_log (lt_max_of_lt_right one_pos)).symm
      _ < Real.exp (B ^ (j + 1) * (M : ℝ) ^ Numbers.lengthExp * 200) := by
        rw [Real.exp_lt_exp]
        rw [div_lt_iff₀ (by positivity)] at hj
        nlinarith
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rcases h : Nat.find hex with _ | k
    · exact hr
    · have := Nat.find_min hex (h ▸ Nat.lt_succ_self k : k < Nat.find hex)
      exact not_lt.mp this
  · rw [hpow]; exact Nat.find_spec hex

/-- `GoodDM` for the pairs of Proposition 17.2 at energies of `I_sym`, from the Proposition 16.1
clause at `M`. -/
lemma goodDM_of_law {μc : Measure Cond} {cstar : ℝ} {Rdep M : ℕ} (hlaw : IsAdmissibleLaw μc cstar Rdep)
    {B C : ℝ} {I : Set ℝ}
    (hPH : ∀ E ∈ intervalSym I, ∀ j : ℕ, ∀ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μc) sol E (lengthJ M B j) A →
        A.PosDef ∧ 0 < massJ (inputLaw μc) sol E (lengthJ M B j) ∧
        ∀ ahom, IsHomogenizedMatrix μc ahom →
          matOpNorm (A - ahom) + |massJ (inputLaw μc) sol E (lengthJ M B j) - 1| ≤ C * (M : ℝ) ^ (-(0.38 : ℝ)) ∧
          IsLoewnerBetween cstar (1 / 4) ahom)
    (hC : C * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ 1 / 2) {E : ℝ} (hE : E ∈ intervalSym I)
    {aM : Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ} (hlim : IsCoeffLimit μc M B E aM ρM) :
    GoodDM (diffusionMatrixOf (vStarReal E) ρM aM) := by
  obtain ⟨hP, hcs, -, -, -, -, hell⟩ := hlaw
  exact goodDM_of_coeffLimit hlim (hPH E hE)
    (QD.Lib.AhomExistence.exists_isHomogenizedMatrix (QD.Lib.AhomEnergy.condBounds hcs hell)) hC

end QD.Blocks
