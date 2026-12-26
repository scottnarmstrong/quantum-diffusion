module

public import QD.Statements.M11.PHomog
public import QD.Defs.M12.Coefficients
public import QD.Lib.QuadOpNorm
public import Mathlib.Topology.Instances.Matrix

/-!
# Library: the diffusion matrices `𝒟_M(λ)` are positive semidefinite and bounded

Moved unchanged (early library rule of 25 Dec) from the work of Proposition 21.1 (`QD/Proofs/Blocks/DM.lean`), shared with
Proposition 22.3 (proof of Proposition 22.2, `𝒟_M ⪯ C Id₃` on `I'`).

  reads `e^{-|t| q·𝒟_M(λ) q}`, and Step 2 uses the Gaussian law `N(0, 2τ𝒟_M)`. For a
pair `(a_M, ρ_M)` with `IsCoeffLimit` (the pair of Proposition 17.2) the matrices `a_J` and masses `ρ_J` of Proposition 16.1
converge to it;
Proposition 16.1 gives `a_J ≻ 0`, `|a_J - ā| + |ρ_J - 1| ≤ C M^{-0.38}` and `ā ⪯ ¼`. So for large `M` the matrix
`𝒟 = (2v_*/ρ_M) a_M` is symmetric with `0 ≤ ξᵀ𝒟ξ ≤ 3|ξ|²` (`GoodDM`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.Lib.DMGood

/-- A symmetric real `3 × 3` matrix with `0 ≤ ξᵀDξ ≤ 3|ξ|²`. -/
def GoodDM (D : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  D.IsSymm ∧ ∀ ξ : Fin 3 → ℝ, 0 ≤ dotProduct ξ (D *ᵥ ξ) ∧ dotProduct ξ (D *ᵥ ξ) ≤ 3 * dotProduct ξ ξ

lemma exists_upperSolutionChoice (M : ℕ) (s : ℝ) (z : ℂ) : ∃ sol : UpperSolMap M, IsUpperSolutionChoice s z sol := by
  classical
  refine ⟨fun c Λ H' => if h : ∃ g, IsUpperSolution H' (walkMatrix c Λ) s z g then h.choose else fun _ => 0, ?_⟩
  intro c Λ H' h
  simp only [h]
  exact h.choose_spec

lemma vStarReal_nonneg (E : ℝ) : 0 ≤ vStarReal E := by
  simp [vStarReal, mscBoundary]

lemma vStarReal_le_one (E : ℝ) : vStarReal E ≤ 1 := by
  simp only [vStarReal, mscBoundary, Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.ofReal_im,
    zero_div, neg_zero, Complex.mul_im, Complex.div_ofNat_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    zero_add]
  have h : √(4 - E ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg E]
  norm_num
  linarith

lemma goodDM_of_approx {aM : Matrix (Fin 3) (Fin 3) ℝ} {ρM v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (m : ℕ → ℝ) (hA : Tendsto A atTop (𝓝 aM)) (hm : Tendsto m atTop (𝓝 ρM))
    (hsymm : ∀ j, (A j).IsSymm)
    (hq : ∀ j ξ, 0 ≤ dotProduct ξ (A j *ᵥ ξ) ∧ dotProduct ξ (A j *ᵥ ξ) ≤ 3 / 4 * dotProduct ξ ξ)
    (hmj : ∀ j, 1 / 2 ≤ m j) : GoodDM (diffusionMatrixOf v ρM aM) := by
  have hρ : 1 / 2 ≤ ρM := ge_of_tendsto' hm hmj
  have hquad : ∀ ξ : Fin 3 → ℝ, Tendsto (fun j => dotProduct ξ (A j *ᵥ ξ)) atTop (𝓝 (dotProduct ξ (aM *ᵥ ξ))) := by
    intro ξ
    have hc : Continuous fun B : Matrix (Fin 3) (Fin 3) ℝ => dotProduct ξ (B *ᵥ ξ) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (hc.tendsto aM).comp hA
  have hsym : aM.IsSymm := by
    have h1 : Tendsto (fun j => (A j)ᵀ) atTop (𝓝 aMᵀ) := (continuous_id.matrix_transpose.tendsto aM).comp hA
    have h2 : (fun j => (A j)ᵀ) = A := funext hsymm
    rw [h2] at h1
    exact (tendsto_nhds_unique hA h1).symm
  have hc0 : 0 ≤ 2 * v / ρM := by positivity
  have hc4 : 2 * v / ρM ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hsym.smul _, fun ξ => ?_⟩
  have hlo : 0 ≤ dotProduct ξ (aM *ᵥ ξ) := ge_of_tendsto' (hquad ξ) fun j => (hq j ξ).1
  have hhi : dotProduct ξ (aM *ᵥ ξ) ≤ 3 / 4 * dotProduct ξ ξ := le_of_tendsto' (hquad ξ) fun j => (hq j ξ).2
  have hξ : 0 ≤ dotProduct ξ ξ := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have heq : dotProduct ξ (diffusionMatrixOf v ρM aM *ᵥ ξ) = 2 * v / ρM * dotProduct ξ (aM *ᵥ ξ) := by
    rw [diffusionMatrixOf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heq]
  constructor
  · positivity
  · nlinarith

/-- `𝒟_M(E)` is `GoodDM` for every `IsCoeffLimit` pair, given the conclusions of Proposition 16.1 at `E` and
`M ≥ M₀`. -/
lemma goodDM_of_coeffLimit {μ : Measure Cond} {M : ℕ} {B E cstar C : ℝ} {aM : Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ}
    (hlim : IsCoeffLimit μ M B E aM ρM)
    (hPH : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        A.PosDef ∧ 0 < massJ (inputLaw μ) sol E (lengthJ M B j) ∧
        ∀ ahom, IsHomogenizedMatrix μ ahom →
          matOpNorm (A - ahom) + |massJ (inputLaw μ) sol E (lengthJ M B j) - 1| ≤ C * (M : ℝ) ^ (-(0.38 : ℝ)) ∧
          IsLoewnerBetween cstar (1 / 4) ahom)
    (hahom : ∃ ahom, IsHomogenizedMatrix μ ahom) (hC : C * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ 1 / 2) :
    GoodDM (diffusionMatrixOf (vStarReal E) ρM aM) := by
  classical
  obtain ⟨ahom, hahom⟩ := hahom
  have hsol : ∀ j, ∃ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol :=
    fun j => exists_upperSolutionChoice M _ _
  choose sol hsol using hsol
  obtain ⟨hex, hconv⟩ := hlim sol hsol
  choose A hA using hex
  obtain ⟨hAlim, hmlim⟩ := hconv A hA
  refine goodDM_of_approx (vStarReal_nonneg E) (vStarReal_le_one E) A _ hAlim hmlim (fun j => ?_) (fun j ξ => ?_)
    (fun j => ?_)
  · have h := (hPH j (sol j) (hsol j) (A j) (hA j)).1.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  · obtain ⟨hpd, -, hah⟩ := hPH j (sol j) (hsol j) (A j) (hA j)
    obtain ⟨hn, hlb⟩ := hah ahom hahom
    have h0 := hpd.posSemidef.dotProduct_mulVec_nonneg ξ
    rw [star_trivial] at h0
    refine ⟨h0, ?_⟩
    have h1 := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (A j - ahom) ξ
    have h2 := (hlb ξ).2
    have hξ : 0 ≤ dotProduct ξ ξ := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hn' : matOpNorm (A j - ahom) ≤ 1 / 2 := by linarith [abs_nonneg (massJ (inputLaw μ) (sol j) E (lengthJ M B j) - 1)]
    rw [Matrix.sub_mulVec, dotProduct_sub] at h1
    have h3 := (abs_le.1 h1).2
    nlinarith
  · obtain ⟨-, -, hah⟩ := hPH j (sol j) (hsol j) (A j) (hA j)
    obtain ⟨hn, -⟩ := hah ahom hahom
    have hm : |massJ (inputLaw μ) (sol j) E (lengthJ M B j) - 1| ≤ 1 / 2 := by
      have h0 : 0 ≤ matOpNorm (A j - ahom) := by unfold matOpNorm; exact norm_nonneg _
      linarith
    linarith [(abs_le.1 hm).1]

end QD.Lib.DMGood
