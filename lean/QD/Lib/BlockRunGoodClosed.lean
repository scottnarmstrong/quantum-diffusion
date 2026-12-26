module

public import QD.Lib.M6Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.BranchRegularity.Closed
public import QD.Defs.M6.Stopping
public import QD.Lib.BlockRunGood

/-!
# Library: the closed set of good unknowns of a block, for any continuous measure of the brackets

Up to the stopping time the proofs of Lemma 10.9 and Lemma 10.10 read, for the block `(x, y)`, the moment bound, the scalar
test bound and the drift bound of (10.36), and bracket bounds `φ(∑ B B^*), φ(∑ B^* B) ≤ C_B c_F h² f` before the end `T_f` of
the far interval and `≤ C_B c_N h` after it, for a continuous `φ` (the Schatten-8 norm scaled by `M^{-1/8}` in Lemma 10.9, the
operator norm in Lemma 10.10). On the closed set where the Jacobian equation holds all these quantities are continuous in the
unknowns, so the set of unknowns satisfying them is closed (`isClosed_good_bounds`). The general form of the argument of
`QD.M6Moment.isClosed_goodF`; shared with Lemma 10.10.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The good unknowns of a block, for a continuous measure `φ` of the brackets, form a closed set. -/
theorem isClosed_good_bounds (D : Setup Λ M) (K : Consts) (hCpr : 0 < K.Cpr) (hq : 0 < K.q) (hT : 0 < 1 - D.T + D.z.im)
    (x y : Λ) {φ : Matrix (Fin M) (Fin M) ℂ → ℝ} (hφ : Continuous φ) (cF cN : ℝ) :
    IsClosed (jacSet D ∩ {u : Unknowns Λ M | M6.blockMoment u.2.2.2.1 x y ≤ K.Cmom * prof D K u.1 x y ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (noise D.S u.1 u.2.2.2.1 x y ι *ᵥ ψ')‖ ^ 2 ≤
          K.CB * K.Cop ^ 4 / M * ∑ w : Λ, prof D K u.1 x w * prof D K u.1 w y) ∧
      matOpNorm (∑ b : Root Λ, block (rootDrift D.S u.1 u.2.2.2.1 b) x y) ≤
        K.CqB / (M : ℝ) ^ 2 * min (D.len u.1 ^ (3 / 2 : ℝ)) (D.len u.1 ^ 2 * profile K.Cpr K.q (D.len u.1) x.1 y.1) ∧
      (K.Tf ≤ u.1 ∨
        (φ (brL (noise D.S u.1 u.2.2.2.1 x y)) ≤ K.CB * cF * D.len u.1 ^ 2 * prof D K u.1 x y ∧
          φ (brR (noise D.S u.1 u.2.2.2.1 x y)) ≤ K.CB * cF * D.len u.1 ^ 2 * prof D K u.1 x y)) ∧
      (u.1 ≤ K.Tf ∨
        (φ (brL (noise D.S u.1 u.2.2.2.1 x y)) ≤ K.CB * cN * D.len u.1 ∧
          φ (brR (noise D.S u.1 u.2.2.2.1 x y)) ≤ K.CB * cN * D.len u.1))}) := by
  set A := jacSet D with hAdef
  have hA : IsClosed A := isClosed_jacSet D
  have ht : Continuous fun u : Unknowns Λ M => u.1 := continuous_fst
  have hG : Continuous fun u : Unknowns Λ M => u.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hunit : ∀ u ∈ A, IsUnit (1 - ((1 - u.1 : ℝ) : ℂ) • (twoRes u.2.2.2.1 u.2.2.2.1 * cplx D.S)) := fun u hu =>
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hu)
  have hnoise : ∀ ι, ContinuousOn (fun u : Unknowns Λ M => noise D.S u.1 u.2.2.2.1 x y ι) A := fun ι =>
    (QD.Lib.BranchRegularity.continuous_block x y).comp_continuousOn
      (QD.Lib.CoeffContinuity.continuousOn_resolventNoise ht.continuousOn hG.continuousOn hunit ι)
  have hdrift : ContinuousOn (fun u : Unknowns Λ M => ∑ b : Root Λ, block (rootDrift D.S u.1 u.2.2.2.1 b) x y) A :=
    continuousOn_finsetSum _ fun b _ => (QD.Lib.BranchRegularity.continuous_block x y).comp_continuousOn
      (QD.Lib.CoeffContinuity.continuousOn_rootDrift ht.continuousOn hG.continuousOn hunit b)
  have hp : ∀ a b : Λ, Continuous fun u : Unknowns Λ M => prof D K u.1 a b := fun a b =>
    (continuous_prof D K hCpr hq hT a b).comp ht
  have hl : Continuous fun u : Unknowns Λ M => D.len u.1 := (D.continuous_len hT).comp ht
  have hl0 := D.len_pos hT
  have hbrL : ContinuousOn (fun u : Unknowns Λ M => φ (brL (noise D.S u.1 u.2.2.2.1 x y))) A := by
    refine hφ.comp_continuousOn ?_
    exact continuousOn_finsetSum _ fun ι _ => (hnoise ι).mul ((continuous_id.matrix_conjTranspose).comp_continuousOn (hnoise ι))
  have hbrR : ContinuousOn (fun u : Unknowns Λ M => φ (brR (noise D.S u.1 u.2.2.2.1 x y))) A := by
    refine hφ.comp_continuousOn ?_
    exact continuousOn_finsetSum _ fun ι _ => ((continuous_id.matrix_conjTranspose).comp_continuousOn (hnoise ι)).mul (hnoise ι)
  refine isClosed_inter_and ?_ (isClosed_inter_and ?_ (isClosed_inter_and ?_ (isClosed_inter_and ?_ ?_)))
  · refine isClosed_inter_le hA ?_ (continuous_const.mul (hp x y)).continuousOn
    unfold M6.blockMoment
    exact (continuous_const.mul (((QD.Lib.BranchRegularity.continuous_schattenNorm (by norm_num)).comp
      ((QD.Lib.BranchRegularity.continuous_block x y).comp hG)).pow 2)).continuousOn
  · refine isClosed_inter_forall fun ψ => isClosed_inter_forall fun ψ' =>
      isClosed_inter_imp hA fun _ => isClosed_inter_imp hA fun _ => isClosed_inter_le hA ?_ ?_
    · refine continuousOn_finsetSum _ fun ι _ => ((continuous_norm.pow 2).comp_continuousOn ?_)
      exact (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn (hnoise ι)
    · exact (continuous_const.mul (continuous_finsetSum _ fun w _ => (hp x w).mul (hp w y))).continuousOn
  · refine isClosed_inter_le hA (QD.Lib.BranchRegularity.continuous_matOpNorm.comp_continuousOn hdrift) ?_
    refine (continuous_const.mul (Continuous.min ?_ ?_)).continuousOn
    · exact hl.rpow_const fun u => Or.inl (hl0 u.1).ne'
    · exact (hl.pow 2).mul ((continuous_profile D K hCpr hq hT x y).comp ht)
  · refine isClosed_inter_or ?_ (isClosed_inter_and ?_ ?_)
    · exact hA.inter (isClosed_le continuous_const ht)
    · exact isClosed_inter_le hA hbrL (((continuous_const.mul (hl.pow 2)).mul (hp x y)).continuousOn)
    · exact isClosed_inter_le hA hbrR (((continuous_const.mul (hl.pow 2)).mul (hp x y)).continuousOn)
  · refine isClosed_inter_or ?_ (isClosed_inter_and ?_ ?_)
    · exact hA.inter (isClosed_le ht continuous_const)
    · exact isClosed_inter_le hA hbrL ((continuous_const.mul hl).continuousOn)
    · exact isClosed_inter_le hA hbrR ((continuous_const.mul hl).continuousOn)

end QD.Lib.BlockRun
