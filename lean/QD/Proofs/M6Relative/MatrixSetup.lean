module

public import QD.Proofs.M6Relative.Path
public import QD.Lib.CoeffContinuity
public import QD.Lib.ContinuationMap
public import QD.Lib.Walk

/-!
# Lemma 10.7, matrix part: the closed conditions read up to the stopping time (Step 1, proof of Lemma 10.7)

Up to the exit time the matrix part reads three bounds at every time, also on the boundary of the good set: the distance
`(1 - t + η)‖X⁺ - K⁺_t‖ ≤ ε` (for the inverses of (10.26)) and the bounds of (10.20) for the noise and the summed
drift of (10.16). As conditions on the unknowns `(t, v, g, G, J)` with `J` the inverse Jacobian they form a closed set.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions of the matrix part on the unknowns `(t, v, g, G, J)`, with `X⁺ = 𝒳(G, G^*)`. -/
def matrixCond (S : Matrix Λ Λ ℝ) (η : ℝ) (m : ℂ) (T ε K : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx S)) * p.2.2.2.2 = 1 ∧
    (1 - p.1 + η) * ‖twoRes p.2.2.2.1 p.2.2.2.1ᴴ - walkKernel S p.1 m (conj m)‖ ≤ ε ∧
    √(familyVariance fun ι : CubeDirection Λ M => pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι) ≤ K * len p.1 ^ 3 / M ∧
    ‖∑ r : Root Λ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ ≤ K * len p.1 ^ 4 / (M : ℝ) ^ 2}

lemma continuousOn_familyVariance {X κ n : Type*} [TopologicalSpace X] [Fintype κ] [Fintype n] [DecidableEq n]
    {u : Set X} {N : X → κ → Matrix n n ℂ} (hN : ∀ ι, ContinuousOn (fun x => N x ι) u) :
    ContinuousOn (fun x => familyVariance (N x)) u := by
  have hm : Continuous fun A : Matrix n n ℂ => matOpNorm A := continuous_norm
  have ha : ContinuousOn (fun x => matOpNorm (∑ ι, N x ι * (N x ι)ᴴ)) u :=
    hm.comp_continuousOn (continuousOn_finsetSum _ fun ι _ => (hN ι).mul (hN ι).star)
  have hb : ContinuousOn (fun x => matOpNorm (∑ ι, (N x ι)ᴴ * N x ι)) u :=
    hm.comp_continuousOn (continuousOn_finsetSum _ fun ι _ => (hN ι).star.mul (hN ι))
  exact ha.sup hb

/-- The conditions of the matrix part form a closed set. -/
lemma isClosed_matrixCond (S : Matrix Λ Λ ℝ) (hS : ‖cplx S‖ ≤ 1) (η : ℝ) (m : ℂ) (T ε K : ℝ) (len : ℝ → ℝ)
    (hlen : Continuous len) (hT : T < ‖walkLambda m (conj m)‖) :
    IsClosed (matrixCond (M := M) S η m T ε K len) := by
  set A : Set (Unknowns Λ M) := {p | p.1 ∈ Set.Icc 0 T ∧
    (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx S)) * p.2.2.2.2 = 1} with hA
  have ht : Continuous fun p : Unknowns Λ M => p.1 := continuous_fst
  have hG : Continuous fun p : Unknowns Λ M => p.2.2.2.1 := continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))
  have hJ : Continuous fun p : Unknowns Λ M => p.2.2.2.2 := continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))
  have htwo : ∀ {f g : Unknowns Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Continuous f → Continuous g →
      Continuous fun p => twoRes (f p) (g p) := fun hf hg => by
    have := Lib.CoeffContinuity.continuousOn_twoRes hf.continuousOn hg.continuousOn (u := Set.univ)
    exact continuousOn_univ.1 this
  have hτ : Continuous fun p : Unknowns Λ M => (((1 - p.1 : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub ht)
  have hAc : IsClosed A := by
    refine (isClosed_Icc.preimage ht).inter (isClosed_eq ?_ continuous_const)
    exact (continuous_const.sub (hτ.smul ((htwo hG hG).matrix_mul continuous_const))).matrix_mul hJ
  have hU1 : ∀ p ∈ A, IsUnit (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx S)) := fun p hp =>
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hp.2)
  have hU2 : ∀ p ∈ A, IsUnit (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1ᴴ p.2.2.2.1ᴴ * cplx S)) := fun p hp =>
    Lib.ContinuationMap.isUnit_one_sub_conjTranspose S p.2.2.2.1 (hU1 p hp)
  have hGh : Continuous fun p : Unknowns Λ M => p.2.2.2.1ᴴ := hG.matrix_conjTranspose
  -- the walk kernel
  have hK : ContinuousOn (fun p : Unknowns Λ M => walkKernel S p.1 m (conj m)) A := by
    refine Lib.CoeffContinuity.continuousOn_matInv (Continuous.continuousOn ?_) fun p hp => ?_
    · exact continuous_const.sub ((Complex.continuous_ofReal.comp ht).smul continuous_const)
    · have h1 : ‖((p.1 : ℝ) : ℂ) • cplx S‖ ≤ T := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.1.1]
        exact (mul_le_of_le_one_right hp.1.1 hS).trans hp.1.2
      exact (Lib.Walk.isUnit_and_norm_inv_le h1 hT).1
  have h1 : ContinuousOn (fun p : Unknowns Λ M =>
      (1 - p.1 + η) * ‖twoRes p.2.2.2.1 p.2.2.2.1ᴴ - walkKernel S p.1 m (conj m)‖) A :=
    ((continuous_const.sub ht).add continuous_const).continuousOn.mul
      ((htwo hG hGh).continuousOn.sub hK).norm
  have h2 : ContinuousOn (fun p : Unknowns Λ M =>
      √(familyVariance fun ι : CubeDirection Λ M => pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι) - K * len p.1 ^ 3 / M) A := by
    refine ContinuousOn.sub (Real.continuous_sqrt.comp_continuousOn (continuousOn_familyVariance fun ι => ?_))
      (((continuous_const.mul ((hlen.comp ht).pow 3)).div_const _).continuousOn)
    exact Lib.CoeffContinuity.continuousOn_pairNoise ht.continuousOn hG.continuousOn hGh.continuousOn hU1 hU2 ι
  have h3 : ContinuousOn (fun p : Unknowns Λ M =>
      ‖∑ r : Root Λ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ - K * len p.1 ^ 4 / (M : ℝ) ^ 2) A := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun r _ => ?_).norm
      (((continuous_const.mul ((hlen.comp ht).pow 4)).div_const _).continuousOn)
    exact Lib.CoeffContinuity.continuousOn_pairRootDrift ht.continuousOn hG.continuousOn hGh.continuousOn hU1 hU2 r
  have e : matrixCond (M := M) S η m T ε K len = (A ∩ (fun p : Unknowns Λ M =>
      (1 - p.1 + η) * ‖twoRes p.2.2.2.1 p.2.2.2.1ᴴ - walkKernel S p.1 m (conj m)‖) ⁻¹' Set.Iic ε) ∩
      ((A ∩ (fun p : Unknowns Λ M => √(familyVariance fun ι : CubeDirection Λ M =>
        pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι) - K * len p.1 ^ 3 / M) ⁻¹' Set.Iic 0) ∩
      (A ∩ (fun p : Unknowns Λ M => ‖∑ r : Root Λ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ -
        K * len p.1 ^ 4 / (M : ℝ) ^ 2) ⁻¹' Set.Iic 0)) := by
    ext p
    simp only [matrixCond, hA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, sub_nonpos]
    tauto
  rw [e]
  exact (h1.preimage_isClosed_of_isClosed hAc isClosed_Iic).inter
    ((h2.preimage_isClosed_of_isClosed hAc isClosed_Iic).inter (h3.preimage_isClosed_of_isClosed hAc isClosed_Iic))

end QD.M6Relative
