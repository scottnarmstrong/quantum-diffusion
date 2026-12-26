module

public import QD.Proofs.M6Relative.MatrixSetup

/-!
# Lemma 10.7 at `η = 0`: the closed conditions of (10.20) read up to the stopping time (Step 1, proof of Lemma 10.7)

"Hence (10.21) gives (10.29) for `h₀⁻²𝒴`. For `T` it follows from the first line of (10.20) …" The box
bounds of `𝒞_{τ'}` (`comparison_box_bounds`) read, at every time up to the exit time, the per-site bounds of the trace
coefficients and trace drifts and, for every set of roots `ℬ`, the variance of the pair noise and the summed pair drift over
`ℬ` (the bounds of `M6EntriesClaim`). As conditions on the unknowns `(t, v, g, G, J)` (with `J` the inverse Jacobian) they form
a
closed set (`isClosed_realCond`), so they hold on the closure of the good unknowns, as `matrixCond` does.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions of (10.20) on the unknowns `(t, v, g, G, J)`, read by the box bounds of `𝒞_{τ'}`. -/
def realCond (S : Matrix Λ Λ ℝ) (T K : ℝ) (len : ℝ → ℝ) : Set (Unknowns Λ M) :=
  {p | (p.1 ∈ Set.Icc 0 T ∧ (1 - ((1 - p.1 : ℝ) : ℂ) • (twoRes p.2.2.2.1 p.2.2.2.1 * cplx S)) * p.2.2.2.2 = 1) ∧
    (∀ x : Λ, ∑ ι : CubeDirection Λ M, ‖traceCoeff S p.1 p.2.2.2.1 (direction S ι) x‖ ^ 2 ≤ K * len p.1 / (M : ℝ) ^ 2) ∧
    (∀ x : Λ, ∑ r : Root Λ, ‖rootTraceDrift S p.1 p.2.2.2.1 r x‖ ≤ K * len p.1 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2) ∧
    (∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
      if ι.root ∈ ℬ then pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι else 0) ≤ K * len p.1 ^ 3 / M) ∧
    ∀ ℬ : Finset (Root Λ), ‖∑ r ∈ ℬ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ ≤ K * len p.1 ^ 4 / (M : ℝ) ^ 2}

/-- A family of continuous bounds on a closed set cuts out a closed set. -/
lemma isClosed_sep_forall {X ι : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) {f : ι → X → ℝ}
    (hf : ∀ i, ContinuousOn (f i) A) : IsClosed {p | p ∈ A ∧ ∀ i, f i p ≤ 0} := by
  have e : {p | p ∈ A ∧ ∀ i, f i p ≤ 0} = A ∩ ⋂ i, (A ∩ f i ⁻¹' Set.Iic 0) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
  rw [e]
  exact hA.inter (isClosed_iInter fun i => (hf i).preimage_isClosed_of_isClosed hA isClosed_Iic)

/-- The conditions of (10.20) form a closed set. -/
lemma isClosed_realCond (S : Matrix Λ Λ ℝ) (T K : ℝ) (len : ℝ → ℝ) (hlen : Continuous len) :
    IsClosed (realCond (M := M) S T K len) := by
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
  have hl : Continuous fun p : Unknowns Λ M => len p.1 := hlen.comp ht
  have c1 := isClosed_sep_forall hAc (f := fun (x : Λ) (p : Unknowns Λ M) =>
      ∑ ι : CubeDirection Λ M, ‖traceCoeff S p.1 p.2.2.2.1 (direction S ι) x‖ ^ 2 - K * len p.1 / (M : ℝ) ^ 2)
    fun x => (continuousOn_finsetSum _ fun ι _ => (((continuous_apply x).comp_continuousOn
      (Lib.CoeffContinuity.continuousOn_traceCoeff ht.continuousOn hG.continuousOn hU1 _)).norm.pow 2)).sub
        ((continuous_const.mul hl).div_const _).continuousOn
  have c2 := isClosed_sep_forall hAc (f := fun (x : Λ) (p : Unknowns Λ M) =>
      ∑ r : Root Λ, ‖rootTraceDrift S p.1 p.2.2.2.1 r x‖ - K * len p.1 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)
    fun x => (continuousOn_finsetSum _ fun r _ => ((continuous_apply x).comp_continuousOn
      (Lib.CoeffContinuity.continuousOn_rootTraceDrift ht.continuousOn hG.continuousOn hU1 r)).norm).sub
        ((continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp hl)).div_const _).continuousOn
  have c3 := isClosed_sep_forall hAc (f := fun (ℬ : Finset (Root Λ)) (p : Unknowns Λ M) =>
      √(familyVariance fun ι : CubeDirection Λ M =>
        if ι.root ∈ ℬ then pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι else 0) - K * len p.1 ^ 3 / M)
    fun ℬ => (Real.continuous_sqrt.comp_continuousOn (continuousOn_familyVariance fun ι => by
      by_cases h : ι.root ∈ ℬ
      · simp only [h, ite_true]
        exact Lib.CoeffContinuity.continuousOn_pairNoise ht.continuousOn hG.continuousOn hGh.continuousOn hU1 hU2 ι
      · simp only [h, ite_false]
        exact continuousOn_const)).sub ((continuous_const.mul (hl.pow 3)).div_const _).continuousOn
  have c4 := isClosed_sep_forall hAc (f := fun (ℬ : Finset (Root Λ)) (p : Unknowns Λ M) =>
      ‖∑ r ∈ ℬ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ - K * len p.1 ^ 4 / (M : ℝ) ^ 2)
    fun ℬ => (continuousOn_finsetSum _ fun r _ => Lib.CoeffContinuity.continuousOn_pairRootDrift ht.continuousOn
      hG.continuousOn hGh.continuousOn hU1 hU2 r).norm.sub ((continuous_const.mul (hl.pow 4)).div_const _).continuousOn
  have e : realCond (M := M) S T K len = ({p | p ∈ A ∧ ∀ x : Λ,
      ∑ ι : CubeDirection Λ M, ‖traceCoeff S p.1 p.2.2.2.1 (direction S ι) x‖ ^ 2 - K * len p.1 / (M : ℝ) ^ 2 ≤ 0} ∩
      {p | p ∈ A ∧ ∀ x : Λ,
        ∑ r : Root Λ, ‖rootTraceDrift S p.1 p.2.2.2.1 r x‖ - K * len p.1 ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 ≤ 0}) ∩
      ({p | p ∈ A ∧ ∀ ℬ : Finset (Root Λ), √(familyVariance fun ι : CubeDirection Λ M =>
        if ι.root ∈ ℬ then pairNoise S p.1 p.2.2.2.1 p.2.2.2.1ᴴ ι else 0) - K * len p.1 ^ 3 / M ≤ 0} ∩
      {p | p ∈ A ∧ ∀ ℬ : Finset (Root Λ),
        ‖∑ r ∈ ℬ, pairRootDrift S p.1 p.2.2.2.1 p.2.2.2.1ᴴ r‖ - K * len p.1 ^ 4 / (M : ℝ) ^ 2 ≤ 0}) := by
    ext p
    simp only [realCond, hA, Set.mem_ofPred_eq, Set.mem_inter_iff, sub_nonpos]
    tauto
  rw [e]
  exact (c1.inter c2).inter (c3.inter c4)

end QD.M6Relative
