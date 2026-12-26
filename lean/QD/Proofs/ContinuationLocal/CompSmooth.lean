module

public import QD.Proofs.ContinuationLocal.CircSmooth

/-!
# Lemma 11.3: smoothness of `𝒞_{τ'}` as a function of `(v, 𝒴)`

Where `1 + τ'𝒴(1 - S)` is invertible, `𝒞_{τ'} = Tᵗ𝓕T` is `C²` in `(v, 𝒴)` (proof of Lemma 11.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The states where the transfer `𝓕_τ` is defined. -/
def compSet (S : Matrix Λ Λ ℝ) (τ : ℝ) : Set ((Λ → ℂ) × (Λ → Λ → ℂ)) :=
  {p | IsUnit (1 + (τ : ℂ) • (Matrix.of p.2 * (1 - cplx S)))}

lemma contDiff_transferArg (S : Matrix Λ Λ ℝ) (τ : ℝ) :
    ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => 1 + (τ : ℂ) • (Matrix.of p.2 * (1 - cplx S)) :=
  contDiff_const.add (((siteOfL.contDiff.comp contDiff_snd).mul contDiff_const).const_smul _)

lemma isOpen_compSet (S : Matrix Λ Λ ℝ) (τ : ℝ) : IsOpen (compSet S τ) := by
  have h : compSet S τ = {p | (1 + (τ : ℂ) • (Matrix.of p.2 * (1 - cplx S))).det ≠ 0} := by
    ext p
    simp only [compSet, Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [h]
  exact isOpen_ne_fun ((contDiff_transferArg S τ).continuous.matrix_det) continuous_const

/-- `𝒞_τ` as a function of `(v, 𝒴)` is `C²` where the transfer is defined. -/
lemma contDiffOn_comparisonMap (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) :
    ContDiffOn ℝ 2 (M7.comparisonMap S 𝒬 τ Δ vs) (compSet S τ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hT : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformT 𝒬 τ Δ vs p.1 :=
    (contDiff_transformT 𝒬 τ Δ vs).comp contDiff_fst
  have hX : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => (Matrix.of p.2 : Matrix Λ Λ ℂ) :=
    siteOfL.contDiff.comp contDiff_snd
  obtain ⟨u, hu⟩ := hp
  have hI : ContDiffAt ℝ 2 (fun q : (Λ → ℂ) × (Λ → Λ → ℂ) =>
      (1 + (τ : ℂ) • (Matrix.of q.2 * (1 - cplx S)))⁻¹) p := by
    have h : ContDiffAt ℝ 2 (Ring.inverse ∘ fun q : (Λ → ℂ) × (Λ → Λ → ℂ) =>
        1 + (τ : ℂ) • (Matrix.of q.2 * (1 - cplx S))) p := by
      refine ContDiffAt.comp p ?_ (contDiff_transferArg S τ).contDiffAt
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    exact Matrix.nonsing_inv_eq_ringInverse _
  unfold M7.comparisonMap comparisonC transfer
  exact siteToPiL.contDiff.contDiffAt.comp p (((transposeL.contDiff.comp hT).contDiffAt.mul
    (contDiffAt_const.sub (hI.mul (hX.const_smul _).contDiffAt))).mul hT.contDiffAt)

end QD.ContinuationLocal
