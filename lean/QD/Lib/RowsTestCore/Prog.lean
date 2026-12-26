module

public import QD.Lib.RowsTestCore.Pair
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.BranchRegularity.ClosedBounds
public import QD.Lib.ItoTools
public import QD.Lib.ItoWindow
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Lemma 18.6: progressive versions of the row and of the adapted test

From progressive versions `H₀, g₁', g₂'` of the input and of the trace fields (`QD.RowsEvolution.Stmt`, clause (1)), the row
`Y_t` with fixed inputs is progressive, the vector `b = S X̄₁ f_r` is known at `s_b`, and the state `(1_{[s_b, 2]}(t) b, Y_t)` of
Itô's formula is progressive ("The resulting test is known at `s_b`" ).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Lib.RowsTestCore

open QD.M13 (signedRes)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The signed resolvent as a function of the entries of the input, the time and the trace field. -/
noncomputable def sres (S : Matrix Λ Λ ℝ) (up : Bool) (z : ℂ) (q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ)) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  signedRes up (shiftedArg (Matrix.of q.1) S q.2.1 z q.2.2)⁻¹

lemma continuous_signedRes (up : Bool) :
    Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => signedRes up G := by
  cases up
  · exact continuous_id.matrix_conjTranspose
  · exact continuous_id

lemma measurable_sres (S : Matrix Λ Λ ℝ) (up : Bool) (z : ℂ) : Measurable (sres (M := M) S up z) := by
  have h1 : Continuous fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) =>
      shiftedArg (Matrix.of q.1) S q.2.1 z q.2.2 :=
    (QD.Lib.BranchRegularity.continuous_shiftedArg S z).comp
      (continuous_id (X := Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ × (Λ → ℂ)))
  exact (continuous_signedRes up).measurable.comp (QD.Lib.ItoTools.measurable_matinv h1.measurable)

lemma continuous_rowVector₂ (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    Continuous fun p : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) =>
      rowVector (Matrix.of p.1) (Matrix.of p.2) ψ₂ ψ₁ := by
  refine continuous_pi fun x => ?_
  unfold rowVector
  exact continuous_const.dotProduct (((continuous_fst.matrix_mul continuous_const).matrix_mul
    continuous_snd).matrix_mulVec continuous_const)

lemma measurable_bvecMap (S : Matrix Λ Λ ℝ) (δ : ℝ) (fr : Λ → ℂ) :
    Measurable fun p : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) =>
      cplx S *ᵥ (continuation S δ (twoRes (Matrix.of p.1) (Matrix.of p.2)) *ᵥ fr) := by
  have hX : Continuous fun p : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) =>
      (Matrix.of.symm (twoRes (Matrix.of p.1) (Matrix.of p.2)) : Λ → Λ → ℂ) :=
    QD.Lib.BranchRegularity.continuous_twoRes₂.comp (continuous_id (X := Matrix (Λ × Fin M) (Λ × Fin M) ℂ ×
      Matrix (Λ × Fin M) (Λ × Fin M) ℂ))
  have hA : Continuous fun p : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) =>
      (1 - (δ : ℂ) • (twoRes (Matrix.of p.1) (Matrix.of p.2) * cplx S) : Matrix Λ Λ ℂ) :=
    continuous_const.sub ((continuous_const_smul (δ : ℂ)).comp
      ((hX.comp (continuous_id)).matrix_mul continuous_const))
  have hinv : Measurable fun p : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) =>
      (Matrix.of.symm (1 - (δ : ℂ) • (twoRes (Matrix.of p.1) (Matrix.of p.2) * cplx S))⁻¹ : Λ → Λ → ℂ) :=
    QD.Lib.ItoTools.measurable_matinv hA.measurable
  have hmul : Continuous fun q : (Λ → Λ → ℂ) × (Λ → Λ → ℂ) =>
      cplx S *ᵥ ((Matrix.of q.1 * Matrix.of q.2) *ᵥ fr) :=
    continuous_const.matrix_mulVec ((continuous_fst.matrix_mul continuous_snd).matrix_mulVec continuous_const)
  have h := hmul.measurable.comp (hinv.prodMk hX.measurable)
  unfold continuation
  exact h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A measurable function of the progressive versions and of the time is progressive. -/
lemma isStronglyProgressive_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₁ : IsStronglyProgressive ℱ g₁)
    (hg₂ : IsStronglyProgressive ℱ g₂)
    {F : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) × (Λ → ℂ) → V} (hF : Measurable F) :
    IsStronglyProgressive ℱ fun t ω => F (Matrix.of.symm (H₀ t ω), (t : ℝ), g₁ t ω, g₂ t ω) := by
  intro i
  have : BorelSpace ((Λ → ℂ) × (Λ → ℂ)) := Prod.borelSpace
  have : BorelSpace (ℝ × (Λ → ℂ) × (Λ → ℂ)) := Prod.borelSpace
  have : BorelSpace (((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) × (Λ → ℂ)) := Prod.borelSpace
  have hin : @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (ℱ i)) fun q : Set.Iic i × Ω =>
      (Matrix.of.symm (H₀ q.1 q.2), ((q.1 : ℝ≥0) : ℝ), g₁ q.1 q.2, g₂ q.1 q.2) :=
    (hH₀ i).prodMk (((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk
      ((hg₁ i).prodMk (hg₂ i)))
  exact (hF.comp hin.measurable).stronglyMeasurable

/-- The two signed resolvents of the progressive versions. -/
noncomputable def resPair (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (up₁ up₂ : Bool)
    (q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) × (Λ → ℂ)) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ((Λ × Fin M) → (Λ × Fin M) → ℂ) :=
  (Matrix.of.symm (sres S up₂ z₂ (q.1, q.2.1, q.2.2.2)), Matrix.of.symm (sres S up₁ z₁ (q.1, q.2.1, q.2.2.1)))

lemma measurable_resPair (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (up₁ up₂ : Bool) :
    Measurable (resPair (M := M) S z₁ z₂ up₁ up₂) := by
  have h₂ : Measurable fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) × (Λ → ℂ) =>
      (q.1, q.2.1, q.2.2.2) := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have h₁ : Measurable fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) × (Λ → ℂ) =>
      (q.1, q.2.1, q.2.2.1) := measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  exact ((measurable_sres S up₂ z₂).comp h₂).prodMk ((measurable_sres S up₁ z₁).comp h₁)

/-- **The row of the progressive versions is progressive.** -/
lemma isStronglyProgressive_row {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₁ : IsStronglyProgressive ℱ g₁)
    (hg₂ : IsStronglyProgressive ℱ g₂) (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (up₁ up₂ : Bool) (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    IsStronglyProgressive ℱ fun t ω =>
      rowVector (signedRes up₂ (shiftedResolvent (H₀ t ω) S t z₂ (g₂ t ω)))
        (signedRes up₁ (shiftedResolvent (H₀ t ω) S t z₁ (g₁ t ω))) ψ₂ ψ₁ :=
  isStronglyProgressive_comp hH₀ hg₁ hg₂
    ((continuous_rowVector₂ ψ₂ ψ₁).measurable.comp (measurable_resPair S z₁ z₂ up₁ up₂))

/-- **The vector `S X̄₁ f_r` of the progressive versions is known at `s_b`.** -/
lemma measurable_bvec {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₁ : IsStronglyProgressive ℱ g₁)
    (hg₂ : IsStronglyProgressive ℱ g₂) (S : Matrix Λ Λ ℝ) (z₁ z₂ : ℂ) (up₁ up₂ : Bool) (δ : ℝ) (fr : Λ → ℂ)
    (t : ℝ≥0) :
    Measurable[ℱ t] fun ω => cplx S *ᵥ (continuation S δ
      (twoRes (signedRes up₂ (shiftedResolvent (H₀ t ω) S t z₂ (g₂ t ω)))
        (signedRes up₁ (shiftedResolvent (H₀ t ω) S t z₁ (g₁ t ω)))) *ᵥ fr) := by
  have h := isStronglyProgressive_comp hH₀ hg₁ hg₂
    ((measurable_bvecMap S δ fr).comp (measurable_resPair S z₁ z₂ up₁ up₂))
  exact (h.stronglyAdapted t).measurable

end QD.Lib.RowsTestCore
