module

public import QD.Lib.GoodMeasurable.Calc

/-!
# Library: the clauses of Definition 3.1 and Definition 3.2 are measurable conditions

For a walk `S`, an input `H`, a trace field `g` and trace fields `gZ z` at the parameters, all measurable in a sample, the
clauses (G1)–(G4) of Definition 3.1 (`QD.RegularClauses`) and (G5)–(G6) of
Definition 3.2 (`QD.GoodClauses`) hold on a measurable set of samples. The clauses
(G5)–(G6) read `gZ` only at the parameters of `Z` (`goodClauses_congr`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate

namespace QD.Lib.GoodMeasurable

open QD.Lib.PairIncrement QD.Lib.CoordSymmetry

variable {α : Type*} [MeasurableSpace α] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : α → Matrix Λ Λ ℝ}
  {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma measM_comparisonC {T F : α → Matrix Λ Λ ℂ} (hT : MeasM T) (hF : MeasM F) :
    MeasM fun a => comparisonC (T a) (F a) := by
  unfold comparisonC
  exact MeasM.mul (MeasM.mul (measM_transpose hT) hF) hT

/-- **(G1)–(G4) hold on a measurable set of samples.** -/
lemma measurableSet_regularClauses (hS : Measurable S) (hH : MeasM H) {g : α → Λ → ℂ} (hg : Measurable g)
    (Cpr ν₀ Cemp q₀ γ₃ CG J E : ℝ) (𝒢 : Finpartition Λ) (a e : ℝ) :
    MeasurableSet {x | RegularClauses (S x) Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e (H x) (g x)} := by
  have hG := measM_shifted hS hH hg (timeOf J) (E : ℂ)
  have hU := measM_realU hS (cellAverage 𝒢) (timeOf J) E hg
  have hC := measM_realC hS (cellAverage 𝒢) (timeOf J) E hg hG
  unfold RegularClauses RegularG1 RegularG2
  refine mset_and (mset_and (measurableSet_crudeBoundsCore _ _ _ _ hH hG) (mset_and ?_ ?_))
    (mset_and ?_ (mset_and ?_ (mset_and ?_ ?_)))
  · exact measurableSet_le (measurable_const.mul (measurable_matOpNorm (MeasM.sub (measM_twoRes hG hG)
      (measM_walkKernel hS _ _ _)))) measurable_const
  · exact mset_forall fun i => measurableSet_le (measurable_displacementError _ _ i
      (measM_twoRes hG (MeasM.conjTranspose hG)) (measM_walkKernel hS _ _ _)) measurable_const
  · exact mset_forall fun Q => mset_imp fun _ => mset_imp fun _ =>
      mset_and (measurableSet_le (measurable_rmsDeviation Q hg _) measurable_const)
        (measurableSet_excessesAtMost _ _ Q hG hg)
  · exact measurableSet_isUnit (MeasM.add (measM_const _) (measM_const_smul _
      (MeasM.mul (measM_twoRes hG (MeasM.conjTranspose hG)) (MeasM.sub (measM_const _) (measM_cplx hS)))))
  · exact measurableSet_le (measurable_relNorm hU (MeasM.sub hC hU)) measurable_const
  · exact measurableSet_le (measurable_relNorm hU (MeasM.sub hC (measM_transpose hC))) measurable_const

/-- `QD.GoodClauses` reads the trace fields `gZ z` only at the parameters `z ∈ Z`. -/
lemma goodClauses_congr {S₀ : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp q₀ CG J E : ℝ} {𝒢 : Finpartition Λ} {Z : List ℂ}
    {H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ} {gZ gZ' : ℂ → Λ → ℂ} (he : ∀ z ∈ Z, gZ z = gZ' z)
    (h : GoodClauses S₀ Cpr ν₀ Cemp q₀ CG J E 𝒢 Z H₀ g gZ) : GoodClauses S₀ Cpr ν₀ Cemp q₀ CG J E 𝒢 Z H₀ g gZ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ => ?_, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  · rw [← he z hz]
    exact h1 z hz
  · rw [← he z hz]
    exact h2 z hz
  · rw [← he z₁ hz₁, ← he z₂ hz₂]
    exact h3 z₁ hz₁ z₂ hz₂
  · rw [← he z hz]
    exact h4 z hz
  · rw [← he z₁ hz₁, ← he z₂ hz₂]
    exact h5 z₁ hz₁ z₂ hz₂

/-- **(G5)–(G6) hold on a measurable set of samples.** -/
lemma measurableSet_goodClauses (hS : Measurable S) (hH : MeasM H) {g : α → Λ → ℂ} (hg : Measurable g)
    {gZ : α → ℂ → Λ → ℂ} (hgZ : ∀ z, Measurable fun x => gZ x z) (Cpr ν₀ Cemp q₀ CG J E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) : MeasurableSet {x | GoodClauses (S x) Cpr ν₀ Cemp q₀ CG J E 𝒢 Z (H x) (g x) (gZ x)} := by
  have hG := measM_shifted hS hH hg (timeOf J) (E : ℂ)
  have hGz : ∀ z, MeasM fun x => shiftedResolvent (H x) (S x) (timeOf J) z (gZ x z) :=
    fun z => measM_shifted hS hH (hgZ z) (timeOf J) z
  have hC := measM_realC hS (cellAverage 𝒢) (timeOf J) E hg hG
  unfold GoodClauses
  refine mset_and ?_ (mset_and ?_ (mset_and ?_ (mset_and ?_ ?_)))
  · exact mset_forall_mem_list Z fun z => measurableSet_crudeBoundsCore _ _ _ _ hH (hGz z)
  · exact mset_forall_mem_list Z fun z => mset_forall fun Q => mset_imp fun _ => mset_imp fun _ =>
      measurableSet_excessesAtMost _ _ Q (hGz z) (hgZ z)
  · refine mset_forall_mem_list Z fun z₁ => mset_forall_mem_list Z fun z₂ => mset_and ?_ ?_
    · exact measurableSet_le (measurable_distFromWalk hS _ _ _ _ _ _ (hgZ z₁) (measurable_conj (hgZ z₂))
        (measM_twoRes (hGz z₁) (MeasM.conjTranspose (hGz z₂)))) measurable_const
    · exact measurableSet_le (measurable_sameSignError _ _ (measM_twoRes (hGz z₁) (hGz z₂))
        (measM_walkKernel hS _ _ _)) measurable_const
  · exact mset_forall_mem_list Z fun z => mset_forall fun i => measurableSet_le (measurable_displacementError _ _ i
      (measM_twoRes (hGz z) (MeasM.conjTranspose (hGz z))) (measM_walkKernel hS _ _ _)) measurable_const
  · refine mset_forall_mem_list Z fun z₁ => mset_forall_mem_list Z fun z₂ => mset_and ?_ ?_
    · exact measurableSet_isUnit (MeasM.add (measM_const _) (measM_const_smul _
        (MeasM.mul (measM_twoRes (hGz z₁) (MeasM.conjTranspose (hGz z₂))) (MeasM.sub (measM_const _) (measM_cplx hS)))))
    · have hT := measM_pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂))
        (hgZ z₁) (measurable_conj (hgZ z₂))
      refine measurableSet_le (measurable_relNorm (measM_energyForm hS _ _) (MeasM.sub (MeasM.sub
        (measM_comparisonC hT (measM_transfer hS _ (measM_twoRes (hGz z₁) (MeasM.conjTranspose (hGz z₂)))))
        (measM_const_smul _ (measM_diagonal (measurable_mulVec (measM_transpose hT) measurable_const)))) hC))
        measurable_const

/-- The inputs that are Hermitian of range one form a measurable set. -/
lemma measurableSet_hermitian_rangeOne (hH : MeasM H) :
    MeasurableSet {x | (H x).IsHermitian ∧ IsRangeOne (H x)} := by
  refine mset_and (measurableSet_isHermitian hH) ?_
  unfold IsRangeOne
  exact mset_forall fun u => mset_forall fun v => mset_imp fun _ => mset_imp fun _ =>
    measurable_of_measM (measM_block hH u v) (measurableSet_singleton 0)

end QD.Lib.GoodMeasurable
