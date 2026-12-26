module

public import QD.Proofs.M6Relative.CentredCont
public import QD.Proofs.M6Relative.RealBoxes

/-!
# Lemma 10.7 at `η = 0`: the root drifts of `𝒞_{τ'}` are integrable (Step 2, proof of Lemma 10.7)

The hypothesis `hint` of `real_boxes`. Along the stopped path the resolvent is continuous on `[s₀, t]` for every live `t`
(`pathG_continuousOn`), hence so are the state `(v, 𝒴)`, its noise and its root drifts (`QD.Lib.CoeffContinuity`). Where the
transfer factor `1 + τ'𝒴(1 - S)` is invertible `𝒞_{τ'}` is smooth, so its Itô root drift is continuous and integrable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The root drifts of `𝒞_{τ'}` are integrable** on `[s₀, t]` for every live `t`, almost surely (the hypothesis `hint` of
`real_boxes`). -/
theorem compRootDrift_integrable (hIto : QD.M2Ito.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒬 : Matrix Λ Λ ℂ) (z : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0)
    (hs : s₀ ≤ s') (hs' : (s' : ℝ) ≤ 1)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation (walkMatrix cd Λ) (s' - t)
        (twoRes (pathG (walkMatrix cd Λ) W z gs t ω) (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ) *
          (1 - cplx (walkMatrix cd Λ))))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ, IntervalIntegrable
      (fun u : ℝ => compRootDriftAt (walkMatrix cd Λ) 𝒬 z s' W gs r u.toNNReal ω) volume s₀ t := by
  set S := walkMatrix cd Λ with hS
  have hcont := pathG_continuousOn hIto hcs hcs' ha hab hb' hΛ cd hcd hdeg hM z hzre hη0 hη1 hW σ hσ gs s₀ s' hs hs'
    (by
      filter_upwards [hgood] with ω hω t h1 h2 h3
      exact ⟨(hω t h1 h2 h3).1, (hω t h1 h2 h3).2.1⟩)
  filter_upwards [hcont, hgood] with ω hc hg t h1 h2 h3 r
  have ht : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
  have hlive : ∀ u ∈ Set.Icc (s₀ : ℝ) t, s₀ ≤ u.toNNReal ∧ u.toNNReal ≤ s' ∧ u.toNNReal ≤ σ ω := by
    intro u hu
    have hu2 : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).2 hu.2
    exact ⟨NNReal.le_toNNReal_of_coe_le hu.1, hu2.trans h2, hu2.trans h3⟩
  have hat := fun u (hu : u ∈ Set.Icc (s₀ : ℝ) t) => hg _ (hlive u hu).1 (hlive u hu).2.1 (hlive u hu).2.2
  set G₁ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => pathG S W z gs u.toNNReal ω with hG₁
  have hsc : ContinuousOn (fun u : ℝ => ((u.toNNReal : ℝ≥0) : ℝ)) (Set.Icc (s₀ : ℝ) t) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn
  have hG₁c : ContinuousOn G₁ (Set.Icc (s₀ : ℝ) t) := hc t h1 h2 h3
  have hG₂c : ContinuousOn (fun u => (G₁ u)ᴴ) (Set.Icc (s₀ : ℝ) t) :=
    QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG₁c
  have hu₁ : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - ((1 - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u) (G₁ u) * cplx S)) := fun u hu => (hat u hu).2.1
  have hu₂ : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - ((1 - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u)ᴴ (G₁ u)ᴴ * cplx S)) := fun u hu =>
    QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose (S := S) (G := G₁ u) (hu₁ u hu)
  have hl : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - (((s' : ℝ) - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u) (G₁ u)ᴴ * cplx S)) := fun u hu =>
    (hat u hu).2.2.1
  have hr : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - (((s' : ℝ) - (u.toNNReal : ℝ) : ℝ) : ℂ) • (cplx S * twoRes (G₁ u) (G₁ u)ᴴ)) := fun u hu =>
    isUnit_one_sub_smul_mul_comm (hl u hu)
  have hp := QD.Lib.CoeffContinuity.continuousOn_contPoint hsc hG₁c hG₂c hl hr
  have hd := QD.Lib.CoeffContinuity.continuousOn_contPointRootDrift hsc hG₁c hG₂c hu₁ hu₂ hl hr r
  have hq := fun ι => QD.Lib.CoeffContinuity.continuousOn_contPointNoise hsc hG₁c hG₂c hu₁ hu₂ hl hr ι
  have hT : ∀ u ∈ Set.Icc (s₀ : ℝ) t, M7.contPoint S (u.toNNReal : ℝ) s' (G₁ u) (G₁ u)ᴴ ∈ transferDomain S (1 - s') :=
    fun u hu => (hat u hu).2.2.2
  have hf := QD.Lib.CoeffContinuity.continuousOn_itoRootDrift (M7.directionSet r)
    (fun u hu => QD.Lib.TransformLine.contDiffAt_comparisonMap S 𝒬 (1 - (s' : ℝ)) 0 (pairStar z) (m := 2)
      (hT u hu)) hp hd hq
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  exact hf

end QD.M6Relative
