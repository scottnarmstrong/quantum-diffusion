module

public import QD.Lib.CoeffContinuity
public import QD.Lib.ContinuationMap
public import QD.Proofs.M6Relative.CentredBoxes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lemma 10.7, Step 2: the root drifts of `C°_{τ'}` are integrable along the path

By Lemma 6.1, on the live times the resolvent is its start value plus an Itô integral (continuous) and the time integral of
an integrable drift (continuous in the upper limit), so it is continuous on `[s₀, t]` for every live `t` (`pathG_continuousOn`).
The coefficients of the state `(v, 𝒴)` are continuous where the inverses exist (`QD.Lib.CoeffContinuity`), and the root drifts
of the smooth map `C°_{τ'}` are then continuous, hence integrable (`rootDrift_integrable`, the hypothesis `hint` of
`circ_boxes`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `1 - c XY` is invertible iff `1 - c YX` is (one direction). -/
lemma isUnit_one_sub_smul_mul_comm {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ} {c : ℂ}
    (h : IsUnit (1 - c • (X * Y))) : IsUnit (1 - c • (Y * X)) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [← smul_mul_assoc, Matrix.det_one_sub_mul_comm, mul_smul_comm] at h
  exact h

/-- **The resolvent is continuous on the live intervals**, almost surely. -/
theorem pathG_continuousOn (hIto : QD.M2Ito.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (z : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0)
    (hs : s₀ ≤ s') (hs' : (s' : ℝ) ≤ 1)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ)))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      ContinuousOn (fun u : ℝ => pathG (walkMatrix cd Λ) W z gs u.toNNReal ω) (Set.Icc (s₀ : ℝ) t) := by
  set S := walkMatrix cd Λ with hS
  have hHm : Measurable[ℱ s₀] ((fun t ω => hermitianBM S W t ω) s₀) :=
    (continuous_input S).measurable.comp (@Measurable.of_eval _ _ _ (ℱ s₀) _ _ fun ι => hW.2.2.2.1 ι.toLattice s₀)
  have hinterval : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' →
      (fun t ω => hermitianBM S W t ω) t ω = (fun t ω => hermitianBM S W t ω) s₀ ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice s₀ ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) := by
    refine ae_of_all _ fun ω t _ _ => ?_
    have e0 : timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t = 0 :=
      intervalIntegral.integral_zero
    have e : Matrix.of (timeIntegral (fun _ => Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s₀ t) =
        (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      rw [e0]
      rfl
    rw [e, add_zero]
    exact input_sub S _ _
  have hbr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (s₀ ≤ t ∧ t ≤ s' ∧ (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)) →
      (if 0 < z.im then IsUpperSolution (hermitianBM S W t ω) S t z (gs t ω)
        else IsPositiveBranch (hermitianBM S W t ω) S t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω))
        (shiftedResolvent (hermitianBM S W t ω) S t z (gs t ω)) * cplx S)) := by
    filter_upwards [hgood] with ω hω t ht
    exact hω t ht.1 ht.2.1 (WithTop.coe_le_coe.1 ht.2.2)
  obtain ⟨_H₀, _g₀, -, -, -, NG, _Ng, hNG, -, hdec⟩ := hIto cstar hcs hcs' a b' ha hab hb' n Λ hΛ cd hcd hdeg M hM
    z hzre hη0 hη1 Ω mΩ P ℱ W hW s₀ s' (fun ω => (σ ω : WithTop ℝ≥0)) hs hs' hσ (fun t ω => hermitianBM S W t ω)
    (fun _ _ => 0) gs hHm (ae_of_all _ fun ω => isHermitian_input S _) (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hinterval hbr
  beta_reduce at hNG hdec
  have hNGc := QD.Lib.Ito.ae_continuous_of_isItoIntegral
    (QD.Lib.Ito.isItoIntegral_linearMap hNG (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)
  filter_upwards [hdec, hNGc] with ω hd hc t h1 h2 h3
  have ht : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
  have hlive : ∀ u ∈ Set.Icc (s₀ : ℝ) t, s₀ ≤ u.toNNReal ∧ u.toNNReal ≤ s' ∧
      ((u.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) := by
    intro u hu
    have hu2 : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).2 hu.2
    exact ⟨NNReal.le_toNNReal_of_coe_le hu.1, hu2.trans h2, WithTop.coe_le_coe.2 (hu2.trans h3)⟩
  have hlt : s₀ ≤ t ∧ t ≤ s' ∧ ((t : ℝ≥0) : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) :=
    ⟨h1, h2, WithTop.coe_le_coe.2 h3⟩
  obtain ⟨hint, -, -, -, -, -⟩ := hd t hlt
  -- the three continuous pieces
  have hcN : Continuous fun u : ℝ => NG u.toNNReal ω := by
    have h := hc.comp continuous_real_toNNReal
    exact (Matrix.ofLinearEquiv ℝ).toLinearMap.continuous_of_finiteDimensional.comp h
  have hcI := intervalIntegral.continuousOn_primitive_interval' hint (Set.left_mem_uIcc (a := (s₀ : ℝ)) (b := t))
  rw [Set.uIcc_of_le ht] at hcI
  set Fd : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => Matrix.of
      (∫ x in (s₀ : ℝ)..u, Matrix.of.symm (resolventDrift S x.toNNReal
        (shiftedResolvent (hermitianBM S W x.toNNReal ω) S x.toNNReal z (gs x.toNNReal ω)) +
        inputDrift S x.toNNReal (shiftedResolvent (hermitianBM S W x.toNNReal ω) S x.toNNReal z (gs x.toNNReal ω))
          0)) with hFd
  have hcI' : ContinuousOn Fd (Set.Icc (s₀ : ℝ) t) := hcI
  have hsum : ContinuousOn (fun u : ℝ => pathG S W z gs s₀ ω + (NG u.toNNReal ω - NG s₀ ω) + Fd u)
      (Set.Icc (s₀ : ℝ) t) :=
    (continuousOn_const.add (hcN.continuousOn.sub continuousOn_const)).add hcI'
  refine hsum.congr fun u hu => ?_
  have hu0 : (0 : ℝ) ≤ u := (NNReal.coe_nonneg s₀).trans hu.1
  obtain ⟨-, -, e, -⟩ := hd u.toNNReal (hlive u hu)
  rw [pathG, e, timeIntegral, Real.coe_toNNReal u hu0]
  rfl

/-- **The root drifts of `C°_{τ'}` are integrable** on `[s₀, t]` for every live `t`, almost surely (the hypothesis `hint` of
`circ_boxes`). -/
theorem rootDrift_integrable (hIto : QD.M2Ito.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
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
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ)))) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ, IntervalIntegrable
      (fun u : ℝ => rootDriftAt (walkMatrix cd Λ) 𝒬 z s' W gs r u.toNNReal ω) volume s₀ t := by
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
  set G₁ : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun u => pathG S W z gs u.toNNReal ω with hG₁
  have hs : ContinuousOn (fun u : ℝ => ((u.toNNReal : ℝ≥0) : ℝ)) (Set.Icc (s₀ : ℝ) t) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousOn
  have hG₁c : ContinuousOn G₁ (Set.Icc (s₀ : ℝ) t) := hc t h1 h2 h3
  have hG₂c : ContinuousOn (fun u => (G₁ u)ᴴ) (Set.Icc (s₀ : ℝ) t) :=
    QD.Lib.CoeffContinuity.continuousOn_conjTranspose hG₁c
  have hu₁ : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - ((1 - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u) (G₁ u) * cplx S)) := fun u hu =>
    (hg _ (hlive u hu).1 (hlive u hu).2.1 (hlive u hu).2.2).2.1
  have hu₂ : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - ((1 - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u)ᴴ (G₁ u)ᴴ * cplx S)) := fun u hu =>
    QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose (S := S) (G := G₁ u) (hu₁ u hu)
  have hl : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - (((s' : ℝ) - (u.toNNReal : ℝ) : ℝ) : ℂ) • (twoRes (G₁ u) (G₁ u)ᴴ * cplx S)) := fun u hu =>
    (hg _ (hlive u hu).1 (hlive u hu).2.1 (hlive u hu).2.2).2.2
  have hr : ∀ u ∈ Set.Icc (s₀ : ℝ) t,
      IsUnit (1 - (((s' : ℝ) - (u.toNNReal : ℝ) : ℝ) : ℂ) • (cplx S * twoRes (G₁ u) (G₁ u)ᴴ)) := fun u hu =>
    isUnit_one_sub_smul_mul_comm (hl u hu)
  have hp := QD.Lib.CoeffContinuity.continuousOn_contPoint hs hG₁c hG₂c hl hr
  have hd := QD.Lib.CoeffContinuity.continuousOn_contPointRootDrift hs hG₁c hG₂c hu₁ hu₂ hl hr r
  have hq := fun ι => QD.Lib.CoeffContinuity.continuousOn_contPointNoise hs hG₁c hG₂c hu₁ hu₂ hl hr ι
  have hf := QD.Lib.CoeffContinuity.continuousOn_itoRootDrift (M7.directionSet r)
    (fun _ _ => (QD.Lib.TransformLine.contDiff_centredCircMap S 𝒬 (1 - (s' : ℝ)) (specGap z (conj z))
      (pairStar z) (m := 2)).contDiffAt) hp hd hq
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  exact hf

end QD.M6Relative
