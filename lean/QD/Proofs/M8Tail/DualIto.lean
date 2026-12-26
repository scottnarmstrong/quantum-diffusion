module

public import QD.Proofs.M8Tail.PairAlg
public import QD.Statements.Background.ItoFormula

/-!
# The Itô differential of the dual pairing (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "`u_s := f + (s' - s)S X̄_{s'} f` ... This vector is known at `s₁` ... Write the differential of `X_s`
as `X_sSX_s ds + dN_s + Y_s ds` ... `d((X_s - X̄_s)u_s) = X_sS(X_s - X̄_s)u_s ds + (dN_s + Y_s ds)u_s`."

The dual vector is affine in the time, `u_t = f + (s' - t)g`, with `g = S X̄_{s'} f` known at `s₀` (`ℱ_{s₀}`-measurable, not
deterministic). So `u` is the process `U_t = 1_{t ≥ s₀} u_t`, progressive with `dU = -g dt` and no noise from `s₀`, and
`X_t u_t = 𝔅(X_t, U_t)` for the bounded bilinear map `𝔅(Y, v) = Y v` (`mulVecCLM`). Itô's formula for `𝔅`
(`QD.Lib.PairIncrement.fderiv_bilin_diag`) gives `d(X_t u_t) = dN_t u_t + (D_t u_t - X_t g) dt` for `dX = dN + D dt`: the
second-order term `𝔅(B_i, 0)` vanishes since `U` has no noise. Matrices are read through their entries (`Matrix.of`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

section Bilin

variable {σ : Type} [Fintype σ]

/-- `(Y, v) ↦ Y v` on the entries, as a bilinear map. -/
noncomputable def mulVecLin : (σ → σ → ℂ) →ₗ[ℝ] (σ → ℂ) →ₗ[ℝ] (σ → ℂ) :=
  LinearMap.mk₂ ℝ (fun Y v => Matrix.of Y *ᵥ v) (fun Y Z v => Matrix.add_mulVec (Matrix.of Y) (Matrix.of Z) v)
    (fun c Y v => Matrix.smul_mulVec c (Matrix.of Y) v) (fun Y v w => Matrix.mulVec_add (Matrix.of Y) v w)
    (fun c Y v => Matrix.mulVec_smul (Matrix.of Y) c v)

/-- `(Y, v) ↦ Y v` on the entries, as a bounded bilinear map. -/
noncomputable def mulVecCLM : (σ → σ → ℂ) →L[ℝ] (σ → ℂ) →L[ℝ] (σ → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((σ → ℂ) →ₗ[ℝ] (σ → ℂ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ mulVecLin)

end Bilin

section Ito

variable {σ Ω κ : Type} [Fintype σ] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}

/-- The dual vector from `s₀`, zero before: progressive for `g` known at `s₀`. -/
lemma progressive_dual (f : σ → ℂ) {g : Ω → σ → ℂ} {s₀ : ℝ≥0} (hg : Measurable[ℱ s₀] g) (s' : ℝ) :
    IsStronglyProgressive ℱ (fun t ω => if s₀ ≤ t then f + (s' - t) • g ω else 0) := by
  refine QD.Lib.PairIncrement.progressive_of_measurable fun i => ?_
  let := ℱ i
  by_cases hi : s₀ ≤ i
  · have hg' : Measurable[ℱ i] g := hg.mono (ℱ.mono hi) le_rfl
    refine Measurable.ite ?_ (measurable_const.add (((measurable_const.sub
      (QD.Lib.PairIncrement.measurable_time (ℱ := ℱ) i)).smul (hg'.comp measurable_snd)))) measurable_const
    exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
  · have h : (fun p : Set.Iic i × Ω => if s₀ ≤ (p.1 : ℝ≥0) then f + (s' - (p.1 : ℝ≥0)) • g p.2 else 0) =
        fun _ => 0 := by
      funext p
      exact ite_eq_right fun h => hi (h.trans p.1.2)
    rw [h]
    exact measurable_const

/-- **The Itô differential of `X_t u_t`** for `u_t = f + (s' - t)g` with `g` known at `s₀` and `dX = ∑ᵢBᵢdWᵢ + D dt` from
`s₀` up to a stopping time: `X_t u_t = X_{s₀}u_{s₀} + ∫_{s₀}^t ∑ᵢ(Bᵢu)dWᵢ + ∫_{s₀}^t (D u - X g)`. -/
theorem dual_ito (hItoF : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) {s₀ : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {X NX DX : ℝ≥0 → Ω → σ → σ → ℂ} {B : κ → ℝ≥0 → Ω → σ → σ → ℂ} (hX : IsStronglyProgressive ℱ X)
    (hN : IsItoIntegral P ℱ W B NX)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DX s.toNNReal ω) volume (s₀ : ℝ) t)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (NX t ω - NX s₀ ω) + timeIntegral (fun s => DX s ω) s₀ t)
    (f : σ → ℂ) {g : Ω → σ → ℂ} (hg : Measurable[ℱ s₀] g) (s' : ℝ) :
    ∃ Nd : ℝ≥0 → Ω → σ → ℂ,
      IsItoIntegral P ℱ W (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => Matrix.of (B i s ω') *ᵥ (f + (s' - s) • g ω')) ω) Nd ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        Matrix.of (X t ω) *ᵥ (f + (s' - t) • g ω) = Matrix.of (X s₀ ω) *ᵥ (f + (s' - s₀) • g ω) + Nd t ω +
          timeIntegral (fun s => Matrix.of (DX s ω) *ᵥ (f + (s' - s) • g ω) - Matrix.of (X s ω) *ᵥ g ω) s₀ t := by
  set U : ℝ≥0 → Ω → σ → ℂ := fun t ω => if s₀ ≤ t then f + (s' - t) • g ω else 0 with hUd
  have hU : ∀ t ω, s₀ ≤ t → U t ω = f + (s' - t) • g ω := fun t ω h => ite_eq_left h
  have hNp : IsItoIntegral P ℱ W (fun i s ω => (B i s ω, (0 : σ → ℂ))) (fun t ω => (NX t ω, (0 : σ → ℂ))) :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inl ℝ (σ → σ → ℂ) (σ → ℂ))
  have hDp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => (DX s.toNNReal ω, -g ω)) volume (s₀ : ℝ) t := by
    filter_upwards [hD] with ω hω t
    exact ⟨(hω t).1.prodMk (intervalIntegrable_const (c := -g ω)).1,
      (hω t).2.prodMk (intervalIntegrable_const (c := -g ω)).2⟩
  have hdecp : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      (X t ω, U t ω) = (X s₀ ω, U s₀ ω) + ((NX t ω, (0 : σ → ℂ)) - (NX s₀ ω, 0)) +
        timeIntegral (fun s => (DX s ω, -g ω)) s₀ t ∧ (X t ω, U t ω) ∈ Set.univ := by
    filter_upwards [hD, hdec] with ω hω hde t ht1 ht2
    refine ⟨?_, Set.mem_univ _⟩
    rw [timeIntegral_prod (fun s => DX s ω) (fun _ => -g ω) s₀ t (hω t) intervalIntegrable_const]
    refine Prod.ext (hde t ht1 ht2) ?_
    simp only [Prod.snd_add, Prod.snd_sub, sub_zero, add_zero, hU t ω ht1, hU s₀ ω le_rfl, timeIntegral,
      intervalIntegral.integral_const]
    simp only [smul_neg, sub_smul]
    abel
  -- `X_t u_t = 𝔅(Z_t, Z_t)` for `Z = (X, U)` and `𝔅(p, q) = p.1 q.2`
  set Bd : ((σ → σ → ℂ) × (σ → ℂ)) →L[ℝ] ((σ → σ → ℂ) × (σ → ℂ)) →L[ℝ] (σ → ℂ) :=
    (mulVecCLM (σ := σ)).bilinearComp (ContinuousLinearMap.fst ℝ (σ → σ → ℂ) (σ → ℂ))
      (ContinuousLinearMap.snd ℝ (σ → σ → ℂ) (σ → ℂ)) with hBd
  have hBa : ∀ p q, Bd p q = Matrix.of p.1 *ᵥ q.2 := fun p q => rfl
  set dg : ((σ → σ → ℂ) × (σ → ℂ)) →ₗ[ℝ] ((σ → σ → ℂ) × (σ → ℂ)) × ((σ → σ → ℂ) × (σ → ℂ)) :=
    LinearMap.prod LinearMap.id LinearMap.id with hdg
  have hdga : ∀ z, dg z = (z, z) := fun z => rfl
  have hNd := QD.Lib.Ito.isItoIntegral_linearMap hNp dg
  have hDd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => dg (DX s.toNNReal ω, -g ω)) volume (s₀ : ℝ) t := by
    filter_upwards [hDp] with ω hω t
    exact ⟨(hω t).1.prodMk (hω t).1, (hω t).2.prodMk (hω t).2⟩
  have hdecd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      dg (X t ω, U t ω) = dg (X s₀ ω, U s₀ ω) + (dg (NX t ω, (0 : σ → ℂ)) - dg (NX s₀ ω, 0)) +
        timeIntegral (fun s => dg (DX s ω, -g ω)) s₀ t ∧ dg (X t ω, U t ω) ∈ Set.univ := by
    filter_upwards [hDp, hdecp] with ω hω hde t ht1 ht2
    refine ⟨?_, Set.mem_univ _⟩
    have hI : timeIntegral (fun s => dg (DX s ω, -g ω)) s₀ t = dg (timeIntegral (fun s => (DX s ω, -g ω)) s₀ t) :=
      (LinearMap.toContinuousLinearMap dg).intervalIntegral_comp_comm (hω t)
    rw [hI, ← map_sub, ← map_add, ← map_add, ← (hde t ht1 ht2).1]
  obtain ⟨hφ, hφ1, hφ2⟩ := QD.Lib.PairIncrement.fderiv_bilin_diag Bd
  obtain ⟨Nd, hNd, hform⟩ := hItoF Ω mΩ P ℱ κ W hW
    (((σ → σ → ℂ) × (σ → ℂ)) × ((σ → σ → ℂ) × (σ → ℂ))) (σ → ℂ) Set.univ
    (fun p => Bd p.1 p.2) isOpen_univ hφ.contDiffOn s₀ τ hτ (fun t ω => dg (X t ω, U t ω)) _ _
    (fun s ω => dg (DX s ω, -g ω))
    (fun i => ((hX i).prodMk (progressive_dual f hg s' i)).prodMk ((hX i).prodMk (progressive_dual f hg s' i)))
    hNd hDd hdecd
  refine ⟨Nd, ?_, ?_⟩
  · convert hNd using 1
    funext i s ω
    by_cases hs : ω ∈ {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hφ1]
      simp only [hdga, hBa, Matrix.mulVec_zero, zero_add, hU s ω hs.1]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  · filter_upwards [hform] with ω hω t ht1 ht2
    have h := hω t ht1 ht2
    beta_reduce at h
    simp only [hdga] at h
    rw [hBa, hBa, hU t ω ht1, hU s₀ ω le_rfl] at h
    refine h.trans (congrArg _ (intervalIntegral.integral_congr fun r hr => ?_))
    have hr : s₀ ≤ r.toNNReal := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht1)] at hr
      exact NNReal.le_toNNReal_of_coe_le hr.1
    simp only [hφ1, hφ2]
    simp only [hBa, Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero, add_zero, hU _ ω hr, Matrix.mulVec_neg]
    abel

end Ito

end QD.M8Tail
