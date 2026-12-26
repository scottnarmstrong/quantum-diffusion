module

public import QD.Proofs.M8Tail.DualAlg
public import QD.Proofs.M8Tail.Delta
public import QD.Proofs.M8Tail.WeightedGronwall
public import QD.Proofs.M8Tail.OpTrans
public import QD.Lib.Walk
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import QD.Lib.CoeffContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import QD.Lib.M8TailShared

/-!
# The `Δ`-form on one stretch, in real time (proof of Lemma 13.9)

"Along the continuous stretches, `d((X_s - X̄_s)u_s) = X_sS(X_s - X̄_s)u_s ds + (dN_s + Y_s ds)u_s`."

Deterministic, one sample. With `X̄' = X̄_{s'}` the continuation of `X₁` (the data at `s₁`) over `s' - s₁`, `g = S X̄' f`,
`u_r = f + (s' - r)g` and `Δ_r = X_r u_r - X̄' f`: if on a stretch `[c, t]` (with `1 - (r - s₁)X₁S` invertible there and at `s'`)
`X_t u_t = X_c u_c + N + ∫_c^t ((X S X + Z)u - Xg)` (the output of `stretch_ito` with `D = XSX + Z`, `pairDriftOn_eq`), `X`
continuous and `Zu` integrable, then `Δ_t - Δ_c - ∫_c^t X S Δ = N + ∫_c^t Zu` (`stretch_delta`). This is `hE`/`hJ` of
`glue_bound` before the bounds.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The direction `g = S X̄_{s'} f` (deterministic form). -/
noncomputable def dirOf (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ) (f : Λ → ℂ) : Λ → ℂ :=
  (cplx S * continuation S (s' - s₁) X₁) *ᵥ f

/-- The dual vector `u_r = f + (s' - r)g`. -/
noncomputable def dualVec (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ) (f : Λ → ℂ) (r : ℝ) : Λ → ℂ :=
  f + (s' - r) • dirOf S X₁ s₁ s' f

/-- `Δ_r = X_r u_r - X̄_{s'} f`. -/
noncomputable def deltaR (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ) (f : Λ → ℂ) (X : ℝ → Matrix Λ Λ ℂ)
    (r : ℝ) : Λ → ℂ :=
  X r *ᵥ dualVec S X₁ s₁ s' f r - continuation S (s' - s₁) X₁ *ᵥ f

lemma continuous_dualVec (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ) (f : Λ → ℂ) :
    Continuous (dualVec S X₁ s₁ s' f) :=
  continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const)

/-- The drift of the dual pairing at one time is `X S Δ + Z u`. -/
lemma drift_eq_delta (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) {s₁ s' r : ℝ} (f : Λ → ℂ) (X Z : ℝ → Matrix Λ Λ ℂ)
    (hr : IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) (h' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) :
    (X r * cplx S * X r + Z r) *ᵥ dualVec S X₁ s₁ s' f r - X r *ᵥ dirOf S X₁ s₁ s' f =
      (X r * cplx S) *ᵥ deltaR S X₁ s₁ s' f X r + Z r *ᵥ dualVec S X₁ s₁ s' f r := by
  have hb := bar_mulVec_dual S X₁ hr h' f
  have h := dual_drift S (X r) (Z r) _ _ _ _ hb
  simp only [deltaR, dualVec, dirOf]
  rw [h, hb]

/-- **The `Δ`-form on one stretch.** -/
theorem stretch_delta (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) {s₁ s' : ℝ} (f : Λ → ℂ) {X Z : ℝ → Matrix Λ Λ ℂ}
    {c t : ℝ} (hct : c ≤ t) (hX : ContinuousOn X (Set.Icc c t))
    (hZu : IntervalIntegrable (fun r => Z r *ᵥ dualVec S X₁ s₁ s' f r) volume c t)
    (hunit : ∀ r ∈ Set.Icc c t, IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (X₁ * cplx S)))
    (h' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) {N : Λ → ℂ}
    (heq : X t *ᵥ dualVec S X₁ s₁ s' f t = X c *ᵥ dualVec S X₁ s₁ s' f c + N +
      ∫ r in c..t, ((X r * cplx S * X r + Z r) *ᵥ dualVec S X₁ s₁ s' f r - X r *ᵥ dirOf S X₁ s₁ s' f)) :
    deltaR S X₁ s₁ s' f X t - deltaR S X₁ s₁ s' f X c - ∫ r in c..t, (X r * cplx S) *ᵥ deltaR S X₁ s₁ s' f X r =
      N + ∫ r in c..t, Z r *ᵥ dualVec S X₁ s₁ s' f r := by
  have hI : ∫ r in c..t, ((X r * cplx S * X r + Z r) *ᵥ dualVec S X₁ s₁ s' f r - X r *ᵥ dirOf S X₁ s₁ s' f) =
      ∫ r in c..t, ((X r * cplx S) *ᵥ deltaR S X₁ s₁ s' f X r + Z r *ᵥ dualVec S X₁ s₁ s' f r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hct] at hr
    exact drift_eq_delta S X₁ f X Z (hunit r hr) h'
  have hXS : ContinuousOn (fun r => X r * cplx S) (Set.Icc c t) :=
    QD.Lib.CoeffContinuity.continuousOn_of_entries fun i j => by
      simp only [Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun k _ =>
        (QD.Lib.CoeffContinuity.continuousOn_entry hX i k).mul continuousOn_const
  have hΔ : ContinuousOn (deltaR S X₁ s₁ s' f X) (Set.Icc c t) :=
    (QD.Lib.CoeffContinuity.continuousOn_mulVec hX (continuous_dualVec S X₁ s₁ s' f).continuousOn).sub
      continuousOn_const
  have hA : IntervalIntegrable (fun r => (X r * cplx S) *ᵥ deltaR S X₁ s₁ s' f X r) volume c t :=
    (QD.Lib.CoeffContinuity.continuousOn_mulVec hXS hΔ).intervalIntegrable_of_Icc hct
  rw [intervalIntegral.integral_add hA hZu] at hI
  have e : deltaR S X₁ s₁ s' f X t - deltaR S X₁ s₁ s' f X c =
      X t *ᵥ dualVec S X₁ s₁ s' f t - X c *ᵥ dualVec S X₁ s₁ s' f c := by
    rw [deltaR, deltaR]
    abel
  rw [e, heq, hI]
  abel

lemma intervalIntegrable_of_eval {f : ℝ → Λ → ℂ} {a b : ℝ} (h : ∀ i, IntervalIntegrable (fun r => f r i) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

/-- `r ↦ A_r v_r` is integrable for `A` integrable and `v` continuous. -/
lemma intervalIntegrable_mulVec {A : ℝ → Λ → Λ → ℂ} {a b : ℝ} (hA : IntervalIntegrable A volume a b) {v : ℝ → Λ → ℂ}
    (hv : Continuous v) : IntervalIntegrable (fun r => Matrix.of (A r) *ᵥ v r) volume a b := by
  refine intervalIntegrable_of_eval fun i => ?_
  have hAi : ∀ j, IntervalIntegrable (fun r => A r i j) volume a b := fun j =>
    intervalIntegrable_eval (f := fun r => A r i)
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) i).integrable_comp hA.1,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => Λ → ℂ) i).integrable_comp hA.2⟩ j
  have h := IntervalIntegrable.sum Finset.univ fun j _ =>
    (hAi j).mul_continuousOn ((continuous_apply j).comp hv).continuousOn
  convert h using 1
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Function.comp_apply]

lemma toNNReal_mem_Icc {c t τ : ℝ≥0} (htτ : t ≤ τ) {r : ℝ} (hr : r ∈ Set.Icc (c : ℝ) t) : r.toNNReal ∈ Set.Icc c τ :=
  ⟨Real.le_toNNReal_iff_coe_le (c.2.trans hr.1) |>.2 hr.1,
    (Real.toNNReal_le_iff_le_coe.2 hr.2).trans htτ⟩

/-- The transposed pair drift: `op(XSX + Z) = op(X) S op(X) + op(Z)`. -/
lemma opM_pairDriftOn {M : ℕ} (cd : Cond) (tr : Bool) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    opM tr (M3.pairDriftOn (walkMatrix cd Λ) s A B Finset.univ) =
      opM tr (twoRes A B) * cplx (walkMatrix cd Λ) * opM tr (twoRes A B) +
        opM tr (M3.residualDrift (walkMatrix cd Λ) s A B Finset.univ) := by
  rw [pairDriftOn_eq, opM_add, opM_mul_mul tr _ _ (QD.Lib.M8TailShared.walk_symm cd)]

/-- **The `Δ`-form on one stretch, from the output of `stretch_ito`** (times in `ℝ≥0`, `timeIntegral`, the pair drift over all
roots), in the orientation `tr`. `X_r = op 𝒳(G₁, G₂)` and `Z_r = op M3.residualDrift` at `r⁺`. -/
theorem stretch_delta_nn {M : ℕ} (cd : Cond) (tr : Bool) (X₁ : Matrix Λ Λ ℂ) {s₁ s' : ℝ} (f : Λ → ℂ)
    {G₁ G₂ : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {c t τ : ℝ≥0} (hct : c ≤ t) (htτ : t ≤ τ)
    (hX : ContinuousOn (fun r => Matrix.of.symm (opM tr (twoRes (G₁ r) (G₂ r)))) (Set.Icc c τ))
    (hD : IntervalIntegrable (fun r : ℝ => Matrix.of.symm
      (M3.pairDriftOn (walkMatrix cd Λ) r.toNNReal (G₁ r.toNNReal) (G₂ r.toNNReal) Finset.univ)) volume c t)
    (hunit : ∀ r ∈ Set.Icc (c : ℝ) t, IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (X₁ * cplx (walkMatrix cd Λ))))
    (h' : IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx (walkMatrix cd Λ)))) {N : Λ → ℂ}
    (heq : opM tr (twoRes (G₁ t) (G₂ t)) *ᵥ (f + (s' - t) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) =
      opM tr (twoRes (G₁ c) (G₂ c)) *ᵥ (f + (s' - c) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) + N +
        timeIntegral (fun s => opM tr (M3.pairDriftOn (walkMatrix cd Λ) s (G₁ s) (G₂ s) Finset.univ) *ᵥ
          (f + (s' - s) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) -
          opM tr (twoRes (G₁ s) (G₂ s)) *ᵥ dirOf (walkMatrix cd Λ) X₁ s₁ s' f) c t) :
    let S := walkMatrix cd Λ
    let X : ℝ → Matrix Λ Λ ℂ := fun r => opM tr (twoRes (G₁ r.toNNReal) (G₂ r.toNNReal))
    let Z : ℝ → Matrix Λ Λ ℂ := fun r =>
      opM tr (M3.residualDrift S r.toNNReal (G₁ r.toNNReal) (G₂ r.toNNReal) Finset.univ)
    deltaR S X₁ s₁ s' f X t - deltaR S X₁ s₁ s' f X c - ∫ r in (c : ℝ)..t, (X r * cplx S) *ᵥ deltaR S X₁ s₁ s' f X r =
      N + ∫ r in (c : ℝ)..t, Z r *ᵥ dualVec S X₁ s₁ s' f r := by
  intro S X Z
  have hct' : (c : ℝ) ≤ t := NNReal.coe_le_coe.2 hct
  have hXc : ContinuousOn X (Set.Icc (c : ℝ) t) :=
    hX.comp continuous_real_toNNReal.continuousOn fun r hr => toNNReal_mem_Icc htτ hr
  have hXSX : ContinuousOn (fun r => (X r * cplx S * X r) *ᵥ dualVec S X₁ s₁ s' f r) (Set.Icc (c : ℝ) t) := by
    refine QD.Lib.CoeffContinuity.continuousOn_mulVec ?_ (continuous_dualVec S X₁ s₁ s' f).continuousOn
    exact (hXc.mul continuousOn_const).mul hXc
  have hZu : IntervalIntegrable (fun r => Z r *ᵥ dualVec S X₁ s₁ s' f r) volume c t := by
    set Lc := LinearMap.toContinuousLinearMap (trLin (σ := Λ) tr)
    have hD' : IntervalIntegrable (fun r : ℝ => Lc (Matrix.of.symm
        (M3.pairDriftOn (walkMatrix cd Λ) r.toNNReal (G₁ r.toNNReal) (G₂ r.toNNReal) Finset.univ))) volume c t :=
      ⟨Lc.integrable_comp hD.1, Lc.integrable_comp hD.2⟩
    have h1 := (intervalIntegrable_mulVec hD' (continuous_dualVec S X₁ s₁ s' f)).sub
      (hXSX.intervalIntegrable_of_Icc hct')
    refine h1.congr fun r _ => ?_
    simp only [Z, X]
    change opM tr _ *ᵥ _ - _ = _
    rw [Equiv.apply_symm_apply, opM_pairDriftOn, Matrix.add_mulVec, add_sub_cancel_left]
  refine stretch_delta S X₁ f hct' hXc hZu hunit h' ?_
  have ht : ((t : ℝ)).toNNReal = t := Real.toNNReal_coe
  have hc : ((c : ℝ)).toNNReal = c := Real.toNNReal_coe
  simp only [X, ht, hc, dualVec]
  rw [heq, timeIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hct'] at hr
  have hr0 : ((r.toNNReal : ℝ)) = r := Real.coe_toNNReal r (c.2.trans hr.1)
  simp only [Z, hr0]
  rw [opM_pairDriftOn]

end QD.M8Tail
