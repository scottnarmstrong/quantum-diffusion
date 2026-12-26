module

public import QD.Proofs.M8Tail.Step1Chain
public import QD.Proofs.M8Tail.StretchDelta

/-!
# The deterministic end of Step 1 (proof of Lemma 13.9), one sample

"Apply Gronwall's inequality to the integral form of (13.23) in the maximum norm after division by `Im g_{s₀}`, including the
jumps in the inhomogeneous term."

`row_det`: cut times `s₁ = c₀ ≤ … ≤ c_k = s' < 1`; on each stretch a continuous matrix path `Xᵢ` (the two-resolvent matrix of
the comparison path between two corrections, or its transpose), with `Δᵢ = deltaR S X₁ s₁ s' f Xᵢ`; the start matrices `Yᵢ =
Xᵢ(cᵢ)` (`i < k`) and the end matrix `Y_k` (the tested side at `s'`); `Y₀u_{s₁} = X̄_{s'}f`; errors `|Δᵢ(t) - Δᵢ(cᵢ) - ∫XᵢSΔᵢ| ≤
ew` on each stretch; jumps `|(Yᵢ₊₁ - Xᵢ(cᵢ₊₁))u_{cᵢ₊₁}| ≤ jw`; the Ward rate of `XᵢS`. Then
`|(Y_k - X̄_{s'})f| ≤ k(e + j)((1 - s₁)/(1 - s'))²w`. The matrices are generic, so the transposed orientation is the same
lemma applied to the transposes.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma dualVec_self (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) (s₁ s' : ℝ) (f : Λ → ℂ) : dualVec S X₁ s₁ s' f s' = f := by
  simp [dualVec]

/-- **Grönwall over the stretches with the jumps**, in the end form `(Y_k - X̄_{s'})f`. -/
theorem row_det (S : Matrix Λ Λ ℝ) (X₁ : Matrix Λ Λ ℂ) {s₁ s' : ℝ} (f : Λ → ℂ) {w : Λ → ℝ} (hw : ∀ y, 0 < w y)
    {c : ℕ → ℝ} {k : ℕ} (hc0 : c 0 = s₁) (hck : c k = s') (hc : ∀ i < k, c i ≤ c (i + 1)) (hs' : s' < 1)
    {X : ℕ → ℝ → Matrix Λ Λ ℂ} {Y : ℕ → Matrix Λ Λ ℂ} {e j : ℝ} (he : 0 ≤ e) (hj : 0 ≤ j)
    (hY0 : Y 0 *ᵥ dualVec S X₁ s₁ s' f s₁ = continuation S (s' - s₁) X₁ *ᵥ f)
    (hY : ∀ i < k, X i (c i) = Y i)
    (hcont : ∀ i < k, ContinuousOn (X i) (Set.Icc (c i) (c (i + 1))))
    (hE : ∀ i < k, ∀ t ∈ Set.Icc (c i) (c (i + 1)), ∀ y,
      ‖(deltaR S X₁ s₁ s' f (X i) t - deltaR S X₁ s₁ s' f (X i) (c i) -
        ∫ s in c i..t, (X i s * cplx S) *ᵥ deltaR S X₁ s₁ s' f (X i) s) y‖ ≤ e * w y)
    (hJ : ∀ i < k, ∀ y, ‖((Y (i + 1) - X i (c (i + 1))) *ᵥ dualVec S X₁ s₁ s' f (c (i + 1))) y‖ ≤ j * w y)
    (hA : ∀ i < k, ∀ s ∈ Set.Icc (c i) (c (i + 1)), ∀ y, ∑ x, ‖(X i s * cplx S) y x‖ * w x ≤ 2 / (1 - s) * w y)
    (y : Λ) :
    ‖((Y k - continuation S (s' - s₁) X₁) *ᵥ f) y‖ ≤ k * (e + j) * ((1 - s₁) / (1 - s')) ^ 2 * w y := by
  set D : ℕ → Λ → ℂ := fun i => Y i *ᵥ dualVec S X₁ s₁ s' f (c i) - continuation S (s' - s₁) X₁ *ᵥ f with hD
  have hcontΔ : ∀ i < k, ContinuousOn (deltaR S X₁ s₁ s' f (X i)) (Set.Icc (c i) (c (i + 1))) := fun i hi =>
    (QD.Lib.CoeffContinuity.continuousOn_mulVec (hcont i hi) (continuous_dualVec S X₁ s₁ s' f).continuousOn).sub
      continuousOn_const
  have hck1 : c k < 1 := hck ▸ hs'
  have hmain := row_chain (Δ := fun i => deltaR S X₁ s₁ s' f (X i)) (A := fun i s => X i s * cplx S) hw hc hck1
    (e := fun _ => e) (j := fun _ => j) (fun _ => he) (fun _ => hj) (D := D)
    (by rw [hD]; simp only [hc0, hY0, sub_self])
    (fun i hi => by simp only [deltaR, hD, hY i hi])
    hcontΔ
    (fun i hi => (QD.Lib.CoeffContinuity.continuousOn_mulVec ((hcont i hi).mul continuousOn_const)
      (hcontΔ i hi)).intervalIntegrable_of_Icc (hc i hi))
    hE
    (fun i hi y => by
      have : D (i + 1) y - deltaR S X₁ s₁ s' f (X i) (c (i + 1)) y =
          ((Y (i + 1) - X i (c (i + 1))) *ᵥ dualVec S X₁ s₁ s' f (c (i + 1))) y := by
        simp only [hD, deltaR, Matrix.sub_mulVec, Pi.sub_apply]
        ring
      rw [this]
      exact hJ i hi y)
    hA k le_rfl y
  have hDk : D k = (Y k - continuation S (s' - s₁) X₁) *ᵥ f := by
    simp only [hD, hck, dualVec_self, Matrix.sub_mulVec]
  rw [← hDk]
  refine hmain.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc0, hck]
