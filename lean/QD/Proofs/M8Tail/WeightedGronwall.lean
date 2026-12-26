module

public import QD.Proofs.M8Tail.Gronwall
public import QD.Proofs.M8Tail.Neumann

/-!
# Grönwall in the weighted maximum norm (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "Apply Gronwall's inequality to the integral form of (13.23) in the maximum norm after division by
`Im g_{s₀}`, including the jumps in the inhomogeneous term."

`weighted_gronwall`: if `Δ_t = F_t + ∫_{t₀}^t A_s Δ_s ds` on `[t₀, t₁]` with `|F_t| ≤ m w` and `∑ₓ|A_s|_{yx} w_x ≤ a(s) w_y`
(`w > 0`, `a ≥ 0` continuous), `Δ` integrable and bounded, then `|Δ_t| ≤ m e^{∫_{t₀}^t a} w`. The jumps of `Δ` are in `F`.
The weighted sup norm is the Pi norm of `w⁻¹Δ`.

`weight_row`: the row condition for `A = X_sS ≥ 0` from `A v ≤ cv` and `w ≤ v ≤ κw` (`v = Im g_s`, `w = Im g_{s₀}`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ]

/-- The weighted vector `w⁻¹Δ`. -/
noncomputable def wdiv (w : σ → ℝ) (v : σ → ℂ) : σ → ℂ := fun y => (w y)⁻¹ • v y

/-- `w⁻¹ ·` as a continuous linear map. -/
noncomputable def wdivCLM (w : σ → ℝ) : (σ → ℂ) →L[ℝ] (σ → ℂ) :=
  ContinuousLinearMap.pi fun y => (w y)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) y

lemma norm_le_wdiv {w : σ → ℝ} (hw : ∀ y, 0 < w y) (v : σ → ℂ) (y : σ) : ‖v y‖ ≤ ‖wdiv w v‖ * w y := by
  have h := norm_le_pi_norm (wdiv w v) y
  rw [wdiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hw y).le)] at h
  rwa [inv_mul_le_iff₀ (hw y), mul_comm] at h

lemma wdiv_le {w : σ → ℝ} (hw : ∀ y, 0 < w y) {v : σ → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ y, ‖v y‖ ≤ r * w y) :
    ‖wdiv w v‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun y => ?_
  rw [wdiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hw y).le), inv_mul_le_iff₀ (hw y), mul_comm]
  exact h y

lemma intervalIntegrable_eval {f : ℝ → σ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (y : σ) :
    IntervalIntegrable (fun s => f s y) volume a b :=
  ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) y).integrable_comp hf.1,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) y).integrable_comp hf.2⟩

lemma integral_eval {f : ℝ → σ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (y : σ) :
    (∫ s in a..b, f s) y = ∫ s in a..b, f s y :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) y).intervalIntegral_comp_comm hf).symm

/-- The weighted row of a nonnegative `A` with `Av ≤ cv` and `w ≤ v ≤ κw`: `∑ₓ|A_{yx}|w_x ≤ cκw_y`. -/
lemma weight_row {A : Matrix σ σ ℂ} (hA : IsNonneg A) {v : σ → ℂ} {w : σ → ℝ} {c κ : ℝ} (hc : 0 ≤ c)
    (hAv : A *ᵥ v ≤ (c : ℂ) • v) (hwv : ∀ x, (w x : ℂ) ≤ v x) (hvw : ∀ x, v x ≤ ((κ * w x : ℝ) : ℂ)) (y : σ) :
    ∑ x, ‖A y x‖ * w x ≤ c * κ * w y := by
  have h1 : ∑ x, A y x * (w x : ℂ) ≤ (A *ᵥ v) y :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hwv x) (hA y x)
  have h2 : (A *ᵥ v) y ≤ ((c * (κ * w y) : ℝ) : ℂ) := by
    refine (hAv y).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hvw y) (Complex.zero_le_real.2 hc)
  have h3 := (Complex.le_def.1 (h1.trans h2)).1
  rw [Complex.re_sum, Complex.ofReal_re] at h3
  simp only [Complex.re_mul_ofReal] at h3
  calc ∑ x, ‖A y x‖ * w x = ∑ x, (A y x).re * w x :=
        Finset.sum_congr rfl fun x _ => by rw [norm_eq_re_of_nonneg (hA y x)]
    _ ≤ c * (κ * w y) := h3
    _ = c * κ * w y := by ring

/-- **Grönwall in the weighted maximum norm**, with the jumps in the inhomogeneous term `F`. -/
theorem weighted_gronwall {Δ F : ℝ → σ → ℂ} {A : ℝ → Matrix σ σ ℂ} {w : σ → ℝ} (hw : ∀ y, 0 < w y) {a : ℝ → ℝ}
    (ha : Continuous a) (ha0 : ∀ s, 0 ≤ a s) {t₀ t₁ m B : ℝ} (hm : 0 ≤ m)
    (hΔi : IntervalIntegrable Δ volume t₀ t₁) (hAΔ : IntervalIntegrable (fun s => A s *ᵥ Δ s) volume t₀ t₁)
    (hB : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, ‖Δ s y‖ ≤ B * w y)
    (heq : ∀ t ∈ Set.Icc t₀ t₁, Δ t = F t + ∫ s in t₀..t, A s *ᵥ Δ s)
    (hF : ∀ t ∈ Set.Icc t₀ t₁, ∀ y, ‖F t y‖ ≤ m * w y)
    (hA : ∀ s ∈ Set.Icc t₀ t₁, ∀ y, ∑ x, ‖A s y x‖ * w x ≤ a s * w y) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ y, ‖Δ t y‖ ≤ m * Real.exp (∫ s in t₀..t, a s) * w y := by
  set f : ℝ → ℝ := fun s => ‖wdiv w (Δ s)‖ with hfd
  have hf0 : ∀ s, 0 ≤ f s := fun s => norm_nonneg _
  have hfi : IntervalIntegrable f volume t₀ t₁ := by
    have h : IntervalIntegrable (fun s => wdivCLM w (Δ s)) volume t₀ t₁ :=
      ⟨(wdivCLM w).integrable_comp hΔi.1, (wdivCLM w).integrable_comp hΔi.2⟩
    exact h.norm
  have hfB : ∀ s ∈ Set.Icc t₀ t₁, f s ≤ max B 0 :=
    fun s hs => wdiv_le hw (le_max_right _ _) fun y => (hB s hs y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw y).le)
  have hle : ∀ t ∈ Set.Icc t₀ t₁, f t ≤ m + ∫ s in t₀..t, a s * f s := by
    intro t ht
    have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ t₁ := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (ht.1.trans ht.2)]
      exact Set.Icc_subset_Icc le_rfl ht.2
    have hAΔt : IntervalIntegrable (fun s => A s *ᵥ Δ s) volume t₀ t := hAΔ.mono_set hsub
    have haf : IntervalIntegrable (fun s => a s * f s) volume t₀ t :=
      (hfi.mono_set hsub).continuousOn_mul ha.continuousOn
    have hI0 : 0 ≤ ∫ s in t₀..t, a s * f s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => mul_nonneg (ha0 s) (hf0 s)
    refine wdiv_le hw (add_nonneg hm hI0) fun y => ?_
    have hpt : ∀ s ∈ Set.Icc t₀ t, ‖(A s *ᵥ Δ s) y‖ ≤ a s * f s * w y := by
      intro s hs
      have hs' : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      calc ‖(A s *ᵥ Δ s) y‖ ≤ ∑ x, ‖A s y x‖ * ‖Δ s x‖ := by
            rw [Matrix.mulVec, dotProduct]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_mul _ _).le)
        _ ≤ ∑ x, ‖A s y x‖ * w x * f s := Finset.sum_le_sum fun x _ => by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact norm_le_wdiv hw _ x) (norm_nonneg _)
        _ = (∑ x, ‖A s y x‖ * w x) * f s := by rw [Finset.sum_mul]
        _ ≤ a s * w y * f s := mul_le_mul_of_nonneg_right (hA s hs' y) (hf0 s)
        _ = a s * f s * w y := by ring
    have hint : ‖(∫ s in t₀..t, A s *ᵥ Δ s) y‖ ≤ (∫ s in t₀..t, a s * f s) * w y := by
      rw [integral_eval hAΔt y, ← intervalIntegral.integral_mul_const]
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_eval hAΔt y).norm
        (haf.mul_const (w y)) hpt
    rw [heq t ht, Pi.add_apply]
    calc ‖F t y + (∫ s in t₀..t, A s *ᵥ Δ s) y‖ ≤ ‖F t y‖ + ‖(∫ s in t₀..t, A s *ᵥ Δ s) y‖ := norm_add_le _ _
      _ ≤ m * w y + (∫ s in t₀..t, a s * f s) * w y := add_le_add (hF t ht y) hint
      _ = (m + ∫ s in t₀..t, a s * f s) * w y := by ring
  intro t ht y
  have hg := gronwall ha ha0 hfi hfB hm hle t ht
  exact (norm_le_wdiv hw (Δ t) y).trans (mul_le_mul_of_nonneg_right hg (hw y).le)

end QD.M8Tail
