module

public import QD.Proofs.PHomresp.Residual

/-!
# Proposition 16.3: the error of the cube solution and of `Tu` (Step 5)

"By (16.18) … `‖u - u^a‖_{(r)} ≤ P(J^{-3} + R/r + J^{-c_av})`; with `‖u^a - Ψ̃_r‖_{(r)} + ‖Ψ̃_r - ū_r‖_{(r)} ≤ PR/r`, the
first bound of (the response bounds) follows. … `‖Tu - υū_r‖_{(r)} ≤ ‖T‖ ‖u - ū_r‖_{(r)} + ‖Tū_r - υū_r‖_{(r)}`."

* `scaledNorm_sub_le_add`: the triangle inequality for `‖·‖_{(r)}`.
* `scaledNorm_trial_le`: `‖uᵃ - Ψ_r‖_{(r)} ≤ 2^{11}PK/r` (16.38).
* `scaledNorm_mulVec_le`, `matOpNorm_le_two`: `‖Tφ‖_{(r)} ≤ ‖T‖ ‖φ‖_{(r)}`, `‖T‖ ≤ 1 + ‖T - 1‖`.
* `scaledNorm_transform_le`: `‖Tφ - υφ‖_{(r)} ≤ 6D(2^{10}κ)^{1/2}` for `φ` with differences `D wt` within `ℓ`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace QD.PHomresp

open QD.Lib.ResponseWeight


variable {Λ : Finset Site}

lemma scaledNorm_sub_le_add {r : ℝ} (hr : 0 < r) (a b c : Λ → ℂ) :
    scaledNorm r (a - c) ≤ scaledNorm r (a - b) + scaledNorm r (b - c) := by
  rw [scaledNorm_eq hr, scaledNorm_eq hr, scaledNorm_eq hr, ← mul_add]
  have h := sqrt_sum_add_le (a - b) (b - c)
  have e : ∀ x, (a - b) x + (b - c) x = (a - c) x := fun x => by simp
  simp only [e] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 (mul_nonneg hr.le (Real.sqrt_nonneg _)))

lemma scaledNorm_add_le {r : ℝ} (hr : 0 < r) (a b : Λ → ℂ) :
    scaledNorm r (a + b) ≤ scaledNorm r a + scaledNorm r b := by
  have h := scaledNorm_sub_le_add hr (a + b) b 0
  rwa [sub_zero, sub_zero, add_sub_cancel_right] at h

/-- `‖Tφ‖_{(r)} ≤ ‖T‖ ‖φ‖_{(r)}`. -/
lemma scaledNorm_mulVec_le {r : ℝ} (hr : 0 < r) (A : Matrix Λ Λ ℂ) (φ : Λ → ℂ) :
    scaledNorm r (A *ᵥ φ) ≤ matOpNorm A * scaledNorm r φ := by
  rw [scaledNorm_eq hr, scaledNorm_eq hr]
  have h := sqrt_sum_mulVec_le A φ
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr.le (Real.sqrt_nonneg _))
  calc (r * √r)⁻¹ * √(∑ x, ‖(A *ᵥ φ) x‖ ^ 2) ≤ (r * √r)⁻¹ * (matOpNorm A * √(∑ x, ‖φ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h hi
    _ = _ := by ring

lemma matOpNorm_le_one_add (A : Matrix Λ Λ ℂ) : matOpNorm A ≤ 1 + matOpNorm (A - 1) := by
  unfold matOpNorm
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) A =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix Λ Λ ℂ) + Matrix.toEuclideanCLM (𝕜 := ℂ) (A - 1) := by
    rw [← map_add, add_sub_cancel]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

/-- **`‖uᵃ - Ψ_r‖_{(r)}`** (16.38). -/
lemma scaledNorm_trial_le {c₀ : Site} {n : ℕ} {P r J Kt : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hD : DecayBound 3 P Ψ) (hr : 1 ≤ r)
    (hKt : 0 ≤ Kt) (Pt : Finpartition (cube c₀ n))
    (hdiam : ∀ Q ∈ Pt.parts, ∀ x ∈ Q, ∀ y ∈ Q, Site.norm (x - y) ≤ r) (Vc Wc : Fin 3 → Site → ℝ)
    (hVt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Vc i x) ≤ Kt)
    (hWt : ∀ i, ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => J * Wc i x) ≤ Kt) :
    scaledNorm r ((trialPair (cube c₀ n) r Ψ Vc Wc).1 + (J : ℂ) • (trialPair (cube c₀ n) r Ψ Vc Wc).2 -
      fun x : cube c₀ n => psiS r Ψ x.1) ≤ 2 ^ 11 * P * Kt / r := by
  have hr0 : 0 < r := by linarith
  have hP := decay_P_nonneg hD
  have hE := sum_trialErr_sq_le hD hr Pt hdiam Vc Wc hVt hWt
  have h1 : √(∑ x : cube c₀ n, ‖((trialPair (cube c₀ n) r Ψ Vc Wc).1 + (J : ℂ) • (trialPair (cube c₀ n) r Ψ Vc Wc).2 -
      fun x : cube c₀ n => psiS r Ψ x.1) x‖ ^ 2) ≤ P / r * (6 * 2 ^ 5 * Kt) * √((1 + 2 * r) ^ 3) := by
    refine le_mul_sqrt_of_sq_le (by positivity) ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ x : cube c₀ n, ‖((trialPair (cube c₀ n) r Ψ Vc Wc).1 + (J : ℂ) • (trialPair (cube c₀ n) r Ψ Vc Wc).2 -
          fun x : cube c₀ n => psiS r Ψ x.1) x‖ ^ 2
        = ∑ x ∈ cube c₀ n, ‖trialV r Ψ Vc x + (J : ℂ) * trialW r Ψ Wc x - psiS r Ψ x‖ ^ 2 := by
          rw [← Finset.sum_coe_sort (cube c₀ n)]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [trialPair, restr]
      _ ≤ (P / r) ^ 2 * 6 ^ 2 * (2 ^ 10 * Kt ^ 2 * (1 + 2 * r) ^ 3) := hE
      _ = (P / r * (6 * 2 ^ 5 * Kt)) ^ 2 * (1 + 2 * r) ^ 3 := by ring
  rw [scaledNorm_eq hr0]
  have h6 := geom_le' hr
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  calc (r * √r)⁻¹ * √(∑ x : cube c₀ n, ‖((trialPair (cube c₀ n) r Ψ Vc Wc).1 +
        (J : ℂ) • (trialPair (cube c₀ n) r Ψ Vc Wc).2 - fun x : cube c₀ n => psiS r Ψ x.1) x‖ ^ 2)
      ≤ (r * √r)⁻¹ * (P / r * (6 * 2 ^ 5 * Kt) * √((1 + 2 * r) ^ 3)) := mul_le_mul_of_nonneg_left h1 hi
    _ = P / r * (6 * 2 ^ 5 * Kt) * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
    _ ≤ P / r * (6 * 2 ^ 5 * Kt) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ 2 ^ 11 * P * Kt / r := by
        have : 0 ≤ P / r * Kt := by positivity
        have e1 : P / r * (6 * 2 ^ 5 * Kt) * 6 = 1152 * (P / r * Kt) := by ring
        have e2 : 2 ^ 11 * P * Kt / r = 2048 * (P / r * Kt) := by ring
        rw [e1, e2]
        linarith

/-- **`‖Tφ - υφ‖_{(r)}`.** -/
lemma scaledNorm_transform_le {c₀ : Site} {n ℓ : ℕ} {r κ D : ℝ} (hr : 1 ≤ r) (hℓ : 3 * (ℓ : ℝ) ≤ r) (hκ0 : 0 ≤ κ)
    (hD : 0 ≤ D) (υ : cube c₀ n → ℝ)
    (hκ : ∀ x : cube c₀ n, ∑ y, QD.Lib.SlidingAverage.avgReal (cube c₀ n) ℓ y x * |υ y - 1| ^ 2 ≤ κ) (F : Site → ℂ)
    (hF : ∀ x y : Site, supDist x y ≤ ℓ → ‖F x - F y‖ ≤ D * wt r y) :
    scaledNorm r ((slidingTransform (slidingAverage (cube c₀ n) ℓ) υ *ᵥ fun z => F z.1) - fun y => (υ y : ℂ) * F y.1) ≤
      6 * D * √(2 ^ 10 * κ) := by
  have hr0 : 0 < r := by linarith
  have h := sum_transform_sq_le hr0 hℓ hκ0 υ hκ F hF
  have h1 : √(∑ y : cube c₀ n, ‖((slidingTransform (slidingAverage (cube c₀ n) ℓ) υ *ᵥ fun z => F z.1) -
      fun y => (υ y : ℂ) * F y.1) y‖ ^ 2) ≤ D * √(2 ^ 10 * κ) * √((1 + 2 * r) ^ 3) := by
    rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by positivity))]
    refine Real.sqrt_le_sqrt (h.trans_eq' ?_ |>.trans (le_of_eq (by ring)))
    rfl
  rw [scaledNorm_eq hr0]
  have h6 := geom_le' hr
  have hi : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  calc (r * √r)⁻¹ * √(∑ y : cube c₀ n, ‖((slidingTransform (slidingAverage (cube c₀ n) ℓ) υ *ᵥ fun z => F z.1) -
        fun y => (υ y : ℂ) * F y.1) y‖ ^ 2) ≤ (r * √r)⁻¹ * (D * √(2 ^ 10 * κ) * √((1 + 2 * r) ^ 3)) :=
        mul_le_mul_of_nonneg_left h1 hi
    _ = D * √(2 ^ 10 * κ) * ((r * √r)⁻¹ * √((1 + 2 * r) ^ 3)) := by ring
    _ ≤ D * √(2 ^ 10 * κ) * 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

end QD.PHomresp
