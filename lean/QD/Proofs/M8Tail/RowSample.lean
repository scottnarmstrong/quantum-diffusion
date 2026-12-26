module

public import QD.Proofs.M8Tail.RowGlue
public import QD.Proofs.M8Tail.RowNum
public import QD.Proofs.M8Tail.Step1Trans

/-!
# Step 1 at one good sample (proof of Lemma 13.9), plan item (P3), deterministic part

"… `‖(X_{s'} - X̄_{s'})f‖_∞ ≤ ℓ_in^{-0.015}h(s')²`." At one sample where every stretch runs to its end (`τᵢ = cᵢ₊₁`) and lies
off the martingale event of `row_event` (`‖Nⁱ_t - Nⁱ_{cᵢ}‖ < 2u`), `row_sample` is `row_glue` with the stretch martingales
`Nⁱ_{cᵢ} = 0` (the equation at `t = cᵢ`), the start `Y₀u_{s₁} = X̄f` (`delta_start_eq`), the direction `gd = SX̄f`, and the end
matrices `Yᵢ = op 𝒳(G₁ⁱ, G₂ⁱ)(cᵢ)` for `i < k`, `Y_k` the tested side. `row_sample_num` adds `num_row`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)}

lemma start_martingale_zero {σ : Type*} {A B : σ → ℂ} {N : σ → ℂ} (h : A = A + N + B) (hB : B = 0) : N = 0 := by
  rw [hB, add_zero] at h
  simpa using h.symm

/-- **`row_glue` at one good sample.** -/
theorem row_sample {M : ℕ} (cd : Cond) (tr : Bool) (X₁ : Matrix Λ Λ ℂ) {s₁ s' : ℝ} (f : Λ → ℂ) {w : Λ → ℝ}
    (hw : ∀ y, 0 < w y) {d : ℝ} (hd : 0 < d) (hwd : ∀ y, d ≤ w y)
    {c : ℕ → ℝ≥0} {k : ℕ} (hc0 : (c 0 : ℝ) = s₁) (hck : (c k : ℝ) = s') (hc : ∀ i < k, c i ≤ c (i + 1)) (hs' : s' < 1)
    {G₁ G₂ : ℕ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Nd : ℕ → ℝ≥0 → Λ → ℂ} (Yend : Matrix Λ Λ ℂ)
    {u b j : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (hstart : 0 < k → opM tr (twoRes (G₁ 0 (c 0)) (G₂ 0 (c 0))) = X₁)
    (hX : ∀ i < k, ContinuousOn (fun r => Matrix.of.symm (opM tr (twoRes (G₁ i r) (G₂ i r))))
      (Set.Icc (c i) (c (i + 1))))
    (hD : ∀ i < k, IntervalIntegrable (fun r : ℝ => Matrix.of.symm (M3.pairDriftOn (walkMatrix cd Λ) r.toNNReal
      (G₁ i r.toNNReal) (G₂ i r.toNNReal) Finset.univ)) volume (c i) (c (i + 1)))
    (hunit : ∀ r ∈ Set.Icc s₁ s', IsUnit (1 - ((r - s₁ : ℝ) : ℂ) • (X₁ * cplx (walkMatrix cd Λ))))
    (heq : ∀ i < k, ∀ t, c i ≤ t → t ≤ c (i + 1) →
      opM tr (twoRes (G₁ i t) (G₂ i t)) *ᵥ (f + (s' - t) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) =
        opM tr (twoRes (G₁ i (c i)) (G₂ i (c i))) *ᵥ (f + (s' - c i) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) + Nd i t +
          timeIntegral (fun s => opM tr (M3.pairDriftOn (walkMatrix cd Λ) s (G₁ i s) (G₂ i s) Finset.univ) *ᵥ
            (f + (s' - s) • dirOf (walkMatrix cd Λ) X₁ s₁ s' f) -
            opM tr (twoRes (G₁ i s) (G₂ i s)) *ᵥ dirOf (walkMatrix cd Λ) X₁ s₁ s' f) (c i) t)
    (hoff : ∀ i < k, ∀ t, c i ≤ t → t ≤ c (i + 1) → ∀ y, ‖Nd i t y - Nd i (c i) y‖ < 2 * u)
    (hZ : ∀ i < k, ∀ r : ℝ, (c i : ℝ) < r → r ≤ c (i + 1) → ∀ y,
      ‖(opM tr (M3.residualDrift (walkMatrix cd Λ) r.toNNReal (G₁ i r.toNNReal) (G₂ i r.toNNReal) Finset.univ) *ᵥ
        dualVec (walkMatrix cd Λ) X₁ s₁ s' f r) y‖ ≤ b)
    (hJ : ∀ i < k, ∀ y, ‖(((if i + 1 < k then opM tr (twoRes (G₁ (i + 1) (c (i + 1))) (G₂ (i + 1) (c (i + 1))))
        else Yend) - opM tr (twoRes (G₁ i (c (i + 1))) (G₂ i (c (i + 1))))) *ᵥ
      dualVec (walkMatrix cd Λ) X₁ s₁ s' f (c (i + 1))) y‖ ≤ j * w y)
    (hA : ∀ i < k, ∀ r : ℝ≥0, c i ≤ r → r ≤ c (i + 1) → ∀ y,
      ∑ x, ‖(opM tr (twoRes (G₁ i r) (G₂ i r)) * cplx (walkMatrix cd Λ)) y x‖ * w x ≤ 2 / (1 - r) * w y)
    (hk : 0 < k) (y : Λ) :
    ‖((Yend - continuation (walkMatrix cd Λ) (s' - s₁) X₁) *ᵥ f) y‖ ≤
      k * ((2 * u + b * (s' - s₁)) / d + j) * ((1 - s₁) / (1 - s')) ^ 2 * w y := by
  set S := walkMatrix cd Λ
  set Y : ℕ → Matrix Λ Λ ℂ := fun i => if i < k then opM tr (twoRes (G₁ i (c i)) (G₂ i (c i))) else Yend with hYd
  have hss : s₁ ≤ s' := by
    rw [← hc0, ← hck]
    exact NNReal.coe_le_coe.2 ((chain_bounds hc) k le_rfl).1
  have hYk : Y k = Yend := by simp [hYd]
  have hN0 : ∀ i < k, Nd i (c i) = 0 := fun i hi =>
    start_martingale_zero (heq i hi (c i) le_rfl (hc i hi)) (intervalIntegral.integral_same)
  have h := row_glue cd tr X₁ f hw hd hwd hc0 hck hc hs' (Y := Y) (by linarith : 0 ≤ 2 * u) hb hj ?_
    (fun i hi => by simp [hYd, hi]) hX hD hunit heq ?_ hZ ?_ hA y
  · rwa [hYk] at h
  · have hY0 : Y 0 = X₁ := by simp [hYd, hk, hstart hk]
    rw [hY0, ← hc0]
    exact delta_start_eq S X₁ _ s' (by simpa [hc0] using hunit s' ⟨hss, le_rfl⟩) f
  · intro i hi t h1 h2 y
    have := hoff i hi t h1 h2 y
    rw [hN0 i hi, Pi.zero_apply, sub_zero] at this
    exact this.le
  · intro i hi y
    have e : Y (i + 1) = if i + 1 < k then opM tr (twoRes (G₁ (i + 1) (c (i + 1))) (G₂ (i + 1) (c (i + 1))))
        else Yend := rfl
    rw [e]
    exact hJ i hi y

/-- `num_row` applied to the output of `row_sample` (`w ≤ R² + 1`). -/
theorem row_sample_num {L C k h Q δ v wy : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hk : 0 ≤ k) (hh : 0 < h) (hQ1 : 1 ≤ Q)
    (hQ : Q ≤ L ^ (1 / 10 ^ 7 : ℝ)) (hδ : 0 ≤ δ) (hδh : δ * h ^ 2 ≤ Q)
    (hkL : 4 * k * (2 * C + 4) ≤ L ^ (0.003 : ℝ)) (hw : wy ≤ M8.radius L ^ 2 + 1)
    (hv : v ≤ k * ((2 * (L ^ (-0.019 : ℝ) * h ^ 2) + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * h ^ 4 *
        (1 + M8.radius L ^ 4 * Q) * δ) / ((M8.radius L ^ 2)⁻¹ / 2) +
        L ^ (-900 : ℝ) * h ^ 2 * (1 + M8.radius L ^ 4 * Q) / ((M8.radius L ^ 2)⁻¹ / 2)) * Q ^ 2 * wy) :
    v ≤ L ^ (-0.015 : ℝ) * h ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hR : 0 < M8.radius L := Real.rpow_pos_of_pos hL0 _
  have hB : 0 ≤ k * ((2 * (L ^ (-0.019 : ℝ) * h ^ 2) + C * M8.radius L ^ 1000 * L ^ (-(4 / 100 : ℝ)) * h ^ 4 *
        (1 + M8.radius L ^ 4 * Q) * δ) / ((M8.radius L ^ 2)⁻¹ / 2) +
        L ^ (-900 : ℝ) * h ^ 2 * (1 + M8.radius L ^ 4 * Q) / ((M8.radius L ^ 2)⁻¹ / 2)) * Q ^ 2 := by
    have := Real.rpow_pos_of_pos hL0 (-0.019 : ℝ)
    have := Real.rpow_pos_of_pos hL0 (-(4 / 100 : ℝ))
    have := Real.rpow_pos_of_pos hL0 (-900 : ℝ)
    have : 0 ≤ 1 + M8.radius L ^ 4 * Q := by positivity
    positivity
  exact hv.trans ((mul_le_mul_of_nonneg_left hw hB).trans (num_row hL hC hk hh hQ1 hQ hδ hδh hkL))

end QD.M8Tail
