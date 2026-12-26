module

public import QD.Proofs.M8Tail.RowGronwall
public import QD.Proofs.M8Tail.GlueDet

/-!
# Grönwall stretch by stretch, with the jumps (proof of Lemma 13.9)

"Apply Gronwall's inequality to the integral form of (13.23) in the maximum norm after division by `Im g_{s₀}`, including the
jumps in the inhomogeneous term. The factor is at most `(h̃(s')/h̃(s₁))⁴`."

Deterministic, one sample. Instead of one function with jumps we run `row_gronwall` on each continuous stretch and carry the
bound across the corrections; the factors `((1 - a)/(1 - b))²` multiply, so the result is the same.

* `stretch_step`: on `[a, b]`, `b < 1`, `Δ` continuous, `|Δ_a| ≤ mw` and `|Δ_t - Δ_a - ∫_a^t AΔ| ≤ ew` give
  `|Δ_t| ≤ (m + e)((1 - a)/(1 - t))²w`.
* `row_chain`: cut times `c₀ ≤ … ≤ c_k < 1`, a continuous `Δᵢ` on each `[cᵢ, cᵢ₊₁]` with error `eᵢ`, start values `Dᵢ = Δᵢ(cᵢ)`,
  `D₀ = 0`, the Ward rate of `Aᵢ` on each stretch, and jumps `|Dᵢ₊₁ - Δᵢ(cᵢ₊₁)| ≤ jᵢw` give `|Dᵢ| ≤ (∑_{i'<i}(e_{i'} + j_{i'}))((1 - c₀)/(1 - cᵢ))²w`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ]

/-- The Grönwall factor `((1 - a)/(1 - b))²` is at least `1` for `a ≤ b < 1`. -/
lemma one_le_factor {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : 1 ≤ ((1 - a) / (1 - b)) ^ 2 :=
  one_le_pow₀ ((one_le_div (by linarith)).2 (by linarith))

/-- The Grönwall factors multiply. -/
lemma factor_mul {a b c : ℝ} (hb : b < 1) (hc : c < 1) :
    ((1 - a) / (1 - b)) ^ 2 * ((1 - b) / (1 - c)) ^ 2 = ((1 - a) / (1 - c)) ^ 2 := by
  have h1 : 1 - b ≠ 0 := by linarith
  have h2 : 1 - c ≠ 0 := by linarith
  field_simp

/-- **Grönwall on one stretch.** -/
theorem stretch_step {Δ : ℝ → σ → ℂ} {A : ℝ → Matrix σ σ ℂ} {w : σ → ℝ} (hw : ∀ y, 0 < w y) {a b m e : ℝ}
    (hab : a ≤ b) (hb : b < 1) (hm : 0 ≤ m) (he : 0 ≤ e) (hΔ : ContinuousOn Δ (Set.Icc a b))
    (hAΔ : IntervalIntegrable (fun s => A s *ᵥ Δ s) volume a b) (h0 : ∀ y, ‖Δ a y‖ ≤ m * w y)
    (hE : ∀ t ∈ Set.Icc a b, ∀ y, ‖(Δ t - Δ a - ∫ s in a..t, A s *ᵥ Δ s) y‖ ≤ e * w y)
    (hA : ∀ s ∈ Set.Icc a b, ∀ y, ∑ x, ‖A s y x‖ * w x ≤ 2 / (1 - s) * w y) :
    ∀ t ∈ Set.Icc a b, ∀ y, ‖Δ t y‖ ≤ (m + e) * ((1 - a) / (1 - t)) ^ 2 * w y := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΔ
  have hB : ∀ s ∈ Set.Icc a b, ∀ y, ‖Δ s y‖ ≤ (C * ∑ x, (w x)⁻¹) * w y := by
    intro s hs y
    have h1 : ‖Δ s y‖ ≤ C := (norm_le_pi_norm (Δ s) y).trans (hC s hs)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
    have h2 : (w y)⁻¹ ≤ ∑ x, (w x)⁻¹ :=
      Finset.single_le_sum (f := fun x => (w x)⁻¹) (fun x _ => (inv_pos.2 (hw x)).le) (Finset.mem_univ y)
    calc ‖Δ s y‖ ≤ C * ((w y)⁻¹ * w y) := by rw [inv_mul_cancel₀ (hw y).ne', mul_one]; exact h1
      _ ≤ C * ((∑ x, (w x)⁻¹) * w y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hw y).le) hC0
      _ = (C * ∑ x, (w x)⁻¹) * w y := by ring
  refine row_gronwall hw (add_nonneg hm he) (lt_of_le_of_lt le_rfl hb) (hΔ.intervalIntegrable_of_Icc hab) hAΔ hB
    (F := fun t => Δ t - ∫ s in a..t, A s *ᵥ Δ s) (fun t _ => by abel) ?_ hA
  intro t ht y
  have h := hE t ht y
  have e1 : (Δ t - ∫ s in a..t, A s *ᵥ Δ s) y = Δ a y + (Δ t - Δ a - ∫ s in a..t, A s *ᵥ Δ s) y := by
    simp only [Pi.sub_apply]
    ring
  rw [e1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h0 y) h)

/-- **The chain over the stretches.** -/
theorem row_chain {Δ : ℕ → ℝ → σ → ℂ} {A : ℕ → ℝ → Matrix σ σ ℂ} {w : σ → ℝ} (hw : ∀ y, 0 < w y) {c : ℕ → ℝ} {k : ℕ}
    (hc : ∀ i < k, c i ≤ c (i + 1)) (hck : c k < 1) {e j : ℕ → ℝ} (he : ∀ i, 0 ≤ e i) (hj : ∀ i, 0 ≤ j i)
    {D : ℕ → σ → ℂ} (hD0 : D 0 = 0) (hstart : ∀ i < k, Δ i (c i) = D i)
    (hcont : ∀ i < k, ContinuousOn (Δ i) (Set.Icc (c i) (c (i + 1))))
    (hint : ∀ i < k, IntervalIntegrable (fun s => A i s *ᵥ Δ i s) volume (c i) (c (i + 1)))
    (hE : ∀ i < k, ∀ t ∈ Set.Icc (c i) (c (i + 1)), ∀ y,
      ‖(Δ i t - Δ i (c i) - ∫ s in c i..t, A i s *ᵥ Δ i s) y‖ ≤ e i * w y)
    (hJ : ∀ i < k, ∀ y, ‖D (i + 1) y - Δ i (c (i + 1)) y‖ ≤ j i * w y)
    (hA : ∀ i < k, ∀ s ∈ Set.Icc (c i) (c (i + 1)), ∀ y, ∑ x, ‖A i s y x‖ * w x ≤ 2 / (1 - s) * w y) :
    ∀ i ≤ k, ∀ y, ‖D i y‖ ≤ (∑ i' ∈ Finset.range i, (e i' + j i')) * ((1 - c 0) / (1 - c i)) ^ 2 * w y := by
  have hm : ∀ {i i'}, i ≤ i' → i' ≤ k → c i ≤ c i' := fun h h' => mono_of_succ hc h h'
  have hlt : ∀ i ≤ k, c i < 1 := fun i hi => (hm hi le_rfl).trans_lt hck
  have hS : ∀ i, 0 ≤ ∑ i' ∈ Finset.range i, (e i' + j i') := fun i =>
    Finset.sum_nonneg fun x _ => add_nonneg (he x) (hj x)
  intro i
  induction i with
  | zero =>
    intro _ y
    simp [hD0]
  | succ i ih =>
    intro hi y
    have hik : i < k := hi
    set m := (∑ i' ∈ Finset.range i, (e i' + j i')) * ((1 - c 0) / (1 - c i)) ^ 2 with hmd
    have hm0 : 0 ≤ m := mul_nonneg (hS i) (sq_nonneg _)
    have hstep := stretch_step hw (hc i hik) (hlt _ hi) hm0 (he i) (hcont i hik) (hint i hik)
      (fun y => by rw [hstart i hik]; exact ih hik.le y) (hE i hik) (hA i hik) (c (i + 1))
      ⟨hc i hik, le_rfl⟩ y
    have hf1 := one_le_factor (hm (Nat.zero_le i) hik.le) (hlt i hik.le)
    have hf2 := one_le_factor (hm (Nat.zero_le (i + 1)) hi) (hlt _ hi)
    have hmul := factor_mul (a := c 0) (hlt i hik.le) (hlt _ hi)
    set φ1 := ((1 - c 0) / (1 - c i)) ^ 2
    set φ2 := ((1 - c i) / (1 - c (i + 1))) ^ 2
    set φ := ((1 - c 0) / (1 - c (i + 1))) ^ 2
    have hφ2 : 0 ≤ φ2 := sq_nonneg _
    have hwy := (hw y).le
    have key : (m + e i) * φ2 * w y + j i * w y ≤
        (∑ i' ∈ Finset.range (i + 1), (e i' + j i')) * φ * w y := by
      rw [Finset.sum_range_succ, hmd]
      have h1 : e i * φ2 ≤ e i * φ := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hφ2 hf1) (he i)
      have h2 : j i ≤ j i * φ := le_mul_of_one_le_right (hj i) hf2
      have h3 : (∑ i' ∈ Finset.range i, (e i' + j i')) * φ1 * φ2 = (∑ i' ∈ Finset.range i, (e i' + j i')) * φ := by
        rw [mul_assoc, hmul]
      nlinarith
    calc ‖D (i + 1) y‖ ≤ ‖Δ i (c (i + 1)) y‖ + ‖D (i + 1) y - Δ i (c (i + 1)) y‖ := norm_le_insert' _ _
      _ ≤ (m + e i) * φ2 * w y + j i * w y := add_le_add hstep (hJ i hik y)
      _ ≤ _ := key

end QD.M8Tail
