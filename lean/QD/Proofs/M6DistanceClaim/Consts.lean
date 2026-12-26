module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `M6DistanceClaim`: the size conditions on `M`

From some `M₀` on, `θ = M^{-0.49}` and `M^{-0.516}` are small enough for the neighborhood of Proposition 5.9, the hypotheses
of Corollary 5.12, `Im g > 0` and the uniqueness of the trace field at time zero.
-/

public section

open Filter Topology

namespace QD.M6DistanceClaim

/-- `M^{-0.49}` and `M^{-0.516}` are eventually below any `ε > 0`. -/
lemma exists_small {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → (M : ℝ) ^ (-0.49 : ℝ) ≤ ε ∧ (M : ℝ) ^ (-0.516 : ℝ) ≤ ε := by
  have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.49)).comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds hε)
  have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.516)).comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds hε)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((h1.and h2).and (eventually_ge_atTop 1))
  exact ⟨max M₀ 1, le_max_right _ _, fun M hM => (hM₀ M ((le_max_left _ _).trans hM)).1⟩

/-- The size conditions. -/
lemma small_conds {R₀ CqR κ c₀ CT cT : ℝ} (hR₀ : 0 < R₀) (hCqR : 0 ≤ CqR) (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hcT : 0 < cT) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 ∧
      (M : ℝ) ^ (-0.49 : ℝ) + CqR * (M : ℝ) ^ (-0.516 : ℝ) ≤ R₀ ∧ (M : ℝ) ^ (-0.49 : ℝ) < κ ∧
      (M : ℝ) ^ (-0.49 : ℝ) + (M : ℝ) ^ (-0.49 : ℝ) / κ ≤ c₀ ∧
      CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * (M : ℝ) ^ (-0.49 : ℝ))) < 1 := by
  set a := R₀ / 2
  set a' := R₀ / (2 * (CqR + 1))
  set k := κ / 2
  set e := c₀ / (1 + 1 / κ)
  set t := cT / (8 * CT ^ 2 + 8)
  have ha : 0 < a := by positivity
  have ha' : 0 < a' := by positivity
  have hk : 0 < k := by positivity
  have he : 0 < e := by positivity
  have ht : 0 < t := by positivity
  obtain ⟨M₀, hM₀1, hM₀⟩ := exists_small (lt_min (lt_min ha ha') (lt_min hk (lt_min he (lt_min ht one_pos))))
  refine ⟨M₀, hM₀1, fun M hM => ?_⟩
  obtain ⟨hθ, hP⟩ := hM₀ M hM
  set θ := (M : ℝ) ^ (-0.49 : ℝ)
  set P := (M : ℝ) ^ (-0.516 : ℝ)
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hθa : θ ≤ a := hθ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hPa : P ≤ a' := hP.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθk : θ ≤ k := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθe : θ ≤ e := hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθt : θ ≤ t :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hθ1 : θ ≤ 1 :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hadef : a = R₀ / 2 := rfl
  have hkdef : k = κ / 2 := rfl
  refine ⟨hθ1, ?_, by linarith, ?_, ?_⟩
  · have h1 : CqR * P ≤ CqR * a' := mul_le_mul_of_nonneg_left hPa hCqR
    have h2 : CqR * a' ≤ R₀ / 2 := by
      have : CqR * a' = R₀ / 2 * (CqR / (CqR + 1)) := by
        simp only [a']
        field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
    linarith
  · have : θ + θ / κ = θ * (1 + 1 / κ) := by ring
    rw [this]
    have h1 : 0 < 1 + 1 / κ := by positivity
    calc θ * (1 + 1 / κ) ≤ e * (1 + 1 / κ) := mul_le_mul_of_nonneg_right hθe h1.le
      _ = c₀ := div_mul_cancel₀ _ h1.ne'
  · have e1 : CT * ((1 - 0) ^ 2 * CT * (2 / cT) * (2 * θ)) = 4 * CT ^ 2 / cT * θ := by
      field_simp
      ring
    rw [e1]
    have h4 : 0 ≤ 4 * CT ^ 2 / cT := by positivity
    calc 4 * CT ^ 2 / cT * θ ≤ 4 * CT ^ 2 / cT * t := mul_le_mul_of_nonneg_left hθt h4
      _ = 4 * CT ^ 2 / (8 * CT ^ 2 + 8) := by
          simp only [t]
          field_simp
      _ < 1 := by
          rw [div_lt_one (by positivity)]
          nlinarith [sq_nonneg CT]

end QD.M6DistanceClaim
