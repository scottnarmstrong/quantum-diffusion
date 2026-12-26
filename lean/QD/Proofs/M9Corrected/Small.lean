module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One smallness constant for Lemma 14.16

Every threshold of the proof is met once the bounds `𝖺_{j-1}`, `𝖾_{j-1}`, `M^{-0.43}`,
`J_-^{-90}` and `J_-^{-0.1}` (times the constants) are small. One constant `T` collects the requirements, and the basic
quantities are taken at most `η = v₀ T / 8`, `v₀ = √(4 - A²)/2`.
-/

@[expose] public section

namespace QD.M9Corrected

/-- The facts of the smallness constant `T`, a minimum of the requirements. -/
lemma T_facts {c₀r Cr ε₀ K μ₀s μ₀r δε ε Cdist c₀ : ℝ} (hc₀r : 0 < c₀r) (hCr : 0 < Cr) (hε₀ : 0 < ε₀) (hK : 0 < K)
    (hμs : 0 < μ₀s) (hμr : 0 < μ₀r) (hδε : 0 < δε) (hε : 0 < ε) (hCd : 0 < Cdist) (hc₀ : 0 < c₀) :
    ∃ T : ℝ, 0 < T ∧ T ≤ c₀r ∧ Cr * T ≤ 1 ∧ T ≤ ε₀ ∧ T ≤ K / 32 ∧ T ≤ 1 / 4 ∧ T ≤ μ₀s ∧ T ≤ μ₀r ∧ T ≤ δε ∧
      (2 * Cdist + 1) * T ≤ ε ∧ T ≤ c₀ := by
  set T := min (min (min c₀r (1 / (Cr + 1))) (min ε₀ (K / 32)))
    (min (min (1 / 4) μ₀s) (min (min μ₀r δε) (min (ε / (2 * Cdist + 1)) c₀))) with hT
  have hCr1 : 0 < Cr + 1 := by linarith
  have hCd1 : 0 < 2 * Cdist + 1 := by linarith
  have h0 : 0 < T := lt_min (lt_min (lt_min hc₀r (by positivity)) (lt_min hε₀ (by positivity)))
    (lt_min (lt_min (by norm_num) hμs) (lt_min (lt_min hμr hδε) (lt_min (by positivity) hc₀)))
  have hA : T ≤ min (min c₀r (1 / (Cr + 1))) (min ε₀ (K / 32)) := min_le_left _ _
  have hB : T ≤ min (min (1 / 4) μ₀s) (min (min μ₀r δε) (min (ε / (2 * Cdist + 1)) c₀)) := min_le_right _ _
  have h1 : T ≤ c₀r := hA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : T ≤ 1 / (Cr + 1) := hA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : T ≤ ε₀ := hA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : T ≤ K / 32 := hA.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h5 : T ≤ 1 / 4 := hB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h6 : T ≤ μ₀s := hB.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h7 : T ≤ μ₀r := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h8 : T ≤ δε := hB.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h9 : T ≤ ε / (2 * Cdist + 1) :=
    hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h10 : T ≤ c₀ := hB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨T, h0, h1, ?_, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  · rw [le_div_iff₀ hCr1] at h2
    nlinarith
  · rw [le_div_iff₀ hCd1] at h9
    linarith

/-- **The thresholds from the smallness of the basic quantities.** `a = 𝖺_{j-1}`, `e = 𝖾_{j-1}`, `σ = M^{-0.43}`,
`d₉₀ = J_-^{-90}`, `d₁ = J_-^{-0.1}`. -/
lemma small_facts {v₀ T c₀r Cr ε₀ K μ₀s μ₀r δε ε Cdist c₀ C a e σ d₉₀ d₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : v₀ ≤ 1)
    (hT0 : 0 < T) (hT1 : T ≤ c₀r) (hT2 : Cr * T ≤ 1) (hT3 : T ≤ ε₀) (hT4 : T ≤ K / 32) (hT5 : T ≤ 1 / 4) (hT6 : T ≤ μ₀s)
    (hT7 : T ≤ μ₀r) (hT8 : T ≤ δε) (hT9 : (2 * Cdist + 1) * T ≤ ε) (hT10 : T ≤ c₀) (hK : 0 < K) (hCr : 0 < Cr)
    (hCd : 0 < Cdist) (hσ0 : 0 < σ) (hd₉₀ : 0 < d₉₀)
    (ha : a ≤ v₀ * T / 8) (he : e ≤ v₀ * T / 8) (hσ : σ ≤ v₀ * T / 8) (hd₉₀η : d₉₀ ≤ v₀ * T / 8)
    (hd₁ : 4 * d₁ ≤ v₀ * T / 8) (hCd₁ : C * d₁ ≤ v₀ * T / 8) :
    let μr := max (max (a + d₉₀) (σ + d₉₀)) (e + d₉₀)
    a / v₀ ≤ 1 / 2 ∧ e + a / v₀ ≤ c₀r ∧ Cr * (e + a / v₀) ≤ 1 ∧ e + a / v₀ ≤ ε₀ ∧ σ * (16 / K) ≤ 1 / 2 ∧ σ ≤ 1 ∧
      a ≤ ε₀ ∧ e ≤ ε₀ ∧ σ ≤ ε₀ ∧ a / v₀ < 1 ∧
      a + d₉₀ ≤ μ₀s ∧ σ + d₉₀ ≤ μ₀s ∧ e + d₉₀ ≤ μ₀s ∧ 1 / 5 + d₉₀ ≤ 1 / 4 ∧
      0 < μr ∧ μr ≤ μ₀r ∧ μr ≤ δε ∧ μr ≤ 1 ∧ Cdist * μr + C * d₁ ≤ ε ∧
      (a + 4 * d₁) / v₀ ≤ c₀ ∧ (a + 4 * d₁) / v₀ ≤ 1 / 2 ∧ e + d₉₀ + C * d₁ ≤ 1 := by
  intro μr
  have hη : v₀ * T / 8 ≤ T / 8 := by nlinarith
  have hη0 : 0 < v₀ * T / 8 := by positivity
  have hdiv : ∀ x, x ≤ v₀ * T / 8 → x / v₀ ≤ T / 8 := fun x hx => by
    rw [div_le_iff₀ hv₀]
    linarith
  have ha' := hdiv a ha
  have h4d : (a + 4 * d₁) / v₀ ≤ T / 4 := by
    rw [div_le_iff₀ hv₀]
    linarith
  have hμr : μr ≤ 2 * (v₀ * T / 8) := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hμr0 : 0 < μr := lt_of_lt_of_le (by linarith) (le_max_right (a + d₉₀) (σ + d₉₀) |>.trans (le_max_left _ _))
  have hσK : σ * (16 / K) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hK]
    linarith
  refine ⟨by linarith, by linarith, ?_, by linarith, hσK, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, hμr0, by linarith, by linarith, by linarith, ?_,
    by linarith, by linarith, by linarith⟩
  · have : e + a / v₀ ≤ T / 4 := by linarith
    nlinarith
  · have h1 : Cdist * μr ≤ Cdist * (2 * (v₀ * T / 8)) := mul_le_mul_of_nonneg_left hμr hCd.le
    nlinarith

/-- **The numerical hypotheses of `final`.** -/
lemma final_numerics {e d₉₀ d₁ C Cg Cdist Ccor ℓJ Jγ Jq J4 μr θ : ℝ} (hCcor : Ccor = 5 + 2 * C + 12 * Cg + Cdist)
    (hC : 0 ≤ C) (hCg : 0 < Cg) (hCd : 0 < Cdist) (hd : d₉₀ ≤ d₁) (hd₉₀ : 0 ≤ d₉₀) (hd₁ : 0 ≤ d₁)
    (he : 0 ≤ e) (hℓ0 : 0 ≤ ℓJ) (hℓ : ℓJ ≤ 6 * J4) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hu : e + d₉₀ + C * d₁ ≤ 1)
    (hJγ : 0 ≤ Jγ) (hJq : 0 ≤ Jq) (hμr : μr ≤ 1) :
    e + d₉₀ + C * d₁ + Cg * ℓJ * (2 * θ) * (1 + (e + d₉₀ + C * d₁)) ≤ e + Ccor * (d₁ + J4) ∧
      2 * (C * d₁) + (Jγ + d₉₀) ≤ Ccor * (Jγ + d₁) ∧
      Cdist * Jq * μr + C * d₁ ≤ Ccor * (Jq + d₁) := by
  have hu0 : 0 ≤ e + d₉₀ + C * d₁ := by positivity
  have hJ40 : 0 ≤ J4 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Cg * ℓJ * (2 * θ) * (1 + (e + d₉₀ + C * d₁)) ≤ Cg * (6 * J4) * 1 * 2 := by
      have hθ2 : 2 * θ ≤ 1 := by linarith
      have h2 : 0 ≤ 2 * θ := by linarith
      gcongr
      linarith
    subst hCcor
    nlinarith
  · subst hCcor
    nlinarith
  · have h1 : Cdist * Jq * μr ≤ Cdist * Jq := by
      have := mul_le_mul_of_nonneg_left hμr (mul_nonneg hCd.le hJq)
      linarith
    subst hCcor
    nlinarith

end QD.M9Corrected
