module

public import QD.Proofs.Persist.TailStop
public import QD.Proofs.Persist.Damping

/-!
# Persistence, Steps 2 and 4 for one test on one piece: damping and the martingale tail

Proposition 8.11 ((8.32)) and (Step 4). On a piece `[a, b]` without corrections, an
unnormalized test `X = ΞY` with normalization `Ξ_t = c ξ(t)` (`c > 0` known at `a`, `ξ` deterministic, growing at least at the
continuous rate `r ≥ 0`) has the Itô form `X_t = X_a + N_t + ∫_a^t D` up to the stopping time `σ` (Lean's integral; when `D` is not
integrable it is `0` and the bound below is immediate), where `N` is an Itô integral whose
integrand vanishes after `σ`. If the drift satisfies `D ≤ Ξ (c_f r + e)` and the integrand of `N` has variance at most `Ξ² v`
strictly before `σ`, then outside an event of conditional probability at most `2 exp(-x²/(16V))` (`∫ v ≤ V`), at every
`t ∈ [a, b]` with `t ≤ σ`,
`X_t ≤ X_a + c_f (Ξ_t - Ξ_a) + Ξ_t ∫_a^t e₊ + 2x Ξ_t`,
that is `Y_t ≤ (Ξ_a/Ξ_t) Y_a + c_f (1 - Ξ_a/Ξ_t) + ∫_a^t e₊ + 2x` after division by `Ξ_t`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace QD.Persist

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **One test on one piece: integration with damping and the martingale tail.** -/
theorem test_tail (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) {a b : ℝ≥0} (hab : a ≤ b)
    {X N D : ℝ≥0 → Ω → ℝ} {β : κ → ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W β N)
    (hβ0 : ∀ᵐ ω ∂P, ∀ i (s : ℝ≥0), σ ω < (s : WithTop ℝ≥0) → β i s ω = 0)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ σ ω →
      X t ω = X a ω + N t ω + timeIntegral (fun s => D s ω) a t)
    {ξ r e v : ℝ → ℝ} {cf V x : ℝ} {c : Ω → ℝ} (hc : Measurable[ℱ a] c) (hc0 : ∀ ω, 0 < c ω)
    (hξ0 : ∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) (hr0 : ∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) (hr : ContinuousOn r (Icc (a : ℝ) b))
    (hrate : ∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁))
    (hcf : 0 ≤ cf) (he : IntervalIntegrable e volume a b)
    (hDle : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω →
      D s ω ≤ c ω * ξ s * (cf * r s + e s))
    (hv : IntervalIntegrable v volume a b) (hv0 : ∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) (hV : ∫ s in (a : ℝ)..b, v s ≤ V)
    (hV0 : 0 < V)
    (hvar : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
      ∑ i, β i s ω ^ 2 ≤ (c ω * ξ s) ^ 2 * v s)
    (hx0 : 0 < x) (hx : 16 * V ≤ x ^ 2) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
        X a ω + cf * (c ω * ξ t - c ω * ξ a) + c ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) + 2 * x * (c ω * ξ t) <
          X t ω}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  have hmono : MonotoneOn ξ (Icc (a : ℝ) b) := monotoneOn_of_rate hr0 hξ0 hrate
  have key := tail_peel_stopped hMax hEx hW hN hσ hβ0 hab (hξ0 a ⟨le_rfl, hab'⟩) hmono hv hv0 hV hV0 hc hc0 hvar hx0 hx hA
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [hdec, hDle] with ω hd hDω
  rintro ⟨hωA, t, h1, h2, h3, hbad⟩
  refine ⟨hωA, t, h1, h2, ?_⟩
  have hX := hd t h1 h2 h3
  have hXa := hd a le_rfl hab ((WithTop.coe_le_coe.2 h1).trans h3)
  have hNa : N a ω = 0 := by
    simp only [timeIntegral, intervalIntegral.integral_same, add_zero] at hXa
    linarith
  have ht1 : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 h1
  have ht2 : (t : ℝ) ≤ b := NNReal.coe_le_coe.2 h2
  have hsub : Icc (a : ℝ) t ⊆ Icc (a : ℝ) b := Icc_subset_Icc le_rfl ht2
  have hΞ : ∀ s ∈ Icc (a : ℝ) t, 0 < c ω * ξ s := fun s hs => mul_pos (hc0 ω) (hξ0 s (hsub hs))
  have hrate' : ∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t →
      ∫ s in t₁..t₂, r s ≤ Real.log (c ω * ξ t₂) - Real.log (c ω * ξ t₁) := by
    intro t₁ t₂ ha h12 h2t
    have hp1 := hξ0 t₁ ⟨ha, h12.trans (h2t.trans ht2)⟩
    have hp2 := hξ0 t₂ ⟨ha.trans h12, h2t.trans ht2⟩
    rw [Real.log_mul (hc0 ω).ne' hp1.ne', Real.log_mul (hc0 ω).ne' hp2.ne']
    have := hrate t₁ t₂ ha h12 (h2t.trans ht2)
    linarith
  have he' : IntervalIntegrable e volume a t :=
    he.mono_set (by rw [uIcc_of_le ht1, uIcc_of_le hab']; exact hsub)
  have hDle' : ∀ s ∈ Ioo (a : ℝ) t, D s.toNNReal ω ≤ c ω * ξ s * (cf * r s + e s) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := (a.2).trans hs.1.le
    have hlt1 : a < s.toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hs.1
    have hlt2 : s.toNNReal < t := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; exact hs.2
    have h := hDω s.toNNReal hlt1 (lt_of_lt_of_le hlt2 h2) ((WithTop.coe_lt_coe.2 hlt2).trans_le h3)
    rwa [Real.coe_toNNReal _ hs0] at h
  have hX' : X t ω = X a ω + (∫ s in (a : ℝ)..t, D s.toNNReal ω) + N t ω := by
    rw [hX]
    simp only [timeIntegral]
    ring
  rw [hNa, sub_zero]
  have hNt : 2 * x * (c ω * ξ t) < N t ω := by
    by_cases hint : IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume a t
    · have hdl := damped_le (Ξ := fun s => c ω * ξ s) (D := fun s : ℝ => D s.toNNReal ω) ht1 hcf
        (fun s hs => hr0 s (hsub hs)) (hr.mono hsub) hΞ hrate' he' hint hDle' hX'
      linarith
    · -- a drift that is not integrable has integral `0` in Lean; the bound then holds with room to spare
      rw [intervalIntegral.integral_undef hint, add_zero] at hX'
      have hmono : ξ a ≤ ξ t := monotoneOn_of_rate hr0 hξ0 hrate ⟨le_rfl, hab'⟩ ⟨ht1, ht2⟩ ht1
      have h1' : 0 ≤ cf * (c ω * ξ t - c ω * ξ a) :=
        mul_nonneg hcf (by nlinarith [hc0 ω])
      have h2' : 0 ≤ c ω * ξ t * ∫ s in (a : ℝ)..t, max (e s) 0 :=
        mul_nonneg (hΞ t ⟨ht1, le_rfl⟩).le (intervalIntegral.integral_nonneg ht1 fun s _ => le_max_right _ _)
      linarith
  exact hNt.trans_le (le_abs_self _)

end QD.Persist
