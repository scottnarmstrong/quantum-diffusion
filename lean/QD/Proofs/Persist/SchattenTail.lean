module

public import QD.Statements.M2.M2Schatten
public import QD.Proofs.Persist.TestTail
public import QD.Proofs.Persist.ItoZero

/-!
# Persistence: the tail bound for the squared Schatten norm on one piece

Proposition 8.11 ("For the Schatten test this holds by the integrated form of (6.23)") and
  (Step 4). For a matrix process `Z_t = Z_a + (N_t - N_a) + ∫_a^t D_Z` on a piece `[a, b]` up to a stopping time `σ`, the
integrated inequality (iii) of Lemma 6.7 gives `F(Z_t) ≤ F(Z_a) + N_F(t) + ∫_a^t (DF(Z)[D_Z] + C q max(…))`,
`F = ‖·‖²_{2q}`, with `N_F(a) = 0` (`QD.Persist.itoIntegral_eq_zero_at`). The right side `X` is an Itô process with
`X_a = F(Z_a)`, so `QD.Persist.test_tail` applies to it: given the drift bound for `DF(Z)[D_Z] + C q max(…)` and the variance
bound for the noise coefficients `DF(Z)[B_ι]` strictly before `σ`, outside conditional probability `2 exp(-x²/(16V))` the squared
Schatten norm satisfies the damped comparison at every `t ≤ σ` of the piece.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

/-- **The tail bound for the squared Schatten norm on one piece.** -/
theorem schatten_tail (hS : QD.M2Schatten.Stmt) (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
    ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : κ → ℝ≥0 → Ω → ℝ}, IsBrownianFamily P ℱ W →
    ∀ {σ : Ω → WithTop ℝ≥0}, IsStoppingTime ℱ σ → ∀ {a b : ℝ≥0}, a ≤ b →
    ∀ {Z N DZ : ℝ≥0 → Ω → (m → n → ℂ)} {B : κ → ℝ≥0 → Ω → Matrix m n ℂ},
      IsStronglyProgressive ℱ Z → IsItoIntegral P ℱ W (fun i t ω => (B i t ω : m → n → ℂ)) N →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume a t) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ σ ω →
        Z t ω = Z a ω + (N t ω - N a ω) + timeIntegral (fun s => DZ s ω) a t) →
    let F : (m → n → ℂ) → ℝ := QD.M2Schatten.sqSchatten q
    let D : ℝ≥0 → Ω → ℝ := fun s ω => fderiv ℝ F (Z s ω) (DZ s ω) +
      C * q * max (schattenNorm q (∑ i, (B i s ω)ᴴ * B i s ω)) (schattenNorm q (∑ i, B i s ω * (B i s ω)ᴴ))
    ∀ {ξ r e v : ℝ → ℝ} {cf V x : ℝ} {c : Ω → ℝ}, Measurable[ℱ a] c → (∀ ω, 0 < c ω) →
      (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) → (∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) → ContinuousOn r (Icc (a : ℝ) b) →
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) →
      0 ≤ cf → IntervalIntegrable e volume a b →
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ ω → D s ω ≤ c ω * ξ s * (cf * r s + e s)) →
      IntervalIntegrable v volume a b → (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) → ∫ s in (a : ℝ)..b, v s ≤ V → 0 < V →
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ ω →
        ∑ i, fderiv ℝ F (Z s ω) (B i s ω : m → n → ℂ) ^ 2 ≤ (c ω * ξ s) ^ 2 * v s) →
      0 < x → 16 * V ≤ x ^ 2 → ∀ {A : Set Ω}, MeasurableSet[ℱ a] A →
      P (A ∩ {ω | ∃ t : ℝ≥0, a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω ∧
          F (Z a ω) + cf * (c ω * ξ t - c ω * ξ a) + c ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
            2 * x * (c ω * ξ t) < F (Z t ω)}) ≤
        ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  obtain ⟨C, hC, hS⟩ := hS
  refine ⟨C, hC, fun q hq m n _ _ _ _ Ω κ mΩ _ P ℱ W hW σ hσ a b hab Z N DZ B hZ hN hDZ hdec => ?_⟩
  intro F D ξ r e v cf V x c hc hc0 hξ0 hr0 hr hrate hcf he hDle hv hv0 hV hV0 hvar hx0 hx A hA
  let σ' : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (b : WithTop ℝ≥0)
  have hσ' : IsStoppingTime ℱ σ' := hσ.min_const b
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → (t : WithTop ℝ≥0) ≤ σ' ω →
      Z t ω = Z a ω + (N t ω - N a ω) + timeIntegral (fun s => DZ s ω) a t := by
    filter_upwards [hdec] with ω hω t h1 h2
    exact hω t h1 (WithTop.coe_le_coe.1 (h2.trans (min_le_right _ _))) (h2.trans (min_le_left _ _))
  obtain ⟨-, NF, hNF, hineq⟩ := (hS q hq m n).2.2 Ω mΩ P ℱ κ W hW a σ' hσ' Z N DZ B hZ hN hDZ hdec'
  -- the integrand of `N_F` and `N_F(a) = 0`
  let β : κ → ℝ≥0 → Ω → ℝ := fun i s ω => {ω' | a ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ' ω'}.indicator
    (fun ω' => fderiv ℝ F (Z s ω') (B i s ω' : m → n → ℂ)) ω
  have hNF' : IsItoIntegral P ℱ W β NF := hNF
  have hNa : ∀ᵐ ω ∂P, NF a ω = 0 :=
    itoIntegral_eq_zero_at hEx hW hNF' fun i s ω hs => indicator_of_notMem (fun h => (not_le.2 hs) h.1) _
  -- the upper process
  let X : ℝ≥0 → Ω → ℝ := fun t ω => F (Z a ω) + NF t ω + timeIntegral (fun s => D s ω) a t
  have hXa : ∀ᵐ ω ∂P, X a ω = F (Z a ω) := by
    filter_upwards [hNa] with ω hω
    simp only [X, hω, timeIntegral, intervalIntegral.integral_same, add_zero]
  have hdecX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → t ≤ b → (t : WithTop ℝ≥0) ≤ σ' ω →
      X t ω = X a ω + NF t ω + timeIntegral (fun s => D s ω) a t := by
    filter_upwards [hXa] with ω hω t _ _ _
    rw [hω]
  have hβ0 : ∀ᵐ ω ∂P, ∀ i (s : ℝ≥0), σ' ω < (s : WithTop ℝ≥0) → β i s ω = 0 :=
    Filter.Eventually.of_forall fun ω i s hs => indicator_of_notMem (fun h => (not_le.2 hs) h.2) _
  have hDle' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a < s → s < b → (s : WithTop ℝ≥0) < σ' ω →
      D s ω ≤ c ω * ξ s * (cf * r s + e s) := by
    filter_upwards [hDle] with ω hω s h1 h2 h3
    exact hω s h1 h2 (lt_of_lt_of_le h3 (min_le_left _ _))
  have hvar' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, a ≤ s → s ≤ b → (s : WithTop ℝ≥0) < σ' ω →
      ∑ i, β i s ω ^ 2 ≤ (c ω * ξ s) ^ 2 * v s := by
    filter_upwards [hvar] with ω hω s h1 h2 h3
    have hmem : ω ∈ {ω' | a ≤ s ∧ (s : WithTop ℝ≥0) ≤ σ' ω'} := ⟨h1, h3.le⟩
    simp only [β, indicator_of_mem hmem]
    exact hω s h1 h2 (lt_of_lt_of_le h3 (min_le_left _ _))
  have key := test_tail hMax hEx hW hσ' hab hNF' hβ0 hdecX hc hc0 hξ0 hr0 hr hrate hcf he hDle' hv hv0 hV hV0 hvar'
    hx0 hx hA
  refine le_trans (measure_mono_ae ?_) key
  filter_upwards [hXa, hineq] with ω hXω hω
  rintro ⟨hωA, t, h1, h2, h3, hbad⟩
  have h3' : (t : WithTop ℝ≥0) ≤ σ' ω := le_min h3 (WithTop.coe_le_coe.2 h2)
  refine ⟨hωA, t, h1, h2, h3', ?_⟩
  have hle := (hω t h1 h3').2
  rw [hXω]
  exact lt_of_lt_of_le hbad hle

end QD.Persist
