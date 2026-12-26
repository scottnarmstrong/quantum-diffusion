module

public import QD.Statements.M8.M8O11Claim
public import QD.Statements.M1.Stability
public import QD.Proofs.M8PersistClaim.Clauses
public import QD.Proofs.M8PersistClaim.Tests
public import QD.Lib.M8Lengths
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.CubeBox

/-!
# (8.11) strictly at the reached sides (proof of Lemma 13.9, §13.5)

"Every quantity in the stopping rule stays strictly below its threshold, including that in (8.11)." `M8O11Claim` with
`θ = 3^{-2q_*}/200` bounds the left side by `θ h² Im g_{s₀,y}` at every reached side in the range `h̃ ≤ h ℓ_in^{10⁻⁸}`, outside
an event of small `P'`-probability; `jumpWeightedStrict_of_bound` gives (8.11) strictly (`Im g_{s₀} > 0` by Proposition 5.1).
Outside the range the clause holds vacuously.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8PersistClaim

/-- The height of the parameter `z_j` is `η_j`. -/
lemma param_im (E ℓ : ℝ) (j : ℕ) : (M8.param E ℓ j).im = M8.eta ℓ j := by
  simp [M8.param]

/-- (8.11) strictly at reached sides, from `M8O11Claim` with `θ = 3^{-2q_*}/200`. -/
theorem weighted_step (hO11 : QD.M8O11Claim.Stmt) (hstab : QD.Stability.Stmt) : Shape badWeighted := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μm, hμm, hμm', k⟩ := hO11 cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μm, hμm, hμm', fun μ hμ hμle => ?_⟩
  obtain ⟨n, hn, hn', l⟩ := k μ hμ hμle
  refine ⟨n, hn, hn', fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨q₀, r⟩ := l μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨q₀, fun qStar hq qin cbox hcbox Cgrid hCgrid ε hε => ?_⟩
  have h3 : 0 < (3 : ℝ) ^ (-(2 * (qStar : ℝ))) := by positivity
  have hθ0 : 0 < (3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 200 := by positivity
  have hθ : (3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 200 < (3 : ℝ) ^ (-(2 * (qStar : ℝ))) / 100 := by linarith
  obtain ⟨M₀, u⟩ := r qStar hq qin cbox hcbox Cgrid hCgrid _ hθ0 ε hε
  refine ⟨max M₀ 1, fun M hM Θ ℓ hset hcell E hE Λ inst hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  intro S 𝒬 ℓin sFin Ω mΩ P ℱ W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have e := u M ((le_max_left _ _).trans hM) Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord Ω mΩ P ℱ
    W hW sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hY hrule
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  obtain ⟨h1, -, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hℓin : 1 ≤ ℓin := le_trans (Real.one_le_rpow hMr (by positivity)) h1
  have hℓ2 : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ
    (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)).ne')
  have hs0 : 0 ≤ M8.startTime ℓin := QD.Lib.M8Stretch.startTime_nonneg hℓin
  have hs1 : M8.startTime ℓin ≤ 1 := by
    have : 0 < ℓin ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    rw [M8.startTime]
    linarith
  refine le_trans (measure_mono fun ω hω => ?_) e
  obtain ⟨t, ht0, htF, side, hR, j, hj, g, hg, hng⟩ := hω
  have hRL : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qStar (fun s => hermitianBM S What s.toNNReal ω)
      (Ytilde ω) (g₀ ω) t := by
    cases side
    · exact hR
    · exact hR.1
  obtain ⟨-, hpos, -⟩ := hstab cstar hc0 hc1 Λ hbox c hc hdeg M (by omega) _
    (QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω) _ hs0 hs1
  have hgpos : ∀ y, 0 < (g₀ ω j y).im := (hpos _ _ (hRL.2.1 j hj)).2.1
  have hτ : 0 < 1 - t := by
    have : t ≤ 1 - ℓ ^ (-2 : ℝ) := htF
    linarith
  have hη : 0 ≤ M8.eta ℓ j := by
    rw [M8.eta]
    positivity
  have he8 : (10 : ℝ) ^ (-8 : ℤ) = 1 / 10 ^ 8 := by norm_num
  beta_reduce at hng
  unfold WeightedClauses at hng
  rw [param_im] at hng
  refine ⟨t, ht0, htF, side, hR, j, hj, ?_, g, hg, fun hb => hng ⟨?_, ?_⟩⟩
  · by_contra hp
    refine hng ⟨fun h => absurd h ?_, fun h => absurd h ?_⟩ <;> rwa [he8] at hp
  · refine jumpWeightedStrict_of_bound hθ hτ hη hgpos fun k hk1 hk2 y => ?_
    exact hb _ (Set.mem_insert _ _) k hk1 hk2 y
  · refine jumpWeightedStrict_of_bound hθ hτ hη hgpos fun k hk1 hk2 y => ?_
    exact hb _ (Set.mem_insert_of_mem _ rfl) k hk1 hk2 y

end QD.M8PersistClaim
