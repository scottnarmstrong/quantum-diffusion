module

public import QD.Proofs.M8Distances.EBlocksSample
public import QD.Proofs.M8Distances.EAssembly
public import QD.Proofs.M8Distances.Step3KCorr
public import QD.Lib.RangeOne

/-!
# Lemma 13.8, the strict-bounds step, blocks: `StrictBlocks`

**`strictBlocks_holds`**: `StrictBlocks` from the inputs of `correction_jumps`. Constants: `μ_max`, `μ₀max`, `q*₀` of
`correction_jumps`; `M₀ = max(M₀^{jumps}, M₀(ℓ_in ≥ max(L₁, 28)), 1)` with `L₁` of `mul_kCorr_le_rpow` (`2K_corr ≤ ℓ_in`), so that
`ℓ_in^{-1000} < ℓ_in^{-0.02}/(2K_corr)` (`jump_lt_share`). At a correction time `s ≤ t` (reached at its right side, since `t⁺`
is), `correction_jumps` applies with `H₀ = Ĥ_{s₀}` (range one, `isRangeOne_sum_direction`), `H = H'_{s⁻}`, the rule's
`G, B, assign, xQ`, `Y' = ∫_{s_prev}^{s} Ḣ` (Hermitian of range one by `IsLawDrift`), `H'_{s⁺} = H'_{s⁻} + Ỹ'_s`; the left
upper solution is the rule's by uniqueness. Then `blocksLt_of_sample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal ComplexConjugate ComplexOrder

namespace QD.M8Distances

/-- The jumps `ℓ_in^{-1000}` are below the per-piece share `ℓ_in^{-0.02}/(2K_corr)` once `2K_corr ≤ ℓ_in`. -/
lemma jump_lt_share {L k : ℝ} (hL : 1 < L) (hk : 0 < k) (hK : 2 * k ≤ L) :
    L ^ (-1000 : ℝ) < L ^ (-0.02 : ℝ) / (2 * k) := by
  have hL0 : 0 < L := by linarith
  rw [lt_div_iff₀ (by positivity)]
  calc L ^ (-1000 : ℝ) * (2 * k) ≤ L ^ (-1000 : ℝ) * L := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = L ^ (-999 : ℝ) := by rw [← Real.rpow_add_one hL0.ne']; norm_num
    _ < L ^ (-0.02 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num)

/-- **Strict bounds, blocks.** -/
theorem strictBlocks_holds (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt) (hJump : QD.M8Jump.Stmt)
    (hStab : QD.Stability.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hLoc : QD.M3LocderivClaim.Stmt)
    (hXj : QD.M8XjumpClaim.Stmt) (hW : QD.WardPairClaim.Stmt) : StrictBlocks := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μ1, hμ1, hμ1', h1⟩ := correction_jumps hEnt hSums hJump hStab hFl hLoc hXj hW cstar hc0 hc1 a b ha hab hb Cpr
    hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μ1, hμ1, hμ1', fun μ hμ hμle => ?_⟩
  obtain ⟨ν, hν, hνμ, k⟩ := h1 μ hμ hμle
  refine ⟨ν, hν, hνμ, fun μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨Q, l⟩ := k μ₀ hμ₀ hμ₀le b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨Q, fun qStar hq qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨M1, m1⟩ := l qStar hq qin cbox hcbox Cgrid hCgrid
  obtain ⟨L₁, -, hL₁⟩ := mul_kCorr_le_rpow (C := 2) (Cvol := Cvol) (ε := 1) (by norm_num) hCvol.le one_pos
  obtain ⟨M2, hM2⟩ := exists_M0_ellIn (max L₁ 28)
  refine ⟨max (max M1 M2) 1, fun M hM Θ ℓ hset hk E hE Λ _ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord => ?_⟩
  have hM1 : M1 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2' : M2 ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMn : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hLbig := hM2 M hM2' b₁ b₂ cbox Θ ℓ hset
  obtain ⟨-, hz, -, hL1, hLℓ, hs0, hsFin⟩ := assembly_setting_facts ha hb hMn hset ((le_max_right _ _).trans hLbig) hE hcube
  have hℓ2 : ℓ ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by
    have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg M) _).trans hset.2.2.2.1
    have h3 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
    have h4 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
    linarith [hord.1]
  have hkc : (0 : ℝ) < kCorr ℓ (M8.ellIn M Θ) := by exact_mod_cast one_le_kCorr hL1
  have hεδ := jump_lt_share (L := M8.ellIn M Θ) (by linarith [le_max_right L₁ 28]) hkc
    (by simpa using hL₁ (M8.ellIn M Θ) ℓ ((le_max_left _ _).trans hLbig) (hL1.trans hLℓ) hℓ2)
  have hcj := m1 M hM1 Θ ℓ hset hk E hE Λ hcube Λobs hobs hcobs c hc hdeg 𝒢 h𝒢 hord
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  intro S 𝒬 ℓin s₀ sFin Ω mΩ P ℱ W hW' sF hsF F hF hPF ℱ' What Hdot hlaw g₀ Ytilde hYm hrule Hhat RL RR G0 K Cm ω
    hcont hCS t ht0 ht1 hRR hEG _
  have hHh : ∀ u, (Hhat ω u).IsHermitian := fun u => QD.Lib.M8Stretch.isHermitian_hermitianBM S What _ ω
  have hY : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian := fun s hs =>
    QD.Lib.M8Stretch.isHermitian_Ytilde (hrule ω) hs
  refine blocksLt_of_sample (by omega) hc' hdeg hz hL1 hLℓ hcont hHh hY hs0 hsFin.le hεδ hCS ht0 ht1 hRR hEG ?_
  intro j hj s hs hst gl hgl gr hgr x y
  have hs0' : s₀ ≤ s := QD.Lib.M8Path.startTime_le_of_isCorrectionTime hL1 hLℓ hs
  have hRRs : RR ω s := by
    rcases hst.lt_or_eq with h | h
    · exact ⟨QD.Lib.M8DistShared.isReachedLeft_anti h.le hRR.1, (hRR.1.2.2 s hs0' h).1⟩
    · rw [h]
      exact hRR
  obtain ⟨G, N, B, assign, xQ, hG, hbox, hYs⟩ := (hrule ω s hs).1 hRRs
  classical
  let gs : ℕ → Λ → ℂ := fun i => if h : i ≤ M8.jFin ℓ ℓin then Classical.choose (hG i h) else 0
  have hgs : ∀ i, i ≤ M8.jFin ℓ ℓin →
      IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) ∧
        G i = shiftedResolvent (M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s) S s (M8.param E ℓ i) (gs i) :=
    fun i hi => by
      simp only [gs, hi, ↓reduceDIte]
      exact Classical.choose_spec (hG i hi)
  have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL1 hHh hY s
  have hgl' : gl = gs j := QD.Lib.UpperUniqueHermitian.upperSolution_unique (by omega) hHl hc' hdeg (hs0.trans hs0')
    (hst.trans (ht1.trans hsFin.le)) hgl (hgs j hj).1
  have e : M8.comparisonPath ℓ ℓin (Hhat ω) (Ytilde ω) s =
      M8.comparisonPathLeft ℓ ℓin (Hhat ω) (Ytilde ω) s + ((1 : ℝ) : ℂ) • Ytilde ω s := by
    rw [Complex.ofReal_one, one_smul]
    exact QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL1 hs
  rw [hYs] at e
  rw [e] at hgr ⊢
  have hcor := hcj (Hhat ω s₀) (hHh s₀) (QD.Lib.RangeOne.isRangeOne_sum_direction S _) hRRs.1.1 (g₀ ω)
    hRRs.1.2.1 s hs hs0' (hst.trans ht1) _ hHl hRRs.2 G gs hgs _
    (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).1) _ _)
    (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hlaw.2.2.2.1 u ω).2) _ _) N B assign xQ hbox j hj gr hgr
  rw [hgl', ← (hgs j hj).2]
  exact hcor.1 x y

end QD.M8Distances
