module

public import QD.Statements.M8.M8XjumpClaim
public import QD.Lib.M8Path
public import QD.Lib.UpperUniqueHermitian

/-!
# The jumps of `X⁺` at a correction (proof of Lemma 13.9, Step 1 of Lemma 13.9)

"By (13.18) the drift and the jumps of `X⁺` at the corrections between `s₁` and `s'` change the right side by at most
`ℓ_in^{-900}h²` each."

`isHermitian_ytilde`: under `M8.IsCorrectionRule` every inserted `Ỹ'` is Hermitian (the truncated correction, or `0`).
`xjump_row`: `QD.M8XjumpClaim.Stmt` at `u = 1`, read along one sample path that follows the rule: at a correction time `t`
whose right side is reached, the right value of the comparison path is the left value plus the truncated correction of
`driftIncrement`, so the change of `X⁺ = 𝒳(G, G*)` across `t` (any upper solutions; they are unique) is at most
`ℓ_in^{-900}h_j(t)²` in `normInfInf` (rows) and in `normOneOne` (columns, for the transpose). The constants are chosen in the
order of `QD.M8Tail.RowBound`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Under the correction rule every inserted matrix is Hermitian. -/
lemma isHermitian_ytilde {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)}
    {qpol qstar : ℕ} {c₁ C₁ : ℝ} {Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ}
    (hrule : M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁ Hhat Hdot Ytilde g₀)
    {s : ℝ} (hs : M8.IsCorrectionTime ℓ ℓin s) : (Ytilde s).IsHermitian := by
  by_cases hr : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ s
  · obtain ⟨G, N, B, assign, xQ, -, -, hY⟩ := (hrule s hs).1 hr
    rw [hY]
    exact QD.Lib.M8Path.isHermitian_truncatedCorrection _ _ _ _ _ _ _ _
  · rw [(hrule s hs).2 hr]
    exact Matrix.isHermitian_zero

/-- **The jump of `X⁺` at a reached correction** (`QD.M8XjumpClaim.Stmt` at `u = 1`), rows and columns. -/
theorem xjump_row (hXjump : QD.M8XjumpClaim.Stmt) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
    ∀ Cpr : ℝ, 1 ≤ Cpr →
    ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
    ∃ μJ : ℝ, 0 < μJ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μJ →
    ∃ μ₀J : ℝ, 0 < μ₀J ∧ ∀ μ₀ : ℝ, 0 < μ₀ → μ₀ ≤ μ₀J →
    ∀ b₁ b₂ : ℝ, 2 ≤ b₁ → b₁ ≤ b₂ → ∀ Cvol : ℝ, 0 < Cvol →
    ∀ qpol : ℕ, 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol →
    ∃ qJ : ℕ, ∀ qStar : ℕ, qJ ≤ qStar → ∀ qin : ℕ, ∀ cbox : ℝ, 0 < cbox →
    ∀ Cgrid : ℝ, 0 < Cgrid →
    ∃ MJ : ℝ, ∀ M : ℕ, MJ ≤ M →
    ∀ Θ ℓ : ℝ, M8.IsSetup M b₁ b₂ cbox Θ ℓ → 1 ≤ M8.cellSide Θ →
    ∀ E : ℝ, E ∈ Set.Icc a b →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ (M8.sideLength ℓ) →
    ∀ Λobs : Finset (Fin 3 → ℤ), Λobs ⊆ Λ → IsCubeOfSide Λobs (M8.nObs M Θ cbox) →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * M8.ellIn M Θ →
    M8.Orders M Θ ℓ (M8.ellIn M Θ) (M8.sideLength ℓ) Cvol qpol qStar qin →
    0 < M → 1 ≤ M8.ellIn M Θ →
    ∀ (Hhat Hdot Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℕ → Λ → ℂ),
      (∀ u, (Hhat u).IsHermitian ∧ IsRangeOne (Hhat u)) → (∀ u, (Hdot u).IsHermitian ∧ IsRangeOne (Hdot u)) →
      M8.IsCorrectionRule (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar c₁ C₁
        Hhat Hdot Ytilde g₀ →
    ∀ t : ℝ, M8.IsCorrectionTime ℓ (M8.ellIn M Θ) t → M8.startTime (M8.ellIn M Θ) ≤ t → t ≤ M8.finTime ℓ →
      0 ≤ t → t ≤ 1 →
      M8.IsReachedRight (walkMatrix c Λ) (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ (M8.ellIn M Θ) Λobs qpol qStar Hhat Ytilde
        g₀ t →
    ∀ j, j ≤ M8.jFin ℓ (M8.ellIn M Θ) → ∀ gl gr : Λ → ℂ,
      IsUpperSolution (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) gl →
      IsUpperSolution (M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t (M8.param E ℓ j) gr →
      let Gl := shiftedResolvent (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t
        (M8.param E ℓ j) gl
      let Gr := shiftedResolvent (M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t) (walkMatrix c Λ) t
        (M8.param E ℓ j) gr
      normInfInf (twoRes Gr Grᴴ - twoRes Gl Glᴴ) ≤
          M8.ellIn M Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) ^ 2 ∧
        normOneOne (twoRes Gr Grᴴ - twoRes Gl Glᴴ) ≤
          M8.ellIn M Θ ^ (-900 : ℝ) * heightLength (1 - t) (M8.eta ℓ j) ^ 2 := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  obtain ⟨μJ, hμJ, -, hμ⟩ := hXjump cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  refine ⟨μJ, hμJ, fun μ hμ0 hμ1 => ?_⟩
  obtain ⟨μ₀J, hμ₀J, -, hμ₀⟩ := hμ μ hμ0 hμ1
  refine ⟨μ₀J, hμ₀J, fun μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol => ?_⟩
  obtain ⟨qJ, hq⟩ := hμ₀ μ₀ hμ₀0 hμ₀1 b₁ b₂ hb₁ hb₁₂ Cvol hCvol qpol hqpol
  refine ⟨qJ, fun qStar hqS qin cbox hcbox Cgrid hCgrid => ?_⟩
  obtain ⟨MJ, hMJ⟩ := hq qStar hqS qin cbox hcbox Cgrid hCgrid
  refine ⟨MJ, fun M hM Θ ℓ hset hcell E hE Λ _ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord hM0 hL Hhat Hdot Ytilde g₀
    hHhat hHdot hrule t hct hst hts ht0 ht1 hreach j hj gl gr hgl hgr => ?_⟩
  have hX := hMJ M hM Θ ℓ hset hcell E hE Λ hΛ Λobs hobs hΛobs c hc hdeg 𝒢 h𝒢 hord
  obtain ⟨G, N, B, assign, xQ, hG, hbox, hY⟩ := (hrule t hct).1 hreach
  choose! gs hgs hGs using hG
  have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft (ℓ := ℓ) hL (fun u => (hHhat u).1)
    (fun s hs => isHermitian_ytilde hrule hs) t
  have hJ := ((hX (Hhat (M8.startTime (M8.ellIn M Θ)))
    (hHhat _).1 (hHhat _).2 hreach.1.1 g₀ hreach.1.2.1 t hct hst hts _ hHl hreach.2 G gs
    (fun j hj => ⟨hgs j hj, hGs j hj⟩) (M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ (M8.ellIn M Θ) t) t)
    (QD.Lib.M8Path.isHermitian_driftIncrement (fun u => (hHdot u).1) _ _)
    (QD.Lib.M8Path.isRangeOne_driftIncrement (fun u => (hHdot u).2) _ _) N B assign xQ hbox j hj 1
    zero_le_one le_rfl).1 gr)
  have hcf : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  have hpath : M8.comparisonPath ℓ (M8.ellIn M Θ) Hhat Ytilde t =
      M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t + ((1 : ℝ) : ℂ) • Ytilde t := by
    rw [QD.Lib.M8Path.comparisonPath_of_isCorrectionTime hL hct]
    simp
  intro Gl Gr
  have hu := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hHl hcf hdeg ht0 ht1 (hgs j hj) hgl
  rw [hpath, hY] at hgr
  obtain ⟨⟨h11, hinf, -⟩, -⟩ := hJ hgr
  have hGl : G j = Gl := by rw [hGs j hj, hu]
  have hGr : Gr = shiftedResolvent (M8.comparisonPathLeft ℓ (M8.ellIn M Θ) Hhat Ytilde t + ((1 : ℝ) : ℂ) •
      M8.truncatedCorrection (M8.ellIn M Θ) (M8.qMax qStar (M8.correctionsFrom ℓ (M8.ellIn M Θ) t))
        (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar)
        (M8.fejerAverage (heightLength (1 - t) 0) (M8.weightFull (M8.jFin ℓ (M8.ellIn M Θ))
          (M8.qMax qStar (M8.correctionsFrom ℓ (M8.ellIn M Θ) t)) (M8.ellIn M Θ)
          (M3.jumpDenominators (M8.ellIn M Θ) (heightLength (1 - t) 0) qStar)
          (fun j => heightLength (1 - t) (M8.eta ℓ j)) G))
        B assign xQ (M8.driftIncrement Hdot (M8.prevCorrectionTime ℓ (M8.ellIn M Θ) t) t))
      (walkMatrix c Λ) t (M8.param E ℓ j) gr := by
    simp only [Gr, hpath, hY]
  rw [hGr, ← hGl]
  exact ⟨hinf, h11⟩
