module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level

/-!
# Claim `RowsLastIntervalClaim` (the restart estimate (18.11)): the exact statement
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.RowsLastIntervalClaim

/-- **Claim `RowsLastIntervalClaim`**, §18.3.

"For each prescribed pair let `h_b := rJ^{-ν₂}`, `τ_b := h_b^{-2} - η`, `s_b := 1 - τ_b`. Since `r²η ≤ J^{ν₁} < J^{2ν₂}` and
`h_b > J²`, we have `s_J < s_b < 1`. Write `X̄_s` for the continuation of `X_{s_b}` to `s` in the sense of (5.20), with the
order of (18.6). On the event of Proposition 11.1, `‖X_s - X̄_s‖ ≤ C h_b^{-0.1} h²`, `s_b ≤ s ≤ 1`. … This uses the
comparison from a deterministic time on the original evolution started at `s_J`."

Clause map (paper clause; Lean form; difference and reason):

* Standing prefix and "the event of Proposition 11.1": as in `QD.RowsInitial.Stmt`; `QD.M13.RowsEvent` contains the event of
  Proposition 11.1 from every prescribed comparison time `s_a ∈ T_a` ("prescribed deterministic times from which to compare
  continuations", §18.1), and the hypothesis `s_b ∈ T_a` is the prescription of `s_b` (it is deterministic).
* The exponents (§18): `c_D, ν > 0`, `ν₁, ν₂` with `RowExponents c_D ν ν₁ ν₂`, after `p`.
* "each prescribed pair": two upper representatives of one entry with `η > 0`, `r²η ≤ J^{ν₁}` and real parts in twice the range of
  (18.1) (`r²(|E₁ - E| + |E₂ - E|) ≤ 2J^{ν₁}` ), signs `up₁, up₂`.
* "`s_J < s_b < 1`": a conclusion (`s_b = QD.lastTime r J ν₂ η`).
* "`X̄_s` the continuation of `X_{s_b}`": `QD.continuation S (s - s_b) X_{s_b}`; it is defined when `1 - (s - s_b) X_{s_b} S` is
  invertible, **Added conclusion** (`IsUnit`), so the bound is not read at a junk inverse.
* "`‖X_s - X̄_s‖ ≤ C h_b^{-0.1} h²`, `s_b ≤ s ≤ 1`": operator norm `matOpNorm` on `ℓ²(Λ)`, `h = heightLength (1 - s) η`,
  `h_b = QD.lastLength r J ν₂`, at every choice of the branch solutions at `s` and `s_b`.

Not vacuous: as `QD.RowsInitial.Stmt`.

Uses: Lemma 18.6 (250: the first drift in (18.15); Step 3 stopping), Lemma 18.7.

Words of the paper's proof: "the factor multiplying this norm in the distance is `τ + |Δ| ≥ h^{-2}` for opposite signs and
`τ + η = h^{-2}` for equal signs"; the continuation error of Proposition 11.1 from `s_b`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ cD ν ν₁ ν₂ : ℝ, 0 < cD → 0 < ν → RowExponents cD ν ν₁ ν₂ →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < μ₁ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal

    ∀ e ∈ 𝓛, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
    ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ → ∀ up₁ up₂ : Bool,
    let η := e.2.1
    let sb : ℝ≥0 := (lastTime r J ν₂ η).toNNReal
    sb ∈ Ta →
      (sJ : ℝ) < lastTime r J ν₂ η ∧ lastTime r J ν₂ η < 1 ∧
      ∀ s : ℝ≥0, sb ≤ s → s ≤ 1 → ∀ gs gb : ℂ → Λ → ℂ,
        (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (gs z)) →
        (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
        let Xs := twoRes (M13.signedRes up₂ (shiftedResolvent (Hs s) S s z₂ (gs z₂)))
          (M13.signedRes up₁ (shiftedResolvent (Hs s) S s z₁ (gs z₁)))
        let Xb := twoRes (M13.signedRes up₂ (shiftedResolvent (Hs sb) S sb z₂ (gb z₂)))
          (M13.signedRes up₁ (shiftedResolvent (Hs sb) S sb z₁ (gb z₁)))
        IsUnit (1 - ((s - sb : ℝ) : ℂ) • (Xb * cplx S)) ∧
        matOpNorm (Xs - continuation S (s - sb) Xb) ≤
          C * lastLength r J ν₂ ^ (-0.1 : ℝ) * heightLength (1 - s) η ^ 2

end QD.RowsLastIntervalClaim
