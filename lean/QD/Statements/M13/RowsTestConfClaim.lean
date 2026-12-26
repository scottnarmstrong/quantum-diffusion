module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level

/-!
# Claim `RowsTestConfClaim` (Testing the row, with any prescribed confidence): the exact statement

This is Lemma 18.6. `QD.RowsTest.Stmt` is the case `D = 3`. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.RowsTestConfClaim

/-- **Claim `RowsTestConfClaim`**, Lemma 18.6 and its proof (setting proof of Lemma 18.5, §18.3; proof Lemma 18.6).

"For every `D` and all `M` sufficiently large depending on `D`, outside an event of conditional probability at most `C_D r^{-D}` given
`𝐜`, simultaneously on the prescribed lists and for all
sites and inputs as in (18.6) with `U(ψ₁) = U(ψ₂) = 1`,
`r^{-2}Y₁f_r = r^{-2}Y_{s_b}f_r + τ_bY_{s_b}S(r^{-2}X̄₁f_r) + O(J^{-0.1})`."

Clause map (paper clause; Lean form; difference and reason):

* Standing prefix as in `QD.RowsInitial.Stmt` (prefix of Theorem 3.3, bulk interval, constants `κ`, `∃ C, μ₁, M₀`, `μ ≤ μ₁`, `M ≥ M₀`),
  with the
  exponents `c_D, ν, ν₁, ν₂` (`RowExponents`, §18) after `p` and the size exponent `k` of the prescribed lists
  ("polynomial size in `r`", §18.1) before `C`.
* "conditional probability … given `𝐜`": a deterministic field (C3) and every Brownian family `(Ω, P, ℱ, W)` with the cube path
  `H_s = hermitianBM (walkMatrix c Λ) W s` (the conditional law of (H) given `𝐜`).
* The prescribed data: the family `𝓛` (`QD.M13.IsRowsEntry`, at most `r^k` entries, containing `(E, 0, [E])`), the comparison times
  `T_a` containing `s_b` of every prescribed pair ("prescribed deterministic times from which to compare continuations";
  the lemma uses Proposition 11.1 from `s_b`, §18.3), and the listed tests: at most `r^k` real smooth tests with support in the ball of
  radius `J^{ν₁}` and `C^{12}` norms at most `J^{ν₁}` (Proposition 18.2; `f_r = f(·/r)` on the sites, `QD.sampleScaled`).
  Smooth is `ContDiff ℝ ∞`, written `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` because the sample is named `ω` (the notation `∞` needs
  `open scoped ContDiff`, which makes `ω` notation); `⊤ : WithTop ℕ∞` would be analytic.
* The probability bound, for the conclusion on the preceding estimates: the event of §18
  (`QD.M13.RowsEvent`, "including the preceding estimates", Lemma 18.7) minus the event of the conclusion satisfies this bound.
  **Reading**: the paper's exceptional event of this lemma excludes the failure of the event of §18, which x.rows-event
  bounds; the statement bounds the remaining part.
* **Confidence**: `∀ D > 0` after `k`, before `C, μ₁, M₀` (which may depend on `D`), and the failure probability `C r^{-D}`. The proof
  gives failure `4 exp(-cJ^{38})` per pair and test (proof of Lemma 18.6), below every power of `r < J^{200B}`;
  Proposition 18.2 needs it for its mesh of `O(r^{10})` energies.
* The conclusion "simultaneously on the prescribed lists and for all sites and inputs … `+ O(J^{-0.1})`" is the event
  `QD.M13.RowsTestEvent` with the constant `C` of `O(J^{-0.1})`: every prescribed pair (twice the range of (18.1),
  `r²η ≤ J^{ν₁}`), all signs, every choice of the branch solutions at `s_b` and at time one, every listed test, all sites and inputs
  with `U(ψ₁) = U(ψ₂) = 1`, with `X̄₁` the continuation of `X_{s_b}` to time one.

Not vacuous: the event of §18 has positive probability (x.rows-event); the bound is a probability bound on a subset of it.

Uses: Lemma 18.7 (on its event), Proposition 18.2.

Words of the paper's proof: Step 1 the adapted test `f̃_s = f_r + τS X̄₁f_r` (18.13) with `∂_s f̃_s = -S X̄_s f̃_s`, the norms
(18.14) by Proposition 5.9 and Lemma 5.7; Step 2 the cancellation (18.15) and the drift and variance bounds;
Step 3 stopped integrals, nets of resolution `1/16` chosen at `s_J`, the exponential martingale inequality, sesquilinearity. -/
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
  ∀ (k : ℕ) (D : ℝ), 0 < D →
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
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ

    (𝓛.length : ℝ) ≤ r ^ k →
    (∀ e ∈ 𝓛, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ → (lastTime r J ν₂ e.2.1).toNNReal ∈ Ta) →
    ∀ Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ), (Lf.length : ℝ) ≤ r ^ k →
      (∀ f ∈ Lf, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      P {ω | M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta (fun s => hermitianBM S W s ω) ∧
          ¬ M13.RowsTestEvent p C ν₁ ν₂ c M j Λ r E 𝓛 Lf (fun s => hermitianBM S W s ω)} ≤
        ENNReal.ofReal (C * r ^ (-D))

end QD.RowsTestConfClaim
