module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level

/-!
# Claim `RowsEventConfClaim` (the event of §18 holds with any prescribed confidence): the exact statement

New claim beside `QD.RowsEventClaim.Stmt` which fixes the confidence at `r^{-3}`. -/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.RowsEventConfClaim

/-- **Claim `RowsEventConfClaim`**, §18.1.

"We have `J^{90} ≤ n ≤ J^{B³}` and `M, log(n + M) ≤ R` for large `M` … Use Theorem 3.3 on `I₀` with a prescribed grid of
level `j`. Take (G1)–(G3) for the datum with empty list at each real reference and (G5) for the datum `(Λ, E', 𝒢, {E' + iη})` …
The initial estimates of Definition 10.2 therefore hold with errors tending to zero as `M` increases. We increase `D₀` in
Theorem 3.3 for the sizes of the lists and the desired confidence. … Proposition 11.1 applies through `h ≤ n` …
Its conditional failure probability for the lists, including prescribed deterministic times from which to compare continuations,
is at most `exp(-J^{0.00002})`. We use Proposition 11.7 at order `q_*` in both orientations at every site, increasing the joint
failure by at most a polynomial times `exp(-J^{0.00003})`. These probabilities and the initial exceptions sum to at most `Cr^{-3}`."

Clause map (paper clause; Lean form; difference and reason):

* The prefix of Theorem 3.3 (`QD.Induction.Stmt`) on `I₀ = [a₀, b₀]`, in its order and restricted to the items the event reads: `I₀`,
  `c_*`, `∃ C_pr⁰ C_bulk⁰`, `∀ C_pr C_bulk` above them, `∃ ν₀max γ₂max Cemp₀ qStar₀ m₀`, `∀ p` with its
  conditions, `∀ C_emp`, the orders `q_*, q₀` as natural numbers, `∃ C_G⁰`, `∀ C_G ≥ C_G⁰`. `D₀` is chosen in the proof ("We increase
  `D₀` … for the sizes of the lists"), so `C_𝖺, C_𝖾` are existential after the size exponent `k` and the confidence `D`.
* "and the desired confidence" (§18.1): `∀ D > 0` with `k`, before `C_𝖺, C_𝖾, M₀, C`, which may depend on `D`; the
  structural constants and `μ₀` do not. The paper's sum `≤ Cr^{-3}` is the case `D = 3`; Proposition 18.2 raises the
  confidence for its energy mesh.
* The constants of the tests and of Proposition 11.1, Proposition 11.6, Proposition 11.7 read by the event (`C_d`, the further families,
  `q₁`,
  `C, C_dist, δ, M₁`, `C_m, C_sh`) are existential (internal to the proof, item 8 and 13 of L1), then `∃ μ₀ > 0`.
* "polynomial size in `r`": `∀ k` (and `D`), then `∃ C_𝖺 C_𝖾` (the error bounds of Theorem 3.3 with `D₀` increased for `k, D`); then every
  precision `μ ≤ μ₀` and only then `∃ M₀ C, ∀ M ≥ M₀` ("The initial estimates of Definition 10.2 therefore hold with errors
  tending to zero as `M` increases": the threshold on `M` depends on `μ`). `C_𝖺, C_𝖾` stay
  before `μ`, so the lemmas on the event (`∀ κ, ∃ C μ₁ M₀`) compose: fix `k`, get `κ`, take `μ = min(μ₀, μ₁(κ))`, then `M₀` of both.
  The family `𝓛` and the comparison times `T_a` have at most `r^k` elements, `T_a ⊆ [s_J, ∞)`.
* The data: `M ≥ M₀`, a deterministic field (C3) ("conditional … given `𝐜`"), the level `j` of `r` (`IsLevelOf`), the cube `Λ` of
  side `n = ⌈r⁴⌉` (nonempty, as in `QD.Propagation.Stmt`) with the grid `𝒢`, a reference `E`, the exponent `ν₁ > 0` of
  (18.1) for the pairs, the entries (`QD.M13.IsRowsEntry`: admissible for Proposition 11.1), each with its datum at level `j`
  (`IsDatumAtLevel` on `I₀` with `C_bulk`: "the imaginary parts and shifts are in the indicated ranges", §18.1, is a
  prescription), every Brownian family and the cube path `H_s = hermitianBM (walkMatrix c Λ) W s`.
* "sum to at most `Cr^{-3}`": `P{¬ RowsEvent} ≤ C r^{-D}` for the constants `κ` assembled from the above.

Not vacuous: the event is a nontrivial conjunction (positive branches, the bounds of Theorem 3.3, Proposition 11.1, Proposition 11.7); the
data exist (a real reference alone is an entry).

Uses: Lemma 18.3, Lemma 18.6, Proposition 18.2, and through them the lemmas of §18 stated on
`QD.M13.RowsEvent`.

Words of the paper's proof: Theorem 3.3 with `D₀` increased; Definition 10.2 from (G1)–(G5) with errors tending to zero; Proposition 11.1
(failure `exp(-J^{0.00002})`), Proposition 11.7 (`exp(-J^{0.00003})` times a polynomial); the sum `≤ Cr^{-D}`. -/
def Stmt : Prop :=
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ qN q₀N : ℕ, (qN : ℝ) = p.qStar → (q₀N : ℝ) = p.q₀ →
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ (Cd : ℝ) (further : List (ℕ × ℝ)) (q₁ : ℕ) (Cprop Cdist : ℝ) (δ M₁ : ℝ → ℝ) (Cm : ℝ)
    (Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (μ₀ : ℝ), 0 < μ₀ ∧
  ∀ (k : ℕ) (D : ℝ), 0 < D → ∃ Ca Ce : ℝ,
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ (M₀ : ℕ) (C : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ ν₁ : ℝ, 0 < ν₁ →
  let J := lengthJ M p.B j
  let n := ⌈r ^ 4⌉₊
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n → ∀ (𝒢 : Finpartition Λ) (E : ℝ),
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (𝓛.length : ℝ) ≤ r ^ k → (Ta.card : ℝ) ≤ r ^ k → (∀ sa ∈ Ta, timeOf J ≤ sa) →
    (∀ e ∈ 𝓛, M13.IsRowsEntry J E r ν₁ n e.1 e.2.1 e.2.2 ∧
      IsDatumAtLevel (Set.Icc a₀ b₀) M p.B Cbulk j Λ n e.1 𝒢 (if e.2.1 = 0 then [] else e.2.2)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let κ : M13.RowsConstants := ⟨Cpr, Cemp, CG, Ca, Ce, qN, q₀N, Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh⟩
    P {ω | ¬ M13.RowsEvent p κ μ c M j Λ n 𝒢 𝓛 Ta (fun s => hermitianBM (walkMatrix c Λ) W s ω)} ≤
      ENNReal.ofReal (C * r ^ (-D))

end QD.RowsEventConfClaim
