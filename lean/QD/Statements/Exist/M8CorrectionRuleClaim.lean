module

public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Law

/-!
# Claim `M8CorrectionRuleClaim` (the inserted corrections exist, chosen from the information through each time): the exact
statement


-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8CorrectionRuleClaim

/-- **Claim `M8CorrectionRuleClaim`**, §13.2 ("We fix the correction times in advance. … At a correction
time `s'` we insert a Hermitian matrix `Ỹ'_{s'}` chosen from the information through that time"), with ("After failure of
initialization or after stopping, take every subsequent correction zero") and the proof of Lemma 13.6 (the construction of `Ỹ'`
from `Y'`:
boxes of sides comparable to `h̃`, the weight `Ψ` and its Fejér average, spectral truncation at `ℓ_in^{-10000}`). The family is
characterized sample by sample by `QD.M8.IsCorrectionRule`; "chosen from the information through that time" is
adaptedness. The claim is stated on the probability space of its users (Lemma 13.8, Lemma 13.9, Lemma 13.10,
`M8RankClaim`, `M8O11Claim`, `M8DampingClaim`, `M8PersistClaim`), and concludes exactly their two hypotheses on `Ỹ'`.

Clause map (paper clause; Lean form; difference and reason):
* Setting of §13 as in the users: `c_* ∈ (0, 1/12]`, a field with (C3), the cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`,
  `M ≥ 1`; the lengths `1 ≤ ℓ_in ≤ ℓ ≤ n` (so the correction times are finitely many and `h̃ ∈ [ℓ_in, ℓ] ⊆ [1, n]` there; in §13
  `n = M8.sideLength ℓ`); the box constants `0 < c₁ ≤ 1/2`, `C₁ ≥ 3` (the users quantify `∀ c₁ C₁` so); every other datum of the
  rule (`𝒬`, `C_pr`, `q_in`, `μ₀`, `μ`, `E`, `Λ_obs`, `q_pol`, `q_*`) arbitrary.
* "the information": the filtration `ℱ'` of (13.8) (§13.2) under the conditioned law `P'`: a triple
  `(ℱ', Ŵ, Ḣ)` with `QD.M8.IsLawDrift P' ℱ ℱ' S W Ŵ Ḣ s_F`, `Ĥ_s = QD.hermitianBM S Ŵ s`.
* The triple is taken **regularized**: every path of `Ŵ` is continuous (not only
  `P'`-almost every one), and the drift integrals `ω ↦ ∫_a^b Ḣ` are `ℱ'_b`-measurable (`IsLawDrift` makes `Ḣ` only adapted). Such
  a triple is obtained from the one of `M8LawClaim` by adding the `P'`-null sets to `ℱ'` and setting `Ŵ, Ḣ` to zero on a
  measurable
  null set; providing it is not part of this claim.
* `g₀`: the initial trace fields, `ℱ'_{s₀}`-measurable (`s₀ = M8.startTime ℓ_in`). That `g₀ ω j` is the upper solution of
  `Ĥ_{s₀}(ω)` at `z_j` is not assumed: the rule reads it inside "reached" (`IsReachedLeft`).
* Conclusion: `∃ Ỹ'` with `∀ s', Ỹ'(·, s')` `ℱ'_{s'}`-measurable, and `∀ ω, IsCorrectionRule … (Ĥ ω) (Ḣ ω) (Ỹ' ω) (g₀ ω)` — the
  two hypotheses of the seven users, verbatim.
* "take every subsequent correction zero": inside `IsCorrectionRule`.

Not vacuous: the hypotheses are satisfiable (a Brownian family with continuous paths after the regularization, `Ḣ = 0`,
`g₀ = 0`).

Uses: Proposition 13.2 (§13.2, the comparison path), which passes `Ỹ'` to the seven lemmas above.

Words of the justification: recursion over the finitely many correction times, since whether the right side of
`s'` is reached depends only on the path on `[0, s']` and on the corrections strictly before `s'`; with continuous paths the
unstopped clauses are strict inequalities of quantities continuous in the input between corrections (Definition 8.10; Proposition
5.1,
Lemma 5.3), so "reached" is the complement of the hitting of a closed set with both sides tested at the finitely many
correction times, an `ℱ'_{s'}`-event (as in `ExitStopping` (2)); the boxes are fixed deterministically from `h̃`; the
upper solutions are unique and continuous in the Hermitian input; the spectral truncation is Borel. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ 1 / 2 → 3 ≤ C₁ →
  ∀ ℓ ℓin : ℝ, 1 ≤ ℓin → ℓin ≤ ℓ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → ℓ ≤ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ μ E : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (qpol qstar : ℕ),
    let S := walkMatrix c Λ
    let s₀ : ℝ≥0 := (M8.startTime ℓin).toNNReal
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P' : Measure Ω) (ℱ ℱ' : Filtration ℝ≥0 mΩ)
    (W What : LatticeDirection M → ℝ≥0 → Ω → ℝ) (Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sF : ℝ≥0),
    M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF →
    -- the regularized triple
    (∀ ι ω, Continuous fun t => What ι t ω) →
    (∀ a b : ℝ≥0, a ≤ b → Measurable[ℱ' b] fun ω => M8.driftIncrement (fun u => Hdot u ω) a b) →
  ∀ g₀ : Ω → ℕ → Λ → ℂ, (∀ j, Measurable[ℱ' s₀] fun ω => g₀ ω j) →
    ∃ Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (∀ s' : ℝ≥0, Measurable[ℱ' s'] fun ω => Ytilde ω (s' : ℝ)) ∧
      ∀ ω, M8.IsCorrectionRule S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar c₁ C₁
        (fun s => hermitianBM S What s.toNNReal ω) (fun u => Hdot u ω) (Ytilde ω) (g₀ ω)

end QD.M8CorrectionRuleClaim
