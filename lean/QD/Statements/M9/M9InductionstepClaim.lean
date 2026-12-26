module

public import QD.Defs.M9.Event

/-!
# Claim `M9InductionstepClaim` (one step of the length induction): the exact statement

Source proof of Theorem 3.3 (the proof of Theorem 3.3, both cases), with the statement of
Theorem 3.3.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.M9InductionstepClaim

/-- **Claim `M9InductionstepClaim`** (one step of the strong induction), proof of Theorem 3.3: "At level
zero use Lemma 14.21, then Lemma 14.22 and Lemma 14.23. For `j ≥ 1` the earlier levels give Proposition 14.1 … Lemma 14.20 … Lemma
14.22 … Lemma 14.23 gives (G5). We take `C_G` larger than the
constants of these two lemmas. At either step the failure is at most `n^{-D_raw} + O(n^{-D₀-5}) ≤ n^{-D₀}`."

Clause map: the prefix (interval, `c_*`, the structural parameters in their order with threshold functions, `C_G`, `D₀`, then
`∃ C_𝖺 C_𝖾 M₀`) is that of `QD.Induction.Stmt`, character for character, so that Theorem 3.3 follows by strong induction on `j`
together with `QD.M9ErrorboundsClaim.Stmt` (the bounds `𝖺_j ≤ M^{-0.45}`, `𝖾_j ≤ M^{-0.41}`, which this step does not assert).
* "Fix `j ≥ 1` and assume Theorem 3.3 at every level below `j`" (§14.3, §14.11): the hypothesis
  `QD.InductionHypothesis (Icc a b) Cpr ν₀ C_emp q₀ B γ₃ C_G C_bulk C_𝖺 C_𝖾 D₀ M c P W j` (`IH(j)`), with the same `C_𝖺, C_𝖾, D₀`
  as the conclusion. At `j = 0` it is vacuous (`∀ i < 0`): this is the level-zero case ("We have used no count at level zero").
* Conclusion: for every datum at level `j`, `P {¬ Good_{J_j}(H^Λ_{s_{J_j}}; 𝔡; 𝖺_j, 𝖾_j)} ≤ n^{-D₀}`, the level-`j` conjunct of
  `IH(j + 1)`.
* `C_𝖺, C_𝖾` are chosen before `M₀` and uniformly in `j` (proof of Theorem 3.3 "independently of the level"); `M₀` is uniform in
  `j`, `c`
  and the datum (§14).

Why a separate statement: it is the per-level statement of the induction (`base0`, `step[j]`), and it isolates the probabilistic
composition (event of
§14.12, Lemma 14.22, Lemma 14.23, choice of `C_G, C_𝖺, C_𝖾`) from the strong induction, which is then a short proof of
Theorem 3.3 with no circular dependency.

Not vacuous: as `QD.Induction.Stmt`; `IH(0)` holds trivially, so the step at `j = 0` is the unconditional level-zero theorem.

Uses: Theorem 3.3 (the assembly). Used through: Lemma 14.21, `M9EventClaim`, Lemma 14.22, Lemma 14.23, `M9ErrorboundsClaim`
(proof). -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∃ (Ca Ce : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ,
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    P {ω | ¬ GoodAtLevel Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG c j E 𝒢 Z
        (errorBoundA M p.B Ca j) (errorBoundE M p.B Ce p.γ₃ j)
        (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B j)).toNNReal ω)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D₀))

end QD.M9InductionstepClaim
