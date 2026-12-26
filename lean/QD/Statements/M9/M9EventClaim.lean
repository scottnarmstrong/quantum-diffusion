module

public import QD.Defs.M9.Event

/-!
# Claim `M9EventClaim` (the event at the new length has failure at most `n^{-D_raw}`): the exact statement

Source: §14.15
(Section 14.15: the event, "The preceding proofs give their joint marginal failure at most `n^{-D_raw}`, including the
conjugate event, by increasing the initial confidences"). The event is `QD.M9Event` (a predicate of `H^Λ_{s_J}` alone). 
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.M9EventClaim

/-- **Claim `M9EventClaim`**, §14.15.

Clause map (paper clause; Lean form; difference and reason):

* Prefix: the interval, `c_*` and the structural parameters exactly as in `QD.Induction.Stmt` up to `C_emp` (items 1–11), then:
  - the tail precision `N` (item 13, §14.2 "at least `210` … and at least the input precision of Lemma 14.10(ii)
    at precision `100`"): `∃ N₀, ∀ N ≥ N₀`;
  - the constant `C` of the event (its constants `C` are one argument `C`; the `C` of (14.33),
    (14.37), (14.38), (14.11), the middle profiles and (14.39)): `∃ Cev₀, ∀ Cev ≥ Cev₀`,
    placed before `C_G`, the confidences and `C_𝖺, C_𝖾`;
  - `C_G` arbitrary (it enters only through `IH(j)`; the proof absorbs it into `M₀`, §14.17);
  - "`D₀ ≥ 10` above the threshold … to cover … Lemma 14.12 with side exponent `101` and output exponent one, with a
    further unit for intersection with the conjugate event" (§14.2): `∃ D₀min, ∀ D₀ ≥ D₀min`;
  - `D_raw` (L4 "`D_raw > D₀ + 115 + c₁₀₀`"): `∃ Draw₀, ∀ D_raw ≥ Draw₀`. The other confidences of the run (`C_sel`,
    `D₁`, `C_cnt`, the count parameters, chosen from `D_raw`) do not occur in the conclusion: they are internal to the
    proof ("by increasing the initial confidences");
  - `∀ C_𝖺 C_𝖾` (the induction hypothesis's bounds), `∀ ε > 0` (the paper's `o_M(1)`: the vanishing displacement errors and the
    normalized conjugate error), then `∃ M₀`.
* "Fix `j ≥ 1` and assume Theorem 3.3 at every preceding level" (§14.11; the event is used at level zero too, where
  the hypothesis is vacuous): `QD.InductionHypothesis … j`.
* "For the parameters of `Z` take the following event at `s_J` and intersect it with its image under conjugation. Require the
  conclusions of Lemma 14.20 at positive levels, or of Lemma 14.21 at level zero …": `QD.M9Event (walkMatrix c Λ) p
  C_pr C_emp J n j E 𝒢 Z 𝖺 𝖾 Cev ε N H` at `J = J_j`, `H = H^Λ_{s_J}`, for every datum `(Λ, E, 𝒢, Z)` at level `j`
  (`[Nonempty Λ]` for `normInfInf`; a cube of side `n ≥ J^{90}` is nonempty). The bounds are those of the two lemmas:
  `𝖺 = 𝖺_{j-1} + Cev(J_{j-1}^{-0.1} + J^{-0.0001})` ((14.33)) and `𝖾 = 𝖾_{j-1} + Cev(J_{j-1}^{-0.1} + J^{-0.2})`
  ((14.37)) at `j ≥ 1`; `𝖺 = 𝖾 = 2M^{-0.46} = 𝖺₀ = 𝖾₀` at `j = 0` (proof of Lemma 14.21 "both error bounds start at `2M^{-0.46}`").
* "joint marginal failure at most `n^{-D_raw}`": `P {¬ M9Event} ≤ n^{-D_raw}` (outer measure).
* Not required: the separation condition of §14.1 for distinct parameters of `Z` ("enters only when continuing the distinct
  parameters", proof of Lemma 14.23); the event does not continue them.

Not vacuous: the hypotheses are satisfiable (as for Theorem 3.3); `IH(0)` is trivial; the event is not true by junk (it asserts the
positive branch, the invertible transfer, the repeated inverse and all bounds).

Uses: Lemma 14.22 (Step 1 : the event at the replaced matrices, "whose exceptions sum to at most `n^{3-D_raw}`"),
Lemma 14.23, `M9InductionstepClaim`. Uses in its proof: Lemma 14.20, Lemma 14.21, Proposition 12.1, Lemma 14.19,
`M9ChangeformsClaim`,
Lemma 14.10 (for the entry tails of (14.39)), invariance of the law under conjugation (a.H). -/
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
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ Cev₀ : ℝ, ∀ Cev : ℝ, Cev₀ ≤ Cev →
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∃ Draw₀ : ℝ, ∀ Draw : ℝ, Draw₀ ≤ Draw →
  ∀ Ca Ce : ℝ, 0 ≤ Ce → ∀ ε : ℝ, 0 < ε →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ,
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ] (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let aj : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundA M p.B Ca (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))
    let ej : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))
    P {ω | ¬ M9Event (walkMatrix c Λ) p Cpr Cemp J n j E 𝒢 Z aj ej Cev ε N
        (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-Draw))

end QD.M9EventClaim
