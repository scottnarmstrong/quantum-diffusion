module

public import QD.Defs.M9.Event

/-!
# Theorem 3.3 (The induction over lengths): the exact statement

 
(statement), §3.1 (order of the structural parameters), §3.2 ((3.3)); proof Theorem 3.3.

**The induction as an acyclic graph.** Every statement of §14 is one statement; statement files import only `QD.Defs`, so no
statement imports another. The induction's cycle (Theorem 3.3 used at the levels below `j` by the proofs of the level-`j`
lemmas, which prove Theorem 3.3 at `j`) is cut by the predicate `QD.InductionHypothesis … j` (`IH(j)`, a definition, not a
statement): every level-`j` statement takes `IH(j)` as its hypothesis, the paper's "assume Theorem 3.3 at every level below `j`"
(§14.3, §14.11); `QD.M9InductionstepClaim.Stmt` (step) says `IH(j) →` the bound at level `j`, for every `j ≥ 0`; this theorem is
the strong-induction assembly, `Induction.proof : M9InductionstepClaim.Stmt → M9ErrorboundsClaim.Stmt → Induction.Stmt`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.Induction

/-- **Theorem 3.3**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2` (a point allowed).
* Standing assumption (C3) with its constant `c_* ∈ (0, 1/12]` (§1.2): `0 < c_* ≤ 1/12`; the field below satisfies
  `c ≥ c_*` on bonds and `∑_y c_{xy} ≤ 1/2` (`∀ x j, c_* ≤ c x j`, `c.degree x ≤ 1/2`).
* **The structural parameters** (§3.1: "fixed in Part II, in a prescribed order; they depend only on `c_*`, the interval `I`
  and the orders of decay needed in the application"; see §14.2). Each "sufficiently
  large/small" choice is `∃ threshold, ∀ value beyond it`, with the threshold a function of exactly the earlier items it may depend
  on (a Skolemized prescribed order, so users can add their own thresholds); each literal restriction is a hypothesis:
  - L0 `C_pr` (§10.1 "`C_pr ≥ 1` depending only on the walk estimate"), `C_bulk` (§14.3 "large enough"):
    `∃ Cpr₀ Cbulk₀, ∀ Cpr ≥ Cpr₀, ∀ Cbulk ≥ Cbulk₀`;
  - item 1 `ν₀` "small enough for §M3" and item 10 `γ₂` "depending only on the bulk and ellipticity" (Lemma 14.11):
    `∃ ν₀max γ₂max > 0`, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max` (smaller `γ₂` keeps (14.14) true);
  - items 2, 8, 9, 11 (literal (14.3)): `p.Admissible` (`QD.M9.Params`; `B₀, B_s, b₁, γ, b₂, γ₃` are its formulas); the
    orders `q_*, m, q₀, q_mid` are integers (§14.2 "orders");
  - item 3 `C_emp` "above the cutoff and the diagonal bounds of Proposition 10.1 at `2M^b, M^{100b/ν₀+1}, M^{bb₃+1}`": a threshold
    function `Cemp₀ ν₀ b b₃`; item 6 `q_*` "sufficiently large for Proposition 8.11" (after `C_w`, which follows `C_emp`):
    `qStar₀ C_emp`;
    item 7 "the orders `m ≥ q_*` needed in Proposition 11.7": `q_* ≤ m` and `m₀ q_* ≤ m`;
  - items 4, 5, 8 (`C_pos … C_op`, `C_w`, `C_d`, `c_w`, `μ₀`), 12–14 (box parameters, tail precisions, list and mesh sizes, further
    orders, `c₁₀₀`) do not occur in the statement: they are internal to the proof;
  - item 15 `C_G` (§3.1; chosen at the proof of Theorem 3.3 "larger than the constants of these two lemmas"):
    `∃ CG₀, ∀ CG ≥ CG₀`, after all the others.
* "For every `D₀` above a threshold depending only on the structural parameters": `∃ D₀min, ∀ D₀ ≥ D₀min` after `C_G`.
* "there are `C_𝖺, C_𝖾, M₀ < ∞`": `∃ Ca Ce : ℝ, ∃ M₀ : ℕ`. "for every `M ≥ M₀`": `∀ M : ℕ, M₀ ≤ M`.
* "every deterministic field `c` satisfying (C3)": `∀ c : Cond` with the two inequalities. The Hermitian Brownian motion
  (a.H): every probability space `(Ω, P)` with a filtration `ℱ` and a family `W` of lattice Brownian paths
  (`QD.IsBrownianFamily`, which includes `IsProbabilityMeasure P`), `H^Λ_s = QD.hermitianBM (walkMatrix c Λ) W s`.
* "every level `j ≥ 0` and every datum `𝔡` at level `j` with a cube of side `n`": `∀ j`, `QD.IsDatumAtLevel I M B C_bulk j Λ n E 𝒢 Z`.
* "`P[Good_J(H^Λ_{s_J}; 𝔡; 𝖺_j, 𝖾_j)] ≥ 1 - n^{-D₀}`": `P {¬ Good} ≤ n^{-D₀}` with `QD.GoodAtLevel` at `J = J_j`, time
  `(timeOf J_j).toNNReal`, error bounds `errorBoundA M B C_𝖺 j`, `errorBoundE M B C_𝖾 γ₃ j` ((3.3)). The complement form is
  equivalent for a measurable event and needs no measurability (outer measure); it is the form of `QD.InductionHypothesis`, so the
  strong induction closes by definition.
* "`𝖺_j ≤ M^{-0.45}`, `𝖾_j ≤ M^{-0.41}`": `Numbers.densityBoundExp = 0.45`, `Numbers.formBoundExp = 0.41`.

Not vacuous: `M9.Params.Admissible` has an explicit instance (`QD/Defs/M9/Examples.lean`); data at every level exist (cubes of side
`⌈J^{90}⌉` with a grid of level `j`, `Z = []`); `Good` is not true by junk (it asserts the positive branch, the invertible transfer
and every bound).

Uses: Definition 18.1, Lemma 15.4, Lemma 15.5, Lemma 16.7, Lemma 17.5,
Lemma 19.9, Lemma 18.3, Lemma 18.6, Lemma 20.3, Proposition 17.1, Proposition 18.2,
  Proposition 19.4, Proposition 20.1, and in §14 `M9CountstepClaim` (the printed Proposition 14.1, through Theorem 3.3 below
`j`), all at one run with these parameters (§14.17); they read `P[Good] ≥ 1 - n^{-D₀}` for prescribed data and the two
bounds on `𝖺_j, 𝖾_j`. The level-`j` lemmas of §14 do not use this statement: they use `QD.InductionHypothesis`.

Words of the paper's proof (proof of Theorem 3.3): level zero by Lemma 14.21, Lemma 14.22, Lemma 14.23; for `j ≥ 1` the earlier
levels give Proposition 14.1, Lemma 14.9, Lemma 14.20, Lemma 14.22, Lemma 14.23; "`C_G` larger than the constants of
these two lemmas"; failure `n^{-D_raw} + O(n^{-D₀-5}) ≤ n^{-D₀}`; the error sums `∑ J_i^{-c} ≤ 2exp(-cM^{0.9})`,
`∑ (log J_i)^{-0.47} = M^{-0.423}/(B^{0.47} - 1)`; "This closes the strong induction." -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  -- L0: `C_pr`, `C_bulk`
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 items 1 and 10, and the thresholds of items 3, 6, 7 as functions of the earlier items
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  -- L1 item 15: `C_G`
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  -- L3: `D₀`; L7: `C_𝖺, C_𝖾`; L8: `M₀`
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∃ (Ca Ce : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    P {ω | ¬ GoodAtLevel Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG c j E 𝒢 Z
        (errorBoundA M p.B Ca j) (errorBoundE M p.B Ce p.γ₃ j)
        (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B j)).toNNReal ω)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D₀)) ∧
    errorBoundA M p.B Ca j ≤ (M : ℝ) ^ (-Numbers.densityBoundExp) ∧
    errorBoundE M p.B Ce p.γ₃ j ≤ (M : ℝ) ^ (-Numbers.formBoundExp)

end QD.Induction
