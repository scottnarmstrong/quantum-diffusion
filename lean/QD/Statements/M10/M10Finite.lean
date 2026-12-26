module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M9.Scalar

/-!
# Lemma 15.4 (Comparison with the real energy): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.M10Finite

/-- **Lemma 15.4** (setting §15; proof Lemma 15.4).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `c_*`, a deterministic field `cf` with (C3), the Brownian realization `W` (`QD.IsBrownianFamily`), the
  cube flow `H^Λ_s = QD.hermitianBM (walkMatrix cf Λ) W s`. "a bulk interval `I'`": `I' = [a, b]`, `-2 < a ≤ b < 2`.
* "We use admissible parameters of Section 14", the run parameters that occur in the statement: `C_pr`, `ν₀`, `q₀` (in
  (14.1), `QD.IsR1Bounds`) and `B` (in `J = J_j = QD.lengthJ M B j` and `n ≤ J^{B³}`). **Reading.** The prefix of
  Theorem 3.3 (`QD.Induction.Stmt`) restricted to the items needed, in the same order, with existential thresholds that are
  functions only of the earlier items: L0 `∃ C_pr⁰, ∀ C_pr ≥ C_pr⁰`; L1 `∃ ν₀max γ₂max, ∃ C_emp⁰ q_*⁰ m⁰, ∀ p : M9.Params`
  admissible with integral orders, `p.ν₀ ≤ ν₀max`, `p.γ₂ ≤ γ₂max`, `∀ C_emp ≥ C_emp⁰(p.ν₀, p.b, p.b₃)`, `q_*⁰(C_emp) ≤ p.q_* ≤
  p.m`, `m⁰(p.q_*) ≤ p.m` (the whole L1 block, since the conditions on `p` are linked through `C_emp`). Items that do not occur
  (`C_bulk`, `C_G`, `D₀`, `C_𝖺`, `C_𝖾`) are chosen inside the proof. Such statements compose by taking the max/min at each level.
* Constants: after the prefix, `∀ k D, ∃ M₀, ∀ M ≥
  M₀`, then the field, the probability space, `j`, `n`, `Λ`, the list. "The list degree `k` is fixed, and the threshold on `M` may
  depend on it" (Lemma 15.4).
* "Let `J = J_j`, `J^{90} ≤ n ≤ J^{B³}` and fix a cube of side `n`": literal; `IsCubeOfSide Λ n`.
* "a prescribed list of at most `n^k` choices of `E, E' ∈ I'` and `z = E' + iη` with `|E'-E| ≤ J^{-10}`, `n^{-2} ≤ η ≤ J^{-10}`":
  a deterministic `L : Finset (ℝ × ℝ × ℝ)` of triples `(E, E', η)` with these conditions and `card L ≤ n^k`.
* "outside an event of probability at most `n^{-D}`": outer probability of the complement `≤ n^{-D}`.
* "the real solution satisfies (14.1) at `E`": for every triple, there is a solution `g` on the positive branch at `E` at
  time `s_J` (`QD.IsPositiveBranch`) whose resolvent satisfies `QD.IsR1Bounds C_pr ν₀ q₀ J`. The positive branch is unique when it
  exists (Proposition 5.1), so `∃` is the paper's "the".
* (15.5) "`max_{x,y∈Λ} sup_{s_J≤s≤1} ‖(G_s(z) - G_{s_J}(E))_{xy}‖ ≤ J^{-7} + J^{-1/4}`": for every `s ∈ [s_J, 1]` the
  upper solution `g'` at `z` for `H^Λ_s` exists (added: `G_s(z)` presupposes it; it is the unique upper solution, §3.1) and,
  for every such `g'` and all `x, y ∈ Λ`, the block bound holds with `G_{s_J}(E)` the resolvent of the positive branch above.

Satisfiable: Brownian families exist; the list may be empty (then only the trivial event is asserted); with a nonempty list the
conclusion is the paper's.

Uses: Lemma 15.5 (a mesh list of `≤ CJ^{80B} ≤ n^k` triples with `E' = E`, the R1 block bounds at the mesh
points, (15.5) at `s = 1`; and the continuation event of the proof, see the report).

Words of the paper's proof: Theorem 3.3, (G1) and (G5) for the datum `(Λ, E, 𝒢, {E'+iη})`, `D_0 > D+k+2`; Lemma 14.2;
Proposition 12.1 with `h_* = J`; uniqueness in Proposition 5.1; initial estimate Definition 10.2; Proposition 11.1; Proposition
11.6. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  ∀ (k : ℕ) (D : ℝ), 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (j n : ℕ) (Λ : Finset Site), IsCubeOfSide Λ n →
    let J := lengthJ M B j
    J ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) →
  ∀ L : Finset (ℝ × ℝ × ℝ), (L.card : ℝ) ≤ (n : ℝ) ^ k →
    (∀ e ∈ L, e.1 ∈ Set.Icc a b ∧ e.2.1 ∈ Set.Icc a b ∧ |e.2.1 - e.1| ≤ J ^ (-10 : ℝ) ∧
      (n : ℝ) ^ (-2 : ℝ) ≤ e.2.2 ∧ e.2.2 ≤ J ^ (-10 : ℝ)) →
    let S := walkMatrix cf Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal
    P {ω | ¬ ∀ e ∈ L,
      let z : ℂ := (e.2.1 : ℂ) + (e.2.2 : ℂ) * Complex.I
      ∃ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W sJ ω) S sJ e.1 g ∧
        IsR1Bounds Cpr ν₀ q₀ J (hermitianBM S W sJ ω) (shiftedResolvent (hermitianBM S W sJ ω) S sJ (e.1 : ℂ) g) ∧
        ∀ s : ℝ≥0, sJ ≤ s → s ≤ 1 →
          (∃ g' : Λ → ℂ, IsUpperSolution (hermitianBM S W s ω) S s z g') ∧
          ∀ g' : Λ → ℂ, IsUpperSolution (hermitianBM S W s ω) S s z g' → ∀ x y : Λ,
            matOpNorm (block (shiftedResolvent (hermitianBM S W s ω) S s z g' -
              shiftedResolvent (hermitianBM S W sJ ω) S sJ (e.1 : ℂ) g) x y) ≤
              J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ))} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-D))

end QD.M10Finite
