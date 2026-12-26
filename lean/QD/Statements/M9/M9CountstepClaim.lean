module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M8.Setup

/-!
# Claim `M9CountstepClaim` (Proposition 14.1 at level `j` under the induction hypothesis): the exact statement

Source: (statement of
Proposition 14.1) ("Proof of Proposition 14.1 assuming Theorem 3.3 below `j`"). 
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9CountstepClaim

/-- **Claim `M9CountstepClaim`**: Proposition 14.1 at a level `j ≥ 1` assuming Theorem 3.3 below
`j`, which is what the paper's proof (proof of Proposition 14.1 "Proof of Proposition 14.1 assuming Theorem 3.3 below `j`")
establishes, and what Lemma 14.9 ("Suppose Theorem 3.3 holds below `j ≥ 1`") and the proof of
Theorem 3.3 ("the earlier levels give Proposition 14.1") use.

Clause map: as `QD.Levelcount.Stmt` (every clause, the same reading of the distance and of the prescribed sites), with:
* after the structural parameters and `N_*`: `∀ C_G`, `∃ D₀min ∀ D₀ ≥ D₀min` (the threshold of Theorem 3.3 covering the
  prescribed lists, §14.2), `∀ C_𝖺 C_𝖾`, all before the count parameters and `M₀`: the induction hypothesis "enters only
  through the probability thresholds `9/10` (start), `Θ^{-11}` (cells) and `> 1/4` (transport). It is never added to the
  exception", so `N_*` and the count exponents do not depend on them; `M₀` may (the earlier error bounds
  `𝖺_i ≤ M^{-0.45}`, `𝖾_i ≤ M^{-0.41}` need `M ≥ M₀(C_𝖺, C_𝖾)`);
* the hypothesis `QD.InductionHypothesis (Icc a b) C_pr ν₀ C_emp q₀ B γ₃ C_G C_bulk C_𝖺 C_𝖾 D₀ M c P W j` (`IH(j)`), for the same
  field and Brownian family.

Why a separate statement: this is the per-level form of the count (`levelcount[j]` depends on `IH(j)`), so that the level-`j`
lemmas of
§14 and `M9InductionstepClaim` depend on it and not on the printed Proposition 14.1, which is proved after Theorem 3.3; the graph
is acyclic.

Not vacuous: as `QD.Levelcount.Stmt`; `IH(1)` is level zero only.

Uses: Lemma 14.9 (with `k_* = 3`), `M9InductionstepClaim` (through Lemma 14.9), Proposition 14.1 (printed form, with
Theorem 3.3). Words of the proof: as Proposition 14.1. -/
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
  ∃ NStar : ℕ → ℕ,
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∀ cp : M9.CountParams, cp.Admissible → NStar cp.kStar ≤ cp.NStar →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ j : ℕ, 1 ≤ j →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
    let J := lengthJ M p.B j
    J ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ 3 * J ^ (100 : ℝ) →
  ∀ x₀ : Fin 3 → ℤ, x₀ ∈ Λ → ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω
    -- the count on the set `A` of sites
    let CountAt : Finset Λ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun A H' =>
      cp.kStar * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E H')) (orbitalsOf M A)) (J ^ (-cp.νStar))
    P {ω | ¬ ∃ A : Finset Λ, A.Nonempty ∧ A.card ≤ cp.NStar ∧
        (∀ x ∈ A, supDist x₀ x.1 ≤ countRadius cp.cRad J M) ∧ CountAt A (H ω)} ≤
      ENNReal.ofReal (J ^ (-cp.D₁)) ∧
    (M8.IsSmallOrbitalCase M (countTheta cp.Ccnt J) →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        (∀ t : ℕ, t ≤ cp.kStar → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ) →
        P {ω | ¬ CountAt (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ cp.kStar ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1)
            (H ω)} ≤
          ENNReal.ofReal (J ^ (-cp.D₁)))

end QD.M9CountstepClaim
