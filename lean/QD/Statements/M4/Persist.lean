module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral

/-!
# Proposition 8.11: the exact statement

 .
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.Persist

/-- **Proposition 8.11** (Definition 8.10; (P1)-(P3) §8.2;
proof Lemma 8.20, proof of Proposition 8.11).

Setting (Definition 8.1, written out by `QD.M4.IsOrbitalSetting`): `c_*`, `I = [a, b]`, the cube, `W` a Brownian family for
`ℱ`, `z = E + iη`, times `s₀ ≤ s_in < s_fin`, `L`, `ν₀`, `R = L^{ν₀}`, the initial input `H₀` with `g₀` on the branch at `s₀`, known at
`s_in`; the input path `H'` with inserted corrections `T`. The system is `cont` with `QD.M4.ContinuationSystem` (for every `ω`; its
datum `H'_{s_in}` is random) or `QD.M4.JumpSystem` (largest order `q_max(t)`). The trace field `g t ω` is the solution on the branch
wherever one exists (uniqueness: Proposition 5.1); `Hpre t` is the left limit of the input at a correction (the value before the jump)
with `gpre` on the branch, used by (P3). The left limit is required for almost every `ω` (`IsBrownianFamily` gives continuous
paths only almost surely; the conclusion is a probability bound, so a null set is immaterial).

Exit time (Definition 8.10): `QD.M4.exitTime s_in s_fin (ok ω)`, where `ok ω t` is: the branch at `t` (for `η = 0` the positive
branch must exist; for `η > 0` it always does), (8.3) (`QD.M4.BasicBounds`, and (8.4) for the continuation), the
conditions of the evolution with `ε₂` (`QD.M4.EvolutionCore`, (8.10) for the continuation, (8.11) with jumps), and the tests with
`θ = 1`. At a correction the value after the jump is tested (`H' t` is that value, `QD.M4.IsInputPath`); the tests at `t` use the
family of `t` (the doubling interval, `q_max(t)`).

Constants, in the paper's order: "let `ε₂` be smaller than a constant depending on `I` and `c_*`" (`∃ ε₂₀`
after `I, c_*`); "`C_w, C_cor ≥ 1`"; "let the constant of each family be larger than one depending on `I, c_*, C_w` and its order"
(`∃ Cfam₀ : ℕ → ℝ` after `C_w`, `C_d ≥ Cfam₀ q_*`, `C_fam ≥ Cfam₀ q`); "let `q_*` be larger than one depending on `I, c_*, C_w` and
`q_pol`" (`∀ q_pol ∃ q_*₀ ∀ q_* ≥ q_*₀`); `C_cor` is quantified after `q_*₀` and before `q_*`, so neither `Cfam₀` nor `q_*₀`
depends on it (only `L₀` does); "If `L` is larger than a constant depending on `I, c_*, C_w, C_cor, q_pol` and the tested
families, their orders and constants" (`∃ L₀` after `C_cor`, `C_d` and `further`). The data `ν₀`, `n`, `Λ`, `c`, `M`, `z`, times, `J`, `T`,
`q_max` come after `L` (uniform in them).

Clause map (paper clause; Lean form; difference and reason):
* "Assume (P1)-(P3)": `QD.M4.PersistP1` (continuation, every `ω`), `QD.M4.PersistP2`, `QD.M4.PersistP3` over the corrections in
  `(s_in, s_ex]` (`T` lies in `(s_in, s_fin]`), with jumps.
* "and the orbital tests of Definition 8.5 at `s_in` with right sides multiplied by `1/8`": `tests (1/8) s_in ω` for every `ω`.
* "then outside an event of probability at most `exp(-L^{0.00004})` given the information at `s_in`, the orbital tests hold with right
  sides multiplied by `3/4` at every time `s ≤ s_ex`": for every `A ∈ ℱ_{s_in}`, `P(A ∩ bad) ≤ exp(-L^{4·10⁻⁵}) P(A)`, `bad` the set of
  `ω` with a time `s ∈ [s_in, s_ex(ω)]` at which `tests (3/4)` fails (`P` of a possibly non-measurable set is its outer measure: the
  statement is not weaker).

Uses: Proposition 13.2 (§13), Proposition 11.1 (§11): both need the conditional form given `ℱ_{s_in}` and the tests with `3/4` up to
`s_ex` (so that the exit is caused by the other bounds).

Not vacuous: `IsProbabilityMeasure P`; the setting is satisfiable (Brownian family, constant input path with `T = ∅`); the hypotheses
on `g` are satisfied by the branch (Proposition 5.1).

Words of the paper's proof: (8.31), (8.32), (8.33); Lemma 8.17, Lemma 8.18, Lemma 8.19, Lemma 8.20;
(8.25); Freedman's inequality with damping; nets of unit vectors; doubling intervals; (P2) and (P3) for the corrections. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧
  ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ Cfam₀ : ℕ → ℝ, (∀ q, 1 ≤ Cfam₀ q) ∧
  ∀ qpol : ℕ, ∃ qstar₀ : ℕ, 1 ≤ qstar₀ ∧
  ∀ Ccor : ℝ, 1 ≤ Ccor →
  ∀ qstar : ℕ, qstar₀ ≤ qstar → ∀ (Cd : ℝ) (further : List (ℕ × ℝ)),
  ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M →
  ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ),
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
    (Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gpre : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    -- the system, with the family constants large
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧
      Cfam₀ qstar ≤ Cd ∧ ∀ F ∈ further, Cfam₀ F.1 ≤ F.2) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    -- the trace fields are those of the branch wherever it exists; `Hpre t` is the value before the jump at a correction
    (∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) S t z g') → M4.IsStabilityBranch (H' t ω) S t z (g t ω)) →
    (∀ᵐ ω ∂P, ∀ t ∈ T, Filter.Tendsto (fun u => H' u ω) (nhdsWithin t (Set.Iio t)) (nhds (Hpre t ω))) →
    (∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) S t z g') → M4.IsStabilityBranch (Hpre t ω) S t z (gpre t ω)) →
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let G₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let tests : ℝ → ℝ≥0 → Ω → Prop := fun θ t ω => if cont then
        M4.ContinuationTests θ S (g₀ ω) (G₀ ω) (G t ω) n J η t sIn sFin qstar Cd further
      else M4.JumpTests θ S (g₀ ω) (G₀ ω) (G t ω) L η t qpol qstar (qmax t)
    -- the bounds of Definition 8.6, Definition 8.9, Definition 8.5 at a time, with the branch
    let ok : Ω → ℝ → Prop := fun ω t => M4.IsStabilityBranch (H' t.toNNReal ω) S t z (g t.toNNReal ω) ∧
      M4.BasicBounds n L R (hf t) (G₀ ω) (G t.toNNReal ω) ∧ (cont = true → M4.OffDiagonalBound R (H' t.toNNReal ω)) ∧
      M4.EvolutionCore S t η m n R ε₂ (G t.toNNReal ω) (g t.toNNReal ω) ∧
      (cont = true → M4.MomentHyp S t η m (G t.toNNReal ω)) ∧
      (cont = false → M4.JumpWeightedHyp S L t η qstar (g₀ ω) (G t.toNNReal ω)) ∧ tests 1 t.toNNReal ω
    let sEx : Ω → ℝ := fun ω => M4.exitTime sIn sFin (ok ω)
    -- (P1)-(P3)
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    (cont = false → M4.PersistP2 Ccor L η sIn sFin T qstar qmaxIn) →
    (cont = false → ∀ ω, M4.PersistP3 S (g₀ ω) (G₀ ω) L η qpol qstar qmax (T.filter fun t => (t : ℝ) ≤ sEx ω)
      (fun t => shiftedResolvent (Hpre t ω) S t z (gpre t ω)) (fun t => G t ω)) →
    -- the tests at `s_in` with right sides multiplied by `1/8`
    (∀ ω, tests (1 / 8) sIn ω) →
    ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
      P (A ∩ {ω | ∃ t : ℝ≥0, sIn ≤ t ∧ (t : ℝ) ≤ sEx ω ∧ ¬ tests (3 / 4) t ω}) ≤
        ENNReal.ofReal (Real.exp (-(L ^ (4 / 10 ^ 5 : ℝ)))) * P A

end QD.Persist
