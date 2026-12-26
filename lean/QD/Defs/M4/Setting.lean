module

public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Directions
public import QD.Defs.Setting.Lengths

/-!
# Definition 8.1 and Definition 8.2: the setting of the orbital tests and the two systems (§8)

Sources: (Definition 8.1) (Definition 8.2),
§7.1 and ("on the branch of Proposition 5.1").

**Random and deterministic parts.** The setting has a random part (the Brownian family `W`, the input path `H'`, the initial input
known at `s_in`), stated by `QD.M4.IsInputPath` and `QD.M4.IsOrbitalSetting`, and a deterministic part at each time (the shifted
resolvent `G = G_s(z)` of `H'_s`, its trace field `g`, the initial resolvent `G_{s₀}` with trace field `g_{s₀}`), on which the
tests and bounds of `QD/Defs/M4/Tests.lean` and `QD/Defs/M4/Bounds.lean` are predicates. Times of paths are `ℝ≥0`, as in
`QD.IsBrownianFamily`.

**The branch.** The resolvent at a time is not chosen: `QD.M4.IsStabilityBranch` says that a trace field is the solution on the
branch of Proposition 5.1 (the upper solution for `η > 0`, the positive branch at `E + i0` for `η = 0`); uniqueness is Proposition
5.1.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M4

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The trace field `g` is the solution of the shifted equation with input `H'` at time `s` and parameter `z` on the branch of
Proposition 5.1 (§7.1, Definition 8.1): the upper solution (`QD.IsUpperSolution`) when `Im z > 0`, the positive branch
at `E = Re z` (`QD.IsPositiveBranch`, which includes `s < 1`) when `Im z = 0`. -/
def IsStabilityBranch {σ : Type*} [Fintype σ] [DecidableEq σ] (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (S : Matrix σ σ ℝ)
    (s : ℝ) (z : ℂ) (g : σ → ℂ) : Prop :=
  IsUpperSolution H' S s z g ∨ (z.im = 0 ∧ IsPositiveBranch H' S s z.re g)

/-- The numerical conditions of the setting (Definition 8.1): `z = E + iη` with `E ∈ I` and `0 ≤ η ≤ 1`; times
`s₀ ≤ s_in < s_fin` in `[1/2, 1]`, with `s_fin < 1` if `η = 0`; a length `L ≥ 2`; `0 < ν₀ ≤ 10⁻¹⁶` (then `R = L^{ν₀}`,
`QD.M3.lengthR`). -/
def SettingParams (I : Set ℝ) (ν₀ L : ℝ) (z : ℂ) (s₀ sIn sFin : ℝ) : Prop :=
  z.re ∈ I ∧ 0 ≤ z.im ∧ z.im ≤ 1 ∧ 1 / 2 ≤ s₀ ∧ s₀ ≤ sIn ∧ sIn < sFin ∧ sFin ≤ 1 ∧ (z.im = 0 → sFin < 1) ∧ 2 ≤ L ∧
    0 < ν₀ ∧ ν₀ ≤ 1 / 10 ^ 16

/-- An input path (Definition 8.1): an adapted Hermitian path `H'_s` on `Λ`, `s_in ≤ s ≤ s_fin`, such that `H'_s - H^Λ_s` is
constant
except at the finitely many times of `T ⊆ (s_in, s_fin]` fixed in advance, the inserted corrections, where it jumps (the value at a
correction is the value after the jump, Definition 8.10). Here `H^Λ_s = QD.hermitianBM S W s` is built from the lattice family `W`.
The jump at a correction `t` is then measurable with respect to the information at `t`, since `H'_t` and `H^Λ_t` are; the
independence of the increments of `H^Λ` after each time from the information at that time is the Brownian property of `W`
(`QD.IsBrownianFamily`, asserted by `QD.M4.IsOrbitalSetting`). -/
def IsInputPath {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sIn sFin : ℝ≥0)
    (T : Finset ℝ≥0) : Prop :=
  (∀ t ∈ T, sIn < t ∧ t ≤ sFin) ∧
    (∀ s, sIn ≤ s → s ≤ sFin → Measurable[ℱ s] (H' s) ∧ ∀ ω, (H' s ω).IsHermitian) ∧
    ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ T, ¬ (s < u ∧ u ≤ t)) → ∀ ω,
      H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω

/-- The setting of the orbital tests, Definition 8.1: the field `c` satisfies (C3) with the constant
`c_* ∈ (0, 1/12]` fixed with the law (§1.2, 69: "Fix `c_* ∈ (0, 1/12]`", "`c_{xy} ≥ c_*` on every
nearest-neighbor bond, and `∑_y c_{xy} ≤ 1/2`"); `Λ` is a
cube of side `n` with walk matrix `S = QD.walkMatrix c Λ`; `W` is a lattice family of independent Brownian motions for the
filtration `ℱ` (which gives `H^Λ_s`, conditionally on `c`); the parameters satisfy `QD.M4.SettingParams`; `H₀` is a Hermitian input
known at `s_in` and `g₀` the trace field of the shifted resolvent `G_{s₀}` of `H₀` at `s₀`, on the branch of Proposition 5.1; `H'`
is
an input path with inserted corrections `T`. The resolvent `G = G_s(z)`, `g` and `X_s` at a time `s` are those of `H'_s` on the
branch of Proposition 5.1 (statements quantify over `g` with `QD.M4.IsStabilityBranch`). -/
def IsOrbitalSetting {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (c : Cond) (cstar : ℝ)
    (n : ℕ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (I : Set ℝ) (ν₀ L : ℝ) (z : ℂ) (s₀ : ℝ) (sIn sFin : ℝ≥0)
    (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (T : Finset ℝ≥0) : Prop :=
  (0 < cstar ∧ cstar ≤ 1 / 12 ∧ (∀ x j, cstar ≤ c x j) ∧ ∀ x, c.degree x ≤ 1 / 2) ∧ IsCubeOfSide Λ n ∧ IsBrownianFamily P ℱ W ∧
    SettingParams I ν₀ L z s₀ sIn sFin ∧
    Measurable[ℱ sIn] H₀ ∧ (∀ ω, (H₀ ω).IsHermitian ∧ IsStabilityBranch (H₀ ω) (walkMatrix c Λ) s₀ z (g₀ ω)) ∧
    IsInputPath ℱ (walkMatrix c Λ) W H' sIn sFin T

/-- The conditions of the tests for the continuation, Definition 8.2 (i): `L = J`, `s_in ≥ s_J`, `M ≤ R`, no
inserted corrections, `(H'_{s_in})_{xy} = 0` for `|x - y|₁ > 1` (range one, `QD.IsRangeOne`), the base family of order
`q_* ≥ 1` with constant `C_d ≥ 1`, and further families `(q, C_fam)` with `q ≥ q_*`, `C_fam ≥ C_d`. The remaining data of the
system, `h̃ = h` and `q_pol = 10⁹`, are fixed in `QD.M4.ContinuationTests`. -/
def ContinuationSystem (J L R sIn : ℝ) (T : Finset ℝ≥0) (Hin : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (qstar : ℕ) (Cd : ℝ)
    (further : List (ℕ × ℝ)) : Prop :=
  L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ R ∧ T = ∅ ∧ IsRangeOne Hin ∧ 1 ≤ qstar ∧ 1 ≤ Cd ∧
    ∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2

/-- The conditions of the tests with jumps, Definition 8.2 (ii): `ν₀ = 10⁻¹⁶`, `s_fin < 1`, an integer
`q_pol ≥ 1` with `(M|Λ|)^{1/(2q_pol)} ≤ L^{5·10⁻⁶}`, one family of order `q_* ≥ 1`, and a largest order `q_max(t) ≥ q_*`, constant
between the inserted corrections `T` and decreased by three at each: `q_max(t) = q_max(s_in) - 3 #{u ∈ T : u ≤ t}` (the value
at a correction is the value after it). The remaining datum `h̃ = τ^{-1/2}` is fixed in `QD.M4.JumpTests`. -/
def JumpSystem (ν₀ sFin L : ℝ) (qpol qstar : ℕ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ) : Prop :=
  ν₀ = 1 / 10 ^ 16 ∧ sFin < 1 ∧ 1 ≤ qpol ∧ ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧
    1 ≤ qstar ∧ (∀ t, qmax t = qmaxIn - 3 * (T.filter fun u => u ≤ t).card) ∧ qstar ≤ qmaxIn - 3 * T.card

end QD.M4
