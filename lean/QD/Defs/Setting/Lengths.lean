module

public import QD.Defs.Setting.Numbers
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fintype.Pi

/-!
# Lengths, times, grids of level `j`, the energy intervals and the error bounds (§3)

Source: §3.1 (lengths, `τ`, `ℓ_J`, `s_J`, grids of level `j`, cells) (`I_sym`, `b_bulk`,
`I_j`), §3.2 ((3.3)).

The definitions of §3 at level `j` depend on `j` only through `J = J_j`; they take `J : ℝ` as an argument and statements put
`J = QD.lengthJ M B j`. The structural parameters (`B`, `C_bulk`, `C_𝖺`, `C_𝖾`, `γ₃`, …) are explicit arguments; their constraints
(`ν₀ ∈ (0, 10^{-16}]`, `γ₃ > 0`, …) are asserted by the statements.
-/

@[expose] public section

namespace QD

/-- The lengths `J₀ = exp(M^{0.9})`, `J_{j+1} = J_j^B` (§3.1). -/
noncomputable def lengthJ (M : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => Real.exp ((M : ℝ) ^ Numbers.lengthExp)
  | j + 1 => lengthJ M B j ^ B

/-- `τ = J^{-2}` (§3.1). -/
noncomputable def tauOf (J : ℝ) : ℝ :=
  J ^ (-2 : ℝ)

/-- The time `s_J = 1 - J^{-2}` (§3.1). -/
noncomputable def timeOf (J : ℝ) : ℝ :=
  1 - J ^ (-2 : ℝ)

/-- `ℓ_J = ⌈J^{0.6}⌉` (§3.1). -/
noncomputable def ellOf (J : ℝ) : ℕ :=
  ⌈J ^ Numbers.cellExp⌉₊

/-- A grid of level `j` on the cube `Λ` (§3.1: "a product of partitions of its sides into intervals of lengths
in `[ℓ_J, 3ℓ_J]`, and its cells are the resulting boxes"), with `ℓ = ℓ_J`: `Λ = cube a n`, and there are partitions `Pᵢ` of the
sides `{aᵢ+1, …, aᵢ+n}` into intervals of `ℓ` to `3ℓ` sites such that the cells of `𝒢` are the products of one interval of each
`Pᵢ`. -/
def IsGridOfLevel (ℓ : ℕ) (Λ : Finset (Fin 3 → ℤ)) (𝒢 : Finpartition Λ) : Prop :=
  ∃ (a : Fin 3 → ℤ) (n : ℕ), Λ = cube a n ∧
    ∃ P : (i : Fin 3) → Finpartition (Finset.Icc (a i + 1) (a i + n)),
      (∀ i, ∀ I ∈ (P i).parts, (∃ u v : ℤ, I = Finset.Icc u v) ∧ ℓ ≤ I.card ∧ I.card ≤ 3 * ℓ) ∧
      𝒢.parts = (Fintype.piFinset fun i => (P i).parts).image Fintype.piFinset

/-- `b_bulk = 1 + ½ max_{E ∈ I} |E|` (§3.1), for a compact interval `I ⊂ (-2, 2)`. -/
noncomputable def bBulk (I : Set ℝ) : ℝ :=
  1 + sSup ((fun E => |E|) '' I) / 2

/-- `I_sym = [-b_bulk, b_bulk]` (§3.1). -/
noncomputable def intervalSym (I : Set ℝ) : Set ℝ :=
  Set.Icc (-bBulk I) (bBulk I)

/-- The enlargement `C_bulk ∑_{i > j} J_i^{-2}` of `I_sym` at level `j` (§3.1). The series converges for
`B > 1`, `M ≥ 1` (statements assert the parameters; a non-summable series would give Lean's `0`). Statements assert
`C_bulk ≥ 0` (else `I_j` is smaller than `I_sym`). -/
noncomputable def bulkEnlargement (M : ℕ) (B Cbulk : ℝ) (j : ℕ) : ℝ :=
  Cbulk * ∑' i : ℕ, lengthJ M B (j + 1 + i) ^ (-2 : ℝ)

/-- `I_j`: `I_sym` enlarged at each end by `C_bulk ∑_{i>j} J_i^{-2}` (§3.1). -/
noncomputable def intervalJ (I : Set ℝ) (M : ℕ) (B Cbulk : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (-bBulk I - bulkEnlargement M B Cbulk j) (bBulk I + bulkEnlargement M B Cbulk j)

/-- The error bound `𝖺_j = 2M^{-0.46} + C_𝖺 ∑_{i=1}^{j} (J_{i-1}^{-0.1} + J_i^{-0.0001})` (§3.2). -/
noncomputable def errorBoundA (M : ℕ) (B Ca : ℝ) (j : ℕ) : ℝ :=
  2 * (M : ℝ) ^ (-Numbers.initialErrorExp) +
    Ca * ∑ i ∈ Finset.range j,
      (lengthJ M B i ^ (-Numbers.flowIncrementExp) + lengthJ M B (i + 1) ^ (-Numbers.removalIncrementExp))

/-- The error bound `𝖾_j = 2M^{-0.46} + C_𝖾 ∑_{i=1}^{j} ((log J_i)^{-0.47} + J_i^{-γ₃})` (§3.2). -/
noncomputable def errorBoundE (M : ℕ) (B Ce γ₃ : ℝ) (j : ℕ) : ℝ :=
  2 * (M : ℝ) ^ (-Numbers.initialErrorExp) +
    Ce * ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M B (i + 1)) ^ (-Numbers.gluingIncrementExp) + lengthJ M B (i + 1) ^ (-γ₃))

end QD
