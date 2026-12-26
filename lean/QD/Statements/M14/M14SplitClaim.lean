module

public import QD.Defs.M14.Shells

/-!
# The splitting identity (the splitting identity (19.1)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M14SplitClaim

/-- **Splitting identity**, §19.1 (19.1): "For every vector `v` on `𝖢`, the range of the
hopping gives `(H - λ)v = A(λ)v + ℛP_{∂𝖢}v`." Deterministic.

Clause map (paper clause; Lean form; difference and reason):

* The setting of Definition 19.1: `IsShellSetting H` (only the range `H_ab = 0` for `|a.1 - b.1|₁ > 1` is used); `x₀ : Site`,
  `l : ℕ`, `λ ∈ ℝ` (Lean name `s`).
* "For every vector `v` on `𝖢`": `v : shellBall x₀ l × Fin M → ℂ`, extended by zero ("We extend vectors by zero") to
  `extendCubeVec v : 𝓗`.
* "`(H - λ)v`": the vector with entries `∑_b H_ab v_b - λ v_a` (`H` acts on the finitely supported `v` by its matrix; the sum has
  finitely many nonzero terms).
* "`= A(λ)v + ℛP_{∂𝖢}v`": `A(λ)v` lives on `𝖢` and `ℛP_{∂𝖢}v` on `𝖢⁺`; both are extended by zero, `A(λ)v` first to `𝖢⁺` by
  `ballToPlus`; `P_{∂𝖢}` followed by `ℛ` is the restriction `ballToBoundary` ("We use `P_{∂𝖢}` … as a restriction when followed
  by `ℛ`"). The identity is asserted entrywise on `ℤ³ × Fin M`, which also says that `(H - λ)v` vanishes off `𝖢⁺`.

Not vacuous: `H = 0` satisfies `IsShellSetting` (essentially self-adjoint as the zero operator on a dense domain).

Uses: Proposition 19.3 (proof, Step 1, at `λ = E`), Lemma 19.8 (through the same identity at time `s_J`).

Words of the paper's proof: "the range of the hopping". -/
def Stmt : Prop :=
  ∀ (M : ℕ) (H : Mat M), IsShellSetting H →
  ∀ (x₀ : Site) (l : ℕ) (s : ℝ) (v : shellBall x₀ l × Fin M → ℂ),
  ∀ a : Site × Fin M,
    (∑' b : Site × Fin M, H a b * extendCubeVec v b) - (s : ℂ) * extendCubeVec v a =
      extendCubeVec (ballToPlus x₀ l *ᵥ (ballMatrix H x₀ l (s : ℂ) *ᵥ v) +
        shellLoad H x₀ l *ᵥ (ballToBoundary x₀ l *ᵥ v)) a

end QD.M14SplitClaim
