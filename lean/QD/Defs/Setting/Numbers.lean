module

public import Mathlib.Basic.Real.Basic

/-!
# The numbers of Table 1 (§3)

Source: §3.2 (Table 1, "The numbers in Definition 3.1 and Definition 3.2 and in
(3.3)"). Each number is a named constant, used by `QD/Defs/Setting/Lengths.lean` and `QD/Defs/Setting/Inputs.lean`, with
its row of the table. The numbers `ν₀/2`, `3ν₀/4`, `3γ₃` and `B³` depend on structural parameters and are written in place.
-/

@[expose] public section

namespace QD.Numbers

/-- `0.9`: `J₀ = exp(M^{0.9})` ("below `J₀^{B³}` the logarithm of the side is at most `M^{0.95}`"). -/
noncomputable def lengthExp : ℝ := 0.9

/-- `90`: the side `n` of the cube of a datum satisfies `J^{90} ≤ n` ("cubes contain the subcubes of side `⌈J^{80}⌉`"). -/
noncomputable def minSideExp : ℝ := 90

/-- `0.6`: `ℓ_J = ⌈J^{0.6}⌉` ("cells between the range one and `J`"). -/
noncomputable def cellExp : ℝ := 0.6

/-- `10`: parameters of `Z` within `J^{-10}` of `E`, heights at most `J^{-10}` ("parameters of `Z` near `E`, seen by the real
form"). -/
noncomputable def paramExp : ℝ := 10

/-- `1000`: the excesses are `L^{1000}` norms ("mean of the excesses, allowing a few bad sites"). -/
def excessExp : ℕ := 1000

/-- `200`: the power in the displacement errors ("decay of `X⁺ - K⁺` beyond `h`"). -/
def displacementPower : ℕ := 200

/-- `1/5`: the bound on the displacement errors. -/
noncomputable def displacementBound : ℝ := 1 / 5

/-- `0.43`: the same-sign error at most `M^{-0.43}` ("stability of the shift"). -/
noncomputable def sameSignExp : ℝ := 0.43

/-- `0.46`: the errors at `J₀`, `2 M^{-0.46}` in (3.3). -/
noncomputable def initialErrorExp : ℝ := 0.46

/-- `0.45`: the bound `𝖺_j ≤ M^{-0.45}` (Theorem 3.3). -/
noncomputable def densityBoundExp : ℝ := 0.45

/-- `0.41`: the bounds `𝖾_j ≤ M^{-0.41}` and the errors at `Z` at most `C_G M^{-0.41}`. -/
noncomputable def formBoundExp : ℝ := 0.41

/-- `0.1`: the increment `J_{i-1}^{-0.1}` of `𝖺` (flow). -/
noncomputable def flowIncrementExp : ℝ := 0.1

/-- `0.0001`: the increment `J_i^{-0.0001}` of `𝖺` (removal). -/
noncomputable def removalIncrementExp : ℝ := 0.0001

/-- `0.47`: the increment `(log J_i)^{-0.47}` of `𝖾` (gluing). -/
noncomputable def gluingIncrementExp : ℝ := 0.47

/-- `4`: the mixed form (3.2) at most `C_G J^{-4}`. -/
noncomputable def mixedFormExp : ℝ := 4

end QD.Numbers
