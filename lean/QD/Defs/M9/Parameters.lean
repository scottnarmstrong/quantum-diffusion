module

public import QD.Defs.Setting.Lengths

/-!
# The parameters of the length induction (§14.2) and the logarithmic scales `Θ`, `Θ_sel`

Source: §14.1 (count parameters, `Θ = C_cnt log J`) (Section 14.2, the
restrictions (14.3), the confidences), §14.3 (the preceding level `J_-`), §14.11 (`Θ_sel = C_sel log J`).

**What is literal here.** The paper fixes the parameters in an order (levels L1–L7) and states both literal
inequalities and clauses "sufficiently large for …" (a later statement). Only the literal inequalities are definitions: they are
the predicates `QD.M9.Params.Admissible`, `QD.M9.CountParams.Admissible` and `QD.M9.RunConfidences`. A clause "sufficiently large
for Lemma X" is a threshold that the statement of `X` (or of Theorem 3.3) quantifies; it is not part of these predicates. The
order of choice is the statements' quantifier order, not a property of these records.
-/

@[expose] public section

namespace QD

namespace M9

/-- The structural parameters named in (14.3) (§14.2), as real numbers (orders are integers in the paper;
statements that need integrality assert it). `γ₂` is the exponent of Lemma 14.11 and Lemma 14.12.
The parameters given by formulas (`B₀`, `B_s`, `b₁`, `γ`, `b₂`, `γ₃`) are the functions below, not fields. -/
structure Params where
  /-- `ν₀`, the exponent of the crude bounds. -/
  ν₀ : ℝ
  /-- `b`, the exponent of the initial length `M^b`. -/
  b : ℝ
  /-- `b₃`, the ratio of logarithms in the choice of `J_-` (§14.3). -/
  b₃ : ℝ
  /-- `q_*`, the base order of the tests. -/
  qStar : ℝ
  /-- `m`, the largest order needed in Proposition 11.7. -/
  m : ℝ
  /-- `q₀`, the order of the profile in the crude bounds. -/
  q₀ : ℝ
  /-- `b₀`, the exponent of `Θ` at the first level of the transport (proof of Lemma 14.8). -/
  b₀ : ℝ
  /-- `b₄`, the exponent of `h_* = J_-^{b₄}` (Lemma 14.7). -/
  b₄ : ℝ
  /-- `b₅`, the exponent of `ℓ = J_-^{b₅}` (proof of Lemma 14.8). -/
  b₅ : ℝ
  /-- `q_mid`, the profile order for removing a correction. -/
  qMid : ℝ
  /-- `γ₁`, the exponent of the removal bounds (14.28). -/
  γ₁ : ℝ
  /-- `γ₂`, the exponent of Lemma 14.11 and Lemma 14.12. -/
  γ₂ : ℝ
  /-- `B`, the ratio `log J_{j+1} / log J_j`. -/
  B : ℝ
  /-- `γ₄`, the exponent of the tail radii `J^{1+γ₄/…}`. -/
  γ₄ : ℝ

namespace Params

/-- `B₀ = 10⁶(q₀ + 201)` (§14.2). -/
noncomputable def B₀ (p : Params) : ℝ :=
  10 ^ 6 * (p.q₀ + 201)

/-- `B_s = 4B₀ + 100`, the exponent of the support size of a correction (§14.2, (14.7)). -/
noncomputable def Bs (p : Params) : ℝ :=
  4 * p.B₀ + 100

/-- `b₁ = b₀ b₅` (§14.2). -/
noncomputable def b₁ (p : Params) : ℝ :=
  p.b₀ * p.b₅

/-- `γ = γ₁/10⁵` (§14.2). -/
noncomputable def γ (p : Params) : ℝ :=
  p.γ₁ / 10 ^ 5

/-- `b₂ = 2Bb₁` (§14.2). -/
noncomputable def b₂ (p : Params) : ℝ :=
  2 * p.B * p.b₁

/-- `γ₃ = (1/10) min{γ₂, 1/(10B), 0.1}` (§14.2). -/
noncomputable def γ₃ (p : Params) : ℝ :=
  (1 / 10) * min p.γ₂ (min (1 / (10 * p.B)) 0.1)

/-- The literal restrictions (14.3) (§14.2), with `γ₂ > 0` (Lemma 14.11):
`0 < ν₀ ≤ 10^{-16}`, `b > 10³/ν₀`, `b₃ > 26000·10^{16}`, `q₀ > 10^{13}(1 + max{q_*, m})`, `b₀ > 100b`, `b₄ > 10⁷B_s`,
`b₅ > 100b₄`, `q_mid ≥ 4(q₀ + 210)`, `0 < γ₁ < 10^{-6}ν₀`,
`B > max{300·10⁹ b₁b₃, 1000b₃, 1000b₅, 100(B_s + 100)(q_mid + 100)/γ}`, `0 < γ₄ < min{γ₃/100, 10^{-6}/201}`. -/
def Admissible (p : Params) : Prop :=
  0 < p.ν₀ ∧ p.ν₀ ≤ 10 ^ (-16 : ℤ) ∧ 10 ^ 3 / p.ν₀ < p.b ∧ 26000 * 10 ^ 16 < p.b₃ ∧
    10 ^ 13 * (1 + max p.qStar p.m) < p.q₀ ∧ 100 * p.b < p.b₀ ∧ 10 ^ 7 * p.Bs < p.b₄ ∧ 100 * p.b₄ < p.b₅ ∧
    4 * (p.q₀ + 210) ≤ p.qMid ∧ 0 < p.γ₁ ∧ p.γ₁ < 10 ^ (-6 : ℤ) * p.ν₀ ∧ 0 < p.γ₂ ∧
    max (300 * 10 ^ 9 * p.b₁ * p.b₃) (max (1000 * p.b₃) (max (1000 * p.b₅) (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ))) < p.B ∧
    0 < p.γ₄ ∧ p.γ₄ < min (p.γ₃ / 100) (10 ^ (-6 : ℤ) / 201)

end Params

/-- The parameters of the spectral count (§14.1): an integer `k_* ≥ 1`, `ν_*, c_rad, D₁ > 0`, `C_cnt`, `c_box`; `N_*` is
the integer of Proposition 14.1. -/
structure CountParams where
  /-- `k_*`, the number of orbital multiples counted. -/
  kStar : ℕ
  /-- `ν_*`, the exponent of the eigenvalue threshold `J^{-ν_*}`. -/
  νStar : ℝ
  /-- `c_rad`, the radius constant. -/
  cRad : ℝ
  /-- `D₁`, the confidence exponent of the count. -/
  D₁ : ℝ
  /-- `C_cnt`, with `Θ = C_cnt log J`. -/
  Ccnt : ℝ
  /-- `c_box`, the constant of the observation cube in the second case of (13.1). -/
  cBox : ℝ
  /-- `N_*`, the largest number of sites in Proposition 14.1. -/
  NStar : ℕ

namespace CountParams

/-- The literal conditions on the count parameters (§14.1): `k_* ≥ 1`, `ν_*, c_rad, D₁ > 0`, `C_cnt > 10(1 + D₁)`,
`c_box > 0` and `3c_box C_cnt < c_rad`. -/
def Admissible (cp : CountParams) : Prop :=
  1 ≤ cp.kStar ∧ 0 < cp.νStar ∧ 0 < cp.cRad ∧ 0 < cp.D₁ ∧ 10 * (1 + cp.D₁) < cp.Ccnt ∧ 0 < cp.cBox ∧
    3 * cp.cBox * cp.Ccnt < cp.cRad

end CountParams

/-- The literal conditions on the confidences of one run (§14.2), for the parameters `p`, the count parameters `cp` of
the proof of Theorem 3.3, the constant `c₁₀₀` (mesh losses of Lemma 14.10 at precision `100`) and the sum `κ ≥ 0`
of the fixed list exponents: `D₀ ≥ 10`, `D_raw > D₀ + 115 + c₁₀₀`, `C_sel > 100(1 + D_raw)B³ + 500 + κ`,
`D₁ > 100(1 + D_raw)B³ + 500 + κ`, `C_cnt > 10(1 + D₁)`, `k_* = 3`, `0 < ν_* ≤ γ/500`, `3c_box C_cnt < c_rad`. The thresholds
"above the threshold of Theorem 3.3", "sufficiently large for Lemma 14.13", "`c_rad` sufficiently small for
Lemma 14.9" and the exponents of Proposition 13.3 are quantified by the statements. -/
def RunConfidences (p : Params) (cp : CountParams) (c₁₀₀ κ D₀ Draw Csel : ℝ) : Prop :=
  0 ≤ κ ∧ 10 ≤ D₀ ∧ D₀ + 115 + c₁₀₀ < Draw ∧ 100 * (1 + Draw) * p.B ^ 3 + 500 + κ < Csel ∧
    100 * (1 + Draw) * p.B ^ 3 + 500 + κ < cp.D₁ ∧ 10 * (1 + cp.D₁) < cp.Ccnt ∧ cp.kStar = 3 ∧ 0 < cp.νStar ∧
    cp.νStar ≤ p.γ / 500 ∧ 3 * cp.cBox * cp.Ccnt < cp.cRad

end M9

/-- `Θ = C_cnt log J` (§14.1). -/
noncomputable def countTheta (Ccnt J : ℝ) : ℝ :=
  Ccnt * Real.log J

/-- `Θ_sel = C_sel log J` (§14.11). -/
noncomputable def selTheta (Csel J : ℝ) : ℝ :=
  Csel * Real.log J

/-- `J_j` is the largest level at most `x`: `J_j ≤ x < J_{j+1}` (§14.3: "take the largest level `J_- ≤ ℓ^{1/b₃}`").
A predicate; for `B > 1`, `M ≥ 1` and `x ≥ J₀` exactly one `j` satisfies it (the lengths increase), a separate statement. -/
def IsLargestLevelBelow (M : ℕ) (B x : ℝ) (j : ℕ) : Prop :=
  lengthJ M B j ≤ x ∧ x < lengthJ M B (j + 1)

end QD
