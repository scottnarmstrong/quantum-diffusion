module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Definition 7.4: tested multi-indices and denominators (§7)

Source: §7.2 (Definition 7.4; (7.15), (7.16)).

* Tests for the continuation (`L = J`, `s ≥ s_J = 1 - J^{-2}`, `h̃ = h`): the base family of order `q_*` with constant `C_d ≥ 1` has
  the displacement length `h_d = h max(C_d, J^{10⁻⁸} (h(s_J)/h)^{1/4})` and denominators `γ_j = h_d^j` ((7.15)); a further family of
  order `q ≥ q_*` with constant `C_fam ≥ C_d` replaces `C_d` by `C_fam` and `J^{10⁻⁸}` by `J^8`. A family of order `q` tests `|k| = q`.
* Tests with jumps (`s < 1`, `h̃ = τ^{-1/2}`): the family of order `q_*` tests `q_* ≤ |k| ≤ q_max`, with denominators
  `γ_j = h̃^j L^{2·10⁻⁸ j + 10 (j - q_*)₊} (j!)^{2·𝟙_{j > q_*}}` ((7.16)).

The tested multi-indices, the system and the families are assembled in `QD/Defs/M4/Tests.lean`.
-/

@[expose] public section

namespace QD.M3

/-- The displacement length `h_d = h max(C, J^a (h(s_J)/h)^{1/4})` of a family for the continuation (Definition 7.4, (7.15)), with
`h = h(s)` and `hJ = h(s_J)`: the base family takes `C = C_d`, `a = 10⁻⁸`; a further family `C = C_fam`, `a = 8`. -/
noncomputable def familyLength (C a J h hJ : ℝ) : ℝ :=
  h * max C (J ^ a * (hJ / h) ^ (1 / 4 : ℝ))

/-- The exponent `10⁻⁸` of `J` in the displacement length of the base family (Definition 7.4). -/
noncomputable def baseLengthExp : ℝ :=
  1 / 10 ^ 8

/-- The exponent `8` of `J` in the displacement length of a further family (Definition 7.4). -/
noncomputable def furtherLengthExp : ℝ :=
  8

/-- The denominators `γ_j = h_d^j` of a family for the continuation (Definition 7.4, (7.15)). -/
noncomputable def familyDenominators (hd : ℝ) : ℕ → ℝ :=
  fun j => hd ^ j

/-- The denominators of the tests with jumps, `γ_j = h̃^j L^{2·10⁻⁸ j + 10 (j - q_*)₊} (j!)^{2·𝟙_{j > q_*}}` (Definition
7.4,
(7.16)), with `h̃ = τ^{-1/2}`. -/
noncomputable def jumpDenominators (L ht : ℝ) (qstar : ℕ) : ℕ → ℝ :=
  fun j => ht ^ j * L ^ (2 / 10 ^ 8 * (j : ℝ) + 10 * ((j - qstar : ℕ) : ℝ)) * ((j.factorial : ℝ) ^ (if qstar < j then 2 else 0))

end QD.M3
