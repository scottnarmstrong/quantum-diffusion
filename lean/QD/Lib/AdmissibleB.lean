module

public import QD.Defs.M9.Parameters

/-!
# Library: admissible parameters have `B > 1`

From the admissibility clause
`1000 b₃ < B` and `b₃ > 26000·10^16`.
-/

@[expose] public section

namespace QD.Lib.AdmissibleB

lemma one_lt_B {p : M9.Params} (hp : p.Admissible) : 1 < p.B := by
  obtain ⟨-, -, -, hb3, -, -, -, -, -, -, -, -, hB, -, -⟩ := hp
  have h : 1000 * p.b₃ ≤ max (300 * 10 ^ 9 * p.b₁ * p.b₃) (max (1000 * p.b₃) (max (1000 * p.b₅)
      (100 * (p.Bs + 100) * (p.qMid + 100) / p.γ))) := (le_max_left _ _).trans (le_max_right _ _)
  linarith

end QD.Lib.AdmissibleB
