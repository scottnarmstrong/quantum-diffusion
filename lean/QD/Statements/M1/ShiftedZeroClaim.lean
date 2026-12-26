module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Text claim `ShiftedZeroClaim` (the branch at `H' = 0`, `s = 0`): the exact statement

Source: §2.2 and
§5.1.
-/

@[expose] public section

open scoped Matrix

namespace QD.ShiftedZeroClaim

/-- **Text claim `ShiftedZeroClaim`**, §2.2, §5.1.

Standing assumptions of §5 (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`).

Clause map (paper clause; Lean form; difference and reason):
* "For `Im z > 0` the first line has a unique solution with `Im g ≥ 0`. At `s = 0` it is `msc(z)Id`" (the input at `s = 0`
  is `H^Λ_0 = 0`): for every `z` with `Im z > 0`, the constant field `g = msc(z)𝟙` (`scStieltjes z`) is the upper solution
  (`IsUpperSolution 0 S 0 z g`; uniqueness is Proposition 5.1) and `G_0(z) = msc(z) Id`. §2 has no bulk restriction, so every
  `z` in the upper half-plane is stated.
* "At `H' = 0` and `s = 0`, it is `G_0(z) = msc(z)Id` for bulk parameters, since `msc + 1/msc = -z` and `S𝟙 = 𝟙`" (§5.1): the
  previous clause for `Im z > 0`; at a real bulk energy `E` (`|E| < 2`) the field `g = msc(E + i0)𝟙` (`mscBoundary E`) with
  `G_0(E) = msc(E + i0) Id`.
* "At a real bulk energy, `msc(E+i0)²` is outside `[1, ∞)` and `0 ⪯ S ⪯ Id` by (C3), so the required Jacobian is invertible": the
  field is the positive branch, `IsPositiveBranch 0 S 0 E g` (which contains the trace equation, `S Im g > 0` and the invertible
  Jacobian `Id - X^{++}S`).

Uses: Theorem 3.3 (the start of the induction at `s = 0`).

Not vacuous: any box, any (C3) field, `M = 1`, `z = i`, `E = 0`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
    let S := walkMatrix c Λ
    let H0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := 0
    (∀ z : ℂ, 0 < z.im →
      IsUpperSolution H0 S 0 z (fun _ => scStieltjes z) ∧
        shiftedResolvent H0 S 0 z (fun _ => scStieltjes z) = scStieltjes z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) ∧
    (∀ E : ℝ, -2 < E → E < 2 →
      IsPositiveBranch H0 S 0 E (fun _ => mscBoundary E) ∧
        shiftedResolvent H0 S 0 (E : ℂ) (fun _ => mscBoundary E) =
          mscBoundary E • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))

end QD.ShiftedZeroClaim
