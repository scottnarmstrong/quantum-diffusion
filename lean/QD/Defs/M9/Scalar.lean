module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M5.Linear

/-!
# The scalar shift, the count radius, the crude bounds (14.1) and the separation of two parameters (§14.1)

Source: ((14.1)) (separation of two upper parameters) ((14.2)),
Proposition 14.1 and the proof of Lemma 14.9 (the radius `⌊c_rad log J/log(eM)⌋`), §14.3 ((14.5)).

The resolvent at the scalar shift is C2's `QD.matResolvent` (`(H' - z Id)⁻¹`, `QD/Defs/M5/Linear.lean`); the cube matrix at time
`s_J` is `QD.hermitianBM` with `S = QD.walkMatrix c Λ`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The scalar shift `z_* = E + iJ^{-10} + J^{-2} msc(E + iJ^{-10})` (§14.1, (14.2)). `msc` is `QD.scStieltjes`, evaluated at the
upper parameter `E + iJ^{-10}`; statements assert `J > 0` (so that `Im(E + iJ^{-10}) ≠ 0`). -/
noncomputable def scalarShift (J E : ℝ) : ℂ :=
  (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) +
    ((J ^ (-2 : ℝ) : ℝ) : ℂ) * scStieltjes ((E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ))

/-- `G⁰ = (H' - z_*)⁻¹`, the resolvent at the scalar shift (§14.1, (14.2)), for the input `H' = H^Λ_{s_J}`.
Statements assert `H'` Hermitian and `J > 0` (then `Im z_* > 0` and the inverse exists). -/
noncomputable def scalarResolvent (J E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  matResolvent H' (scalarShift J E)

/-- The normalized scalar shift `E_* + iη_* = z_*/√s_J` (§14.3, (14.5)); `E_*` and `η_*` are its real and
imaginary parts. Statements assert `J > 1` (so `s_J = 1 - J^{-2} > 0`). -/
noncomputable def normalizedShift (J E : ℝ) : ℂ :=
  scalarShift J E / ((√(timeOf J) : ℝ) : ℂ)

/-- The radius `⌊c_rad log J / log(eM)⌋` of Proposition 14.1 and of the candidates in Lemma 14.9. For `M ≥ 1`, `J > 1`
the argument is nonnegative and `⌊·⌋₊` is the paper's floor. -/
noncomputable def countRadius (cRad J : ℝ) (M : ℕ) : ℕ :=
  ⌊cRad * Real.log J / Real.log (Real.exp 1 * M)⌋₊

/-- The crude bounds of (G1), (14.1) (§14.1): `‖H'‖ ≤ J^{ν₀/2}`, `J^{-ν₀/2} Id ⪯ Im G_{xx} ⪯ J^{ν₀/2} Id` and
`‖G_{xy}‖ ≤ J^{ν₀/2} p_J(x,y)` with `p_J` of order `q₀`, for the input `H'` and its shifted resolvent `G = G_{s_J}`. It is
`QD.CrudeBoundsCore` at the constant `R = J^{ν₀/2}`. -/
def IsR1Bounds (Cpr ν₀ q₀ J : ℝ) (H' G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  CrudeBoundsCore Cpr q₀ J (J ^ (ν₀ / 2)) H' G

-- The separation `|(z₁ - z̄₂)/(2i)| ≤ J^{0.005}η` required for the continuation of two upper parameters (§14.1) is C2's
-- `QD.M6.IsAdmissibleSecondParam J z₁ z₂` (QD/Defs/M6/Initial.lean, §10.1).

end QD
