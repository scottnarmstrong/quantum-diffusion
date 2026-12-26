module

public import QD.Proofs.M6Moment.Point
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import QD.Lib.BlockRunDeter

/-!
# Lemma 10.9: the deterministic times of one block

The end `T = min(1, 1 + η - L⁻²)` of the live times (`endTime`): every live time is `≤ T`, and `h ≤ L` up to `T`. The end of
the far interval `T_f = min(T, max(0, farEnd))` (`farTime`): far before it, not far after it (up to `T`). The start bound
`Y_0 ≤ C_mom f_0/32` (`start_bound`).
-/

@[expose] public section

namespace QD.M6Moment

open QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `Y_0 ≤ C_mom f_0/32` for the start `m·1`. -/
lemma start_bound (hM : 0 < M) {m : ℂ} (hm : ‖m‖ ≤ 1) {Cm Cpr q η : ℝ} (hCm : 64 ≤ Cm) (hCq : 0 < Cpr * q)
    (hb : 0 < 1 - 0 + η) (x y : Λ) :
    normMoment (blockL x y (Matrix.of.symm (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)))) ≤
      Cm * profAt Cpr q η x.1 y.1 0 / 32 := by
  rw [normMoment_blockL, blockMoment_smul_one hM]
  have hp := profAt_pos x.1 y.1 hCq hb
  split_ifs with hxy
  · subst hxy
    have e : profAt Cpr q η x.1 x.1 0 = 1 := by
      simp [profAt, M6.sqProfile, supDist_self']
    rw [e]
    have : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
    linarith
  · positivity

end QD.M6Moment
