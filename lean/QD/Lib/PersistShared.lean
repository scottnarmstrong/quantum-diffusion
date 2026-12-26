module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Ito
public import QD.Lib.Eigenbasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Library: small facts shared by several proofs (cubes, `h`, the input drift, site projections)
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.PersistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M n : ℕ}

/-- A cube of side `n` has `n³` sites. -/
lemma card_cube (hΛ : IsCubeOfSide Λ n) : Λ.card = n ^ 3 := by
  obtain ⟨a, rfl⟩ := hΛ
  have h : ∀ i : Fin 3, (a i + (n : ℤ) + 1 - (a i + 1)).toNat = n := fun i => by omega
  simp only [cube, box, Pi.card_Icc, Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `h(t)² = (1 - t + η)⁻¹`. -/
lemma heightLength_sq {t η : ℝ} (h : 0 < 1 - t + η) : heightLength (1 - t) η ^ 2 = (1 - t + η)⁻¹ := by
  unfold heightLength
  rw [← Real.rpow_mul_natCast h.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

/-- `log h(t) = -½ log(1 - t + η)`. -/
lemma log_heightLength {t η : ℝ} (h : 0 < 1 - t + η) :
    Real.log (heightLength (1 - t) η) = -(1 / 2) * Real.log (1 - t + η) := by
  unfold heightLength
  rw [Real.log_rpow h]

/-- With no input drift, the input part of the drift of `G` vanishes. -/
lemma inputDrift_zero (S : Matrix Λ Λ ℝ) (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : inputDrift S s G 0 = 0 := by
  have h1 : inputTraceDrift S s G 0 = 0 := by
    simp only [inputTraceDrift, Matrix.mul_zero, Matrix.zero_mul]
    have : siteTraces (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
      ext x
      simp [siteTraces, siteTrace]
    rw [this, Matrix.mulVec_zero, neg_zero]
  have h2 : (orbDiag (cplx S *ᵥ (0 : Λ → ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = 0 := by
    ext p q
    simp [orbDiag]
  simp only [inputDrift, h1, h2, smul_zero, sub_zero, Matrix.mul_zero, Matrix.zero_mul, neg_zero]

/-- `‖P_Q‖ ≤ 1`. -/
lemma norm_orbProjSet_le (Q : Finset (Fin 3 → ℤ)) : ‖(orbProjSet M Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 :=
  QD.Lib.norm_diagonal_le zero_le_one fun p => by split_ifs <;> simp

end QD.Lib.PersistShared
