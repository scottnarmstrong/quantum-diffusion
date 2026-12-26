module

public import QD.Defs.Model.Semicircle
public import QD.Defs.Setting.Inputs
public import QD.Defs.Setting.Lengths
public import QD.Defs.M1.Walk
public import QD.Defs.M3.Band
public import QD.Defs.M6.Profiles
public import QD.Lib.GridDiameter
public import QD.Lib.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: small facts shared by the proof of Lemma 14.8 and other proofs

(Promoted from the proofs of Proposition 13.2, Proposition 12.4, Lemma 14.7, Lemma 10.7, Lemma 9.12.)
* `matImPart_sub_eq`: the imaginary part is additive;
* `profile_nonneg_of`: the profile weight is nonnegative;
* `gridDiameter_le_six_mul`: a grid of level `ℓ_J` has diameter at most `6J`;
* `cellAverage_singletonGrid_eq_one`: the averaging matrix of the singleton grid is the identity;
* `trace_mul_re_nonneg_of_posSemidef`: `Re Tr(AB) ≥ 0` for positive semidefinite `A, B`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.M9TransportShared

lemma matImPart_sub_eq {n : Type*} (A B : Matrix n n ℂ) : matImPart (A - B) = matImPart A - matImPart B := by
  rw [matImPart, matImPart, matImPart, Matrix.conjTranspose_sub, ← smul_sub]
  congr 1
  abel

lemma profile_nonneg_of {Cpr q J : ℝ} (hCpr : 0 ≤ Cpr) (hq : 0 ≤ q) (hJ : 0 ≤ J) (x y : Fin 3 → ℤ) :
    0 ≤ profile Cpr q J x y :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCpr hq) hJ))) _)

/-- The grid of level `ℓ_J` has diameter at most `6J`. -/
lemma gridDiameter_le_six_mul {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {J : ℝ} (hJ : 1 ≤ J)
    (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢) : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J := by
  have h1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
  have h2 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)).le
  have h3 : J ^ Numbers.cellExp ≤ J := by
    calc J ^ Numbers.cellExp ≤ J ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hJ (by unfold Numbers.cellExp; norm_num)
      _ = J := Real.rpow_one _
  linarith

lemma cellAverage_singletonGrid_eq_one (Λ : Finset (Fin 3 → ℤ)) : cellAverage (M6.singletonGrid Λ) = 1 := by
  have hp : ∀ x : Λ, (M6.singletonGrid Λ).part x.1 = {x.1} := by
    intro x
    refine (M6.singletonGrid Λ).part_eq_of_mem ?_ (Finset.mem_singleton_self _)
    simp [M6.singletonGrid, Finpartition.parts_bot]
  ext x y
  simp only [cellAverage, hp, Finset.singleton_inj, Matrix.one_apply, Finset.card_singleton, Nat.cast_one, inv_one,
    Subtype.coe_inj]

/-- The trace of a product of two positive semidefinite matrices has nonnegative real part. -/
lemma trace_mul_re_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := QD.Lib.SchattenNorm.exists_eq_conjTranspose_mul_self hA
  have h : (C * B * Cᴴ).PosSemidef := hB.mul_mul_conjTranspose_same C
  have e : (Cᴴ * C * B).trace = (C * B * Cᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.nonneg_iff.1 h.trace_nonneg).1

end QD.Lib.M9TransportShared
