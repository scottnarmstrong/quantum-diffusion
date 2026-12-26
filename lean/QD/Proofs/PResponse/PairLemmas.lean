module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M5.Linear

/-!
# Proposition 17.1: two small facts for the assembly at one pair

* `goodAtLevel_nil`: `GoodAtLevel` for the list `[E₁ + iη, E₂ + iη]` of Step 1 (proof of Proposition 17.1) gives it for the
  empty list,
  the datum `QD.M11Form.Stmt` is stated for (the regular part is the same; (G5)-(G6) are vacuous).
* `matResolvent_conj`: `(H - z̄)⁻¹ = ((H - z)⁻¹)ᴴ` for Hermitian `H`, so `X_1` at a lower parameter is built from the adjoint of
  the resolvent at the upper one ("also for two lower parameters by adjunction").
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- `GoodAtLevel` for a list gives it for the empty list. -/
lemma goodAtLevel_nil {Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ} {c : Cond} {j : ℕ} {E : ℝ} {𝒢 : Finpartition Λ} {U : List ℂ}
    {a e : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e H) :
    GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 [] a e H := by
  obtain ⟨hH, hr, g, hg, hreg, gZ, -, -⟩ := h
  refine ⟨hH, hr, g, hg, hreg, gZ, fun z hz => absurd hz List.not_mem_nil, ?_⟩
  unfold GoodClauses
  simp

/-- The resolvent at `z̄` is the adjoint of the resolvent at `z`, for Hermitian `H`. -/
lemma matResolvent_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    matResolvent H (conj z) = (matResolvent H z)ᴴ := by
  rw [matResolvent, matResolvent, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, hH.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  rfl

end QD.PResponse
