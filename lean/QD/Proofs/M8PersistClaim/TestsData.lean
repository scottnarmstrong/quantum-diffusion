module

public import QD.Proofs.M8PersistClaim.TestsP3
public import QD.Lib.Walk

/-!
# The side conditions of one correction (§13.3)

The sizes used in the jumps of the column and Schatten tests: `U(ψ) ≥ R⁻¹` from (8.3) ("`h_j U(ψ)^{1/2} ≥ h_j R^{-1/2}`",
`testU_ge_of_basic`), the weight `S Im g_{s₀}` in `[0, R²]` from the bound `Im g_{s₀} ≤ R²` of (8.9) at `s₀`
(`weightField_nonneg`, `weightField_le`), and the bounds of Lemma 13.7 in the form `SiteBounds` (`siteBounds_of_jump`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The weight is nonnegative at an upper solution. -/
lemma weightField_nonneg {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {g₀ : Λ → ℂ}
    (hg : ∀ y, 0 ≤ (g₀ y).im) (x : Λ) : 0 ≤ M4.weightField (walkMatrix c Λ) g₀ x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y) (hg y)

/-- The weight is at most the largest `Im g_{s₀}` (the rows of `S` sum to one). -/
lemma weightField_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {g₀ : Λ → ℂ} {K : ℝ}
    (hg : ∀ y, (g₀ y).im ≤ K) (x : Λ) : M4.weightField (walkMatrix c Λ) g₀ x ≤ K := by
  calc M4.weightField (walkMatrix c Λ) g₀ x = ∑ y, walkMatrix c Λ x y * (g₀ y).im := rfl
    _ ≤ ∑ y, walkMatrix c Λ x y * K :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)
    _ = K := by rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]

/-- The bounds of Lemma 13.7 on the displaced change, in the form `SiteBounds`. -/
lemma siteBounds_of_jump {a b c : ℝ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h1 : matOpNorm Z ≤ c)
    (h2 : ∀ x y : Λ, matOpNorm (siteProj M x * Z * siteProj M y) ≤ a)
    (h3 : ∀ x : Λ, matOpNorm (siteProj M x * Z) + matOpNorm (Z * siteProj M x) ≤ b) : SiteBounds a b c Z := by
  simp only [QD.Lib.BranchRegularity.matOpNorm_eq_norm] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end QD.M8PersistClaim
