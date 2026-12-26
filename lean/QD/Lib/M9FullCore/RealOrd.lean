module

public import QD.Lib.M9FullCore.StepF2
public import QD.Lib.M9FullCore.RefBand
public import QD.Lib.FormChange
public import QD.Lib.MomentKernel

/-!
# Lemma 14.20: (14.38) on the full cube (Step 4)

proof of Lemma 14.20: "`‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ CJ^{-4γ₃}` … the transfer of the full cube is compared, through the
common parameter `E + iJ^{-10}`, with those of the subcubes". With `𝒞⁰ = (T⁰)ᵗ𝓕⁰T⁰`:
* `transfer_shift_le`: `‖𝓕(X') - 𝓕(X)‖ ≤ (6 + 2·6³)τd` when both are within `1/12` of `K⁺(E)` (normalized) and `‖X' - X‖ ≤ d`
  (`RefBand.isUnit_and_norm_inv_le_six`, `FormChange.norm_transfer_change_le`);
* `realord_full`: `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ ‖T⁰‖²‖𝓕⁰ - (𝓕⁰)ᵗ‖ ≤ 4(…)` from `StepF2.norm_transfer_asym_of_sub` at `z₀`, `‖T⁰ - 1‖ ≤ 1`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The change of the transfer** between two matrices near `K⁺(E)`. -/
lemma transfer_shift_le {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : ‖cplx S‖ ≤ 1)
    (hL : ‖1 - cplx S‖ ≤ 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {E : ℝ} (hE : E ^ 2 ≤ 4) {X X' : Matrix n n ℂ}
    {e₁ e₂ d : ℝ}
    (hK : ‖((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1)
    (hX : ‖((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₁) (he₁ : e₁ ≤ 1 / 12)
    (hX' : ‖((1 - s : ℝ) : ℂ) • (X' - walkKernel S s (mscBoundary E) (conj (mscBoundary E)))‖ ≤ e₂)
    (he₂ : e₂ ≤ 1 / 12) (hd : ‖X' - X‖ ≤ d) :
    ‖transfer S (1 - s) X' - transfer S (1 - s) X‖ ≤ (6 + 2 * 6 ^ 3) * ((1 - s) * d) := by
  obtain ⟨hu, hi⟩ := isUnit_and_norm_inv_le_six hS hs0 hs1 hE hX he₁
  obtain ⟨hu', hi'⟩ := isUnit_and_norm_inv_le_six hS hs0 hs1 hE hX' he₂
  have hτ : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hτX : ‖((1 - s : ℝ) : ℂ) • X‖ ≤ 6 := by
    have e : ((1 - s : ℝ) : ℂ) • X = ((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E))) +
        ((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E)) := by
      rw [← smul_add, sub_add_cancel]
    rw [e]
    linarith [norm_add_le (((1 - s : ℝ) : ℂ) • (X - walkKernel S s (mscBoundary E) (conj (mscBoundary E))))
      (((1 - s : ℝ) : ℂ) • walkKernel S s (mscBoundary E) (conj (mscBoundary E)))]
  have hdd : ‖((1 - s : ℝ) : ℂ) • (X' - X)‖ ≤ (1 - s) * d := by
    rw [norm_smul, hτ]
    exact mul_le_mul_of_nonneg_left hd (by linarith)
  have := QD.Lib.FormChange.norm_transfer_change_le S (1 - s) hL hτX hdd hu hu' hi hi'
  linarith

/-- **(14.38) on the full cube** from the transfer asymmetry at `z₀` (`StepF2.norm_transfer_asym_of_sub`). -/
theorem realord_full {T F : Matrix Λ Λ ℂ} {bnd : ℝ} (hT : ‖T - 1‖ ≤ 1) (hF : ‖F - Fᵀ‖ ≤ bnd) :
    ‖comparisonC T F - (comparisonC T F)ᵀ‖ ≤ 4 * bnd := by
  have hT2 : ‖T‖ ≤ 2 := by
    have e : T = (T - 1) + 1 := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := QD.Lib.Approx.norm_one_le
    linarith
  have hb : 0 ≤ bnd := (norm_nonneg _).trans hF
  refine (norm_comparisonC_asym_le T F).trans ?_
  have : ‖T‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg T]
  nlinarith [norm_nonneg (F - Fᵀ)]

end QD.Lib.M9FullCore
