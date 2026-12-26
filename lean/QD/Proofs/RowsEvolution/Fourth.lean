module

public import QD.Defs.M4.Tests
public import QD.Defs.M3.Families
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The fourth-power bound from the tests of the continuation (proof of Lemma 18.5, "by (7.15)")

The fourth-power test of `M4.ContinuationTests` at `θ = 1` gives `∑ₓ pₓ² ≤ h_d U(ψ)²` for `G` and `G^*`, with
`h_d = h max(C_d, J^{10⁻⁸}(h_J/h)^{1/4})`; the crude bounds at `s_J` give `R⁻¹ ≤ U(ψ) ≤ R`. Hence
`(∑ₓ pₓ²)^{1/2} ≤ R h_d^{1/2}` (`fourth_bound`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma star_dot_self_eq (ψ : Fin M → ℂ) : star ψ ⬝ᵥ ψ = ((M3.euclidNormSq ψ : ℝ) : ℂ) := by
  unfold M3.euclidNormSq dotProduct
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.mul_conj', mul_comm]

/-- `c ≤ Re⟨ψ, Aψ⟩` for a unit `ψ` when `A - c ⪰ 0`, and `Re⟨ψ, Aψ⟩ ≤ c` when `c - A ⪰ 0`. -/
lemma re_dot_bounds (A : Matrix (Fin M) (Fin M) ℂ) (c : ℝ) {ψ : Fin M → ℂ} (hψ : M3.IsUnitVec ψ) :
    ((A - ((c : ℝ) : ℂ) • 1).PosSemidef → c ≤ (star ψ ⬝ᵥ (A *ᵥ ψ)).re) ∧
    ((((c : ℝ) : ℂ) • 1 - A).PosSemidef → (star ψ ⬝ᵥ (A *ᵥ ψ)).re ≤ c) := by
  have e : star ψ ⬝ᵥ ψ = 1 := by rw [star_dot_self_eq, hψ, Complex.ofReal_one]
  constructor
  · intro hP
    have h := (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg ψ)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, e,
      mul_one, Complex.sub_re, Complex.ofReal_re] at h
    linarith
  · intro hP
    have h := (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg ψ)).1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, e,
      mul_one, Complex.sub_re, Complex.ofReal_re] at h
    linarith

/-- **The fourth-power bound**: `(∑ₓ pₓ²)^{1/2} ≤ R h_d^{1/2}` for `G` and `G^*`. -/
theorem fourth_bound {θ : ℝ} (hθ : θ = 1) {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {n : ℕ} {J η s sIn sFin : ℝ} {q : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (hT : M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin q Cd further) {R : ℝ} (hR : 0 < R)
    (hlo : ∀ x, (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : ∀ x, (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef)
    (hd0 : 0 ≤ M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η)) :
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤
        R * √(M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η)) := by
  intro G' hG' x₀ ψ hψ
  set hd := M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η)
  have h4 : ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ θ * (hd * M4.testU G₀ x₀ ψ ^ 2) :=
    ((hT G' hG').1 x₀ ψ hψ).1
  have hU0 : R⁻¹ ≤ M4.testU G₀ x₀ ψ := (re_dot_bounds (matImPart (block G₀ x₀ x₀)) R⁻¹ hψ).1 (hlo x₀)
  have hU1 : M4.testU G₀ x₀ ψ ≤ R := (re_dot_bounds (matImPart (block G₀ x₀ x₀)) R hψ).2 (hhi x₀)
  have hUsq : M4.testU G₀ x₀ ψ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ ((inv_pos.2 hR).le.trans hU0) hU1 2
  rw [hθ, one_mul] at h4
  calc √(∑ x, M3.columnWeight G' x₀ ψ x ^ 2) ≤ √(R ^ 2 * hd) :=
        Real.sqrt_le_sqrt (h4.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hUsq hd0))
    _ = R * √hd := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]

end QD.RowsEvolution
