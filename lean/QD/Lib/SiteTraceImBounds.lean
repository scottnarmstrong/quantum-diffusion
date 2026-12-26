module

public import QD.Lib.DiagonalBound
public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Semicircle

/-!
# Library: the imaginary part of a diagonal block and of the site trace

* `block_matImPart`: the diagonal block of `Im G` is `Im` of the diagonal block.
* `im_siteTrace_bounds`: `R⁻¹ ⪯ Im G_{xx} ⪯ R` gives `R⁻¹ ≤ Im ⟨G⟩ₓ ≤ R`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.SiteTraceImBounds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma block_matImPart (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    block (matImPart G) x x = matImPart (block G x x) := by
  funext a b
  simp [block, matImPart, Matrix.conjTranspose_apply]

/-- `R⁻¹ ≤ Im tr_x G ≤ R` from `R⁻¹ ⪯ Im G_{xx} ⪯ R`. -/
lemma im_siteTrace_bounds (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {R : ℝ} (x : Λ)
    (h₁ : (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (h₂ : (((R : ℝ) : ℂ) • 1 - matImPart (block G x x)).PosSemidef) :
    R⁻¹ ≤ (siteTrace G x).im ∧ (siteTrace G x).im ≤ R := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have e : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a : Fin M, (matImPart (block G x x) a a).re := by
    simp only [siteTrace, QD.Lib.DiagonalBound.re_matImPart_diag, block]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  have d₁ : ∀ a, R⁻¹ ≤ (matImPart (block G x x) a a).re := fun a => by
    have := (Complex.nonneg_iff.1 (h₁.diag_nonneg (i := a))).1
    simpa [Matrix.sub_apply, Matrix.smul_apply] using this
  have d₂ : ∀ a, (matImPart (block G x x) a a).re ≤ R := fun a => by
    have := (Complex.nonneg_iff.1 (h₂.diag_nonneg (i := a))).1
    simpa [Matrix.sub_apply, Matrix.smul_apply] using this
  rw [e]
  constructor
  · rw [le_inv_mul_iff₀ hM']
    calc (M : ℝ) * R⁻¹ = ∑ _a : Fin M, R⁻¹ := by simp
      _ ≤ _ := Finset.sum_le_sum fun a _ => d₁ a
  · rw [inv_mul_le_iff₀ hM']
    calc ∑ a : Fin M, (matImPart (block G x x) a a).re ≤ ∑ _a : Fin M, R := Finset.sum_le_sum fun a _ => d₂ a
      _ = M * R := by simp

end QD.Lib.SiteTraceImBounds
