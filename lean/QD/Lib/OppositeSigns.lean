module

public import QD.Defs.M1.Shifted
public import QD.Lib.ModDirection
import QD.Lib.SiteTrace

/-!
# Library: adjoints of the two-resolvent matrix, and the gap of opposite signs

§18.3: at a pair of upper parameters of common imaginary part `η`, the lower sign is the adjoint
resolvent, and for opposite signs "the factor multiplying this norm in the distance is `τ + |Δ| ≥ h^{-2}`".
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.Lib.OppositeSigns

/-- The two-resolvent matrix of the adjoints is the adjoint, in the same order. -/
lemma twoRes_conjTranspose_conjTranspose {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    twoRes Aᴴ Bᴴ = (twoRes A B)ᴴ := by
  rw [QD.Lib.twoRes_conjTranspose, QD.Lib.twoRes_swap]
  rfl

/-- `η ≤ |Δ|` for opposite signs at the common imaginary part `η`: the real part of `Δ = (z₁ - z̄₂)/(2i)` is `η`. -/
lemma le_norm_specGap_conj {z₁ z₂ : ℂ} {η : ℝ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) : η ≤ ‖specGap z₁ (conj z₂)‖ := by
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  have e : specGap z₁ (conj z₂) = (z₁ - conj z₂) * (-(Complex.I / 2)) := by
    rw [specGap, div_eq_mul_inv, mul_inv, Complex.inv_I]
    ring
  rw [e]
  simp [h₁, h₂]
  ring

end QD.Lib.OppositeSigns
