module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the real quadratic form `Re(w^* A w)` of a complex matrix

`qf`, `qf_smul`: moved from `QD.Proofs.M14Exterior.EntrySchur` (Lemma 19.6), for Lemma 19.7.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.Lib.ComplexQuadForm

/-- The real quadratic form `Re(w^* A w)`. -/
noncomputable def qf {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (w : κ → ℂ) : ℝ :=
  (star w ⬝ᵥ (A *ᵥ w)).re

lemma qf_smul {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (s : ℂ) (w : κ → ℂ) :
    qf A (s • w) = ‖s‖ ^ 2 * qf A w := by
  unfold qf
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

end QD.Lib.ComplexQuadForm
