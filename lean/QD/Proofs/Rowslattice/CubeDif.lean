module

public import QD.Proofs.Rowslattice.CubeNorm
public import QD.Proofs.Rowslattice.Interp
public import QD.Lib.Eigenbasis

/-!
# Proposition 18.2, piece (a): the coefficient block on the cube against the lattice (Step 2)

proof of Proposition 18.2. The block `[(G_{s_b}(z_+) - G_{s_b}(z_-))/(2i)]_{xy}` of Lemma 18.7 is compared with
`[Im G]_{xy}(E + iη₀)` of the lattice in four moves, each a bound on the blocks at `(x, y)` and `(y, x)`:
`G_{s_b}(z) ≈ G_{s_J}(E)` (Lemma 18.3, `C J^{-1/4}`), `G_{s_J}(E) ≈ G_1(E + ir⁻²)` (Lemma 18.3 at the entry
`E + ir⁻²`), the cube block `≈` the lattice block (Proposition 15.1), the lattice block at `r⁻²` `≈` that at `η₀` (Proposition
15.2).
`norm_imPair_sub_le` adds them. The same comparison on the diagonal block and the lag bounds of `[Im G]_{xx}(E + i0)` give the
two-sided bounds of the form `U` (`re_form_matImPart_bounds`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Rowslattice

variable {M : ℕ}

/-- **Step 2, the chain of blocks**: `‖(P_{xy} - M_{yx}^*)/(2i) - (B_{xy} - B_{yx}^*)/(2i)‖ ≤ 2e + β + δ`. -/
lemma norm_imPair_sub_le {Pxy Myx Exy Eyx Cxy Cyx Lxy Lyx Bxy Byx : Matrix (Fin M) (Fin M) ℂ} {e β δ : ℝ}
    (h1 : ‖Pxy - Exy‖ ≤ e) (h2 : ‖Myx - Eyx‖ ≤ e) (h3 : ‖Exy - Cxy‖ ≤ e) (h4 : ‖Eyx - Cyx‖ ≤ e)
    (h5 : ‖Cxy - Lxy‖ ≤ β) (h6 : ‖Cyx - Lyx‖ ≤ β) (h7 : ‖Lxy - Bxy‖ ≤ δ) (h8 : ‖Lyx - Byx‖ ≤ δ) :
    ‖(2 * Complex.I)⁻¹ • (Pxy - Myxᴴ) - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)‖ ≤ 2 * e + β + δ := by
  have e0 : (2 * Complex.I)⁻¹ • (Pxy - Myxᴴ) - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ) =
      (2 * Complex.I)⁻¹ • ((Pxy - Bxy) - (Myx - Byx)ᴴ) := by
    rw [← smul_sub, Matrix.conjTranspose_sub]
    congr 1
    abel
  have k1 : ‖Pxy - Bxy‖ ≤ 2 * e + β + δ := by
    have : Pxy - Bxy = (Pxy - Exy) + (Exy - Cxy) + (Cxy - Lxy) + (Lxy - Bxy) := by abel
    rw [this]
    refine norm_add₄_le.trans ?_
    linarith
  have k2 : ‖Myx - Byx‖ ≤ 2 * e + β + δ := by
    have : Myx - Byx = (Myx - Eyx) + (Eyx - Cyx) + (Cyx - Lyx) + (Lyx - Byx) := by abel
    rw [this]
    refine norm_add₄_le.trans ?_
    linarith
  rw [e0]
  refine (norm_imCombo_le _ _).trans ?_
  linarith

lemma matImPart_sub (A B : Matrix (Fin M) (Fin M) ℂ) : matImPart (A - B) = matImPart A - matImPart B := by
  rw [matImPart, matImPart, matImPart, ← smul_sub, Matrix.conjTranspose_sub]
  congr 1
  abel

lemma nv_sq (u : Fin M → ℂ) : QD.Lib.nv u ^ 2 = (star u ⬝ᵥ u).re := by
  rw [QD.Lib.nv, ← re_star_dotProduct_self]

/-- `|Re u^* (Im A) u - Re u^* (Im B) u| ≤ ‖A - B‖ ‖u‖²`. -/
lemma abs_re_form_matImPart_sub_le (A B : Matrix (Fin M) (Fin M) ℂ) (u : Fin M → ℂ) :
    |(star u ⬝ᵥ (matImPart A *ᵥ u)).re - (star u ⬝ᵥ (matImPart B *ᵥ u)).re| ≤ ‖A - B‖ * (star u ⬝ᵥ u).re := by
  rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec, ← matImPart_sub]
  refine (Complex.abs_re_le_norm _).trans ((QD.Lib.dot_le _ u u).trans ?_)
  rw [mul_assoc, ← sq, nv_sq]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [← nv_sq]; positivity)
  have := norm_imCombo_le (A - B) (A - B)
  rw [matImPart]
  linarith

/-- **The bounds of the form `U`** at one site: if `c ≤ Im B ≤ c'` (Loewner) and `‖A - B‖ ≤ e ≤ c`, then
`0 ≤ Re u^* (Im A) u ≤ (c' + e) ‖u‖²`. -/
lemma re_form_matImPart_bounds {A B : Matrix (Fin M) (Fin M) ℂ} {c c' e : ℝ}
    (hlo : (matImPart B - ((c : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef)
    (hhi : (((c' : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart B).PosSemidef) (hAB : ‖A - B‖ ≤ e) (hec : e ≤ c)
    (u : Fin M → ℂ) :
    0 ≤ (star u ⬝ᵥ (matImPart A *ᵥ u)).re ∧ (star u ⬝ᵥ (matImPart A *ᵥ u)).re ≤ (c' + e) * (star u ⬝ᵥ u).re := by
  have hu0 : 0 ≤ (star u ⬝ᵥ u).re := by rw [← nv_sq]; positivity
  have hd := abs_re_form_matImPart_sub_le A B u
  have hd' := (abs_le.1 hd)
  have hAe : ‖A - B‖ * (star u ⬝ᵥ u).re ≤ e * (star u ⬝ᵥ u).re := mul_le_mul_of_nonneg_right hAB hu0
  have h1 := hlo.re_dotProduct_nonneg u
  have h2 := hhi.re_dotProduct_nonneg u
  change 0 ≤ (star u ⬝ᵥ _).re at h1 h2
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at h1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at h2
  constructor
  · nlinarith
  · nlinarith

end QD.Rowslattice
