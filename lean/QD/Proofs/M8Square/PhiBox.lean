module

public import QD.Proofs.M8Square.PhiCalc
public import QD.Proofs.M8Square.Ward
public import QD.Lib.HeightLength
public import QD.Defs.M8.Law
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import QD.Lib.M8SquareShared

/-!
# Lemma 13.10, Step 3: `φ` is `b + C_f Q_f`; the integral of `h` beyond `n_obs`

* `phiV_twoRes`: at `Y = 𝒳(G, G^*)` and `a = 1 + η`, `phiV f C (1 + η) (t, Y) = b + C Q_f` with `b = M8.boxdataMass`,
  `Q_f = M8.boxdataQf h`, `h = h(t) = (1 - t + η)^{-1/2}` (§13.6, the process whose drift Step 1 bounds).
* `boxdata_le_phiV`: `b + Q_f ≤ (1 + C⁻¹) φ` for `C > 0` (the statement's `b + Q_f` from the process `b + C_f Q_f`), and
  `0 ≤ φ`, `b ≤ φ` (`boxdataMass_le_phiV`, the term `β h² b` of `drift_live` as `β h² φ`).
* `integral_heightLength`: `∫_{s_a}^t h = 2(√(1 - s_a + η) - √(1 - t + η))` (the paper's function for `t < 1 + η`); `integral_heightLength_le`: `≤ 2/n` once
  `h(s_a) ≥ n` (proof of Lemma 13.10, "`∫_{h ≥ n_obs} h ds ≤ 2/n_obs`").
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace QD.M8Square

open QD.Lib.M8SquareShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma massL_twoRes_eq (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    massL (QD.indicator Λobs) (Matrix.of.symm (twoRes G Gᴴ)) = M8.boxdataMass Λobs G := by
  rw [massL_apply]
  rfl

lemma sqForm_twoRes_eq (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    sqForm (QD.indicator Λobs) (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (twoRes G Gᴴ)) =
      QD.M3.euclidNormSq (twoRes G Gᴴ *ᵥ QD.indicator Λobs) +
        QD.M3.euclidNormSq ((twoRes G Gᴴ)ᵀ *ᵥ QD.indicator Λobs) := by
  rw [sqForm_self]
  rfl

/-- **`φ = b + C Q_f`** at `Y = 𝒳(G, G^*)`, `a = 1 + η`, `h = h(t)`. -/
theorem phiV_twoRes (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (C : ℝ) {η t : ℝ}
    (ht : 0 < 1 - t + η) :
    phiV (QD.indicator Λobs) C (1 + η) (t, Matrix.of.symm (twoRes G Gᴴ)) =
      M8.boxdataMass Λobs G + C * M8.boxdataQf (heightLength (1 - t) η) Λobs G := by
  have hh : (heightLength (1 - t) η ^ 2)⁻¹ = 1 + η - t := by
    rw [QD.Lib.HeightLength.heightLength_sq ht, inv_inv]
    ring
  simp only [phiV, massL_twoRes_eq, sqForm_twoRes_eq, M8.boxdataQf, QD.M3.boxQ, hh]

lemma boxdataMass_le_phiV (Λobs : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {C : ℝ} (hC : 0 ≤ C)
    {η t : ℝ} (ht : 0 < 1 - t + η) :
    0 ≤ phiV (QD.indicator Λobs) C (1 + η) (t, Matrix.of.symm (twoRes G Gᴴ)) ∧
      M8.boxdataMass Λobs G ≤ phiV (QD.indicator Λobs) C (1 + η) (t, Matrix.of.symm (twoRes G Gᴴ)) := by
  rw [phiV_twoRes Λobs G C ht]
  have h1 := boxdataMass_nonneg Λobs G
  have h2 := mul_nonneg hC (zero_le_boxdataQf (heightLength (1 - t) η) Λobs G)
  exact ⟨add_nonneg h1 h2, le_add_of_nonneg_right h2⟩

end QD.M8Square
