module

public import QD.Defs.M7.Continuation
public import QD.Lib.Transforms

/-!
# Library: the difference of the real data with itself

* `realDataDiff_self`: `QD.M7.realDataDiff` between equal data is `0`.
-/

public section

open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Lib.RealDataDiff

variable {Λ : Finset (Fin 3 → ℤ)}

lemma realDataDiff_self (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vs : ℂ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ) :
    M7.realDataDiff S 𝒬 τ vs v X v X = 0 := by
  unfold M7.realDataDiff
  have h0 : matOpNorm (0 : Matrix Λ Λ ℂ) = 0 := by
    unfold matOpNorm
    simp
  simp only [sub_self, QD.Lib.Transforms.relNorm_zero, h0, ENNReal.ofReal_zero, add_zero]

end QD.Lib.RealDataDiff
