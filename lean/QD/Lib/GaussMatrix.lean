module

public import QD.Defs.M5.Gaussian

/-!
# The Gaussian matrix of a noise: continuity and symmetry

§9: `QD.gaussMatOfNoise sd` is continuous in the noise, and Hermitian for symmetric `sd`. Used by
Proposition 9.1 and Lemma 9.10.
-/

@[expose] public section

namespace QD.Lib.GaussMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_gauss (sd : ι → ι → ℝ) : Continuous (gaussMatOfNoise sd) := by
  unfold gaussMatOfNoise
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
lemma gauss_isHermitian {sd : ι → ι → ℝ} (h : ∀ a b, sd a b = sd b a) (g : ι × ι → ℝ) :
    (gaussMatOfNoise sd g).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [gaussMatOfNoise, h b a, Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end QD.Lib.GaussMatrix
