module

public import QD.Defs.Setting.Inputs

/-!
# Library: the real transform is the transform of `Im g`
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.RealTEq

variable {Λ : Finset (Fin 3 → ℤ)}

lemma sub_conj_div (w : ℂ) : (w - conj w) / (2 * Complex.I) = ((w.im : ℝ) : ℂ) := by
  rw [Complex.sub_conj]
  push_cast
  field_simp

lemma traceGap_conj (g : Λ → ℂ) : traceGap g (fun x => conj (g x)) = fun x => (((g x).im : ℝ) : ℂ) :=
  funext fun x => sub_conj_div (g x)

/-- At a real energy the real transform is the transform of `Im g`. -/
lemma realT_eq (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) :
    realT 𝒬 s E g = transformT 𝒬 (1 - s) 0 ((vStarReal E : ℝ) : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) := by
  have e0 : specGap (E : ℂ) (E : ℂ) = 0 := by rw [specGap, sub_self, zero_div]
  unfold realT pairT
  rw [e0, traceGap_conj, vStarPair, sub_conj_div]
  rfl

end QD.Lib.RealTEq
