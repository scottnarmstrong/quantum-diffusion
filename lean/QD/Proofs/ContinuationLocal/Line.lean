module

public import QD.Lib.ContinuationMap
public import QD.Lib.LineCurve
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 11.3: derivatives along lines, and the pair `𝒳(A, B^*)` as a bilinear map

Tools for Step 1 (proof of Lemma 11.3): along a line `x + t w` inside an open set on which `f` is `C²`, the
first derivative near `0` and the second derivative at `0`; `(A, B) ↦ 𝒳(A, B^*)` on the entries, as a bounded real bilinear map.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace QD.ContinuationLocal

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma eventually_line_mem {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (w : E) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ U := by
  have hc : Continuous fun t : ℝ => x + t • w := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU.mem_nhds hx)

lemma hasDerivAt_line (x w : E) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add x

end Line

section Pair

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `B ↦ (B)^*` on the entries, as a real linear map into matrices. -/
noncomputable def conjTransposeLin : (Λ × Fin M → Λ × Fin M → ℂ) →ₗ[ℝ] Matrix (Λ × Fin M) (Λ × Fin M) ℂ where
  toFun B := (Matrix.of B)ᴴ
  map_add' a b := by
    rw [← Matrix.conjTranspose_add]
    rfl
  map_smul' c a := by
    ext p q
    simp [Matrix.conjTranspose_apply]

/-- `(A, B) ↦ 𝒳(A, B^*)` on the entries, as a bounded real bilinear map. -/
noncomputable def pairConjL :
    (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Λ × Fin M → Λ × Fin M → ℂ) →ₗ[ℝ] (Λ → Λ → ℂ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      ((QD.Lib.ContinuationMap.twoResLin (Λ := Λ) (M := M)).compl₁₂ (Matrix.ofLinearEquiv ℝ).toLinearMap
        conjTransposeLin).compr₂ (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)

lemma pairConjL_apply (A B : Λ × Fin M → Λ × Fin M → ℂ) :
    pairConjL A B = Matrix.of.symm (twoRes (Matrix.of A) (Matrix.of B)ᴴ) := by
  simp only [pairConjL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Matrix.coe_ofLinearEquiv,
    Matrix.coe_ofLinearEquiv_symm, QD.Lib.ContinuationMap.twoResLin_apply]
  rfl

end Pair

end QD.ContinuationLocal
