module

public import QD.Defs.M1.Shifted
public import QD.Lib.Resolvent

/-!
# `M6DistanceClaim`: the data at zero continue to the reference

At `s = 0` the trace field is `m 𝟙` and `G_0 = m Id`, so `v = v_* 𝟙` and `X⁺_0 = |m|² Id = K_0⁺`; continuing `K_0⁺` to `s`
gives `K_s⁺` (§10.4, "The data at zero continue to the reference").
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M6DistanceClaim

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {M : ℕ}

omit [Fintype Λ] [DecidableEq Λ] in
/-- `v = (g - ḡ)/(2i) = Im g`. -/
lemma traceGap_conj (g : Λ → ℂ) : traceGap g (fun x => conj (g x)) = fun x => ((g x).im : ℂ) := by
  funext x
  unfold traceGap
  rw [Complex.sub_conj]
  push_cast
  field_simp

/-- Continuing `|m|² Id` from `0` to `s` gives the walk resolvent `K_s(z, z̄)`. -/
lemma continuation_smul_one (S : Matrix Λ Λ ℝ) (s : ℝ) {m : ℂ} (hm : m ≠ 0)
    (hu : IsUnit (1 - (s : ℂ) • ((m * conj m) • (1 : Matrix Λ Λ ℂ) * cplx S))) :
    continuation S s ((m * conj m) • (1 : Matrix Λ Λ ℂ)) = walkKernel S s m (conj m) := by
  have hμ : m * conj m ≠ 0 := mul_ne_zero hm ((map_ne_zero _).2 hm)
  set μ := m * conj m with hμdef
  set A : Matrix Λ Λ ℂ := 1 - (s : ℂ) • (μ • (1 : Matrix Λ Λ ℂ) * cplx S) with hA
  have hdet := (Matrix.isUnit_iff_isUnit_det A).1 hu
  have e : walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S = μ⁻¹ • A := by
    rw [hA, walkLambda, ← hμdef, smul_sub, Matrix.smul_mul, one_mul, smul_comm (s : ℂ) μ, smul_smul μ⁻¹ μ,
      inv_mul_cancel₀ hμ, one_smul]
  unfold continuation walkKernel
  rw [e]
  symm
  apply Matrix.inv_eq_left_inv
  have h1 : A⁻¹ * (μ • (1 : Matrix Λ Λ ℂ)) = μ • A⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, smul_smul, mul_inv_cancel₀ hμ, one_smul]

end QD.M6DistanceClaim
