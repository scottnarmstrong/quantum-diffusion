module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Library: the relative norm of zero and the reality of the transform

`‖0‖_Φ = 0` for every form `Φ`, and the transform `T_τ` of a real site function at `Δ = 0` and real `v_*` has real entries
(§5.6).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.Lib.Transforms

variable {σ : Type*} [Fintype σ]

/-- The relative norm of the zero matrix vanishes. -/
lemma relNorm_zero (Φ : Matrix σ σ ℂ) : relNorm Φ 0 = 0 := by
  refine le_antisymm (sInf_le ?_) zero_le
  intro f w
  simp

/-- The transform of a real site function at `Δ = 0` and a real `v_*` has real entries. -/
theorem transformT_im {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) (τ a : ℝ) (v : Λ → ℝ) (x y : Λ) :
    (transformT (cellAverage 𝒢) τ 0 (a : ℂ) (fun z => (v z : ℂ)) x y).im = 0 := by
  have hc : (τ : ℂ) / (0 + τ * a) = ((τ / (τ * a) : ℝ) : ℂ) := by
    rw [zero_add, Complex.ofReal_div, Complex.ofReal_mul]
  have h1 : ((1 : Matrix Λ Λ ℂ) x y).im = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h2 : (cellAverage 𝒢 x y).im = 0 := by
    unfold cellAverage
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    · exact Complex.zero_im
  unfold transformT
  rw [hc, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, Complex.add_im, h1, zero_add,
    ← Complex.ofReal_sub, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h2, mul_zero, mul_zero]

end QD.Lib.Transforms
