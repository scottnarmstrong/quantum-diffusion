module

public import QD.Lib.CalcAdjoint
public import QD.Defs.Model.Lattice

/-!
# Proposition 18.2, piece (a): the lattice resolvent at `z̄` is the adjoint of that at `z`

proof of Proposition 18.2 ("using the adjoint of the reversed block for the lower parameter"), from `f(A)* = f̄(A)`
(`QD.Lib.CalcAdjoint.adjoint_calc`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.Rowslattice

variable {M : ℕ}

/-- The resolvent function at `z̄` is the conjugate of that at `z`. -/
lemma conj_res_fun (z : ℂ) (s : ℝ) : conj (((s : ℂ) - z)⁻¹) = ((s : ℂ) - conj z)⁻¹ := by
  rw [map_inv₀, map_sub, Complex.conj_ofReal]

/-- **The lattice resolvent at `z̄`** is the adjoint of that at `z`. -/
lemma adjoint_res {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : UnboundedSpectral.IsBorelCalculus A Φ) {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousLinearMap.adjoint (Φ fun s => ((s : ℂ) - z)⁻¹) = Φ fun s => ((s : ℂ) - conj z)⁻¹ := by
  have hm : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ := (Complex.measurable_ofReal.sub_const _).inv
  have hb : ∀ s : ℝ, ‖((s : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    intro s
    rw [norm_inv]
    refine inv_anti₀ (abs_pos.2 hz) (le_trans ?_ (Complex.abs_im_le_norm _))
    simp
  rw [QD.Lib.CalcAdjoint.adjoint_calc hΦ hm ⟨_, hb⟩]
  simp only [conj_res_fun]

end QD.Rowslattice
