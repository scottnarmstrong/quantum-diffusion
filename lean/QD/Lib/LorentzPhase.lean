module

public import QD.Defs.Model.Lattice
public import QD.Defs.Observables.Laws

/-!
# Library: the Lorentz kernel, the site phase `e^{iq·z/r}`, unit vectors of `ℂ^M`

 
* the Lorentz kernel `η/((s - c)² + η²)` is at most `η⁻¹` and continuous for `η > 0`;
* the site phase `e^{iq·z/r}` has modulus one;
* a unit vector of `EuclideanSpace ℂ (Fin M)` has `∑ |u_o|² = 1`.
-/

@[expose] public section

open Complex
open scoped InnerProductSpace RealInnerProductSpace

namespace QD.Lib.LorentzPhase

/-- The Lorentz kernel `η/((s - c)² + η²)`. -/
noncomputable def lorK (c η s : ℝ) : ℝ :=
  η / ((s - c) ^ 2 + η ^ 2)

lemma lorK_le {c η : ℝ} (hη : 0 < η) (s : ℝ) : lorK c η s ≤ η⁻¹ := by
  unfold lorK
  rw [div_le_iff₀ (by positivity)]
  have : η⁻¹ * η ^ 2 = η := by field_simp
  nlinarith [sq_nonneg (s - c), inv_pos.2 hη]

lemma continuous_lorK {c η : ℝ} (hη : 0 < η) : Continuous (lorK c η) := by
  unfold lorK
  refine continuous_const.div (by fun_prop) fun s => ?_
  positivity

/-- The character at the site `z`: `e^{iq·z/r}`. -/
noncomputable def es (q : QD.R3) (r : ℝ) (z : QD.Site) : ℂ :=
  cexp (I * (⟪q, r⁻¹ • QD.Site.toE z⟫ : ℂ))

lemma norm_es (q : QD.R3) (r : ℝ) (z : QD.Site) : ‖es q r z‖ = 1 := by
  unfold es
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma sum_sq_ofLp {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) : ∑ o, ‖u.ofLp o‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu] at h
  simpa using h.symm

end QD.Lib.LorentzPhase
