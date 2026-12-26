module

public import QD.Lib.FContState.BStateHyp
public import QD.Defs.M7.ContinuationIto

/-!
# `QD.Lib.FContState` (from Proposition 11.5), Step 1: the scaled projection `(v, 𝒴) ↦ r𝒴` and the second resolvent

 `linMap Λ r` is the scaled projection; its Itô noise and root drifts along the state are `r` times those of
`𝒴` (`linMap_noise`, `linMap_drift`). `sideRes_ite` writes the second resolvent in the form of Proposition 7.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The projection `(v, 𝒴) ↦ r𝒴`, a real linear map. -/
noncomputable def linMap (Λ : Finset (Fin 3 → ℤ)) (r : ℝ) : (Λ → ℂ) × (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  r • ContinuousLinearMap.snd ℝ (Λ → ℂ) (Λ → Λ → ℂ)

lemma linMap_apply (r : ℝ) (p : (Λ → ℂ) × (Λ → Λ → ℂ)) : Matrix.of (linMap Λ r p) = ((r : ℝ) : ℂ) • Matrix.of p.2 := by
  ext i j
  simp [linMap, Complex.real_smul]

lemma linMap_noise (r : ℝ) (p q : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    Matrix.of (M7.itoNoise (linMap Λ r) p q) = ((r : ℝ) : ℂ) • Matrix.of q.2 := by
  rw [M7.itoNoise, ContinuousLinearMap.fderiv, linMap_apply]

lemma linMap_drift {κ : Type*} (r : ℝ) (p d : (Λ → ℂ) × (Λ → Λ → ℂ)) (A : Finset κ) (q : κ → (Λ → ℂ) × (Λ → Λ → ℂ)) :
    Matrix.of (M7.itoRootDrift (linMap Λ r) p d A q) = ((r : ℝ) : ℂ) • Matrix.of d.2 := by
  have e : fderiv ℝ (fderiv ℝ (linMap Λ r)) p = 0 := by
    have e' : fderiv ℝ (linMap Λ r) = fun _ => linMap Λ r := funext fun _ => ContinuousLinearMap.fderiv _
    rw [e']
    exact fderiv_const_apply _
  rw [M7.itoRootDrift, e, ContinuousLinearMap.fderiv]
  simp only [zero_apply, Finset.sum_const_zero, smul_zero, add_zero]
  exact linMap_apply r d

/-- The second resolvent of the pair in the form of Proposition 7.1 (`up₂ = !l`). -/
lemma sideRes_ite {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (t : ℝ) (l : Bool)
    (z : ℂ) (g : Λ → ℂ) :
    sideRes H S t l z g = if (!l) = true then shiftedResolvent H S t z g else (shiftedResolvent H S t z g)ᴴ := by
  rw [sideRes_eq hH]
  cases l <;> rfl

end QD.Lib.FContState
