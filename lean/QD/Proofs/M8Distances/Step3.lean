module

public import QD.Defs.M8.Stopping
public import QD.Defs.M3.Columns
public import QD.Defs.M4.Setting
public import QD.Lib.HeightLength
public import QD.Defs.M2.ItoIntegral

/-!
# Lemma 13.8, Step 3: the hypotheses of Proposition 7.1 from the stop

The bound on one correction interval is proved by stopping the path when one of the closed conditions of the good set fails,
and applying Proposition 7.1 to the stopped process. This file and the files `Step3*` contain the data bounds (7.2) from the
stop, the tails of the increments of the continued data and of `C°`, the comparison at far horizons, the union bound over the
correction intervals and mesh horizons, and the constants.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `√(L^{-0.08}) = L^{-0.04}`. -/
lemma sqrt_rpow_eight {L : ℝ} (hL : 0 < L) : √(L ^ (-(8 / 100 : ℝ))) = L ^ (-(4 / 100 : ℝ)) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hL.le _), ← Real.rpow_add hL]
  norm_num

/-- **The bracket of a stopped coefficient** (379, "the square root of the bracket per entry is at most …"): if `∑ᵢ bᵢ² ≤ β` on
`(s₀, t]`, then `∫_{s₀}^t ∑ᵢ bᵢ² ≤ β (t - s₀)`. No integrability is needed. -/
lemma timeIntegral_sum_sq_le {κ : Type*} [Fintype κ] {b : κ → NNReal → ℝ} {β : ℝ} {s₀ t : NNReal} (hst : s₀ ≤ t)
    (hb : ∀ s : NNReal, s₀ < s → s ≤ t → ∑ i, b i s ^ 2 ≤ β) :
    timeIntegral (fun s => ∑ i, b i s ^ 2) s₀ t ≤ β * ((t : ℝ) - s₀) := by
  have hst' : (s₀ : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s₀ : ℝ)) (b := (t : ℝ)) (C := β)
    (f := fun s : ℝ => ∑ i, b i s.toNNReal ^ 2) fun x hx => by
      rw [Set.uIoc_of_le hst'] at hx
      have hx0 : 0 ≤ x := (NNReal.coe_nonneg s₀).trans hx.1.le
      have h1 : s₀ < x.toNNReal := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]; exact hx.1
      have h2 : x.toNNReal ≤ t := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]; exact hx.2
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hb _ h1 h2
  rw [abs_of_nonneg (sub_nonneg.2 hst')] at h
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)

/-- The branch clause of Proposition 7.1: an upper solution is on the stability branch. -/
lemma isStabilityBranch_of_upper {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z : ℂ}
    {g : Λ → ℂ} (h : IsUpperSolution H S s z g) : QD.M4.IsStabilityBranch H S s z g :=
  Or.inl h

end QD.M8Distances
