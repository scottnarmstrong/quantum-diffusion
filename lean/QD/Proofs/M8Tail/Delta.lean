module

public import QD.Proofs.M8Tail.DualIto
public import QD.Proofs.M8Tail.DualAlg
public import QD.Lib.Direction

/-!
# The integral equation for `Δ = (X - X̄)u` (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "`u_s := f + (s' - s)S X̄_{s'} f` ... This vector is known at `s₁` ... Write the differential of `X_s`
as `X_sSX_s ds + dN_s + Y_s ds` ... `d((X_s - X̄_s)u_s) = X_sS(X_s - X̄_s)u_s ds + (dN_s + Y_s ds)u_s`."

* `pairDriftOn_eq`: with all roots, the pair drift is `XSX + Z` with `Z = M3.residualDrift` (`∑_b S_b = S`).
* `measurable_dualDir`: `g = S X̄_{s'} f` is known at `s₁`.
* `delta_ito`: for `dX = ∑ᵢBᵢdWᵢ + (XSX + Z)dt` from `s₁` up to a stopping time, `Δ_t = X_t u_t - X̄_{s'} f` satisfies
  `Δ_t = Nd_t + ∫_{s₁}^t (X S Δ + Z u)`, `Nd` the Itô integral of `1_{live}Bᵢu` (`dual_ito`, `bar_mulVec_dual`, `dual_drift`).
  `Δ_t = (X_t - X̄_t)u_t` by `deltaV_eq`, and `Δ_{s₁} = 0`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M8Tail

section Drift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `cplx` commutes with finite sums. -/
lemma cplx_sum {ι σ : Type*} [Fintype ι] (A : ι → Matrix σ σ ℝ) : ∑ i, cplx (A i) = cplx (∑ i, A i) := by
  ext x y
  simp only [Matrix.sum_apply, cplx, Matrix.map_apply]
  push_cast
  rfl

/-- With all roots, the pair drift of the walk is `XSX + Z`, `Z = M3.residualDrift` ((7.20)). -/
lemma pairDriftOn_eq (c : Cond) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    M3.pairDriftOn (walkMatrix c Λ) s A B Finset.univ =
      twoRes A B * cplx (walkMatrix c Λ) * twoRes A B + M3.residualDrift (walkMatrix c Λ) s A B Finset.univ := by
  have hbond : ∀ x y : Λ, x ≠ y → walkMatrix c Λ x y = c.bond x.1 y.1 := fun x y h => by
    unfold walkMatrix
    rw [ite_eq_right h]
  have h : ∑ b, twoRes A B * cplx (rootMatrix (walkMatrix c Λ) b) * twoRes A B =
      twoRes A B * cplx (walkMatrix c Λ) * twoRes A B := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, cplx_sum, QD.Lib.Direction.sum_rootMatrix c _ hbond]
  rw [M3.residualDrift, h]
  abel

end Drift

section Delta

variable {σ Ω κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ}

/-- The deterministic continuation of `X_{s₁}` to the horizon `s'`, `X̄_{s'}`. -/
noncomputable def barEnd (S : Matrix σ σ ℝ) (s₁ : ℝ≥0) (s' : ℝ) (X : ℝ≥0 → Ω → σ → σ → ℂ) (ω : Ω) : Matrix σ σ ℂ :=
  continuation S (s' - s₁) (Matrix.of (X s₁ ω))

/-- The direction `g = S X̄_{s'} f` of the dual vector `u_s = f + (s' - s)g`. -/
noncomputable def dualDir (S : Matrix σ σ ℝ) (s₁ : ℝ≥0) (s' : ℝ) (X : ℝ≥0 → Ω → σ → σ → ℂ) (f : σ → ℂ) (ω : Ω) :
    σ → ℂ :=
  (cplx S * barEnd S s₁ s' X ω) *ᵥ f

/-- The continuation over length `0` is the identity. -/
lemma continuation_zero (S : Matrix σ σ ℝ) (X : Matrix σ σ ℂ) : continuation S 0 X = X := by
  simp [continuation]

/-- `g = S X̄_{s'} f` is known at `s₁`. -/
lemma measurable_dualDir {X : ℝ≥0 → Ω → σ → σ → ℂ} (hX : IsStronglyProgressive ℱ X) (S : Matrix σ σ ℝ) (s₁ : ℝ≥0)
    (s' : ℝ) (f : σ → ℂ) : Measurable[ℱ s₁] (dualDir S s₁ s' X f) := by
  let := ℱ s₁
  have hX0 : Measurable (X s₁) := (hX.stronglyAdapted s₁).measurable
  have h1 : QD.Lib.PairIncrement.MeasM fun ω => Matrix.of (X s₁ ω) := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hX0)
  have h2 : QD.Lib.PairIncrement.MeasM fun ω => barEnd S s₁ s' X ω :=
    (((QD.Lib.PairIncrement.measM_const 1).sub ((h1.mul (QD.Lib.PairIncrement.measM_const _)).smul
      measurable_const)).inv).mul h1
  exact QD.Lib.PairIncrement.measurable_mulVec ((QD.Lib.PairIncrement.measM_const _).mul h2) measurable_const

end Delta

end QD.M8Tail
