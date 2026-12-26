module

public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.NearUnique
public import QD.Lib.MomentKernel
public import QD.Lib.BranchSolves

/-!
# `M6DistanceClaim`: the data at time zero

The Brownian input `H_s = hermitianBM S W s` is Hermitian of range one, and `H_0 = 0` almost surely (`W_ι(0) = 0`). At `s = 0`
with `H_0 = 0` the trace field of the path is the constant `m`: both solve the shifted equation near `m` with the bounds of
`M6ToStopClaim`, so they agree (`QD.Lib.NearUnique.eq_of_solves`; §10.2, "at `s = 0` … `g = msc 𝟙`").
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma hermitianBM_isHermitian {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0)
    (ω : Ω) : (hermitianBM S W u ω).IsHermitian :=
  QD.Lib.M6Path.isHermitian_input S _

lemma hermitianBM_isRangeOne {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (u : ℝ≥0)
    (ω : Ω) : IsRangeOne (hermitianBM S W u ω) :=
  QD.Lib.RangeOne.isRangeOne_sum_direction S _

/-- `H_0 = 0` almost surely. -/
lemma ae_hermitianBM_zero {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) :
    ∀ᵐ ω ∂P, hermitianBM S W 0 ω = 0 := by
  have h2 : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, W ι.toLattice 0 ω = 0 :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h2] with ω h
  unfold hermitianBM
  simp [h]

/-- `h(τ)^{-2} = τ + η`. -/
lemma heightLength_rpow_neg_two {τ η : ℝ} (h : 0 < τ + η) : heightLength τ η ^ (-2 : ℝ) = τ + η := by
  rw [heightLength, ← Real.rpow_mul h.le]
  norm_num

/-- Uniqueness at time zero with `H_0 = 0`. -/
lemma start_unique (hM : 0 < M) (S : Matrix Λ Λ ℝ) (hSnorm : ‖cplx S‖ ≤ 1) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x, ∑ y, S x y = 1) {E η c C θ : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : C * ((1 - 0) ^ 2 * C * (2 / c) * (2 * θ)) < 1) {m : ℂ} (hm : ‖m‖ ≤ 1) {g g' : Λ → ℂ}
    (hsol : SolvesShifted (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g) (hsol' : SolvesShifted (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g')
    (hD : ∀ x, c * heightLength (1 - 0) η ^ (-2 : ℝ) ≤ η + (1 - 0) * (S *ᵥ fun y => (g y).im) x)
    (hD' : ∀ x, c * heightLength (1 - 0) η ^ (-2 : ℝ) ≤ η + (1 - 0) * (S *ᵥ fun y => (g' y).im) x)
    (hG : matOpNorm (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g) ≤ C * heightLength (1 - 0) η ^ 2)
    (hJ1 : IsUnit (1 - ((1 - 0 : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g) (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g) * cplx S)))
    (hJ : matOpNorm (traceSolve S 0 (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g)) +
      (1 - 0) * matOpNorm (twoRes (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g) (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g)ᴴ) ≤ C)
    (hg : ∀ x, ‖g x - m‖ ≤ θ) (hg' : ∀ x, ‖g' x - m‖ ≤ θ) : g = g' := by
  have hpos : (0 : ℝ) < 1 - 0 + η := by linarith
  have hh2 : heightLength (1 - 0) η ^ (-2 : ℝ) = 1 - 0 + η := heightLength_rpow_neg_two hpos
  have hsq : heightLength (1 - 0) η ^ 2 ≤ 1 := by
    rw [QD.Lib.Moment.heightLength_sq hpos]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hm' : ∀ A : Matrix Λ Λ ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  have hm'' : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, matOpNorm A = ‖A‖ := fun _ => rfl
  have hC0 : 0 ≤ C := le_trans (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))) hJ
  have hD₁ : ∀ x, c ≤ (⟨E, η⟩ : ℂ).im + (1 - 0) * (S *ᵥ fun y => (g y).im) x := fun x => by
    have := hD x
    rw [hh2] at this
    change c ≤ η + _
    nlinarith
  have hD₁' : ∀ x, c ≤ (⟨E, η⟩ : ℂ).im + (1 - 0) * (S *ᵥ fun y => (g' y).im) x := fun x => by
    have := hD' x
    rw [hh2] at this
    change c ≤ η + _
    nlinarith
  have hG₁ : ‖shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g‖ ≤ C := by
    rw [← hm'']
    exact hG.trans (mul_le_of_le_one_right hC0 hsq)
  have hJ₁ : ‖traceSolve S 0 (shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 ⟨E, η⟩ g)‖ ≤ C := by
    rw [← hm']
    refine le_trans ?_ hJ
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _))
  have hb : ∀ f : Λ → ℂ, (∀ x, ‖f x - m‖ ≤ θ) → ∀ x, ‖f x‖ ≤ 2 := fun f hf x => by
    have := norm_le_norm_sub_add (f x) m
    linarith [hf x]
  refine QD.Lib.NearUnique.eq_of_solves hM S hSnorm hS0 hS1 0 Matrix.isHermitian_zero 0 ⟨E, η⟩ g g' hsol hsol'
    c C C (2 * θ) hc hD₁ hD₁' hG₁ hJ1 hJ₁ (hb g hg) (hb g' hg') (fun x => ?_) (by linarith) hsmall
  calc ‖g x - g' x‖ = ‖(g x - m) - (g' x - m)‖ := by ring_nf
    _ ≤ ‖g x - m‖ + ‖g' x - m‖ := norm_sub_le _ _
    _ ≤ 2 * θ := by linarith [hg x, hg' x]

end QD.M6DistanceClaim
