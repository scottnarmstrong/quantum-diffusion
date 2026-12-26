module

public import QD.Lib.FourthTools
public import QD.Proofs.Column.Calculus
public import QD.Proofs.Column.Phi
public import QD.Defs.M2.Ito

/-!
# Lemma 8.19: the rate and Itô's formula

 .
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The damping rate** (proof of Lemma 8.19), from the rates of the denominators and of the height.
-/
lemma rate_integrated {γt hf htf : ℝ → ℝ} {j U η t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hU0 : 0 < U)
    (hpos : ∀ t ∈ Set.Icc t₁ t₂, 0 < 1 - t + η) (ehf : hf = fun t => heightLength (1 - t) η)
    (hγ : 0 < γt t₁ ∧ 0 < γt t₂)
    (hint : IntervalIntegrable (fun t => 3 / 8 * j * htf t ^ 2) volume t₁ t₂)
    (hle : ∫ t in t₁..t₂, 3 / 8 * j * htf t ^ 2 ≤ Real.log (γt t₂) - Real.log (γt t₁))
    (hlog : Real.log (hf t₂) - Real.log (hf t₁) = ∫ t in t₁..t₂, hf t ^ 2 / 2) :
    IntervalIntegrable (fun t => 3 / 4 * j * htf t ^ 2 + hf t ^ 2) volume t₁ t₂ ∧
      ∫ t in t₁..t₂, 3 / 4 * j * htf t ^ 2 + hf t ^ 2 ≤
        Real.log (γt t₂ ^ 2 * hf t₂ ^ 2 * U) - Real.log (γt t₁ ^ 2 * hf t₁ ^ 2 * U) := by
  have hfpos : ∀ t ∈ Set.Icc t₁ t₂, 0 < hf t := fun t ht => by
    rw [ehf]
    exact Real.rpow_pos_of_pos (hpos t ht) _
  have hint0 : IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ := by
    rw [ehf]
    exact height_integrable _ h12 hpos
  have hint2 : IntervalIntegrable (fun t => hf t ^ 2) volume t₁ t₂ :=
    (hint0.const_mul (8 / 3)).congr fun t _ => by ring
  have hint3 : IntervalIntegrable (fun t => 3 / 4 * j * htf t ^ 2) volume t₁ t₂ :=
    (hint.const_mul 2).congr fun t _ => by ring
  refine ⟨hint3.add hint2, ?_⟩
  have elog : ∀ t ∈ Set.Icc t₁ t₂, 0 < γt t → Real.log (γt t ^ 2 * hf t ^ 2 * U) =
      2 * Real.log (γt t) + 2 * Real.log (hf t) + Real.log U := by
    intro t ht h8
    have h83 := pow_pos h8 2
    have h84 := pow_pos (hfpos t ht) 2
    rw [Real.log_mul (mul_pos h83 h84).ne' hU0.ne', Real.log_mul h83.ne' h84.ne', Real.log_pow, Real.log_pow]
    norm_num
  have e1 : ∫ t in t₁..t₂, 3 / 4 * j * htf t ^ 2 = 2 * ∫ t in t₁..t₂, 3 / 8 * j * htf t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have e2 : ∫ t in t₁..t₂, hf t ^ 2 = 2 * (Real.log (hf t₂) - Real.log (hf t₁)) := by
    rw [hlog, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [intervalIntegral.integral_add hint3 hint2, e1, e2, elog t₂ (Set.right_mem_Icc.2 h12) hγ.2,
    elog t₁ (Set.left_mem_Icc.2 h12) hγ.1]
  linarith only [hle]

/-- **Itô's formula for the column test** (proof of Lemma 8.19 ): the drift and the bracket from the estimates of the
column test of the noise and of the drift. -/
lemma ito_bounds {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) {γ : ℕ → ℝ} (k : Fin 3 → ℕ) (hγk : 0 < γ (multiIndexAbs k)) (x₀ : Λ)
    (ψ : Fin M → ℂ) (G D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Nf : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {V E₁ E₂ E₃ Ξ : ℝ} (hV : 0 < V)
    (hΞ : Ξ = γ (multiIndexAbs k) ^ 2 * V)
    (h1 : ∑ ι, ‖colT W γ k (embed x₀ ψ) (Matrix.of.symm (Nf ι))‖ ^ 2 ≤ E₁ * V)
    (h2 : ⟪colT W γ k (embed x₀ ψ) (Matrix.of.symm G), colT W γ k (embed x₀ ψ) (Matrix.of.symm D)⟫_ℝ ≤ E₂ * V)
    (h3 : ∑ ι, ⟪colT W γ k (embed x₀ ψ) (Matrix.of.symm G), colT W γ k (embed x₀ ψ) (Matrix.of.symm (Nf ι))⟫_ℝ ^ 2 ≤
      E₃ * V ^ 2) :
    let Φ := fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ => ∑ x, W x * M3.columnWeight (orbDisplace k (Matrix.of Z)) x₀ ψ x
    ContDiffAt ℝ 2 Φ (Matrix.of.symm G) ∧
      (fderiv ℝ Φ (Matrix.of.symm G) (Matrix.of.symm D) + (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G)
        (Matrix.of.symm (Nf ι)) (Matrix.of.symm (Nf ι))) / Ξ ≤ E₁ + 2 * E₂ ∧
      (∑ ι, fderiv ℝ Φ (Matrix.of.symm G) (Matrix.of.symm (Nf ι)) ^ 2) / Ξ ^ 2 ≤ 4 * E₃ := by
  intro Φ
  set γk : ℝ := γ (multiIndexAbs k) with hγkd
  set T := colT W γ k (embed x₀ ψ) with hT
  have hΦq : Φ = fun Z => γk ^ 2 * ‖T Z‖ ^ 2 := columnSum_eq_colT hW0 k hγk.ne' x₀ ψ
  have hDΦ : ∀ N, fderiv ℝ Φ (Matrix.of.symm G) N = 2 * γk ^ 2 * ⟪T (Matrix.of.symm G), T N⟫_ℝ := fun N => by
    rw [hΦq, fderiv_mul_normSq_apply]
  have hD2 : ∀ N, fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G) N N = 2 * γk ^ 2 * ‖T N‖ ^ 2 := fun N => by
    rw [hΦq, fderiv_fderiv_mul_normSq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hΦq]
    exact (contDiff_mul_normSq T _).contDiffAt
  · have e : fderiv ℝ Φ (Matrix.of.symm G) (Matrix.of.symm D) + (1 / 2 : ℝ) * ∑ ι,
        fderiv ℝ (fderiv ℝ Φ) (Matrix.of.symm G) (Matrix.of.symm (Nf ι)) (Matrix.of.symm (Nf ι)) =
        γk ^ 2 * (2 * ⟪T (Matrix.of.symm G), T (Matrix.of.symm D)⟫_ℝ + ∑ ι, ‖T (Matrix.of.symm (Nf ι))‖ ^ 2) := by
      simp only [hDΦ, hD2, ← Finset.mul_sum]
      ring
    rw [e, hΞ, mul_div_mul_left _ _ (pow_ne_zero 2 hγk.ne'), div_le_iff₀ hV]
    linarith only [h1, h2]
  · have e : ∑ ι, fderiv ℝ Φ (Matrix.of.symm G) (Matrix.of.symm (Nf ι)) ^ 2 =
        4 * (γk ^ 2) ^ 2 * ∑ ι, ⟪T (Matrix.of.symm G), T (Matrix.of.symm (Nf ι))⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      rw [hDΦ]
      ring
    have e2 : 4 * (γk ^ 2) ^ 2 * (∑ ι, ⟪T (Matrix.of.symm G), T (Matrix.of.symm (Nf ι))⟫_ℝ ^ 2) / Ξ ^ 2 =
        4 * (∑ ι, ⟪T (Matrix.of.symm G), T (Matrix.of.symm (Nf ι))⟫_ℝ ^ 2) / V ^ 2 := by
      rw [hΞ]
      have := hγk.ne'
      have := hV.ne'
      field_simp
    rw [e, e2, div_le_iff₀ (pow_pos hV 2)]
    linarith only [h3]

end QD.Column
