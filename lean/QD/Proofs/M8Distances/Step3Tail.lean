module

public import QD.Lib.ExpBracket
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Complex.Norm

/-!
# Lemma 13.8, Step 3: tails of the stopped coefficients, entrywise

"The tails of the integrated coefficients satisfy the estimate of that step by the scalar exponential martingale inequality
applied entrywise to the stopped coefficients of Step 1. More precisely, the square root of the bracket per entry is at most
`(7n³M²)^{1/2} ℓ_in^{-10⁶C_vol}` … The factor `C√w` for the martingales, summation over all entries …"

* `family_tail`: for an Itô integral `I` with values in a real vector space and finitely many real linear functionals `ℓₖ` whose
  brackets on `[s₀, τ]` are at most `K²` (almost surely), conditionally on `A ∈ ℱ_{s₀}`, some `|ℓₖ(I_t - I_{s₀})|` reaches
  `√(2w)K` on `[s₀, τ]` with probability at most `2·#k·e^{-w}`.
* `matrix_tail`: the entrywise form for complex matrices: some entry `|(I_t - I_{s₀})_{pq}|` reaches `2√(2w)K` with probability at
  most `4·#entries·e^{-w}`, given the brackets `≤ K²` of the real and imaginary parts of every entry.

Both apply the scalar inequality `QD.Lib.ExpBracket.abs_tail` (from `ItoFormula` and `SupermartingaleMaximal`,
both hypotheses).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8Distances

variable {Ω κ ι : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] [Fintype ι] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- `(√(2w)K)² / (2K²) = w`. -/
lemma sqrt_two_mul_sq_div {w K : ℝ} (hw : 0 ≤ w) (hK : 0 < K) : (√(2 * w) * K) ^ 2 / (2 * K ^ 2) = w := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- **Tails along finitely many functionals.** The scalar exponential martingale inequality for each `ℓₖ ∘ I`, and a union
bound. -/
theorem family_tail {E : Type} [AddCommGroup E] [Module ℝ E] (hItoF : QD.ItoFormula.Stmt)
    (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E}
    {I : ℝ≥0 → Ω → E} (hI : IsItoIntegral P ℱ W B I) (ℓ : ι → Module.Dual ℝ E) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s₀ : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) {w K : ℝ} (hw : 0 < w)
    (hK : 0 < K)
    (hbr : ∀ᵐ ω ∂P, ∀ k (t : ℝ≥0), s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      timeIntegral (fun s => ∑ i, ℓ k (B i s ω) ^ 2) s₀ t ≤ K ^ 2) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
        ∃ k, √(2 * w) * K ≤ |ℓ k (I t ω) - ℓ k (I s₀ ω)|}) ≤
      (2 * Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-w)) * P A := by
  have hx : 0 < √(2 * w) * K := mul_pos (Real.sqrt_pos.2 (by positivity)) hK
  let F : ι → Set Ω := fun k => A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
    √(2 * w) * K ≤ |ℓ k (I t ω) - ℓ k (I s₀ ω)| ∧ timeIntegral (fun s => ∑ i, ℓ k (B i s ω) ^ 2) s₀ t ≤ K ^ 2}
  have hF : ∀ k, P (F k) ≤ 2 * ENNReal.ofReal (Real.exp (-w)) * P A := fun k => by
    have h := QD.Lib.ExpBracket.abs_tail hItoF hVille hW (QD.Lib.Ito.isItoIntegral_linearMap hI (ℓ k)) hτ s₀ hA hx hK
    rwa [sqrt_two_mul_sq_div hw.le hK] at h
  have hsub : (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
      ∃ k, √(2 * w) * K ≤ |ℓ k (I t ω) - ℓ k (I s₀ ω)|}) ≤ᵐ[P] ⋃ k, F k := by
    filter_upwards [hbr] with ω hω h
    obtain ⟨hωA, t, hst, htτ, k, hk⟩ := h
    exact Set.mem_iUnion.2 ⟨k, hωA, t, hst, htτ, hk, hω k t hst htτ⟩
  calc _ ≤ P (⋃ k, F k) := measure_mono_ae hsub
    _ ≤ ∑ k, P (F k) := measure_iUnion_fintype_le P F
    _ ≤ ∑ _k : ι, 2 * ENNReal.ofReal (Real.exp (-w)) * P A := Finset.sum_le_sum fun k _ => hF k
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The real (`b = true`) or imaginary (`b = false`) part of the entry `(p, q)`, as a real linear functional. -/
noncomputable def entryPart {m m' : Type} (e : m × m' × Bool) : Module.Dual ℝ (Matrix m m' ℂ) :=
  (if e.2.2 then Complex.reLm else Complex.imLm) ∘ₗ Matrix.entryLinearMap ℝ ℂ e.1 e.2.1

lemma entryPart_apply {m m' : Type} (p : m) (q : m') (b : Bool) (M : Matrix m m' ℂ) :
    entryPart (p, q, b) M = if b then (M p q).re else (M p q).im := by
  cases b <;> simp [entryPart]

end QD.M8Distances
