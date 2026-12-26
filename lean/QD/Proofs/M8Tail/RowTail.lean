module

public import QD.Proofs.M8Tail.ExpTail
public import QD.Proofs.M8Tail.RowBounds
public import QD.Lib.Ito

/-!
# The union over rows of the martingale tail (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "By the scalar exponential martingale inequality with `w = ℓ_in^{0.001}` and a union over all rows, the
supremum of the stochastic integral in maximum norm ... outside probability `Cn³e^{-cw}`."

`row_tail`: for a vector-valued Itô integral `N` (entries in `ℂ`) whose rows have bracket rate `∑ᵢ‖Bᵢ(s)_x‖² ≤ c` on
`[s₀, s₁]` up to `τ`, `c(s₁ - s₀) ≤ K`, the event `A ∈ ℱ_{s₀}` intersected with `{∃ t, ∃ x, 2u ≤ ‖N_t x - N_{s₀} x‖}` has
probability at most `4|σ| e^{-u²/(2K)} P(A)`: the real and imaginary parts of each row are real Itô integrals
(`QD.Lib.Ito.isItoIntegral_linearMap`) and `abs_tail` applies to each.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Tail

variable {Ω κ σ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] [Fintype σ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The two real coordinates of the row `x`. -/
noncomputable def rowPart (x : σ) : Bool → (σ → ℂ) →ₗ[ℝ] ℝ
  | false => Complex.reLm.comp (LinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) x)
  | true => Complex.imLm.comp (LinearMap.proj (R := ℝ) (φ := fun _ : σ => ℂ) x)

omit [Fintype σ] in
lemma rowPart_sq_le (x : σ) (p : Bool) (v : κ → σ → ℂ) : ∑ i, rowPart x p (v i) ^ 2 ≤ ∑ i, ‖v i x‖ ^ 2 := by
  cases p
  · exact sq_re_le Finset.univ fun i => v i x
  · exact sq_im_le Finset.univ fun i => v i x

lemma exists_rowPart_le {z : ℂ} {u : ℝ} (h : 2 * u ≤ ‖z‖) : ∃ p : Bool, u ≤ |rowPart (σ := Unit) () p (fun _ => z)| := by
  have hz := Complex.norm_le_abs_re_add_abs_im z
  by_cases hr : u ≤ |z.re|
  · exact ⟨false, hr⟩
  · refine ⟨true, ?_⟩
    change u ≤ |z.im|
    linarith

/-- **The union over rows.** -/
theorem row_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {B : κ → ℝ≥0 → Ω → σ → ℂ} {N : ℝ≥0 → Ω → σ → ℂ} (hN : IsItoIntegral P ℱ W B N) {s₀ s₁ : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {c K u : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (hcK : c * ((s₁ : ℝ) - s₀) ≤ K) (hu : 0 ≤ u)
    (hb : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) ≤ τ ω → ∀ x, ∑ i, ‖B i s ω x‖ ^ 2 ≤ c)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ ∃ x, 2 * u ≤ ‖N t ω x - N s₀ ω x‖}) ≤
      ENNReal.ofReal (4 * Fintype.card σ * Real.exp (-(u ^ 2) / (2 * K))) * P A := by
  set e : ℝ := 2 * Real.exp (-(u ^ 2) / (2 * K)) with he
  set E : σ × Bool → Set Ω := fun q => A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
    u ≤ |rowPart q.1 q.2 (N t ω) - rowPart q.1 q.2 (N s₀ ω)|} with hE
  have hEq : ∀ q, P (E q) ≤ ENNReal.ofReal e * P A := by
    intro q
    have hbq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) ≤ τ ω →
        ∑ i, rowPart q.1 q.2 (B i s ω) ^ 2 ≤ c := by
      filter_upwards [hb] with ω hω s h0 h1 h2
      exact (rowPart_sq_le q.1 q.2 fun i => B i s ω).trans (hω s h0 h1 h2 q.1)
    exact abs_tail hItoF hVille hW (QD.Lib.Ito.isItoIntegral_linearMap hN (rowPart q.1 q.2)) hτ hK hc hcK hu hbq hA
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ ∃ x, 2 * u ≤ ‖N t ω x - N s₀ ω x‖} ⊆
      ⋃ q, E q := by
    rintro ω ⟨hωA, t, h0, h1, h2, x, hx⟩
    obtain ⟨p, hp⟩ := exists_rowPart_le hx
    refine Set.mem_iUnion.2 ⟨(x, p), hωA, t, h0, h1, h2, ?_⟩
    rw [← map_sub]
    cases p <;> exact hp
  calc _ ≤ P (⋃ q, E q) := measure_mono hsub
    _ ≤ ∑ q, P (E q) := measure_iUnion_fintype_le P E
    _ ≤ ∑ _q : σ × Bool, ENNReal.ofReal e * P A := Finset.sum_le_sum fun q _ => hEq q
    _ = ENNReal.ofReal (4 * Fintype.card σ * Real.exp (-(u ^ 2) / (2 * K))) * P A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), he]
        congr 1
        push_cast
        ring

end QD.M8Tail
