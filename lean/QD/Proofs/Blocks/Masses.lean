module

public import QD.Proofs.Blocks.Bridge

/-!
# Proposition 21.1: filtered masses on the resolvent event

On `ResGood` the spectral measure of `ψ = vecAt x u` gives the interval
`[α, β] ⊆ [a', b' - 2η]` at most `K(β - α + 2η)`; hence `‖χ((H-E)/δ)ψ‖² ≤ C_χ² K(β - α + 2η)` when `χ((s-E)/δ)` vanishes off
`[α, β]`, and the set `S` of Proposition 20.2, if inside `[α, β]`, has `μ(S) ≤ K(β - α + 2η)`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The spectral measure of `vecAt x u` on the resolvent event. -/
lemma exists_spec_good (hMeas : BorelCalculusMeasures.Stmt) {a b K Csupp : ℝ} {r : ℕ} {H : Mat M}
    (hres : ResGood a b K Csupp M r H) (hΦ : IsBorelCalculus (hamOp H).closure Φ) {x : Site}
    (hx : Site.norm x ≤ Csupp * r) (u : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ IsSpectralMeasureOfCalculus Φ (vecAt x u.ofLp) μ ∧
      (∀ g : ℝ → ℂ, Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) →
        ‖Φ g (vecAt x u.ofLp)‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ) ∧
      ∀ η : ℝ, 0 < η → η ≤ Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ))) → ∀ α β : ℝ, a ≤ α → α ≤ β → β + 2 * η ≤ b →
        μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)) := by
  obtain ⟨μ, hfin, hsp, hform⟩ := exists_spec hMeas hΦ (vecAt x u.ofLp)
  refine ⟨μ, hfin, hsp, fun g hg hb => (hform g hg hb).2, fun η hη hηh α β hα hαβ hβ => ?_⟩
  exact measure_Icc_le_of_form (fun g hg hb => (hform g hg hb).1) hη
    (fun c hc => form_le_of_resGood hres hΦ hx u hu hc hη hηh) hα hαβ hβ

/-- The filtered mass. -/
lemma filter_mass_le {μ : Measure ℝ} [IsFiniteMeasure μ] {ψ : Hil M}
    (hn : ∀ g : ℝ → ℂ, Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) → ‖Φ g ψ‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {Cχ : ℝ} (hCχ : ∀ θ, |χ θ| ≤ Cχ) (E δ : ℝ) {α β B : ℝ}
    (hsupp : ∀ s ∉ Set.Icc α β, χ ((s - E) / δ) = 0) (hμ : μ (Set.Icc α β) ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    ‖Φ (filterFn χ E δ) ψ‖ ^ 2 ≤ Cχ ^ 2 * B := by
  have h := sq_le_of_support (hn _ (measurable_filterFn hχ E δ) ⟨Cχ, norm_filterFn_le hCχ E δ⟩)
    (norm_filterFn_le hCχ E δ) measurableSet_Icc (fun s hs => by
      unfold filterFn
      rw [hsupp s hs, Complex.ofReal_zero])
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact ENNReal.toReal_le_of_le_ofReal hB hμ

end QD.Blocks
