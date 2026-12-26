module

public import QD.Proofs.Blocks.Step2b
public import QD.Proofs.Blocks.Far
public import QD.Proofs.Blocks.Targ

/-!
# Proposition 21.1, the deterministic core: small facts

Uniqueness of boundary blocks, interval masses of the spectral measure on the resolvent event (step 1 of
the proof of Proposition 21.1) turned into filter masses `‖χ((H-E)/d)ψ‖² ≤ C²K(2L+1)d`, the set of Proposition 20.2,
and the
conversion of the Proposition 21.4 and Proposition 20.1 clauses into the forms used by `step2_at` and `far_bound`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- Boundary blocks are unique. -/
lemma boundaryBlock_unique {E₀ : ℝ} {x y : Site} {B B' : Matrix (Fin M) (Fin M) ℂ}
    (hB : IsBoundaryBlock Φ E₀ x y B) (hB' : IsBoundaryBlock Φ E₀ x y B') : B = B' :=
  tendsto_nhds_unique (tendsto_block_seq hB) (tendsto_block_seq hB')

/-- An interval mass bound with a free margin `w`. -/
lemma meas_Icc_le {μ : Measure ℝ} {a' b' K e : ℝ}
    (hμ : ∀ η : ℝ, 0 < η → η ≤ e → ∀ α β : ℝ, a' ≤ α → α ≤ β → β + 2 * η ≤ b' →
      μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)))
    (hK : 0 ≤ K) (he : 0 < e) {α β w : ℝ} (hw : 0 < w) (ha : a' ≤ α) (hb : β + w ≤ b') :
    μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (max (β - α) 0 + w)) := by
  rcases le_or_gt α β with hab | hab
  · have hη : 0 < min e (w / 2) := lt_min he (half_pos hw)
    have h1 : min e (w / 2) ≤ w / 2 := min_le_right _ _
    refine (hμ _ hη (min_le_left _ _) α β ha hab (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (β - α) 0]) hK
  · rw [Set.Icc_eq_empty_of_lt hab, measure_empty]
    exact bot_le

/-- A filter mass on the resolvent event: `‖χ((H-E)/d)ψ‖² ≤ C²K(2Ld+w)` (margin `w`). -/
lemma mass_le {μ : Measure ℝ} [IsFiniteMeasure μ] {ψ : Hil M}
    (hn : ∀ g : ℝ → ℂ, Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) → ‖Φ g ψ‖ ^ 2 = ∫ s, ‖g s‖ ^ 2 ∂μ)
    {a' b' K e : ℝ}
    (hμ : ∀ η : ℝ, 0 < η → η ≤ e → ∀ α β : ℝ, a' ≤ α → α ≤ β → β + 2 * η ≤ b' →
      μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)))
    (hK : 0 ≤ K) (he : 0 < e) {χ : ℝ → ℝ} (hχ : Continuous χ) {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C) {L : ℝ}
    (hL : tsupport χ ⊆ Set.Icc (-L) L) (hL0 : 0 ≤ L) {E d : ℝ} (hd : 0 < d) {α β : ℝ}
    (hadm : ∀ θ ∈ tsupport χ, E + d * θ ∈ Set.Icc α β) {w : ℝ} (hw0 : 0 < w) (hα : a' ≤ α) (hβ : β + w ≤ b') :
    ‖Φ (filterFn χ E d) ψ‖ ^ 2 ≤ C ^ 2 * (K * (2 * L * d + w)) := by
  set α₁ := max α (E - d * L)
  set β₁ := min β (E + d * L)
  have hsupp : ∀ s ∉ Set.Icc α₁ β₁, χ ((s - E) / d) = 0 := by
    intro s hs
    by_contra h0
    have hθ : (s - E) / d ∈ tsupport χ := subset_tsupport _ (Function.mem_support.mpr h0)
    have hθL := hL hθ
    have hs' := hadm _ hθ
    have he' : E + d * ((s - E) / d) = s := by field_simp; ring
    rw [he'] at hs'
    apply hs
    have h1 : d * (-L) ≤ d * ((s - E) / d) := mul_le_mul_of_nonneg_left hθL.1 hd.le
    have h2 : d * ((s - E) / d) ≤ d * L := mul_le_mul_of_nonneg_left hθL.2 hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h1 h2
    exact ⟨max_le hs'.1 (by linarith), le_min hs'.2 (by linarith)⟩
  have hm := meas_Icc_le (α := α₁) hμ hK he hw0 (le_trans hα (le_max_left _ _))
    (by linarith [min_le_left β (E + d * L)] : β₁ + w ≤ b')
  have hw : max (β₁ - α₁) 0 ≤ 2 * L * d := by
    refine max_le ?_ (by positivity)
    linarith [min_le_right β (E + d * L), le_max_right α (E - d * L)]
  have hB : K * (max (β₁ - α₁) 0 + w) ≤ K * (2 * L * d + w) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  exact filter_mass_le hn hχ hC E d hsupp (hm.trans (ENNReal.ofReal_le_ofReal hB)) (by positivity)

/-- The set of Proposition 20.2 lies in an interval of length `2δL + 2δ'` inside `[a - δ', b + δ']`.
-/
lemma freeze_set_le {μ : Measure ℝ} [IsFiniteMeasure μ] {a' b' K e : ℝ}
    (hμ : ∀ η : ℝ, 0 < η → η ≤ e → ∀ α β : ℝ, a' ≤ α → α ≤ β → β + 2 * η ≤ b' →
      μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)))
    (hK : 0 ≤ K) (he : 0 < e) {χ : ℝ → ℝ} {L : ℝ} (hL : tsupport χ ⊆ Set.Icc (-L) L) (hL0 : 0 ≤ L)
    {a b E δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hδδ' : δ' ≤ δ)
    (hadm : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) (ha : a' + δ' ≤ a) (hb : b + 2 * δ' ≤ b') :
    (μ {u | ∃ θ ∈ tsupport χ, ∃ v : ℝ, |v| ≤ δ' ∧ u = E + δ * θ + v}).toReal ≤ K * (2 * L + 3) * δ := by
  set α₁ := max (a - δ') (E - δ * L - δ')
  set β₁ := min (b + δ') (E + δ * L + δ')
  have hsub : {u | ∃ θ ∈ tsupport χ, ∃ v : ℝ, |v| ≤ δ' ∧ u = E + δ * θ + v} ⊆ Set.Icc α₁ β₁ := by
    rintro u ⟨θ, hθ, v, hv, rfl⟩
    have hθL := hL hθ
    have hs := hadm θ hθ
    have h1 : δ * (-L) ≤ δ * θ := mul_le_mul_of_nonneg_left hθL.1 hδ.le
    have h2 : δ * θ ≤ δ * L := mul_le_mul_of_nonneg_left hθL.2 hδ.le
    have hv' := abs_le.mp hv
    exact ⟨max_le (by linarith [hs.1]) (by linarith), le_min (by linarith [hs.2]) (by linarith)⟩
  have hm := meas_Icc_le hμ hK he hδ' (by linarith [le_max_left (a - δ') (E - δ * L - δ')] : a' ≤ α₁)
    (by linarith [min_le_left (b + δ') (E + δ * L + δ')] : β₁ + δ' ≤ b')
  have hw : max (β₁ - α₁) 0 ≤ 2 * L * δ + 2 * δ' := by
    refine max_le ?_ (by positivity)
    linarith [min_le_right (b + δ') (E + δ * L + δ'), le_max_right (a - δ') (E - δ * L - δ')]
  have hB : K * (max (β₁ - α₁) 0 + δ') ≤ K * (2 * L + 3) * δ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hK
  have h0 : 0 ≤ K * (2 * L + 3) * δ := by positivity
  calc (μ _).toReal ≤ (μ (Set.Icc α₁ β₁)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ K * (2 * L + 3) * δ := by
      rw [← ENNReal.toReal_ofReal h0]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans (ENNReal.ofReal_le_ofReal hB))

/-- The clauses of Proposition 21.4 at one energy, for a list of tests, give the form used by `step2_at`, with the
boundary blocks
`Gxy`, `Gyx` (unique). -/
lemma narrow_form {lam d rr εN : ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} {u : R3} {x y : Site}
    {Lt : List (R3 → ℝ)} {T : (R3 → ℝ) → Hil M →L[ℂ] Hil M} {Gxy Gyx : Matrix (Fin M) (Fin M) ℂ}
    (hGxy : IsBoundaryBlock Φ lam x y Gxy) (hGyx : IsBoundaryBlock Φ lam y x Gyx)
    (hN : ∀ f ∈ Lt, Integrable (gNar D f t rr u) ∧
      ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ lam x y Bxy ∧ IsBoundaryBlock Φ lam y x Byx ∧
        matOpNorm (siteBlock M (T f) x y -
          (((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, gNar D f t rr u s) • ((2 * I)⁻¹ • (Bxy - Byxᴴ))) ≤ d * εN) :
    ∀ f ∈ Lt, Integrable (gNar D f t rr u) ∧
      matOpNorm (siteBlock M (T f) x y -
        (((d / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ s, gNar D f t rr u s) • ((2 * I)⁻¹ • (Gxy - Gyxᴴ))) ≤ d * εN := by
  intro f hf
  obtain ⟨hi, Bxy, Byx, h1, h2, h3⟩ := hN f hf
  rw [boundaryBlock_unique h1 hGxy, boundaryBlock_unique h2 hGyx] at h3
  exact ⟨hi, h3⟩

/-- The sums of Proposition 20.1 with `m = 0`. -/
lemma tails_sum {A : Hil M →L[ℂ] Hil M} {x₀ : Site} {R r S : ℝ}
    (h : Summable (fun x => if R < Site.norm (x - x₀) then (1 + Site.norm (x - x₀) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M A x x₀) ^ 2 else 0) ∧
      ∑' x, (if R < Site.norm (x - x₀) then (1 + Site.norm (x - x₀) / r) ^ (0 : ℝ) *
        hsNorm (siteBlock M A x x₀) ^ 2 else 0) ≤ S) :
    Summable (fun x => if R < Site.norm (x - x₀) then hsNorm (siteBlock M A x x₀) ^ 2 else 0) ∧
      ∑' x, (if R < Site.norm (x - x₀) then hsNorm (siteBlock M A x x₀) ^ 2 else 0) ≤ S := by
  simp only [Real.rpow_zero, one_mul] at h
  exact h

end QD.Blocks
