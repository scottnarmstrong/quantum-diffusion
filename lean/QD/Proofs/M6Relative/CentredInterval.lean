module

public import QD.Statements.M1.M1FloorClaim
public import QD.Lib.Transforms
public import QD.Proofs.M6Relative.CentredStep5
public import QD.Proofs.M6Relative.CentredForm
public import QD.Proofs.M6Relative.CentredPathRun
public import QD.Proofs.M6Relative.GenericMesh
public import QD.Lib.CubeBox

/-!
# Lemma 10.7 for `C°_{τ'}`: one interval, over a mesh of horizons

"We keep `s'` fixed … For a time reached in the interval use the next mesh point as horizon." `circ_interval`: on an interval
`[s₀, s₁]` with `(s₁ - s₀)(1 - s₀ + η)⁻¹ ≤ 3/4`, given the data (`CircData`) along the stopped path and, at every horizon `s'`
and every `0 < τ ≤ 1 - s₀`, a bound `β` in `ℰ_{τ,η}` off an event of probability `≤ p` (Steps 1–4, `circ_horizon`), the
difference of `C°` of the two data is at most `(1 + C_mn²δ)β + (1 + C_mn²)2C_d(10L + 3)^κδ` at every time of the interval up
to `σ`, off an event of probability `≤ ((s₁ - s₀)/δ + 2)p` (`mesh_run`, Step 5 = `circ_mesh`). At a horizon `s' < 1` take
`τ = 1 - s'`; at `s' = 1` (`η > 0`) take `τ₁ = min(η, 1 - s₀)` and pass from `ℰ_{τ₁,η}` to `ℰ_{0,η} ⪰ ℰ_{τ₁,η}` by the last
clause of `M1FloorClaim` (`relNorm_le_of_posSemidef_sub`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6Relative
open QD.Lib.M8TailShared (norm_specGap_conj)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bound at a horizon `s' = 1` in `ℰ_{0,η}` from the bound in `ℰ_{τ₁,η}`, `0 < τ₁ ≤ η` (last clause of
`M1FloorClaim`). -/
lemma relNorm_horizon_one (hFl : QD.M1FloorClaim.Stmt) {cstar : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {cd : Cond} (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) {η τ₁ β : ℝ}
    (hτ : 0 < τ₁) (hτη : τ₁ ≤ η) (hβ : 0 ≤ β) {Y : Matrix Λ Λ ℂ}
    (h : relNorm (energyForm (walkMatrix cd Λ) τ₁ η) Y ≤ ENNReal.ofReal β) :
    relNorm (energyForm (walkMatrix cd Λ) 0 η) Y ≤ ENNReal.ofReal β := by
  have hη : 0 < η := hτ.trans_le hτη
  have hh : heightLength 0 η ≤ 2 * heightLength τ₁ η := by
    have := height_le_double (η := η) (t := 1) (s₀ := 1 - τ₁) (by linarith) (by linarith)
    rwa [sub_self, sub_sub_cancel] at this
  have hF := ((hFl cstar hcs hcs' Λ hbox cd hcd hdeg τ₁ η η hτ.le hη.le le_rfl (by linarith)).2.2.2 0 le_rfl hτ.le
    (by linarith) hh).1
  exact relNorm_le_of_posSemidef_sub hF hβ h

/-- **One interval** `[s₀, s₁]`: the bounds at the mesh horizons and Step 5 give the bound at every time up to `σ`. -/
theorem circ_interval (hFl : QD.M1FloorClaim.Stmt) (hMesh : QD.M2Mesh.Stmt) (hDer : QD.M2Derivatives.Stmt)
    (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12) (ha : -2 < a)
    (hab : a ≤ b') (hb' : b' < 2) :
    ∃ κ Cd Cm : ℝ, 0 < κ ∧ 0 < Cd ∧ 0 < Cm ∧
    ∀ {n : ℕ} {Λ : Finset (Fin 3 → ℤ)}, IsCubeOfSide Λ n → 1 ≤ n → ∀ {cd : Cond}, (∀ x j, cstar ≤ cd x j) →
    (∀ x, cd.degree x ≤ 1 / 2) → ∀ {M : ℕ}, 1 ≤ M → ∀ (𝒢 : Finpartition Λ) {z : ℂ}, z.re ∈ Set.Icc a b' →
    0 ≤ z.im → z.im ≤ 1 →
    ∀ {Ω : Type} {_ : MeasurableSpace Ω} {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
      {gs : ℝ≥0 → Ω → Λ → ℂ} {s₀ : ℝ≥0} {s₁ L ε δ β p : ℝ}, (s₀ : ℝ) ≤ s₁ → s₁ ≤ 1 → (z.im = 0 → s₁ < 1) →
    (z.im + (1 - s₁))⁻¹ ≤ L → (s₁ - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4 → 0 ≤ ε → ε ≤ 1 / 256 → 0 < δ → 0 ≤ β → 0 ≤ p →
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : ℝ) ≤ s₁ → t ≤ σ ω →
      CircData cd Λ z ε t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω)) →
    (∀ s' : ℝ≥0, s₀ ≤ s' → (s' : ℝ) ≤ s₁ → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - s₀ →
      ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) τ z.im)
          (circData cd Λ 𝒢 z t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s' -
            circData cd Λ 𝒢 z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s') ≤ ENNReal.ofReal β) →
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (((s₁ - s₀) / δ + 2) * p) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ s : ℝ≥0, s₀ ≤ s → (s : ℝ) ≤ s₁ → s ≤ σ ω →
        relNorm (energyForm (walkMatrix cd Λ) (1 - s) z.im)
          (circData cd Λ 𝒢 z s (hermitianBM (walkMatrix cd Λ) W s ω) (gs s ω) s -
            circData cd Λ 𝒢 z s₀ (hermitianBM (walkMatrix cd Λ) W s₀ ω) (gs s₀ ω) s) ≤
        ENNReal.ofReal ((1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 3) ^ κ)) * δ) := by
  obtain ⟨κ, Cd, Cm, hκ, hCd, hCm, hm⟩ := circ_mesh hMesh hDer hCanc hcs hcs' ha hab hb'
  refine ⟨κ, Cd, Cm, hκ, hCd, hCm, fun {n Λ} hΛ hn {cd} hcd hdeg {M} hM 𝒢 {z} hz hη0 hη1 {Ω _ P W σ gs s₀ s₁ L ε δ β p}
    hs01 hs₁ hs₁η hL hlen hε0 hε hδ hβ hp hdata hrun => ?_⟩
  set S := walkMatrix cd Λ with hS
  set B : ℝ := (1 + Cm * n ^ 2 * δ) * β + (1 + Cm * n ^ 2) * (2 * (Cd * (10 * L + 3) ^ κ)) * δ with hB
  have hp0 : 0 ≤ ((s₁ - s₀) / δ + 2) * p := mul_nonneg (by have := div_nonneg (sub_nonneg.2 hs01) hδ.le; linarith) hp
  -- a degenerate interval
  rcases hs01.lt_or_eq with hlt | heq
  swap
  · refine ⟨∅, by rw [measure_empty]; exact zero_le, ae_of_all _ fun ω _ s h0 h1 _ => ?_⟩
    have hs : s = s₀ := le_antisymm (by rw [← NNReal.coe_le_coe]; linarith) h0
    subst hs
    rw [sub_self, QD.Lib.Transforms.relNorm_zero]
    exact zero_le
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_horizonMesh hδ hs01
  have hbox := QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn
  let Bound : ℝ → Ω → Prop := fun s' ω => ∀ t : ℝ≥0, s₀ ≤ t → (t : ℝ) ≤ s' → t ≤ σ ω →
    relNorm (energyForm S (1 - s') z.im)
      (circData cd Λ 𝒢 z t (hermitianBM S W t ω) (gs t ω) s' -
        circData cd Λ 𝒢 z s₀ (hermitianBM S W s₀ ω) (gs s₀ ω) s') ≤ ENNReal.ofReal β
  let Final : ℝ → Ω → Prop := fun s ω => s.toNNReal ≤ σ ω →
    relNorm (energyForm S (1 - s) z.im)
      (circData cd Λ 𝒢 z s (hermitianBM S W s.toNNReal ω) (gs s.toNNReal ω) s -
        circData cd Λ 𝒢 z s₀ (hermitianBM S W s₀ ω) (gs s₀ ω) s) ≤ ENNReal.ofReal B
  have hbound : ∀ s' ∈ 𝒩, ∃ E : Set Ω, P E ≤ ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ω ∉ E → Bound s' ω := by
    intro s' hs'
    obtain ⟨h0, h1⟩ := h𝒩.1 s' hs'
    have hs'0 : 0 ≤ s' := s₀.coe_nonneg.trans h0
    have hc : ((s'.toNNReal : ℝ≥0) : ℝ) = s' := Real.coe_toNNReal _ hs'0
    have h0' : s₀ ≤ s'.toNNReal := by rw [← NNReal.coe_le_coe, hc]; exact h0
    rcases (h1.trans hs₁).lt_or_eq with hlt1 | heq1
    · obtain ⟨E, hPE, hE⟩ := hrun s'.toNNReal h0' (by rw [hc]; exact h1) (1 - s') (by linarith) (by linarith)
      refine ⟨E, hPE, ?_⟩
      filter_upwards [hE] with ω hω hnot t ht0 ht1 htσ
      have := hω hnot t ht0 (by rw [← NNReal.coe_le_coe, hc]; exact ht1) htσ
      rwa [hc] at this
    · have hη : 0 < z.im := by
        rcases hη0.lt_or_eq with h | h
        · exact h
        · linarith [hs₁η h.symm]
      set τ₁ := min z.im (1 - (s₀ : ℝ)) with hτ₁
      have hτ₁0 : 0 < τ₁ := lt_min hη (by linarith)
      obtain ⟨E, hPE, hE⟩ := hrun s'.toNNReal h0' (by rw [hc]; exact h1) τ₁ hτ₁0 (min_le_right _ _)
      refine ⟨E, hPE, ?_⟩
      filter_upwards [hE] with ω hω hnot t ht0 ht1 htσ
      have := hω hnot t ht0 (by rw [← NNReal.coe_le_coe, hc]; exact ht1) htσ
      rw [hc] at this
      rw [← heq1, sub_self]
      exact relNorm_horizon_one hFl hcs hcs' hbox hcd hdeg hτ₁0 (min_le_left _ _) hβ this
  have hstep : ∀ᵐ ω ∂P, ∀ s, (s₀ : ℝ) ≤ s → s ≤ s₁ → Bound (nextHorizon 𝒩 s) ω → Final s ω := by
    filter_upwards [hdata] with ω hd s h0 h1 hBd hσ
    have hs0 : 0 ≤ s := s₀.coe_nonneg.trans h0
    have hc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs0
    have h0' : s₀ ≤ s.toNNReal := by rw [← NNReal.coe_le_coe, hc]; exact h0
    obtain ⟨hn1, -, -⟩ := nextHorizon_mem h𝒩 h1
    have hd₁ := hd s.toNNReal h0' (by rw [hc]; exact h1) hσ
    rw [hc] at hd₁
    have hd₀ := hd s₀ le_rfl hs01 (h0'.trans hσ)
    have hnext := hBd s.toNNReal h0' (by rw [hc]; exact hn1) hσ
    rw [hc, ← norm_specGap_conj hη0] at hnext
    have := hm n Λ hΛ cd hcd hdeg M hM 𝒢 z hz hη0 hη1 δ s₀ s₁ L ε hδ s₀.coe_nonneg hlt hs₁ hs₁η hL hlen hε0 hε 𝒩 h𝒩 s
      h0 h1 _ _ _ _ hd₁ hd₀ β hβ hnext
    rwa [norm_specGap_conj hη0] at this
  obtain ⟨E, hPE, hE⟩ := mesh_run h𝒩 Bound Final hbound hstep
  refine ⟨E, hPE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hp)), ?_⟩
  filter_upwards [hE] with ω hω hnot s h0 h1 hσ
  have := hω hnot s (NNReal.coe_le_coe.2 h0) h1 (by rw [Real.toNNReal_coe]; exact hσ)
  rwa [Real.toNNReal_coe] at this

end QD.M6Relative
