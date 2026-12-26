module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M12.Coefficients
public import QD.Defs.M12.Packets
public import QD.Defs.M11.Cube
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 18.2, piece (a): the response event of Lemma 18.7 from Proposition 17.1

proof of Proposition 18.2 ("Proposition 17.1 with confidence increased for the energy mesh"). The first clause
of the event of Proposition 17.1 (the response bounds for every pair `Mixed ∨ Equal` of `J, r, ν, E`, at every positive branch
at
`s_J`) gives `M13.RowsResponseEvent` for every list whose entries of positive height have parameters of that height, since
the signed parameters of a pair of an entry are an `M12` pair (`isM12Pair_of`): `r²(|Re z₁ - E| + |Re z₂ - E|) ≤ 2J^{ν₁} ≤ J^ν`
and `J^{-ν} ≤ J^{-ν₁} ≤ r²η ≤ J^{ν₁} ≤ J^ν`. The pair is taken in the order `(w₂, w₁)`, so that `twoRes (G(w₂)) (G(w₁))` is
the matrix `X₁` of the event and the two `Δ` agree.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- **The parameters of an entry form an `M12` pair** (`z` upper, `conj w` lower). -/
lemma isM12Pair_of {J r ν ν₁ E η : ℝ} {z w : ℂ} (hr : 0 < r) (hz : z.im = η) (hw : w.im = η)
    (h2 : 2 * J ^ ν₁ ≤ J ^ ν) (hνm : J ^ (-ν) ≤ J ^ (-ν₁)) (hν : J ^ ν₁ ≤ J ^ ν)
    (h1 : J ^ (-ν₁) ≤ r ^ 2 * η) (h3 : r ^ 2 * η ≤ J ^ ν₁)
    (hre : r ^ 2 * (|z.re - E| + |w.re - E|) ≤ 2 * J ^ ν₁) : IsM12Pair J r ν E z (conj w) := by
  refine ⟨z.re, w.re, η, ?_, ?_, ?_, hνm.trans h1, h3.trans hν⟩
  · conv_lhs => rw [← Complex.re_add_im z]
    rw [hz]
  · apply Complex.ext <;> simp [hw]
  · have hr2 : 0 < r ^ 2 := by positivity
    have e : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [Real.rpow_neg hr.le, Real.rpow_two]
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hr2, mul_comm]
    exact hre.trans h2

/-- **Lemma 18.7's response event from the first clause of Proposition 17.1's event.** -/
lemma rowsResponseEvent_of {p : M9.Params} {Cr cr ν ν₁ ρ r E : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {c : Cond} {j : ℕ}
    {𝓛 : List (ℝ × ℝ × List ℂ)} {Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ)}
    {Hp : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hr : 0 < r) (hJ : 1 ≤ lengthJ M p.B j)
    (h2 : 2 * lengthJ M p.B j ^ ν₁ ≤ lengthJ M p.B j ^ ν)
    (hνm : lengthJ M p.B j ^ (-ν) ≤ lengthJ M p.B j ^ (-ν₁))
    (hν : lengthJ M p.B j ^ ν₁ ≤ lengthJ M p.B j ^ ν)
    (h𝓛 : ∀ e ∈ 𝓛, 0 < e.2.1 → ∀ z ∈ e.2.2, z.im = e.2.1)
    (hLf : ∀ f ∈ Lf, IsTestFunctionWithin (lengthJ M p.B j ^ ν) (fun x => (f x : ℂ)))
    (hresp : ∀ g : Λ → ℂ, IsPositiveBranch (Hp (timeOf (lengthJ M p.B j)).toNNReal) (walkMatrix c Λ)
        (timeOf (lengthJ M p.B j)) E g →
      ∀ z₁ z₂ : ℂ, ((IsM12Pair (lengthJ M p.B j) r ν E z₁ z₂ ∨ IsM12Pair (lengthJ M p.B j) r ν E z₂ z₁) ∨
          (IsM12Pair (lengthJ M p.B j) r ν E z₁ (conj z₂) ∨ IsM12Pair (lengthJ M p.B j) r ν E (conj z₁) z₂)) →
      ∀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (lengthJ M p.B j ^ ν) f₁ →
        IsTestFunctionWithin (lengthJ M p.B j ^ ν) f₂ →
        let f₁r : Λ → ℂ := fun x => sampleScaled r f₁ x.1
        let Y := twoRes ((Hp 1 - z₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)
          ((Hp 1 - z₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)
        ((IsM12Pair (lengthJ M p.B j) r ν E z₁ z₂ ∨ IsM12Pair (lengthJ M p.B j) r ν E z₂ z₁) →
          let Δ : ℂ := if 0 < z₁.im then (z₁ - z₂) / (2 * Complex.I) else (z₂ - z₁) / (2 * Complex.I)
          ∀ ubar, IsDecayingSolution A ρ ((r ^ 2 : ℝ) * Δ / vStarReal E) f₁ ubar →
            let υu : Λ → ℂ := fun x => (massRatio g (vStarReal E) x : ℂ) * sampleScaled r ubar x.1
            ‖testPairing r f₂ Y f₁ - (ρ : ℂ) * ∫ x, f₂ x * ubar x‖ ≤ Cr * lengthJ M p.B j ^ (-cr) ∧
            scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r) - υu) +
              scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r) - υu) ≤ Cr * lengthJ M p.B j ^ (-cr)) ∧
        ((IsM12Pair (lengthJ M p.B j) r ν E z₁ (conj z₂) ∨ IsM12Pair (lengthJ M p.B j) r ν E (conj z₁) z₂) →
          ‖testPairing r f₂ Y f₁‖ ≤ Cr * lengthJ M p.B j ^ (-cr) ∧
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ f₁r)) +
            scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ f₁r)) ≤ Cr * lengthJ M p.B j ^ (-cr))) :
    M13.RowsResponseEvent p Cr cr ν₁ A ρ c M j Λ r E 𝓛 Lf Hp := by
  intro gE hgE υ e he hη hlo hhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ w₁ w₂ X1 f hf fr
  have hs : (((timeOf (lengthJ M p.B j)).toNNReal : ℝ≥0) : ℝ) = timeOf (lengthJ M p.B j) := by
    refine Real.coe_toNNReal _ ?_
    have : lengthJ M p.B j ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
    simp only [timeOf]
    linarith
  rw [hs] at hgE
  have hi₁ := h𝓛 e he hη z₁ hz₁
  have hi₂ := h𝓛 e he hη z₂ hz₂
  have hre' : r ^ 2 * (|z₂.re - E| + |z₁.re - E|) ≤ 2 * lengthJ M p.B j ^ ν₁ := by
    rw [add_comm]
    exact hre
  have P12 := isM12Pair_of (E := E) hr hi₁ hi₂ h2 hνm hν hlo hhi hre
  have P21 := isM12Pair_of (E := E) hr hi₂ hi₁ h2 hνm hν hlo hhi hre'
  have hT := hLf f hf
  have k := fun hm => hresp gE hgE (M13.signedParam up₂ z₂) (M13.signedParam up₁ z₁) hm (fun x => (f x : ℂ))
    (fun x => (f x : ℂ)) hT hT
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hm : IsM12Pair (lengthJ M p.B j) r ν E (M13.signedParam up₂ z₂) (M13.signedParam up₁ z₁) ∨
        IsM12Pair (lengthJ M p.B j) r ν E (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) := by
      cases up₁ <;> cases up₂ <;> simp only [M13.signedParam, Bool.false_eq_true, ↓reduceIte] <;>
        first | exact absurd rfl hne | exact Or.inl P21 | exact Or.inr P12
    intro Δ ubar hubar
    have hΔ : Δ = if 0 < (M13.signedParam up₂ z₂).im then
        (M13.signedParam up₂ z₂ - M13.signedParam up₁ z₁) / (2 * Complex.I) else
        (M13.signedParam up₁ z₁ - M13.signedParam up₂ z₂) / (2 * Complex.I) := by
      have hpos : 0 < z₂.im := hi₂ ▸ hη
      cases up₁ <;> cases up₂
      · exact absurd rfl hne
      · simp [Δ, w₁, w₂, M13.signedParam, hpos]
      · have : ¬ 0 < -z₂.im := by linarith
        simp [Δ, w₁, w₂, M13.signedParam, this]
      · exact absurd rfl hne
    rw [hΔ] at hubar
    exact ((k (Or.inl hm)).1 hm ubar hubar).2
  · have hm : IsM12Pair (lengthJ M p.B j) r ν E (M13.signedParam up₂ z₂) (conj (M13.signedParam up₁ z₁)) ∨
        IsM12Pair (lengthJ M p.B j) r ν E (conj (M13.signedParam up₂ z₂)) (M13.signedParam up₁ z₁) := by
      subst heq
      cases up₁ <;> simp only [M13.signedParam, Bool.false_eq_true, ↓reduceIte, Complex.conj_conj]
      · exact Or.inr P21
      · exact Or.inl P21
    exact ((k (Or.inr hm)).2 hm).2

end QD.Rowslattice
