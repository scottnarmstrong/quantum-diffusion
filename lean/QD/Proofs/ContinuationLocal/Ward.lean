module

public import QD.Statements.M1.M1Sums
public import QD.Statements.M1.ResidualClaim
public import QD.Lib.ModDirection

/-!
# Lemma 11.3: the zero sums of `C°_{τ'}` for a varied shift

Source: (Step 1): for the shifts `Φ₀` (in the inverse) and `Φ₁` (in the continuation) with
`Φ₀ - Φ₁ = τ'S`, the pair `(v, 𝒴)` of an upper parameter and the adjoint of another satisfies the two Ward identities
((5.22)), so both sums of `C°_{τ'}` vanish (Lemma 5.8).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The matrix of the shifted equation with shift `Φ₀`. -/
def argOf (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Φ₀ : Matrix Λ Λ ℝ) (z : ℂ) (g : Λ → ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  H' - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - orbDiag (cplx Φ₀ *ᵥ g)

lemma argOf_conj (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H'.IsHermitian) (Φ₀ : Matrix Λ Λ ℝ) (z : ℂ)
    (g : Λ → ℂ) : argOf H' Φ₀ (conj z) (star g) = (argOf H' Φ₀ z g)ᴴ := by
  rw [argOf, argOf, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, QD.Lib.cplx_mulVec_star, QD.Lib.orbDiag_star]
  rfl

/-- The Ward identities of the continued pair of an upper parameter and the adjoint of another. -/
theorem wardPair_cont (hRes : QD.ResidualClaim.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) (c : Cond) (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H'.IsHermitian) (Φ₀ Φ₁ : Matrix Λ Λ ℝ) (h0 : Φ₀.IsSymm)
    (h1 : Φ₁.IsSymm) (s' : ℝ) (hΦ : Φ₀ - Φ₁ = (1 - s') • walkMatrix c Λ) (z₁ z₂ : ℂ) (g₁ g₂ : Λ → ℂ)
    (hg1 : IsUnit (argOf H' Φ₀ z₁ g₁) ∧ ∀ x, g₁ x = siteTrace (argOf H' Φ₀ z₁ g₁)⁻¹ x)
    (hg2 : IsUnit (argOf H' Φ₀ z₂ g₂) ∧ ∀ x, g₂ x = siteTrace (argOf H' Φ₀ z₂ g₂)⁻¹ x)
    (hX : IsUnit (1 - twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ ((argOf H' Φ₀ z₂ g₂)⁻¹)ᴴ * cplx Φ₁)) :
    let X := twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ ((argOf H' Φ₀ z₂ g₂)⁻¹)ᴴ
    WardPair (walkMatrix c Λ) (1 - s') (specGap z₁ (conj z₂)) (traceGap g₁ (star g₂)) ((1 - X * cplx Φ₁)⁻¹ * X) := by
  intro X
  have hg2' : IsUnit (argOf H' Φ₀ (conj z₂) (star g₂)) ∧
      ∀ x, (star g₂) x = siteTrace (argOf H' Φ₀ (conj z₂) (star g₂))⁻¹ x := by
    rw [argOf_conj H' hH]
    refine ⟨hg2.1.star, fun x => ?_⟩
    rw [← Matrix.conjTranspose_nonsing_inv]
    have := congrFun (QD.Lib.siteTraces_conjTranspose (argOf H' Φ₀ z₂ g₂)⁻¹) x
    change star (g₂ x) = siteTraces _ x
    rw [this, hg2.2 x]
    rfl
  have hX' : X = twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ (argOf H' Φ₀ (conj z₂) (star g₂))⁻¹ := by
    rw [argOf_conj H' hH, ← Matrix.conjTranspose_nonsing_inv]
  have hW := hRes cstar hc0 hc1 Λ hbox c hcl hcd M hM H' hH Φ₀ Φ₁ h0 h1 (1 - s') hΦ z₁ (conj z₂) g₁ (star g₂) hg1 hg2'
    (by
      change IsUnit (1 - twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ (argOf H' Φ₀ (conj z₂) (star g₂))⁻¹ * cplx Φ₁)
      rw [← hX']
      exact hX)
  change WardPair _ _ _ _ ((1 - twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ (argOf H' Φ₀ (conj z₂) (star g₂))⁻¹ * cplx Φ₁)⁻¹ *
    twoRes (argOf H' Φ₀ z₁ g₁)⁻¹ (argOf H' Φ₀ (conj z₂) (star g₂))⁻¹) at hW
  rw [← hX'] at hW
  exact hW

/-- Both sums of `C°_{τ'}` vanish at a Ward pair ((5.22), Lemma 5.8). -/
theorem zeroSums_of_ward (hSums : QD.M1Sums.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hbox : IsBox Λ) (c : Cond)
    (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) (s' : ℝ) (hs0 : 0 ≤ s')
    (hs1 : s' ≤ 1) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (z₁ z₂ : ℂ) (hz1 : z₁.im = η) (hz2 : z₂.im = η)
    (hre1 : z₁.re ∈ Set.Icc a b) (hre2 : z₂.re ∈ Set.Icc a b) (v : Λ → ℂ) (Y : Matrix Λ Λ ℂ)
    (hW : WardPair (walkMatrix c Λ) (1 - s') (specGap z₁ (conj z₂)) v Y)
    (hpos : 0 < ‖specGap z₁ (conj z₂)‖ + (1 - s')) :
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
    let Δ := specGap z₁ (conj z₂)
    let vs := vStarPair (msc z₁) (mscLow z₂)
    HasZeroSums (centredCirc (walkMatrix c Λ) (1 - s') Δ vs Y (transformT (cellAverage 𝒢) (1 - s') Δ vs v)) := by
  intro msc mscLow Δ vs
  obtain ⟨C, -, hC⟩ := hSums cstar hc0 hc1 a b ha hab hb
  have hz₁ : z₁ = ⟨z₁.re, η⟩ := Complex.ext rfl hz1
  have hz₂ : conj z₂ = ⟨z₂.re, -η⟩ := Complex.ext rfl (by rw [Complex.conj_im, hz2])
  have h := (hC Λ hbox c hcl hcd 𝒢 z₁.re z₂.re η hre1 hre2 hη0 hη1 s' hs0 hs1 (by
    rw [← hz₁, ← hz₂]; exact hpos) v Y (by rw [← hz₁, ← hz₂]; exact hW)).1
  have hm1 : msc z₁ = if 0 < η then scStieltjes ⟨z₁.re, η⟩ else mscBoundary z₁.re := by
    simp only [msc, hz1, ← hz₁]
  have hm2 : mscLow z₂ = if 0 < η then scStieltjes ⟨z₂.re, -η⟩ else conj (mscBoundary z₂.re) := by
    simp only [mscLow, hz2, ← hz₂]
  simp only [vs, Δ, hm1, hm2]
  have hΔ : specGap z₁ (conj z₂) = specGap ⟨z₁.re, η⟩ ⟨z₂.re, -η⟩ := by rw [← hz₁, ← hz₂]
  rw [hΔ]
  exact h

end QD.ContinuationLocal
