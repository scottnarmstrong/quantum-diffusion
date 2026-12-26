module

public import QD.Proofs.Rowslattice.CubeCore
public import QD.Proofs.Rowslattice.CubeNum

/-!
# Proposition 18.2, piece (a): the realization lies in `T` at one sample

`mem_goodSet_of_events` joins `meshOk_of_events` (every observation of the mesh), its
numerics `meshNum` (with `β = r⁻¹`, `K = r^{-10}`, the lag bounds `c = L^{-ν₀}/4`, `c' = 3L^{ν₀}` and `L^{ν₀} ≤ J^{ν₂/20}`) and
`mem_goodSet_of`: at one sample, the inputs' conclusions in the shapes they give put the matrix in the set `T` of `CoreAt`.
-/

@[expose] public section

open scoped Matrix NNReal ComplexOrder

namespace QD.Rowslattice

variable {M : ℕ} {Λ : Finset Site}

/-- The lag bounds of `meshNum`: `L^{ν₀} ≤ J^{ν₂/20}` gives `J^{-ν₂/20}/4 ≤ L^{-ν₀}/4`. -/
lemma lag_lower_le {J L ν₀ ν₂ : ℝ} (hJ : 0 < J) (hL0 : 0 < L) (hL : L ^ ν₀ ≤ J ^ (ν₂ / 20)) :
    J ^ (-(ν₂ / 20)) / 4 ≤ L ^ (-ν₀) / 4 := by
  rw [Real.rpow_neg hJ.le, Real.rpow_neg hL0.le]
  have h0 : 0 < L ^ ν₀ := Real.rpow_pos_of_pos hL0 _
  gcongr

/-- **The realization lies in `T` at one sample**, from the inputs' conclusions at the mesh energies. -/
lemma mem_goodSet_of_events {h : Mat M} (g : QD.Lib.ResolventLimit.Good h)
    {Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH1 : (Hs 1).IsHermitian) {S : Matrix Λ Λ ℝ}
    {r J ν₁ ν₂ a b CI Cl CK Cδ L ν₀ Cc cc bn R : ℝ} {n : ℕ} {Es : Finset ℝ} {Sb W : Finset Site}
    {Lf : List (R3 → ℝ)} {Dof : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hr2 : 2 ≤ r) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (h12 : 200 * ν₁ ≤ ν₂)
    (hν₂s : ν₂ ≤ 1 / 1000) (hCI : 0 ≤ CI) (hCl : 0 ≤ Cl) (hbig : meshBig CI Cl CK Cδ ≤ J ^ (ν₂ / 20))
    (hL0 : 0 < L) (hL : L ^ ν₀ ≤ J ^ (ν₂ / 20)) (hR : 0 ≤ R) (hab : a ≤ b) (hJr : J ^ ν₁ ≤ r ^ 2)
    (hrη₀ : (r ^ 2)⁻¹ ≤ etaOf J) (hEs : ∀ E ∈ Es, E ∈ Set.Icc a b)
    (hSb : ∀ x ∈ Sb, x ∈ Λ ∧ ∀ w : Site, w ∉ Λ → R ≤ (supDist x w : ℝ))
    (hLfF : ∀ f ∈ Lf, ∀ u, ‖f u‖ ≤ J ^ ν₁) (hLfW : ∀ f ∈ Lf, ∀ w ∉ W, (((sampleScaled r f w : ℝ)) : ℂ) = 0)
    (hsb : ∀ η : ℝ, 0 < η → r ^ 2 * η ≤ J ^ ν₁ →
      (timeOf J).toNNReal ≤ (lastTime r J ν₂ η).toNNReal ∧ lastTime r J ν₂ η ≤ 1)
    (hbr : ∀ E ∈ Es, ∀ e ∈ meshList r J ν₁ E, e.2.1 ≠ 0 → ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s → s ≤ 1 →
      ∃ g : ℂ → Λ → ℂ, ∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (g z))
    (hinit : ∀ E ∈ Es, (∃ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE) ∧
      ∀ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → ∀ z ∈ e.2.2, ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s →
        (s : ℝ) ≤ M7.finalTime n e.2.1 → ∀ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g → ∀ x y : Λ,
          matOpNorm (block (shiftedResolvent (Hs s) S s z g -
            shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE) x y) ≤
              CI * J ^ (-(1 / 4 : ℝ)))
    (hlead : ∀ E ∈ Es, ∀ gE : Λ → ℂ, IsPositiveBranch (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal E gE →
      let GE := shiftedResolvent (Hs (timeOf J).toNNReal) S (timeOf J).toNNReal (E : ℂ) gE
      ∀ e ∈ meshList r J ν₁ E, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
      ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
      ∀ up₁ up₂ : Bool,
      let sb : ℝ≥0 := (lastTime r J ν₂ e.2.1).toNNReal
      ∀ gb g1 : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
        (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs 1) S 1 z (g1 z)) →
      let Gb₁ := M13.signedRes up₁ (shiftedResolvent (Hs sb) S sb z₁ (gb z₁))
      let Gb₂ := M13.signedRes up₂ (shiftedResolvent (Hs sb) S sb z₂ (gb z₂))
      let G1₁ := M13.signedRes up₁ (shiftedResolvent (Hs 1) S 1 z₁ (g1 z₁))
      let G1₂ := M13.signedRes up₂ (shiftedResolvent (Hs 1) S 1 z₂ (g1 z₂))
      ∀ f ∈ Lf, ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
        (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
      let fr : Λ → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
      let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
      (up₁ ≠ up₂ →
        let Dif := if up₁ then Gb₁ - Gb₂ else Gb₂ - Gb₁
        ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) *
            rowSolutionPair (Dof E) r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x₀.1)‖ ≤
          Cl * J ^ (-(ν₂ / 5))) ∧
      (up₁ = up₂ → ‖lhs‖ ≤ Cl * J ^ (-(ν₂ / 5))))
    (hcutv : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ (E η R : ℝ), 0 < η → η ≤ 1 → 0 ≤ R →
      ∀ ψ : Hil M, (∀ p : Site × Fin M, ψ p ≠ 0 → p.1 ∈ Λ ∧ ∀ y : Site, y ∉ Λ → R ≤ (supDist p.1 y : ℝ)) →
        ‖Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ -
            extendCubeVec ((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖ ∧
        ‖ContinuousLinearMap.adjoint (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹)) ψ -
            extendCubeVec (((Hs 1 - ((E : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)ᴴ *ᵥ
              restrictToCube Λ ψ)‖ ≤ Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) * ‖ψ‖)
    (hβ : Cc * (n : ℝ) ^ 4 * bn * ((r ^ 2)⁻¹) ^ (-2 : ℤ) * Real.exp (-(cc * R * (r ^ 2)⁻¹ / bn)) ≤ r⁻¹)
    (hK : ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → η ≤ 1 →
      Cc * (n : ℝ) ^ 4 * bn * η ^ (-2 : ℤ) * Real.exp (-(cc * R * η / bn)) ≤ (r ^ 10)⁻¹)
    (hbd : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ x ∈ Sb, ∀ E ∈ Set.Icc a b, ∀ y : Site, ∀ η : ℝ, 0 < η → η ≤ etaOf J →
        matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y -
          latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x y) ≤ |Cδ| * J ^ (-(1 / 4 : ℝ)))
    (hlag : ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ →
      ∀ E ∈ Es, ∀ x ∈ Sb, ∃ Bxx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x x Bxx ∧
      (matImPart Bxx - ((L ^ (-ν₀) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
      (((3 * L ^ ν₀ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart Bxx).PosSemidef)
    (hκn : ∀ E ∈ Es, ∀ η : ℝ, J ^ (-ν₁) ≤ r ^ 2 * η → r ^ 2 * η ≤ J ^ ν₁ → ∀ w₁ w₂ : ℂ, w₁.im = η → w₂.im = η →
      ∀ up₁ up₂ : Bool, ∀ f ∈ Lf, ∀ u : R3,
        ‖rowSolutionPair (Dof E) r (M13.signedParam up₁ w₁) (M13.signedParam up₂ w₂) f u‖ ≤
          |CK| * J ^ (12 * ν₁)) :
    h ∈ goodSet M (meshQ r J ν₁ Es Sb W Lf Dof) ((r ^ 2)⁻¹) (etaOf J) (J ^ (-(ν₂ / 10)) / 2) a b
      (|Cδ| * J ^ (-(1 / 4 : ℝ))) Sb := by
  have hJ0 : 0 < J := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hη₀ : 0 < etaOf J := Real.rpow_pos_of_pos hJ0 _
  have hc := lag_lower_le hJ0 hL0 hL
  have hc'0 : 0 ≤ 3 * L ^ ν₀ := by have := Real.rpow_pos_of_pos hL0 ν₀; positivity
  have hc' : 3 * L ^ ν₀ ≤ 3 * J ^ (ν₂ / 20) := by linarith
  have hβ0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hK0 : 0 ≤ (r ^ 10)⁻¹ := by positivity
  obtain ⟨hec, hε⟩ := meshNum hJ hr hr2 hν₁ hν₂ h12 hν₂s hCI hCl hβ0 le_rfl hK0 le_rfl hc hc'0 hc' hbig
  have hε₀ : 0 ≤ Cl * J ^ (-(ν₂ / 5)) := mul_nonneg hCl (Real.rpow_nonneg hJ0.le _)
  have hF : 0 ≤ J ^ ν₁ := Real.rpow_nonneg hJ0.le _
  refine mem_goodSet_of g hη₀ hab hbd fun Φ hΦ => ?_
  exact meshOk_of_events g hΦ hH1 hr1 hJ hν₁ hJr hε₀ hc'0 hK0 hβ0 hR hab hη₀ hrη₀ hF hEs hSb hLfF hLfW hsb hbr
    hinit hlead (hcutv Φ hΦ) hβ hK (boundaryOk_of g hη₀ hab (hbd)) (hlag Φ hΦ) hec hκn
    (fun η h1 _ κ hκ => hε η h1 κ hκ)

end QD.Rowslattice
