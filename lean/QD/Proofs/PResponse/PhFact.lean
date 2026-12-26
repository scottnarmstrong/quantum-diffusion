module

public import QD.Proofs.PResponse.Normalize
public import QD.Defs.M12.Coefficients
public import QD.Defs.M11.Cube

/-!
# Proposition 17.1, Step 3: the event of Proposition 16.3 at `ζ = r²Δ/v_*` (proof of Proposition 17.1)

"Proposition 16.3 at `ζ = r²Δ/v_*` (with `c₀ = 1`; `J^{-ν} ≤ Re ζ`, `|ζ| ≤ (3/2)J^ν/v_* ≤ J^{ν_h}`, tests within
`J^ν ≤ J^{ν_h}`) gives the cube response `u` and `‖Tu - υū_r‖_{(r)}`, `|avg υ - ρ∫f₂ū| ≤ CJ^{-c_h}`."

`ph_fact` reads the clauses used by `body_of_facts` off the event of `QD.PHomresp.Stmt`.
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A test within `K` is a test within every `K' ≥ K`. -/
lemma isTestFunctionWithin_of_le {K K' : ℝ} (hK : K ≤ K') {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsTestFunctionWithin K f) : IsTestFunctionWithin K' f :=
  ⟨hf.1, hf.2.1.trans (Metric.closedBall_subset_closedBall hK), fun k hk x => (hf.2.2 k hk x).trans hK⟩

/-- **The clauses of Proposition 16.3 used in Step 3.** -/
theorem ph_fact {c : Cond} {r J ν νh γ R E ρ : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {Hs : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hr : 0 < r) (hK : J ^ ν ≤ J ^ νh) (hre : J ^ (-νh) ≤ J ^ (-ν))
    (hR : R ≤ J ^ νh)
    (h : let S := walkMatrix c Λ
      let vs := vStarReal E
      let τ := tauOf J
      (∃ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g) ∧
      ∀ g : Λ → ℂ, IsPositiveBranch Hs S (timeOf J) E g →
        let G := shiftedResolvent Hs S (timeOf J) (E : ℂ) g
        let 𝒬 := slidingAverage Λ (ellOf J)
        let υ := massRatio g vs
        let T := slidingTransform 𝒬 υ
        let ϖ := transposeSum T
        let Cs := symPart (slidingComparison S 𝒬 τ vs g G)
        IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        ∀ (ζ : ℂ) (f f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ζ‖ ≤ J ^ νh → 1 * J ^ (-νh) ≤ ζ.re →
          IsTestFunctionWithin (J ^ νh) f → IsTestFunctionWithin (J ^ νh) f₂ →
          (∃! u : Λ → ℂ, IsCubeResponse r τ Cs T ζ f u) ∧
          ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ),
            IsCubeResponse r τ Cs T ζ f u → IsDecayingSolution A ρ ζ f ubar →
            let ubr : Λ → ℂ := fun x => sampleScaled r ubar x.1
            let avg : (Λ → ℂ) → ℂ := fun m =>
              ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, m x * sampleScaled r (fun y => f₂ y * ubar y) x.1
            scaledNorm r (u - ubr) + scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * ubr x) ≤ γ ∧
            ‖avg ϖ - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ ∧
            ‖avg (fun x => (υ x : ℂ)) - (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ) :
    let S := walkMatrix c Λ
    let τ := tauOf J
    let s := timeOf J
    let vs := vStarReal E
    let 𝒬 := slidingAverage Λ (ellOf J)
    (∃ g : Λ → ℂ, IsPositiveBranch Hs S s E g) ∧
    ∀ g : Λ → ℂ, IsPositiveBranch Hs S s E g →
      let G := shiftedResolvent Hs S s (E : ℂ) g
      let υ := massRatio g vs
      let T := slidingTransform 𝒬 υ
      let 𝒞 := slidingComparison S 𝒬 τ vs g G
      ∀ (ζ : ℂ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ R →
        IsTestFunctionWithin (J ^ ν) f₁ → IsTestFunctionWithin (J ^ ν) f₂ →
      (∃ u : Λ → ℂ, IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u) ∧
      ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ), IsCubeResponse r τ (symPart 𝒞) T ζ f₁ u →
        IsDecayingSolution A ρ ζ f₁ ubar →
        scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * sampleScaled r ubar x.1) ≤ γ ∧
        ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, (υ x : ℂ) * sampleScaled r (fun y => f₂ y * ubar y) x.1 -
          (ρ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ γ := by
  intro S τ s vs 𝒬
  refine ⟨h.1, fun g hg => ?_⟩
  intro G υ T 𝒞 ζ f₁ f₂ hζ hζR h₁ h₂
  have k := (h.2 g hg).2 ζ f₁ f₂ (hζR.trans hR) (by rw [one_mul]; exact hre.trans hζ)
    (isTestFunctionWithin_of_le hK h₁) (isTestFunctionWithin_of_le hK h₂)
  refine ⟨k.1.exists, fun u ubar hu hub => ?_⟩
  obtain ⟨k1, -, k3⟩ := k.2 u ubar hu hub
  refine ⟨?_, k3⟩
  have := scaledNorm_nonneg hr.le (u - fun x : Λ => sampleScaled r ubar x.1)
  linarith

end QD.PResponse
