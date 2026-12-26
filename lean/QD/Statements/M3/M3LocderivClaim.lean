module

public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto

/-!
# Claim `M3LocderivClaim`: the exact statement

Source: §7.5.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3LocderivClaim

/-- **Claim `M3LocderivClaim`**, §7.5 ("The same proof treats a derivative in a Hermitian input direction `Y''`
supported within distance `b'` of the root, with operator and Hilbert–Schmidt norms bounded by a fixed power of `𝖶`, using
(6.6). … the bands are constructed around the support of `Y''`, which changes (7.41) only by a constant factor").

Setting, constants and hypotheses: those of `QD.M2Locality.Stmt`, written out (`𝖶` is `Wt`); the constants `C_p`, `C` are those of
this claim ("only by a constant factor").

Clause map: for every root `r` and Hermitian `Y''` whose blocks lie within `ℓ^∞` distance `b'` of the site of `r`, with `‖Y''‖`,
`‖Y''‖_HS ≤ 𝖶^K`, the derivatives in the direction `Y''` ((6.6): `QD.inputDrift` for `G`, `QD.inputTraceDrift` for `g`, the
product rule for `X`, `𝓡 dX 𝓡'` for `𝒴`, `DΦ` at `(v, 𝒴)` for `C°_{τ'}` and the centered `𝒞_{τ'}`) have approximations to accuracy `𝖶^{-p}`
supported within the width `C_p b'(1 + log 𝖶)^C`, resp. `C_p(b' + b_𝒬)(1 + log 𝖶)^C`, of `r`. Not included: "One can integrate such
derivatives along a path on which the hypotheses hold uniformly" (a remark on use, no fixed assertion) and the sentences on `𝒰_{τ'}`
(they state that Lemma 7.10 is not used there).

Uses: Lemma 13.8. Not vacuous: as `QD.M2Locality.Stmt`.
Words of the proof: Steps 1-3 of Lemma 7.10 with `Y''` in Hilbert–Schmidt norm; bands around the support of `Y''`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ K A : ℝ, 1 ≤ K → 1 ≤ A → ∀ p : ℝ, 0 < p → ∃ q : ℝ, 0 < q ∧ ∃ Cp C : ℝ, 0 < Cp ∧ 0 < C ∧
  ∀ Wt : ℝ, 2 ≤ Wt →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Wt ^ K →
  ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ up₁ up₂ : Bool, (up₁ = false → up₂ = false) →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 →
  ∀ (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gf : ℂ → Λ → ℂ), H'.IsHermitian →
  ∀ (𝒢 : Finpartition Λ) (b' : ℝ), 1 ≤ b' →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let τ' : ℝ := 1 - s'
    let ζ₁ : ℂ := ⟨E₁, η⟩
    let ζ₂ : ℂ := ⟨E₂, η⟩
    let mζ : ℂ → ℂ := fun ζ => if 0 < η then scStieltjes ζ else mscBoundary ζ.re
    let Gf : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ζ => shiftedResolvent H' S s ζ (gf ζ)
    let G₁ := if up₁ then Gf ζ₁ else (Gf ζ₁)ᴴ
    let G₂ := if up₂ then Gf ζ₂ else (Gf ζ₂)ᴴ
    let z₁ : ℂ := if up₁ then ζ₁ else starRingEnd ℂ ζ₁
    let z₂ : ℂ := if up₂ then ζ₂ else starRingEnd ℂ ζ₂
    let m₁ : ℂ := if up₁ then mζ ζ₁ else starRingEnd ℂ (mζ ζ₁)
    let m₂ : ℂ := if up₂ then mζ ζ₂ else starRingEnd ℂ (mζ ζ₂)
    let X := twoRes G₁ G₂
    let 𝒴 := continuation S (s' - s) X
    let Δ := specGap z₁ z₂
    let vs := vStarPair m₁ m₂
    let p₀ := M7.contPoint S s s' G₁ G₂
    let T := transformT 𝒬 τ' Δ vs p₀.1
    -- `M` and the factor norms are bounded by `Wt^K` (the inverses are factors); each inverse after the resolvents is bounded
    -- after a scalar normalization
    let NormInv : Matrix Λ Λ ℂ → Prop := fun Z =>
      IsUnit Z ∧ matOpNorm Z⁻¹ ≤ Wt ^ K ∧
        ∃ l : ℝ, 0 < l ∧ matOpNorm (((l⁻¹ : ℝ) : ℂ) • Z) ≤ A ∧ matOpNorm (((l : ℝ) : ℂ) • Z⁻¹) ≤ A
    (∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), M4.IsStabilityBranch H' S s ζ (gf ζ) ∧ matOpNorm (Gf ζ) ≤ Wt ^ K ∧
      M3.HasBlockSumBandApprox b' (Wt ^ (-q)) (Gf ζ)) →
    (∀ G' ∈ ({G₁, G₂} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      NormInv (1 - ((1 - s : ℝ) : ℂ) • (twoRes G' G' * cplx S))) →
    NormInv (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) → NormInv (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X)) →
    -- localization of a site matrix, an orbital matrix and a site vector near a root
    let near : ℝ → Root Λ → Λ → Prop := fun D r x => (supDist x.1 r.site.1 : ℝ) ≤ D
    let locS : ℝ → Root Λ → Matrix Λ Λ ℂ → Prop := fun D r Z =>
      ∃ Z' : Matrix Λ Λ ℂ, (∀ x y, Z' x y ≠ 0 → near D r x ∧ near D r y) ∧ matOpNorm (Z - Z') ≤ Wt ^ (-p)
    let locO : ℝ → Root Λ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun D r Z =>
      ∃ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ x y, block Z' x y ≠ 0 → near D r x ∧ near D r y) ∧
        matOpNorm (Z - Z') ≤ Wt ^ (-p)
    let locV : ℝ → Root Λ → (Λ → ℂ) → Prop := fun D r f =>
      ∃ f' : Λ → ℂ, (∀ x, f' x ≠ 0 → near D r x) ∧ √(∑ x, ‖f x - f' x‖ ^ 2) ≤ Wt ^ (-p)
    let D₀ : ℝ := Cp * b' * (1 + Real.log Wt) ^ C
    let D𝒬 : ℝ := Cp * (b' + M3.gridDiameter 𝒢) * (1 + Real.log Wt) ^ C
    ∀ r : Root Λ, ∀ Y'' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Y''.IsHermitian →
      (∀ x y, block Y'' x y ≠ 0 → (supDist x.1 r.site.1 : ℝ) ≤ b' ∧ (supDist y.1 r.site.1 : ℝ) ≤ b') →
      matOpNorm Y'' ≤ Wt ^ K → hsNorm Y'' ≤ Wt ^ K →
      -- the derivatives in the input direction `Y''` ((6.6))
      let dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun G' => inputDrift S s G' Y''
      let dX := twoRes (dG G₁) G₂ + twoRes G₁ (dG G₂)
      let R := contFactorLeft S (s' - s) X
      let R' := contFactorRight S (s' - s) X
      let dv := traceGap (inputTraceDrift S s G₁ Y'') (inputTraceDrift S s G₂ Y'')
      let dp : (Λ → ℂ) × (Λ → Λ → ℂ) := (dv, Matrix.of.symm (R * dX * R'))
      ((∀ G' ∈ ({G₁, G₂} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        locO D₀ r (dG G') ∧ locV D₀ r (inputTraceDrift S s G' Y'')) ∧
      locS D₀ r dX ∧ locS D₀ r (R * dX * R')) ∧
      (up₁ ≠ up₂ → Δ + τ' * vs ≠ 0 → matOpNorm T ≤ Wt ^ K →
        locS D𝒬 r (Matrix.of (M7.itoNoise (M7.centredCircMap S 𝒬 τ' Δ vs) p₀ dp)) ∧
        (NormInv (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))) →
          let Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ) := fun p' =>
            Matrix.of.symm (comparisonC (transformT 𝒬 τ' Δ vs p'.1) (transfer S τ' (Matrix.of p'.2)) -
              alphaTau τ' Δ vs • Matrix.diagonal ((transformT 𝒬 τ' Δ vs p'.1)ᵀ *ᵥ fun _ => 1))
          ContDiffAt ℝ 2 Φ p₀ ∧ locS D𝒬 r (Matrix.of (M7.itoNoise Φ p₀ dp))))

end QD.M3LocderivClaim
