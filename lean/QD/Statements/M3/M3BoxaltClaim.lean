module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M4.Setting

/-!
# Claim `M3BoxaltClaim`: the exact statement

Source: §7.3.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3BoxaltClaim

/-- **Claim `M3BoxaltClaim`**, §7.3: "For the two box estimates we can also take any `L ≥ 2` and
`R = L^{ν₀}` with arbitrary `ν₀ > 0` if we retain (7.1) and (7.2) and supply the following bounds directly. For the
chosen set of roots we need the two trace sums of (7.10) and `‖Υ‖ ≤ CR^{150}υ`. … Here `C_V` depends only on `I` and the
constants in the supplied bounds. … The perturbation has norm at most `ε₂`, so the bound on `𝓘` needed in (7.28)
holds with a constant depending only on `I`."

The two box estimates are those of Lemma 7.8 ((7.31)) and of Lemma 7.7 (the box clause), for the test of
(7.22): a conjugate pair `(z, z̄)`, `z = E + iη` upper, `G₁ = G`, `G₂ = G^*`, `f = 𝟙_𝒜`.

Clause map (paper clause; Lean form; difference and reason):
* "any `L ≥ 2` and `R = L^{ν₀}` with arbitrary `ν₀ > 0`": `∀ ν₀ > 0`, `∀ L ≥ 2`.
* "retain (7.1) and (7.2)": `QD.M3.FourthPowerHyp υ h G`, `QD.M3.DataBounds … G g`, `0 < υ ≤ 1`, with
  `0 < ε₂ ≤ ε₂₀(I)` ("The perturbation has norm at most `ε₂`", the inverse "bounded in terms of `I` alone": `ε₂₀` depends on `I`).
* "the two trace sums of (7.10)" and "`‖Υ‖ ≤ CR^{150}υ`" "for the chosen set of roots" `𝒮`, with a supplied constant `C₁`:
  for `G' ∈ {G, G^*}`, every `x` and `r ∈ 𝒮`,
  `(∑_{ι∈𝒮} |g'_ι(x)|²)^{1/2} + (∑_x ∑_{ι∈r} |g'_ι(x)|²)^{1/2} ≤ C₁R^{30}υh` and `‖Υ_𝒮(G')‖ ≤ C₁R^{150}υ`.
* "`C_V` depends only on `I` and the constants in the supplied bounds": `∀ C₁ ∃ CV` after `I`, before `c_*` and the rest.
* conclusions: `‖X_res f‖₂ + ‖X_resᵗ f‖₂ ≤ C_V R^{154} υ h³ √(b_f + 𝖰_f)` for the chosen `𝒮`, and the noise box estimate
  `∑_{ι ∈ D} (‖X'_ι f‖₂² + ‖(X'_ι)ᵗ f‖₂²) ≤ C_V R⁸ υ h⁴ (b_f + 𝖰_f)` for every subset `D` of
  directions, as in Lemma 7.7.
* `IsUnit (1 - τX⁺⁺S)` (the paper proves the bound on `𝓘`; `𝓘` is junk otherwise).

Uses: Lemma 7.9 (in the variant for arbitrary `L ≥ 2`, `ν₀ > 0`), Lemma 13.10 ("the estimates on a
box in Lemma 7.7 and Lemma 7.8").

Not vacuous: as for `QD.M3Residual.Stmt`, with the supplied bounds from Lemma 7.3, Lemma 7.5 at a large `L`.

Words of the paper's proof: (5.9) and `Id - τK⁺⁺S = (Id - msc² S)(Id - s msc² S)⁻¹`, whose inverse is bounded in terms of `I`
alone; perturbation at most `ε₂`; the proofs of Lemma 7.7 and Lemma 7.8. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ ε₂₀ : ℝ, 0 < ε₂₀ ∧
  ∀ C₁ : ℝ, 0 < C₁ → ∃ CV : ℝ, 0 < CV ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ ν₀ : ℝ, 0 < ν₀ → ∀ L : ℝ, 2 ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ g : Λ → ℂ, M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ υ : ℝ, 0 < υ → υ ≤ 1 →
  ∀ 𝒮 : Finset (Root Λ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G := shiftedResolvent H' S s z g
    let h : ℝ := heightLength (1 - s) η
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let R := M3.lengthR L ν₀
    let D : Root Λ → Finset (CubeDirection Λ M) := fun r' => Finset.univ.filter (fun ι => ι.root = r')
    M3.FourthPowerHyp υ h G → M3.DataBounds S s η m n L R ε₂ G g →
    (∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      (∀ x : Λ, ∀ r ∈ 𝒮,
        √(∑ r' ∈ 𝒮, ∑ ι ∈ D r', ‖traceCoeff S s G' (direction S ι) x‖ ^ 2) +
          √(∑ x' : Λ, ∑ ι ∈ D r, ‖traceCoeff S s G' (direction S ι) x'‖ ^ 2) ≤ C₁ * R ^ 30 * υ * h) ∧
      matOpNorm (M3.upsilonOn S s G' 𝒮) ≤ C₁ * R ^ 150 * υ) →
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
    ∀ 𝒜 : Finset (Fin 3 → ℤ),
      let f : Λ → ℂ := indicator 𝒜
      let Xp := twoRes G Gᴴ
      let bQ := M3.boxMass Xp f + M3.boxQ h Xp f
      let Xres := M3.residualDrift S s G Gᴴ 𝒮
      √(M3.euclidNormSq (Xres *ᵥ f)) + √(M3.euclidNormSq (Xresᵀ *ᵥ f)) ≤ CV * R ^ 154 * υ * h ^ 3 * √bQ ∧
      ∀ D' : Finset (CubeDirection Λ M),
        ∑ ι ∈ D', (M3.euclidNormSq (pairNoise S s G Gᴴ ι *ᵥ f) + M3.euclidNormSq ((pairNoise S s G Gᴴ ι)ᵀ *ᵥ f)) ≤
          CV * R ^ 8 * υ * h ^ 4 * bQ

end QD.M3BoxaltClaim
