module

public import QD.Defs.M3.Data
public import QD.Defs.M2.Ito
public import QD.Defs.M4.Setting

/-!
# Lemma 7.2: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M3Ward

/-- **Lemma 7.2** (standing assumptions §7.1; proof Lemma 7.2).

Standing assumptions of §7, written out: `0 < c_* ≤ 1/12` and (C3) for the field `c`; the bulk interval
`I = [a, b] ⊂ (-2, 2)`; a cube `Λ` of side `n`, `S = walkMatrix c Λ`, `M ≥ 1`; a Hermitian input `H'` ("allowing a Hermitian
input `H'_s`"); a time `s ∈ [0, 1]`, `τ = 1 - s`; an upper parameter `z = E + iη`, `E ∈ I`, `0 ≤ η ≤ 1`; the trace field `g` on
the branch of Proposition 5.1 (`QD.M4.IsStabilityBranch`: upper solution for `η > 0`, positive branch for `η = 0`, which
contains
`τ > 0`); `G = G_s(z)`, `h = (τ + η)^{-1/2}`; `R = L^{ν₀}` with `0 < ν₀ ≤ 10⁻¹⁶`; "`L` sufficiently large and `ε₂ > 0`
sufficiently small, depending only on `I` and `c_*`": `∃ L₀ ε₂₀` after `I, c_*` and before `ν₀`; the constant `C` depends only
on `I`, `c_*` (`∃ C` in the same place). `msc(z)` is `scStieltjes z` for `η > 0` and `mscBoundary E` for `η = 0`.

Clause map (paper clause; Lean form; difference and reason):
* "These estimates only use the block and trace bounds of (7.2)" (proof of Lemma 7.2): the first three bounds of (7.6) are
  stated under `‖G_{xy}‖ ≤ R²` and `R⁻² ≤ Im gₓ ≤ R²` alone, for every `R ≥ 1` (not only `R = L^{ν₀}`). Lemma 7.6 and Lemma 7.7
  assume only these bounds (and `M3NoisealtClaim` takes any `R ≥ 1`).
* (7.8) (proved inside the proof, used by Lemma 7.6 ): `GG^*, G^*G ⪯ R²h² Im G`
  (Loewner order: `R²h² Im G - GG^*` and `R²h² Im G - G^*G` positive semidefinite). Class 2.
* "in both orientations, for every site `x`, `‖G‖ ≤ R²h²`, `max(‖PₓG‖, ‖GPₓ‖) ≤ R²h`,
  `max(‖X⁺‖_{1→1}, ‖X⁺‖_{∞→∞}) ≤ R⁴h²`": for `G' ∈ {G, G^*}` and `X⁺ = 𝒳(G', G'^*)` (`twoRes`): operator norms, and every
  absolute row sum and every absolute column sum of `X⁺` (the two maxima, written entrywise to avoid a maximum over a possibly
  empty index type).
* "The inverse `𝓘 = (Id - τX⁺⁺S)⁻¹` satisfies `‖𝓘‖ ≤ 2`, `‖𝓘‖_{1→1} + ‖𝓘‖_{∞→∞} ≤ CR^{10}`" under (7.2)
  (`QD.M3.DataBounds`): in both orientations (`X⁺⁺ = 𝒳(G', G')`, `𝓘 = QD.traceSolve S s G'`); added conclusion
  `IsUnit (1 - τX⁺⁺S)` (`𝓘` is Lean's inverse, junk on singular matrices); the sum of the two maxima is written as
  `row sum at x + column sum at y ≤ CR^{10}` for all `x, y`, which is equivalent.
* "Under (7.1) alone every row and column of the matrix with entries `‖G_{xy}‖²` has Euclidean norm at most `Mυh`":
  for every `υ`, `QD.M3.FourthPowerHyp υ h G →` the two bounds `(∑_y ‖G_{xy}‖⁴)^{1/2} ≤ Mυh`, `(∑_x ‖G_{xy}‖⁴)^{1/2} ≤ Mυh`.

Uses (lines checked): Lemma 7.6 (`‖diag(f)G‖_{2,M} ≤ R²h‖f‖₂` from the second bound, (7.8)),
Lemma 7.3 (`ℓ^∞` bound of `𝓘`, the Euclidean row/column bound), Lemma 7.5, Lemma 7.7
(`‖𝓘‖ ≤ 2` ), Lemma 7.8, Lemma 7.9, Lemma 7.13, Proposition 7.1 (§7.1: the inverse
hypotheses of the cancellation), Lemma 11.4 ("every row and column of `(‖G_{xy}‖²)` has Euclidean
norm at most `Mυh`, by Lemma 7.2").

Not vacuous: the hypotheses hold at `H' = 0`, `s = 0`, `g = msc(z)𝟙` with `R` large (then `G = msc(z) Id`); `DataBounds` is
exhibited in `QD/Defs/M3/Examples.lean`.

Words of the paper's proof: `Im G = G diag(η𝟙 + τS Im g) G^* = G^* diag(…) G`; `η𝟙 + τS Im g ≥ R⁻²h⁻²`; compress to a site;
normalized traces as in (5.3); `‖K⁺⁺‖ ≤ C` by (5.9), so `‖τX⁺⁺S‖ ≤ 4CL⁻² + ε₂ ≤ 1/2`; Lemma 5.4 with `ϱ ≤ R⁴`,
`log(n+M) ≤ R`; an orthonormal basis at `y` and the triangle inequality in `ℓ²(Λ)`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C L₀ ε₂₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ g : Λ → ℂ, M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G := shiftedResolvent H' S s z g
    let τ : ℝ := 1 - s
    let h : ℝ := heightLength τ η
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    -- the first three bounds and (7.8), under the block and trace bounds alone
    (∀ R : ℝ, 1 ≤ R → (∀ x y, matOpNorm (block G x y) ≤ R ^ 2) →
      (∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2) →
      ((((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart G - G * Gᴴ).PosSemidef ∧
        (((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart G - Gᴴ * G).PosSemidef) ∧
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        matOpNorm G' ≤ R ^ 2 * h ^ 2 ∧
        (∀ x, matOpNorm (siteProj M x * G') ≤ R ^ 2 * h ∧ matOpNorm (G' * siteProj M x) ≤ R ^ 2 * h) ∧
        (∀ x, ∑ y, ‖twoRes G' G'ᴴ x y‖ ≤ R ^ 4 * h ^ 2) ∧ (∀ y, ∑ x, ‖twoRes G' G'ᴴ x y‖ ≤ R ^ 4 * h ^ 2)) ∧
    -- (7.7) under (7.2)
    (M3.DataBounds S s η m n L (M3.lengthR L ν₀) ε₂ G g →
      ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        IsUnit (1 - (τ : ℂ) • (twoRes G' G' * cplx S)) ∧ matOpNorm (traceSolve S s G') ≤ 2 ∧
        ∀ x y, ∑ y', ‖traceSolve S s G' x y'‖ + ∑ x', ‖traceSolve S s G' x' y‖ ≤ C * M3.lengthR L ν₀ ^ 10) ∧
    -- the rows and columns of `(‖G_{xy}‖²)` under (7.1) alone
    (∀ υ : ℝ, M3.FourthPowerHyp υ h G →
      (∀ x, √(∑ y, matOpNorm (block G x y) ^ 4) ≤ M * υ * h) ∧
      ∀ y, √(∑ x, matOpNorm (block G x y) ^ 4) ≤ M * υ * h)

end QD.M3Ward
