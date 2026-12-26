module

public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.M7.ContinuationIto

/-!
# Lemma 7.9: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.M2Locality

/-- **Lemma 7.9** (definitions §7.5; proof Lemma 7.10; remark ).

Setting: the formulas (6.3)-(6.11) at one time `s ≤ s'` for a pair of resolvents of one Hermitian input `H'`
(upper parameters `ζᵢ = Eᵢ + iη`, `Eᵢ ∈ I`, signs as in `QD.Increments.Stmt`), on the branch, with grid `𝒢`, `𝒬 = QD.cellAverage 𝒢`,
horizon `s'`, `τ' = 1 - s'`, `Δ = (z₁ - z₂)/(2i)`, `v_* = (m₁ - m₂)/(2i)`, `T = QD.transformT 𝒬 τ' Δ v_* v`.

Notation: `𝖶` is `Wt` (the sans-serif letter is not an identifier).

Constants: "Fix `𝖶 ≥ 2` and `p > 0` … For sufficiently large `q = q(p)` … supported within distance `C_p(b' + b_𝒬)(1 + log 𝖶)^C` …
Constants depend also on the fixed powers and inverse bounds": the fixed power `K ≥ 1` and the inverse bound `A ≥ 1` first, then
`∀ p ∃ q C_p C` (after `I, c_*`), then `∀ 𝖶 ≥ 2` and the data.

Clause map (paper clause; Lean form; difference and reason):
* "suppose `M` and all factor norms, including those of the resolvents, are bounded by fixed powers of `𝖶`": `M ≤ 𝖶^K`,
  `‖G(ζᵢ)‖ ≤ 𝖶^K`, `‖T‖ ≤ 𝖶^K`, and `‖Z⁻¹‖ ≤ 𝖶^K` for every inverse `Z⁻¹` after the resolvents (in `NormInv`); the other factors
  (`V_ι`, `S`, `𝒬`, `Pₓ`) have norm at most `C`. The users supply `‖Z⁻¹‖ ≤ 𝖶^K`: the inverted matrices "and their inverses have
  bounded norms" (proof of Lemma 10.7), "the inverses … are bounded in operator norm" (proof of Lemma 13.8).
* "For each inverse after the resolvents, assume that after scalar normalization the matrix and its inverse are bounded by a fixed
  constant": `NormInv Z` (`Z` invertible, `‖Z⁻¹‖ ≤ 𝖶^K`, and `‖l⁻¹Z‖ ≤ A`, `‖lZ⁻¹‖ ≤ A` for some `l > 0`) for `1 - τX(G', G')S` at both resolvents
  (`𝓘`, (6.3)), `1 - (s' - s)XS`, `1 - (s' - s)SX` (`𝓡`, `𝓡'`), and, for `𝒞`, `1 + τ'𝒴(1 - S)`; the scalar `Δ + τ'v_*` (normalized,
  any nonzero scalar) is assumed nonzero.
* (paraphrased) suppose the resolvents have the above approximations with `b' ≥ 1` and `ε = 𝖶^{-q}`: `QD.M3.HasBlockSumBandApprox b' 𝖶^{-q}` at
  `G(ζ₁)`, `G(ζ₂)` (both absolute block sums; the adjoint orientation has the same approximation).
* "The noise and drift coefficients at one root for `G, g, X, 𝒴, C°_{τ'}` and the centered `𝒞_{τ'}` then have approximations to
  accuracy `𝖶^{-p}` in operator norm for matrices and Euclidean norm for vectors, supported within distance (7.41) of that root in
  every site index": for every root `r`, the noise coefficients in the directions of `r` (`QD.M7.directionSet r`) and the drift at
  `r` of `G` (`QD.resolventNoise`, `QD.rootDrift`), `g` (`QD.traceCoeff`, `QD.rootTraceDrift`), `X` (`QD.pairNoise`,
  `QD.pairRootDrift`), `𝒴` (`QD.M7.contNoise`, `QD.M7.contRootDrift`), `C°_{τ'}` (`QD.M7.centredCircNoise`, `…RootDrift`) and the
  centered `𝒞_{τ'} - α_{τ'}diag(Tᵗ𝟙)` (Itô coefficients by `QD.M7.itoNoise`, `QD.M7.itoRootDrift` of the map of `(v, 𝒴)`, as in
  `QD.M2Cancellation.Stmt`); "supported within distance `D` of that root in every site index": an approximant whose nonzero entries
  (blocks) have both sites within `ℓ^∞` distance `D` of the site of the root (`Root.site`; the other endpoint of a bond is at
  distance one, absorbed in `C_p`). `b_𝒬 = 0` "if no averaging occurs": the width is `C_pb'(1 + log 𝖶)^C` for `G, g, X, 𝒴` and
  `C_p(b' + b_𝒬)(1 + log 𝖶)^C` (`QD.M3.gridDiameter`) for `C°`, `𝒞`. `C°`, `𝒞` are stated for opposite signs, where they are
  defined ((6.10)).
* the centered comparison map is `C²` at `(v, 𝒴)` (its coefficients are not junk).

Uses: Lemma 10.7 (§10), Lemma 13.8 (§13): localization of the coefficients at one root, both for matrices and the
trace vector.

Not vacuous: at `s = s' = 1` (`τ = τ' = 0`) all inverses are the identity; the resolvents of a range-one input at `η > 0` have
exponentially decaying blocks, so band approximations exist.

Words of the paper's proof: Schur test; telescoping products; the normalized block trace; (7.42) (`𝒥` an isometry);
(6.33) with degree a multiple of `1 + log 𝖶`; Hilbert–Schmidt norms for `GV_ιG`; `‖⟨Z⟩‖₂ ≤ M^{-1/2}‖Z‖_HS`; (6.7);
derivatives of inverses and of `𝒯`. -/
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
    ∀ r : Root Λ,
      -- `G`, `g`, `X`, `𝒴`: noise in the directions of `r` and drift at `r`
      ((∀ G' ∈ ({G₁, G₂} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        (∀ ι ∈ M7.directionSet r, locO D₀ r (resolventNoise S s G' ι) ∧ locV D₀ r (traceCoeff S s G' (direction S ι))) ∧
        locO D₀ r (rootDrift S s G' r) ∧ locV D₀ r (rootTraceDrift S s G' r)) ∧
      (∀ ι ∈ M7.directionSet r, locS D₀ r (pairNoise S s G₁ G₂ ι) ∧ locS D₀ r (M7.contNoise S s s' G₁ G₂ ι)) ∧
      locS D₀ r (pairRootDrift S s G₁ G₂ r) ∧ locS D₀ r (M7.contRootDrift S s s' G₁ G₂ r)) ∧
      -- `C°_{τ'}` and the centered `𝒞_{τ'}` for opposite signs
      (up₁ ≠ up₂ → Δ + τ' * vs ≠ 0 → matOpNorm T ≤ Wt ^ K →
        (∀ ι ∈ M7.directionSet r, locS D𝒬 r (M7.centredCircNoise S 𝒬 Δ vs s s' G₁ G₂ ι)) ∧
        locS D𝒬 r (M7.centredCircRootDrift S 𝒬 Δ vs s s' G₁ G₂ r) ∧
        (NormInv (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))) →
          let Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → (Λ → Λ → ℂ) := fun p' =>
            Matrix.of.symm (comparisonC (transformT 𝒬 τ' Δ vs p'.1) (transfer S τ' (Matrix.of p'.2)) -
              alphaTau τ' Δ vs • Matrix.diagonal ((transformT 𝒬 τ' Δ vs p'.1)ᵀ *ᵥ fun _ => 1))
          ContDiffAt ℝ 2 Φ p₀ ∧
          (∀ ι ∈ M7.directionSet r, locS D𝒬 r (Matrix.of (M7.itoNoise Φ p₀ (M7.contPointNoise S s s' G₁ G₂ ι)))) ∧
          locS D𝒬 r (Matrix.of (M7.itoRootDrift Φ p₀ (M7.contPointRootDrift S s s' G₁ G₂ r) (M7.directionSet r)
            (M7.contPointNoise S s s' G₁ G₂)))))

end QD.M2Locality
