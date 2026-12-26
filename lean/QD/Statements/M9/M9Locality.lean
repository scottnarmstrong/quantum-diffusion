module

public import QD.Defs.M9.Event
public import QD.Defs.M4.Setting

/-!
# Lemma 14.10 (localization of changes under independent replacement): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Locality

/-- **Lemma 14.10** (setting §14.7; proof Lemma 14.10).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "`τ = J_-^{-2}`, `n ≥ J_-^{80}`, `M ≤ J_-`, `log(n + M) ≤ J_-^{10^{-16}}`": hypotheses on a length `J_- ≥ J₀`
  (implicit "large"). "a fixed product grid of sides at most `CJ_-`": `𝒢` with box cells of `ℓ^∞` diameter `≤ C_grid J_-`. The
  cube `Λ` of side `n`, the field `c` with (C3), `S = walkMatrix c Λ`, time `s = s_{J_-}`.
* Parameters: "a real parameter" (`z₁ = z₂ = E`, a bulk energy `|E| ≤ E_b < 2`), or "two upper parameters `z₁, z₂` of the same
  height at most `J_-^{-10}`, with real parts within `J_-^{-10}` of one bulk energy" (the pair `(z₁, z̄₂)`). Trace fields: the branch
  of Proposition 5.1 (`QD.M4.IsStabilityBranch`).
* "fixed polynomial bounds in `n` on the norms of the Hamiltonian, the shifted resolvent and the reciprocals of the imaginary
  traces": `≤ n^{C_poly}`. "uniform operator norm bounds on (14.11)": `QD.FactorBounds S τ C_fac` at each single parameter
  (transform of `(z, z̄)`), and at the pair `QD.TransferFactorBounds` with `|τ/(Δ + τv_*)| + |α_τ| ≤ C_fac`.
* "Partition the independent coordinates into at most `n³` groups belonging to boxes `Ω`, assigning each bond to one endpoint. A
  superscript `(Ω)` denotes independent replacement": a partition `𝒫` of `Λ` into boxes; coordinates `w(ω)ι = W_ι(s)(ω)` over
  `QD.CubeDirection Λ M` (so `H^Λ_s = QD.coordMatrix S w`), the replacement `QD.replaceCoords Ω w w'` with `w' = w(ω')`, `ω'` an
  independent copy: probabilities over `P.prod P`.
* "Suppose the bounds above and one of the following hold with probability at least `1 - n^{-D'}` under the original Gaussian law
  at `s_{J_-}`": `P {¬ Ev} ≤ n^{-D'}`, `Ev(H)` = there are branches with the bounds and (i) "the parameter is real, `‖H‖ ≤ J_-`,
  `‖G‖ ≤ J_-³`" (radius `J_-^8`), or (ii) "the side is bounded by a fixed power of `J_-`" (`n ≤ J_-^{C_side}`) "and both absolute
  block sums beyond `J_-^{1+γ₄/4}` are at most `n^{-N₀}` for each shifted resolvent" (radius `J_-^{1+γ₄/2}`). The case is `case`.
* "For fixed `N` and sufficiently large `N₀` depending on `N`, outside probability `n^{c_N-D'} + n^{-D'}` every replacement changes
  `T, 𝒫, 𝒞` and `α_τ diag(Tᵗ𝟙)` only within the indicated enlargement of `Ω` in both indices, up to `n^{-N}` in norm. The exponents
  `N₀, c_N` are independent of `D'`": `∀ N ∃ N₀ c_N ∀ D'`; for every `Ω ∈ 𝒫` and all branches at `H` and `H^{(Ω)}`, the four
  differences satisfy `QD.IsLocalizedWithin (QD.enlargeSites Λ Ω r) (n^{-N})`. `𝒫 = QD.formP T`, `𝒞 = comparisonC T (transfer S τ X)`.
* Constants `C_grid, C_poly, C_fac, C_side, E_b` before `N`.

Not vacuous: the hypotheses hold for the run (e.g. on the events of Lemma 14.3); the conclusion is not junk.

Uses: Lemma 14.12 ((i), radius `J_-^8`), Lemma 14.13 (hypothesis, (ii) at precision `100`), Lemma 14.22 (Step 1),
`M9EventClaim`. Words of the proof: polynomial approximation of the inverses of degree `O_N(log n)` (`QD.polyInverse`), range of
products, band approximation (`HasBlockSumBandApprox`), Gaussian concentration of the norm bounds, union over `n³` groups. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ Eb : ℝ, 0 ≤ Eb → Eb < 2 → ∀ Cgrid Cpoly Cfac Cside : ℝ,
  ∀ N : ℝ, ∃ N₀ cN J₀ : ℝ, ∀ D' : ℝ, ∀ Jm : ℝ, J₀ ≤ Jm →
  ∀ (n M : ℕ), Jm ^ (80 : ℝ) ≤ n → (M : ℝ) ≤ Jm → Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
  ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Cgrid * Jm) →
  ∀ Pgrp : Finpartition Λ, (∀ Q ∈ Pgrp.parts, IsBox Q) →
  ∀ (case : Bool) (E : ℝ) (z₁ z₂ : ℂ), |E| ≤ Eb →
    ((z₁ = E ∧ z₂ = E) ∨ (0 < z₁.im ∧ z₁.im = z₂.im ∧ z₁.im ≤ Jm ^ (-10 : ℝ) ∧
      |z₁.re - E| ≤ Jm ^ (-10 : ℝ) ∧ |z₂.re - E| ≤ Jm ^ (-10 : ℝ))) →
    (case = true → z₁.im = 0) → (case = false → (n : ℝ) ≤ Jm ^ Cside) →
    let S := walkMatrix c Λ
    let s := timeOf Jm
    let τ := tauOf Jm
    let 𝒬 := cellAverage 𝒢
    let r : ℝ := if case then Jm ^ (8 : ℝ) else Jm ^ (1 + p.γ₄ / 2)
    let mOf : ℂ → ℂ := fun z => if z.im = 0 then mscBoundary z.re else scStieltjes z
    let Gof : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun H z g => shiftedResolvent H S s z g
    -- the transform and the two-resolvent matrix of the pair `(z, z̄')`
    let Tof : ℂ → ℂ → (Λ → ℂ) → (Λ → ℂ) → Matrix Λ Λ ℂ := fun z z' g g' =>
      pairT 𝒬 s z (conj z') (mOf z) (conj (mOf z')) g (fun x => conj (g' x))
    let Xof : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → ℂ → (Λ → ℂ) → (Λ → ℂ) → Matrix Λ Λ ℂ := fun H z z' g g' =>
      twoRes (Gof H z g) (Gof H z' g')ᴴ
    let Δ := specGap z₁ (conj z₂)
    let vs := vStarPair (mOf z₁) (conj (mOf z₂))
    -- the single-parameter bounds at `z` with trace field `g`
    let Single : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Prop := fun H z g =>
      M4.IsStabilityBranch H S s z g ∧ matOpNorm H ≤ (n : ℝ) ^ Cpoly ∧ matOpNorm (Gof H z g) ≤ (n : ℝ) ^ Cpoly ∧
      (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly) ∧
      FactorBounds S τ Cfac (Tof z z g g) (Xof H z z g g) (twoRes (Gof H z g) (Gof H z g)) ∧
      (case = true → matOpNorm H ≤ Jm ∧ matOpNorm (Gof H z g) ≤ Jm ^ (3 : ℝ)) ∧
      (case = false → BlockTailsAtMost (Jm ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N₀)) (Gof H z g))
    let Bnd : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → (Λ → ℂ) → Prop := fun H g₁ g₂ =>
      Single H z₁ g₁ ∧ Single H z₂ g₂ ∧ TransferFactorBounds S τ Cfac (Tof z₁ z₂ g₁ g₂) (Xof H z₁ z₂ g₁ g₂) ∧
      ‖(τ : ℂ) / (Δ + τ * vs)‖ + ‖alphaTau τ Δ vs‖ ≤ Cfac
    -- the four quantities whose changes are localized
    let Quant : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → (Λ → ℂ) → Fin 4 → Matrix Λ Λ ℂ := fun H g₁ g₂ k =>
      let T := Tof z₁ z₂ g₁ g₂
      match k with
      | 0 => T
      | 1 => formP T
      | 2 => comparisonC T (transfer S τ (Xof H z₁ z₂ g₁ g₂))
      | 3 => alphaTau τ Δ vs • Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)
    let w : Ω → CubeDirection Λ M → ℝ := fun ω ι => W ι.toLattice s.toNNReal ω
    P {ω | ¬ ∃ g₁ g₂ : Λ → ℂ, Bnd (coordMatrix S (w ω)) g₁ g₂} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')) →
    (P.prod P) {ωω | ¬ ∀ Q ∈ Pgrp.parts, ∀ g₁ g₂ g₁' g₂' : Λ → ℂ,
        Bnd (coordMatrix S (w ωω.1)) g₁ g₂ →
        Bnd (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' →
        ∀ k : Fin 4, IsLocalizedWithin (enlargeSites Λ Q r) ((n : ℝ) ^ (-N))
          (Quant (coordMatrix S (w ωω.1)) g₁ g₂ k - Quant (coordMatrix S (replaceCoords Q (w ωω.1) (w ωω.2))) g₁' g₂' k)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (cN - D') + (n : ℝ) ^ (-D'))

end QD.M9Locality
