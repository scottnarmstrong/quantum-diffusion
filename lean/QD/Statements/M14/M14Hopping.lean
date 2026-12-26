module

public import QD.Defs.M14.Exterior
public import QD.Defs.M5.Linear
public import QD.Defs.M10.Coupling
public import QD.Defs.M9.Parameters
public import QD.Defs.M2.Directions

/-!
# Lemma 19.7 (Outward hopping): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M14Hopping

/-- **Lemma 19.7** (setting §19.3; proof Lemma 19.7).

"For `ν₅ > 0` and `ν_e` sufficiently small depending on `l, ν₅`, with the probability of Lemma 19.6,
`min_{0≤k≤l} s_min(𝒲_k(s_J)) ≥ J^{-ν₅}`, `𝒲_l(s_J)^*(Im G^e)_{∂⁺𝖢 ∂⁺𝖢}𝒲_l(s_J) ⪰ J^{-2ν₅} Id`. The norms of `(H^Λ_{s_J})_{𝖢𝖢}` and
of all the `𝒲_k(s_J)` are at most `J^{ν_e}`."

Clause map (paper clause; Lean form; difference and reason):

* Prefix, probability convention (`∀ D' ∃ M₀ C ∀ M ≥ M₀`), field, Brownian family, `j ≥ 1`, `E ∈ I'`, `x₀`, `Λ'`, `G^e`: as in `QD.M14Exterior.Stmt`.
* "For `ν₅ > 0` and `ν_e` sufficiently small depending on `l, ν₅`": `∀ ν₅ > 0, ∃ νe₀ > 0, ∀ ν_e ∈ (0, νe₀]`, before `D'`.
* `𝒲_k(s_J) = (H^Λ_{s_J})_{𝒮_{k+1}𝒮_k}` (`QD.hoppingBlock`): read on `Λ'` ("The two cubes agree on these blocks", §19.3), so the
  four Lemma 19.6–elimination share one matrix `H^{Λ'}_{s_J}`; `(H^Λ_{s_J})_{𝖢𝖢}` likewise.
* `s_min` is `QD.leastSingularValue`; the quadratic-form bound as positive semidefiniteness; the norms of the rectangular `𝒲_k` as
  `‖𝒲_k u‖ ≤ J^{ν_e}‖u‖` for all `u`.

Not vacuous: as `QD.M14Exterior.Stmt`.

Uses: Lemma 19.8, Lemma 19.9, Proposition 19.4.

Words of the paper's proof: `|𝒜⁺| ≥ |𝒜| + 1` by the rays; `Υ = Id` or `(Im G^e)^{1/2}`; the covariance of `𝒲_k u`; (19.3) and
(19.5); the exponents `ν_h(i)`; nets; Proposition 15.1 for the norms; failure `exp(-cM log J)`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a'' b'' : ℝ, -2 < a'' → a'' < b'' → b'' < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ l : ℕ,
  ∀ a' b' : ℝ, a'' < a' → a' ≤ b' → b' < b'' →
  ∀ ν₅ : ℝ, 0 < ν₅ → ∃ νe₀ : ℝ, 0 < νe₀ ∧ ∀ νe : ℝ, 0 < νe → νe ≤ νe₀ →
  ∀ D' : ℝ, 0 < D' → ∃ (M₀ : ℕ) (C : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j → ∀ E ∈ Set.Icc a' b', ∀ x₀ : Site,
    let J := lengthJ M p.B j
  ∀ Λ' : Finset Site, IsCubeCenteredNear x₀ ⌈J ^ (80 : ℝ)⌉₊ Λ' →
    let H' : Ω → Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ := fun ω =>
      hermitianBM (walkMatrix c Λ') W (timeOf J).toNNReal ω
    let 𝓑 : Finset (Λ' × Fin M) := orbitalsOf M (Λ'.attach.filter fun x => x.1 ∈ shellBall x₀ l)
    let Ge : Ω → Mat M := fun ω a b => ∑ a' : (𝓑ᶜ : Finset (Λ' × Fin M)), ∑ b' : (𝓑ᶜ : Finset (Λ' × Fin M)),
      if a'.1.1.1 = a.1 ∧ a'.1.2 = a.2 ∧ b'.1.1.1 = b.1 ∧ b'.1.2 = b.2 then
        deletedResolvent (H' ω) (scalarShift J E) 𝓑 a' b' else 0
    P {ω | ¬ ((∀ k ≤ l, J ^ (-ν₅) ≤ leastSingularValue (hoppingBlock (H' ω) x₀ k)) ∧
        ((hoppingBlock (H' ω) x₀ l)ᴴ * matImPart (matCompress (Ge ω) (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) *
            hoppingBlock (H' ω) x₀ l - ((J ^ (-(2 * ν₅)) : ℝ) : ℂ) • 1).PosSemidef ∧
        matOpNorm (matCompress (cubeToMat (H' ω)) (shellBall x₀ l) (shellBall x₀ l)) ≤ J ^ νe ∧
        ∀ k ≤ l, ∀ u : shellSet x₀ k × Fin M → ℂ,
          vecNorm2 (hoppingBlock (H' ω) x₀ k *ᵥ u) ≤ J ^ νe * vecNorm2 u)} ≤
      ENNReal.ofReal (C * J ^ (-D'))

end QD.M14Hopping
