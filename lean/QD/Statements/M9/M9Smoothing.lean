module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Smoothing
public import QD.Defs.M6.Initial

/-!
# Lemma 14.12 (the antisymmetric part of the continuation): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Smoothing

/-- **Lemma 14.12** (setting §14.8; proof Lemma 14.12).

Clause map (paper clause; Lean form; difference and reason):

* The setting of §14.6: `J₊ ≥ J_-^{40}`, `J₊^{80} ≤ n ≤ J₊^{b'}` with `b' ≥ 100` fixed; `τ = J_-^{-2}`, time
  `s_{J_-}`; the real parameter `E` in the bulk (see below); "the real event of Lemma 14.10(i)" (`RealEv`): `H`
  Hermitian of range one, the positive branch `g` at `E`, `‖H‖ ≤ J_-`, `‖G‖ ≤ J_-³`, the polynomial bound on `1/Im g`, the
  bounds (14.11) with `C_fac`, the setting of Lemma 14.10 (`M ≤ J_-`, `log(n+M) ≤ J_-^{10^{-16}}`, a product grid of
  sides `≤ C_grid J_-`); "suppose also that the relative error plus `‖T - Id‖` is at most `ε` for a sufficiently small fixed `ε`":
  `∃ ε₀ ∀ ε ≤ ε₀` (the relative error finite and its real value used).
* "`J_-` large": `∃ J₀ ∀ J_- ≥ J₀` (implicit).
* "There is `γ₂ > 0` depending only on the bulk and ellipticity": the run's exponent `p.γ₂`, admissible below `γ₂max`, which Σ
  chooses after `a, b, c_*` only (the users Lemma 14.16, Lemma 14.21 need `p.γ₂`).
  The bulk is fixed by the interval before `γ₂max`: `|E| ≤ (6 + m)/4`, `m = max(|a|, |b|) < 2`. This is `< 2` (a fixed bulk
  interval, where the paper's estimate holds with `γ₂` depending only on it) and equals `b_bulk + (2 - m)/4`, where
  `I_sym = [-b_bulk, b_bulk]`, `b_bulk = 1 + m/2`. So it contains every `I_j` (`I_sym` enlarged by
  `C_bulk ∑_{i>j} J_i^{-2} ≤ C_bulk ∑_i J_i^{-2}`) once `M` is large depending on `C_bulk, B, a, b`; the users Lemma 14.16
  (`E ∈ I_j`) and Lemma 14.21 (`E ∈ I_0`) have such an `M₀`.
* "Suppose the real initial estimate and the bounds of Lemma 14.10(i) and this subsection hold on an event invariant
  under entrywise conjugation, of probability at least `1 - n^{-D'}` under the original Gaussian law": every predicate `Ev` of the
  matrix `H^Λ_{s_{J_-}}` with `Ev H → ∃ g, RealEv H g ∧ QD.M6.InitialEstimateReal … J_- μ 𝒢 E H` (the real initial estimate of
  Definition 10.2 at length `J_-`, error `μ ≤ ε`), `Ev H ↔ Ev (QD.entrywiseConj H)`, and `P {¬ Ev} ≤ n^{-D'}`.
* "For every fixed `D_out`, if `D'` is sufficiently large depending on `D_out, b'`": `∀ D_out ∃ D'₀ ∀ D' ≥ D'₀` (after `b'` and the
  setting constants).
* "outside probability `n^{-D_out}`, `‖ℱ_{J₊^{-2}} - ℱᵗ_{J₊^{-2}}‖ ≤ J₊^{-γ₂}`" with `γ₂ = p.γ₂`: for every positive branch `g` at `E`, with
  `ℱ_{J₊^{-2}} = QD.continuedTransfer S J_- J₊ X⁺` (the deterministic continuation from `s_{J_-}` to `s_{J₊}`); the
  continuation factor `1 - (s_{J₊} - s_{J_-})X⁺S` invertible.

Not vacuous: the event of the run has these properties (Lemma 14.16, Lemma 14.21); `γ₂max` from `QD.M9Energy.Stmt`.

Uses: Lemma 14.16 ((14.26) second line), Lemma 14.21 ((14.16)). Words of the proof: Lemma 5.7;
`𝒲`, `Ψ = b₊𝒲⁻¹`; Lemma 14.11; conjugation symmetry of the law; Lemma 14.10(i); concentration over boxes of radius
`J_-^{10}`. -/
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
  ∀ Cgrid Cpoly Cfac : ℝ, ∀ b' : ℝ, 100 ≤ b' → ∀ Dout : ℝ,
  ∃ D'₀ ε₀ J₀ : ℝ, 0 < ε₀ ∧ ∀ D' : ℝ, D'₀ ≤ D' → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ μ : ℝ, 0 < μ → μ ≤ ε →
  ∀ Jm : ℝ, J₀ ≤ Jm →
  ∀ Jp : ℝ, Jm ^ (40 : ℝ) ≤ Jp →
  ∀ (n M : ℕ), Jp ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ Jp ^ b' → (M : ℝ) ≤ Jm →
    Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
  ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Cgrid * Jm) →
  ∀ E : ℝ, |E| ≤ (6 + max |a| |b|) / 4 →
    let S := walkMatrix c Λ
    let s := timeOf Jm
    let τ := tauOf Jm
    let 𝒬 := cellAverage 𝒢
    -- the real event of Lemma 14.10(i) and the smallness of this subsection, at the branch `g`
    let RealEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop := fun H g =>
      let G := shiftedResolvent H S s (E : ℂ) g
      H.IsHermitian ∧ IsRangeOne H ∧ IsPositiveBranch H S s E g ∧
      matOpNorm H ≤ Jm ∧ matOpNorm G ≤ Jm ^ (3 : ℝ) ∧ (∀ x, 0 < (g x).im ∧ ((g x).im)⁻¹ ≤ (n : ℝ) ^ Cpoly) ∧
      FactorBounds S τ Cfac (realT 𝒬 s E g) (twoRes G Gᴴ) (twoRes G G) ∧
      (relNorm (realU S 𝒬 s E g) (realC S 𝒬 s E g G - realU S 𝒬 s E g)).toReal + matOpNorm (realT 𝒬 s E g - 1) ≤ ε ∧
      relNorm (realU S 𝒬 s E g) (realC S 𝒬 s E g G - realU S 𝒬 s E g) ≠ ⊤
  ∀ Ev : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop,
    (∀ H, Ev H → (∃ g, RealEv H g) ∧ M6.InitialEstimateReal S Cpr p.ν₀ Cemp p.q₀ Jm μ 𝒢 E H) →
    (∀ H, Ev H ↔ Ev (entrywiseConj H)) →
    P {ω | ¬ Ev (hermitianBM S W s.toNNReal ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D')) →
    P {ω | ¬ ∀ g : Λ → ℂ, IsPositiveBranch (hermitianBM S W s.toNNReal ω) S s E g →
        let G := shiftedResolvent (hermitianBM S W s.toNNReal ω) S s (E : ℂ) g
        let F := continuedTransfer S Jm Jp (twoRes G Gᴴ)
        IsUnit (1 - ((timeOf Jp - timeOf Jm : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
        matOpNorm (F - Fᵀ) ≤ Jp ^ (-p.γ₂)} ≤
      ENNReal.ofReal ((n : ℝ) ^ (-Dout))

end QD.M9Smoothing
