module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Smoothing

/-!
# Lemma 14.11 (local energy decay): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Energy

/-- **Lemma 14.11** (setting §14.8; proof Lemma 14.11).

Clause map (paper clause; Lean form; difference and reason):

* The setting of §14.6: `J₊ ≥ J_-^{40}`, `J₊^{80} ≤ n ≤ J₊^{b'}` with `b' ≥ 100` fixed; `τ = J_-^{-2}`, time
  `s_{J_-}`; the real parameter `E` in the bulk (`|E| ≤ E_b < 2`); "the real event of Lemma 14.10(i)" (`RealEv`): `H`
  Hermitian of range one, the positive branch `g` at `E`, `‖H‖ ≤ J_-`, `‖G‖ ≤ J_-³`, the polynomial bound on `1/Im g`, the
  bounds (14.11) with `C_fac`, the setting of Lemma 14.10 (`M ≤ J_-`, `log(n+M) ≤ J_-^{10^{-16}}`, a product grid of
  sides `≤ C_grid J_-`); "suppose also that the relative error plus `‖T - Id‖` is at most `ε` for a sufficiently small fixed `ε`":
  `∃ ε₀ ∀ ε ≤ ε₀` (the relative error finite and its real value used).
* "`J_-` large": `∃ J₀ ∀ J_- ≥ J₀` (implicit).
* "There is `γ₂ > 0` depending only on the bulk and ellipticity": `∃ γ₂ > 0` after `c_*` and `E_b` only. A smaller `γ₂` keeps the
  conclusion true, which is how `QD.M9.Params` uses it (`p.γ₂ ≤ γ₂max`).
* "`b₊ = J_-²/J₊²`, `𝒲 = b₊𝒫 + (1 - b₊)𝒞`" ((14.13)): `QD.smoothingRatio`, `QD.smoothingW b₊ (formP T⁰) 𝒞⁰`.
* "For `‖f‖ = 1` let `w` solve either `𝒲w = √b₊ f` or `𝒲ᵗw = √b₊ f`": every `f` with `∑|f_x|² = 1` and every solution `w`
  ("for either equation").
* "for every fixed `c' > 0` and every center … `ℰ_w(Q_{c'J_-^{10}}) ≤ C_{c'}J₊^{-5γ₂}`": `∀ c' > 0 ∃ C_{c'}` (also depending on the
  fixed constants of the setting), every site `x`, `QD.localEnergy J_- b₊ S w (QD.boxAbout Λ x (c'J_-^{10})) ≤ C_{c'}J₊^{-5γ₂}`.

Not vacuous: the event holds for the run (Lemma 14.16's setting); solutions exist since `𝒲` is invertible on the event.

Uses: Lemma 14.12 (proof). Words of the proof: coercivity of `Re 𝒲 ⪰ c(b₊ + Φ)`; (5.46) with `Ψ = Id`
(`ℰ_w(Λ) ≤ C`); Caccioppoli-type iteration on boxes; (5.45); localization by Lemma 14.10(i). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Eb : ℝ, 0 ≤ Eb → Eb < 2 →
  ∃ γ₂ : ℝ, 0 < γ₂ ∧
  ∀ c' : ℝ, 0 < c' → ∀ Cgrid Cpoly Cfac : ℝ, ∀ b' : ℝ, 100 ≤ b' →
  ∃ Cc ε₀ J₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Jm : ℝ, J₀ ≤ Jm →
  ∀ Jp : ℝ, Jm ^ (40 : ℝ) ≤ Jp →
  ∀ (n M : ℕ), Jp ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ Jp ^ b' → (M : ℝ) ≤ Jm →
    Real.log ((n : ℝ) + M) ≤ Jm ^ ((10 : ℝ) ^ (-16 : ℤ)) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ n →
  ∀ 𝒢 : Finpartition Λ, (∀ Q ∈ 𝒢.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ Cgrid * Jm) →
  ∀ E : ℝ, |E| ≤ Eb →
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
  ∀ (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), RealEv H g →
    let bp := smoothingRatio Jm Jp
    let 𝒲 := smoothingW bp (formP (realT 𝒬 s E g)) (realC S 𝒬 s E g (shiftedResolvent H S s (E : ℂ) g))
  ∀ f w : Λ → ℂ, ∑ x, ‖f x‖ ^ 2 = 1 →
    (𝒲 *ᵥ w = (Real.sqrt bp : ℂ) • f ∨ 𝒲ᵀ *ᵥ w = (Real.sqrt bp : ℂ) • f) →
  ∀ x : Fin 3 → ℤ, localEnergy Jm bp S w (boxAbout Λ x (c' * Jm ^ (10 : ℝ))) ≤ Cc * Jp ^ (-5 * γ₂)

end QD.M9Energy
