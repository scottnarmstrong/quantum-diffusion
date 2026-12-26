module

public import QD.Defs.M9.Event

/-!
# Lemma 14.22 (the relative estimates on the event): the exact statement

The event of Section 14.15 is `QD.M9Event`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace QD.M9Realrelative

/-- **Lemma 14.22**.

Clause map (paper clause; Lean form; difference and reason):

* Prefix: interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`; then the event's tail precision `N`
  (`∃ N₀ ∀ N ≥ N₀`) and constant `Cev` (`∃ Cev₀ ∀ Cev ≥ Cev₀`) as in `QD.M9EventClaim.Stmt`.
* "`C`" of the lemma: `∃ Crr` placed right after `Cev`, before `ε`, `C_G`, `D₀`, `C_𝖺`, `C_𝖾` (the constants of Lemma 14.22 depend
  only on `c_*`, `I` and the structural parameters
  other than `C_G`). The `o_M(1)` of the event: `∃ ε₀ > 0, ∀ ε ∈ (0, ε₀]` after `Crr` (the proof needs the
  normalized conjugate error small, (14.38) at `J`).
* "On the event of Section 14.15": `QD.M9Event (walkMatrix c Λ) p C_pr C_emp J n j E 𝒢 Z 𝖺⁽ʲ⁾ 𝖾⁽ʲ⁾ Cev ε N H` at
  `J = J_j`, `H = H^Λ_{s_J}`, with the bounds `𝖺⁽ʲ⁾, 𝖾⁽ʲ⁾` of `QD.M9EventClaim.Stmt` (those of Lemma 14.20, Lemma 14.21). The event
  is a hypothesis of the paper's statement; the probability `n^{-D_raw}` of its complement is `M9EventClaim`'s, not this lemma's
  (rule 2), so the conclusion is `P {event ∧ ¬ conclusions} ≤ C' n^{-D₀-5}`.
* "outside a further probability `O(n^{-D₀-5})`": `∃ C' : ℝ` after `D₀, C_𝖺, C_𝖾`, before `M₀`; `n^{-D₀-5}` literal. `D₀` above a
  threshold (the proof needs `n^{3-D_raw} ≤ n^{-D₀-5}` with `D_raw > D₀ + 115`, and the success events of Lemma 14.13 and
  Lemma 14.10(ii) at side exponent `101`, §14.2): `∃ D₀min ∀ D₀ ≥ D₀min`. `C_G, C_𝖺, C_𝖾` arbitrary (they enter through
  `IH(j)` and the event's bounds).
* The step uses the earlier levels through the event at replaced matrices (Step 1, "the events at all the replaced matrices,
  whose exceptions sum to at most `n^{3-D_raw}`"): `QD.InductionHypothesis … j`; at `j = 0` vacuous.
* Conclusions, for every positive branch `g` at `E` (unique by Proposition 5.1; stated for every one so users need not identify
  it) and the matrices `𝒞⁰ = realC`, `𝒰 = realU` on `𝒢` at `s_J`:
  - "`‖𝒞 - 𝒞ᵗ‖_𝒰 ≤ CJ^{-3γ₃}` at `E`": `relNorm 𝒰 (𝒞⁰ - (𝒞⁰)ᵀ) ≤ Crr J^{-3γ₃}` (the form of (G4));
  - "(3.2) for each opposite pair formed from `Z`": for every choice `gZ` of upper solutions at `Z`, for `z₁, z₂ ∈ Z` (also
    `z₁ = z₂`), `1 + τX(z₁, z̄₂)(1 - S)` invertible ((3.2) presupposes `𝒞`) and
    `‖𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰‖_τ ≤ Crr J^{-4}` ((3.2), Definition 3.2, `Numbers.mixedFormExp = 4`), the form of (G6);
  - for `j ≥ 1`, (14.40): `‖𝒞⁰ - 𝒰‖_𝒰 ≤ 𝖾_{j-1} + Crr(J_-^{-0.1} + J^{-0.2} + (log J)^{-0.47} + J^{-3γ₃})` with
    `J_- = J_{j-1}`, `𝖾_{j-1} = errorBoundE M B C_𝖾 γ₃ (j-1)`.
* Measurability: the probability is the outer measure of the bad set.

Not vacuous: as `QD.M9EventClaim.Stmt`; the conclusions are not junk (`relNorm` is `∞` unless the difference is dominated).

Uses: `M9InductionstepClaim` ((G3) at `j ≥ 1` from (14.40) with `C_𝖾 ≥ Crr`; (G4) and (G6) with `C_G ≥ Crr`), Lemma 14.23
(its (3.2) hypothesis; proof of Lemma 14.23). Words of the proof: Lemma 5.8, Lemma 14.13 at length `J`, Lemma 14.10(ii),
(5.34), conjugation transposes, (14.38), (14.39), (5.45), Lemma 14.14
(block hypothesis via the derivation `(x_i - y_i)/J`, (14.32), (14.36)), (14.37). -/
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
  ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
  ∃ Cev₀ : ℝ, ∀ Cev : ℝ, Cev₀ ≤ Cev →
  ∃ Crr : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∃ (C' : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ,
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ] (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 Z →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    let aj : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundA M p.B Ca (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ))
    let ej : ℝ := if j = 0 then 2 * (M : ℝ) ^ (-Numbers.initialErrorExp)
      else errorBoundE M p.B Ce p.γ₃ (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))
    -- the conclusions of the lemma at the input `H`
    let Concl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun H =>
      ∀ g : Λ → ℂ, IsPositiveBranch H S s E g →
        let G := shiftedResolvent H S s (E : ℂ) g
        relNorm (realU S 𝒬 s E g) (realC S 𝒬 s E g G - (realC S 𝒬 s E g G)ᵀ) ≤
          ENNReal.ofReal (Crr * J ^ (-(3 * p.γ₃))) ∧
        (1 ≤ j →
          relNorm (realU S 𝒬 s E g) (realC S 𝒬 s E g G - realU S 𝒬 s E g) ≤
            ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ (j - 1) +
              Crr * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ) + Real.log J ^ (-Numbers.gluingIncrementExp) +
                J ^ (-(3 * p.γ₃))))) ∧
        ∀ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H S s z (gZ z)) →
          ∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
            let X := twoRes (shiftedResolvent H S s z₁ (gZ z₁)) (shiftedResolvent H S s z₂ (gZ z₂))ᴴ
            let T := pairT 𝒬 s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁) (fun x => conj (gZ z₂ x))
            IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧
            relNorm (energyForm S τ 0)
                (comparisonC T (transfer S τ X) -
                  alphaTau τ (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
                    Matrix.diagonal (Tᵀ *ᵥ fun _ => 1) -
                  realC S 𝒬 s E g G) ≤
              ENNReal.ofReal (Crr * J ^ (-Numbers.mixedFormExp))
    P {ω | M9Event S p Cpr Cemp J n j E 𝒢 Z aj ej Cev ε N (hermitianBM S W s.toNNReal ω) ∧
        ¬ Concl (hermitianBM S W s.toNNReal ω)} ≤
      ENNReal.ofReal (C' * (n : ℝ) ^ (-D₀ - 5))

end QD.M9Realrelative
