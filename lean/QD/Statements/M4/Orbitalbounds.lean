module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Proposition 8.8: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.Orbitalbounds

/-- **Proposition 8.8** (cases §8.2; proof §8.5).

Pointwise setting of §8, written out (Definition 8.1, Definition 8.2, §8.1): `c_*`, (C3), `I = [a, b]`, a cube
`Λ` of side `n`, `S = walkMatrix c Λ`, `M ≥ 1`; `z = E + iη`, `E ∈ I`, `0 ≤ η ≤ 1`; times `1/2 ≤ s₀ ≤ s_in < s_fin ≤ 1`, `s_fin < 1`
if `η = 0`, and the current time `s ∈ [s_in, s_fin]`; `L`, `0 < ν₀ ≤ 10⁻¹⁶`, `R = L^{ν₀}`; the initial resolvent
`G_{s₀} = G₀` of a Hermitian input `H₀` with trace field `g₀` on the branch at `s₀`, and `G = G_s(z)` of the Hermitian input `H'`
(the value of the input path at `s`) with `g` on the branch at `s`. The lemma is pointwise in time, so the path enters only
through its value at `s`. The system is `cont` (`true`: the tests for the continuation, `false`: with jumps), with its conditions:
continuation `L = J`, `s_in ≥ s_J`, `M ≤ R`, `q_pol = 10⁹`, base family of order `q_* ≥ 1` with `C_d ≥ 1`, further families
`(q, C_fam)` with `q ≥ q_*`, `C_fam ≥ C_d` (orders `fo`, constants `fc`), and `H'` of range one (the pointwise form of "no inserted
corrections, `(H'_{s_in})_{xy} = 0` for `|x - y|₁ > 1`": `H'_s` then has range one, proof of Lemma 8.15); jumps `ν₀ = 10⁻¹⁶`,
`s_fin < 1`,
`q_pol ≥ 1` with `(M|Λ|)^{1/(2q_pol)} ≤ L^{5·10⁻⁶}`, one family of order `q_* ≥ 1` testing `q_* ≤ |k| ≤ q_max`. Thresholds
(Definition 8.4): `𝗐, 𝖻, 𝖿, υ` (`QD.M4.wCont` … `QD.M4.upsilonJump`), `h̃ = h` or `τ^{-1/2}`, the families as triples
(denominators `γ`, order `q`, largest tested order: `q` for the continuation, `q_max` with jumps; (7.15), (7.16)), the boxes
`𝒦(h₀)` of the doubling interval containing `s`. The tests at `s` are `QD.M4.ContinuationTests 1 …` or `QD.M4.JumpTests 1 …`; the
basic bounds are `QD.M4.BasicBounds` and, for the continuation, `QD.M4.OffDiagonalBound`.

Constants: "Let `L` be larger than a constant depending on `I`, `c_*`, `q_pol`, the orders of the families and `C_d`":
`∀ q_pol q_* C_d fo ∃ L₀`, before `ν₀`, `L` and everything else (in particular uniform in `q_max` and in the constants
`C_fam`, which the paper does not list).

Clause map (paper clause; Lean form; difference and reason):
* "When the bounds of Definition 8.6 and the tests of Definition 8.5 hold": `basic → tests` (`θ = 1`).
* "in both orientations, for every site `x₀`, unit vector `ψ` at `x₀`, family of order `q` and `k` with `|k| ≤ q`, or `|k| ≤ q_max`
  with jumps": `∀ F ∈ Fams`, `∀ G' ∈ {G, G^*}`, `∀ x₀ ψ` (`QD.M3.IsUnitVec`), `|k| ≤ topOf F`.
* (8.7): `∑ₓ pₓ ≤ 2Rh²U(ψ)`, `‖p‖₂ ≤ υh`, `υ𝖿 ≤ 1`, `‖G^{(k)}‖ ≤ 28R𝖿h²`, `‖P_{x₀}G^{(k)}‖ + ‖G^{(k)}P_{x₀}‖ ≤ 5R²h`, with
  `pₓ = QD.M3.columnWeight G' x₀ ψ x` in the orientation `G'`, `U(ψ) = QD.M4.testU G₀ x₀ ψ` (unchanged in the reverse orientation).
* "If one of (a)–(c) holds, then for every `k` with `|k| ≤ q`" (8.8): for every `C_w` with case (a) (`C_w = 0`, jumps) or
  (b)/(c) (`QD.M4.SharpCaseCont`), `∑ₓ (S Im g_{s₀})ₓ p^{(k)}ₓ ≤ 12(1 + C_w)(h̃²)^{1-|k|/q}(h²)^{|k|/q}U(ψ)`, `q = ordOf F` (with jumps
  `q = q_*`).

Uses: Lemma 7.5 hypotheses via (8.7) and Lemma 8.16 (§8.2, §18.1, proof of Lemma 11.4), Lemma 8.17, Lemma 8.19,
Lemma 8.18, Lemma 8.20, Lemma 13.10, Lemma 13.5, Lemma 11.4, Lemma 18.5, Proposition 11.5,
Proposition 13.2. All need (8.7) in both orientations with the explicit numerical constants.

Not vacuous: `QD/Defs/M4/Examples.lean` exhibits the tests and basic bounds; for `G` near `msc(z) Id` with `L` large the tests hold.

Words of the paper's proof: (8.15); the fourth-power test with (8.14); (8.19); `S Im g_{s₀} ≥ R⁻¹`;
Lemma 8.15; `𝖿 ≥ (L/2)^{10⁻⁴}`; `υ𝖿 = L^{-0.04+10⁻⁴}`; `h_d ≤ C_dJ^{10⁻⁸}h`; Lemma 8.14. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ), ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s₀ sIn sFin s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → sFin ≤ 1 → (η = 0 → sFin < 1) → sIn ≤ s → s ≤ sFin →
  ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ (cont : Bool) (J : ℝ) (fc : List ℝ) (qmax : ℕ),
    let further : List (ℕ × ℝ) := fo.zip fc
    fc.length = fo.length →
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ M3.lengthR L ν₀ ∧ qpol = 10 ^ 9 ∧ IsRangeOne H' ∧ 1 ≤ qstar ∧
      1 ≤ Cd ∧ ∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) →
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ sFin < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax) →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent H' S s z g
    let hf : ℝ → ℝ := fun t => heightLength (1 - t) η
    let htf : ℝ → ℝ := fun t => if cont then hf t else heightLength (1 - t) 0
    let h := hf s
    let ht := htf s
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    let hd := hdf s
    let ff : ℝ → ℝ := fun t => if cont then M4.fCont (hf t) else M4.fJump L
    let fF := ff s
    let υ := if cont then M4.upsilonCont R hd h else M4.upsilonJump L
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let Fams : Set (Option (ℕ × ℝ)) := {F | F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')}
    let γf : Option (ℕ × ℝ) → ℝ → ℕ → ℝ := fun F t => match F with
      | none => if cont then M3.familyDenominators (hdf t) else M3.jumpDenominators L (htf t) qstar
      | some F' => M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf t) hJ)
    let ordOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => qstar
      | some F' => F'.1
    let topOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => if cont then qstar else qmax
      | some F' => F'.1
    let W := M4.weightField S g₀
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    let p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Λ → (Fin M → ℂ) → Λ → ℝ := M3.columnWeight
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    basic → tests →
    -- (8.7)
    (∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ topOf F →
        ∑ x, p G' x₀ ψ x ≤ 2 * R * h ^ 2 * U x₀ ψ ∧ √(∑ x, p G' x₀ ψ x ^ 2) ≤ υ * h ∧ υ * fF ≤ 1 ∧
        matOpNorm (orbDisplaceNorm (γf F s) k G') ≤ 28 * R * fF * h ^ 2 ∧
        matOpNorm (siteProj M x₀ * orbDisplaceNorm (γf F s) k G') +
          matOpNorm (orbDisplaceNorm (γf F s) k G' * siteProj M x₀) ≤ 5 * R ^ 2 * h) ∧
    -- (8.8) in the cases (a)-(c)
    ∀ Cw : ℝ, (if cont then M4.SharpCaseCont s η J Cd Cw n S g₀ else Cw = 0) →
      ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ ordOf F →
        ∑ x, W x * p (orbDisplaceNorm (γf F s) k G') x₀ ψ x ≤
          12 * (1 + Cw) * ((ht ^ 2) ^ (1 - (multiIndexAbs k : ℝ) / ordOf F) * (h ^ 2) ^ ((multiIndexAbs k : ℝ) / ordOf F)) * U x₀ ψ

end QD.Orbitalbounds
