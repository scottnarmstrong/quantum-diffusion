module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Lemma 8.15: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.Operator

/-- **Lemma 8.15** (proof §8.4).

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

Constants: the absolute `c` of (8.23) first (`∃ cC`); `C_q` depends on
`I, c_*` and the order `q` of the family (`∃ Cq : ℕ → ℝ` after `I`); "let `L` be larger than a constant depending on `I`, `c_*`,
`q_pol` and the orders of the families": `∀ q_pol q_* fo ∃ L₀`, and `C_d`, `C_fam`, `q_max` after it (uniform in them).

Clause map (paper clause; Lean form; difference and reason):
* "Assume the basic bounds and the orbital tests at time `s`": `basic → tests`.
* "For a family of order `q` and `|k| ≤ q`, and for `(P, P')` equal to `(P_{Λ'}, Id)` or `(Id, P_{Λ'})` with `Λ' ∈ 𝒦(h₀)`":
  (8.22), `‖PΦ_kP'‖_{2q_pol} ≤ C_q𝖿^{0.1+0.9|k|/q}h²` (unnormalized Schatten norm `QD.schattenNorm (2q_pol)`),
  `‖Φ_k‖ ≤ C_q𝖿^{0.1+0.9|k|/q}h²`, `Φ_k = QD.M4.weightedDisplaced`; both orientations (the tests are imposed in both).
* "At the tested orders, `‖Φ_k‖ ≤ 28𝖿h²`": `|k| = q` for every family, and with jumps every tested order `q_* ≤ |k| ≤ q_max`
  (Definition 7.4; proof: "At the tested orders with jumps the Schatten test is global", used by Proposition 8.8 at all of them).
* (8.23) "For the continuation, if `h₀ ≤ h ≤ 2h₀`": `‖G_{xy}‖ ≤ 3Rh²exp(-c|x - y|_∞/(R³h²))`; the condition holds for the
  start `h₀` of the doubling interval containing `s` (`QD.M4.doublingStart`), so it is not repeated.
* `‖G‖ ≤ (10/9)Rh²` under the basic bounds alone (reused by Lemma 8.17).

Uses: Proposition 8.8, Lemma 8.17 (`‖G‖ ≤ (10/9)Rh²`), Lemma 8.18 ((8.22), (8.23)).

Not vacuous: as for `QD.Orbitalbounds.Stmt`.

Words of the paper's proof: (8.18); `η + τS Im g ≥ (9/10)R⁻¹h⁻²`; range one of `H'_s`, (8.4), (6.32);
(8.6); the Schatten test; (6.14); near and far parts; Schur's test over 27 boxes; `𝖿 ≥ 28`. -/
def Stmt : Prop :=
  ∃ cC : ℝ, 0 < cC ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ Cq : ℕ → ℝ, (∀ q, 0 < Cq q) ∧
  ∀ (qpol qstar : ℕ) (fo : List ℕ), ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s₀ sIn sFin s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → sFin ≤ 1 → (η = 0 → sFin < 1) → sIn ≤ s → s ≤ sFin →
  ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ (cont : Bool) (J : ℝ) (fc : List ℝ) (qmax : ℕ) (Cd : ℝ),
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
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    let ff : ℝ → ℝ := fun t => if cont then M4.fCont (hf t) else M4.fJump L
    let fF := ff s
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let Fams : Set (Option (ℕ × ℝ)) := {F | F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')}
    let γf : Option (ℕ × ℝ) → ℝ → ℕ → ℝ := fun F t => match F with
      | none => if cont then M3.familyDenominators (hdf t) else M3.jumpDenominators L (htf t) qstar
      | some F' => M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf t) hJ)
    let ordOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => qstar
      | some F' => F'.1
    let h₀ := M4.doublingStart (hf sIn) (hf sFin) h
    let 𝒦 : Set (Finset (Fin 3 → ℤ)) := if cont then {Λ' | M4.IsContinuationBox Λ n h₀ Λ'} else {Λ}
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    -- `‖G‖ ≤ (10/9)Rh²` under the basic bounds alone
    (M4.BasicBounds n L R h G₀ G → matOpNorm G ≤ 10 / 9 * R * h ^ 2) ∧
    (basic → tests →
      (∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ ordOf F →
        let Φ := M4.weightedDisplaced S g₀ (γf F s) k G'
        let bd := Cq (ordOf F) * fF ^ (1 / 10 + 9 / 10 * (multiIndexAbs k : ℝ) / ordOf F) * h ^ 2
        (∀ Λ' ∈ 𝒦, schattenNorm (2 * qpol) (orbProjSet M Λ' * Φ) ≤ bd ∧ schattenNorm (2 * qpol) (Φ * orbProjSet M Λ') ≤ bd) ∧
        matOpNorm Φ ≤ bd ∧ (multiIndexAbs k = ordOf F → matOpNorm Φ ≤ 28 * fF * h ^ 2)) ∧
      -- with jumps, every tested order `q_* ≤ |k| ≤ q_max`
      (cont = false → ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ k : Fin 3 → ℕ,
        qstar ≤ multiIndexAbs k → multiIndexAbs k ≤ qmax →
        matOpNorm (M4.weightedDisplaced S g₀ (γf none s) k G') ≤ 28 * fF * h ^ 2) ∧
      -- (8.23)
      (cont = true → ∀ x y : Λ,
        matOpNorm (block G x y) ≤ 3 * R * h ^ 2 * Real.exp (-(cC * supDist x.1 y.1 / (R ^ 3 * h ^ 2)))))

end QD.Operator
