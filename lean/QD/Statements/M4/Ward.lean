module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Lemma 8.12: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.Ward

/-- **Lemma 8.12**.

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

Constants: `C` (in (8.17)) depends on `I, c_*` (`∃ C` after `I`); no largeness of `L` is required (`L ≥ 2`).

Clause map (paper clause; Lean form; difference and reason):
* "Assume (8.3) at time `s`": `basic` only.
* (8.15), "for every site `x₀`, unit vector `ψ` and orientation": `∑ₓ(η + τ(S Im g)ₓ)pₓ = ⟨ψ, Im G_{x₀x₀}ψ⟩ ≤ (11/10)U(ψ)`,
  `∑ₓpₓ ≤ 2Rh²U(ψ)`; in the orientation `G^*` the identity has the same right side `⟨ψ, Im G_{x₀x₀}ψ⟩` (the second form of
  (8.18)), so `block G` is written.
* (8.16) "in each of the cases (a)–(c), if in (c) the column tests of the base family and the fourth-power test at
  `(x₀, ψ)` hold": case hypothesis as in `QD.Orbitalbounds.Stmt`; in case (c) (`cont`, `τ < η`) the column tests at every `|k| = q_*`
  of the base family and the fourth-power test at `(x₀, ψ)` in the orientation `G'`; conclusion `∑ₓ(S Im g_{s₀})ₓpₓ ≤ 4(1 + C_w)h̃²U(ψ)`.
* (8.17) "For the continuation, if the orbital tests and the first bound of (8.5) hold": `cont`, `C_w ≥ 1`
  (Definition 8.7), `tests`, and the mean of `(S Im g_{s₀})^{-1000}` over every box `Q ⊆ Λ` of sides `≥ min(n, J)` is
  `≤ C_w`; conclusion `∑ₓpₓ ≤ C(1 + C_w)(h_d/h)^{1/10}h²U(ψ)`.
* (8.18) `Im G = G^* diag(η𝟙 + τS Im g) G = G diag(η𝟙 + τS Im g) G^*` and
  `η + τ(S Im g)ₓ ≥ (9/10)R⁻¹h⁻²` (used by Lemma 8.15, Lemma 13.4, Lemma 13.9, Lemma 13.10 proof of Lemma 13.9, proof of Proposition
  13.2).

Uses: Proposition 8.8, Lemma 8.13, Lemma 8.14, Lemma 8.15, Lemma 8.17, Lemma 8.19, Lemma 13.4, Lemma 13.9, Lemma 13.10,
Proposition 13.2, proof of Lemma 11.2 ("the matrix Ward identity").

Not vacuous: `basic` holds at `G = G₀ = msc(z) Id` for `R ≥ 2`; the identity is exact.

Words of the paper's proof: `G⁻¹ - (G^*)⁻¹ = -2i diag(η𝟙 + τS Im g)`; the `(x₀, x₀)` block against `ψ`; `Im g ≥ (1 - 1/(10R)) Im g_{s₀}`;
`τ = h̃⁻²` with jumps, `τ⁻¹ ≤ 2h²` for `τ ≥ η`; case (c): `h_d = C_dh`, the split into a bounded part, the excess (Cauchy–Schwarz,
(8.5), fourth-power test) and the far region (column tests at `q_*eᵢ`); dyadic shells for (8.17). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ),
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, 2 ≤ L →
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
    let wf : ℝ → ℝ → ℝ := fun t U => if cont then M4.wCont (hdf t) U else M4.wJump L (hf t)
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let γf : Option (ℕ × ℝ) → ℝ → ℕ → ℝ := fun F t => match F with
      | none => if cont then M3.familyDenominators (hdf t) else M3.jumpDenominators L (htf t) qstar
      | some F' => M3.familyDenominators (M3.familyLength F'.2 M3.furtherLengthExp J (hf t) hJ)
    let W := M4.weightField S g₀
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    let p : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Λ → (Fin M → ℂ) → Λ → ℝ := M3.columnWeight
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    let D : Λ → ℝ := fun x => η + (1 - s) * (S *ᵥ fun y => (g y).im) x
    basic →
    -- (8.18) and `η + τ S Im g ≥ (9/10)R⁻¹h⁻²`
    (matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G ∧ matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ ∧
      ∀ x, 9 / 10 * R⁻¹ * (h ^ 2)⁻¹ ≤ D x) ∧
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
      -- (8.15)
      (∑ x, D x * p G' x₀ ψ x = (star ψ ⬝ᵥ (matImPart (block G x₀ x₀) *ᵥ ψ)).re ∧
        (star ψ ⬝ᵥ (matImPart (block G x₀ x₀) *ᵥ ψ)).re ≤ 11 / 10 * U x₀ ψ ∧
        ∑ x, p G' x₀ ψ x ≤ 2 * R * h ^ 2 * U x₀ ψ) ∧
      -- (8.16) in the cases (a)-(c)
      (∀ Cw : ℝ, (if cont then M4.SharpCaseCont s η J Cd Cw n S g₀ else Cw = 0) →
        (cont = true → 1 - s < η →
          (∀ k : Fin 3 → ℕ, multiIndexAbs k = qstar →
            M4.ColumnTest 1 h S g₀ G₀ (orbDisplaceNorm (γf none s) k G') x₀ ψ) ∧
          M4.FourthPowerTest 1 (wf s (U x₀ ψ)) G' x₀ ψ) →
        ∑ x, W x * p G' x₀ ψ x ≤ 4 * (1 + Cw) * ht ^ 2 * U x₀ ψ) ∧
      -- (8.17) for the continuation
      (cont = true → ∀ Cw : ℝ, 1 ≤ Cw → tests →
        (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (min (n : ℝ) J) Q → boxMean Q (fun x => (W x)⁻¹ ^ 1000) ≤ Cw) →
        ∑ x, p G' x₀ ψ x ≤ C * (1 + Cw) * (hd / h) ^ (1 / 10 : ℝ) * h ^ 2 * U x₀ ψ)

end QD.Ward
