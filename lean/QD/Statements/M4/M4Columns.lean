module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting

/-!
# Lemma 8.13: the exact statement

 .
-/

@[expose] public section

open scoped Matrix ComplexOrder NNReal

namespace QD.M4Columns

/-- **Lemma 8.13** (`ϑ_k` at §8.4; proof Lemma 8.13). Named `M4Columns`
because `QD.Columns` is Proposition 11.7 (§11).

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

Clause map (paper clause; Lean form; difference and reason):
* "Assume (8.3) and the orbital tests at time `s`": `basic → tests`.
* "For every family, site `x₀`, unit vector `ψ`, orientation and multi-index `k` with `|k|` at most the largest tested order of the
  family": `∀ F ∈ Fams`, `G' ∈ {G, G^*}`, `|k| ≤ topOf F`.
* (8.19): `∑ₓ(S Im g_{s₀})ₓp^{(k)}ₓ ≤ 6R²h²U(ψ)`, `‖P_{x₀}G^{(k)}‖ + ‖G^{(k)}P_{x₀}‖ ≤ 5R²h`,
  `‖p^{(k)}‖₂ ≤ 5R²hυ^{1-ϑ_k}𝖻^{ϑ_k}` with `ϑ_k = min(|k|/q, 1)` (`QD.M4.thetaIndex`, `q = ordOf F`).
* (8.20) for every nonnegative weight `μ` on the sector `𝒜ᵢ = {x : |xᵢ - x₀ᵢ| = |x - x₀|_∞}`, for
  `0 < |k| < q` and denominators with `γ_j = γ₁^j` (`j ≤ q`), `ϑ = |k|/q`:
  `∑_{x∈𝒜ᵢ} μₓ|(x - x₀)^k|²/γ_{|k|}² ≤ (∑ₓ μₓ)^{1-ϑ}(∑ₓ μₓ(xᵢ - x₀ᵢ)^{2q}/γ_q²)^ϑ` (used by Lemma 8.14 and §13.5; for
  `μ = (S Im g_{s₀})p` it is the paper's display, since `p^{(k)}ₓ = |(x - x₀)^k|²γ_{|k|}⁻²pₓ`).

Uses: Proposition 8.8, Lemma 8.14, Lemma 8.18, Lemma 8.19, Lemma 8.20 (all through (8.19)) ((8.20)).

Not vacuous: as for `QD.Orbitalbounds.Stmt`.

Words of the paper's proof: sectors `𝒜ᵢ`; `γ_{|k|} = γ_q^ϑ`; Hölder for the measure `(S Im g_{s₀})ₓpₓ`; the column test at `qeᵢ`;
(8.15); `(G^{(k)})^* = (-1)^{|k|}(G^*)^{(k)}`; the block test; the fourth-power test and (8.14). -/
def Stmt : Prop :=
  -- (8.20) for a general nonnegative weight
  (∀ (Λ : Finset (Fin 3 → ℤ)) (μ : Λ → ℝ) (γ : ℕ → ℝ) (q : ℕ) (x₀ : Λ) (k : Fin 3 → ℕ) (i : Fin 3),
    (∀ x, 0 ≤ μ x) → 0 < γ 1 → (∀ j ≤ q, γ j = γ 1 ^ j) → 0 < multiIndexAbs k → multiIndexAbs k < q →
    let ϑ : ℝ := (multiIndexAbs k : ℝ) / q
    ∑ x ∈ Finset.univ.filter (fun x : Λ => (x.1 i - x₀.1 i).natAbs = supDist x.1 x₀.1),
        μ x * ((displacementMonomial k (x.1 - x₀.1) : ℝ) ^ 2 / γ (multiIndexAbs k) ^ 2) ≤
      (∑ x, μ x) ^ (1 - ϑ) * (∑ x, μ x * (((x.1 i - x₀.1 i : ℤ) : ℝ) ^ (2 * q) / γ q ^ 2)) ^ ϑ) ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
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
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    let hd := hdf s
    let bf : ℝ → ℝ := fun t => if cont then M4.bCont J (hf t) else M4.bJump L
    let bb := bf s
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
    ∀ F ∈ Fams, ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
    ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ topOf F →
      let Gk := orbDisplaceNorm (γf F s) k G'
      let ϑ := M4.thetaIndex (ordOf F) k
      ∑ x, W x * p Gk x₀ ψ x ≤ 6 * R ^ 2 * h ^ 2 * U x₀ ψ ∧
      matOpNorm (siteProj M x₀ * Gk) + matOpNorm (Gk * siteProj M x₀) ≤ 5 * R ^ 2 * h ∧
      √(∑ x, p Gk x₀ ψ x ^ 2) ≤ 5 * R ^ 2 * h * υ ^ (1 - ϑ) * bb ^ ϑ

end QD.M4Columns
