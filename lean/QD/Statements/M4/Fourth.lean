module

public import QD.Defs.M4.Bounds
public import QD.Defs.M4.Setting
public import QD.Defs.M2.Ito
public import QD.Defs.M2.ItoIntegral

/-!
# Lemma 8.17: the exact statement

 .
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.Fourth

/-- **Lemma 8.17** (setting §8.5; proof Lemma 8.17).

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

Hypotheses (§8.5, "They hold in the setting … under (P1)–(P3), with constants `C_w, C_cor ≥ 1` …, with `C_d ≥ 100` for
the continuation and `ε₂` smaller than the constant of Section 8.3, at times `s < s_ex` between two inserted corrections";
"At these times the basic bounds, the conditions of the evolution with `ε₂` and the orbital tests hold"): pointwise at `s`,
`basic`, `QD.M4.EvolutionCore` with `ε₂` and `m = m_sc(z)` (`m(E + i0)` at `η = 0`), the moment condition (8.10)
(`QD.M4.MomentHyp`) for the continuation and (8.11) (`QD.M4.JumpWeightedHyp`) with jumps (the rest of Definition 8.9),
the tests with `θ = 1`, and (P1) (`QD.M4.PersistP1`) with `C_d ≥ 100` for the continuation. (P2) and (P3) concern the inserted
corrections and the whole path; they are not used at a fixed time between corrections and are omitted (the lemma is stronger).
"For every site, orientation, unit vector, family, tested multi-index `k` and box": `∀ F ∈ Fams, ∀ k, tk F k` (`|k| = q` for the
continuation, `q_* ≤ |k| ≤ q_max` with jumps), `adj : Bool` (`G' = G` or `G^*`).

Form of (8.24) (§8.5, pointwise): the quantity is `Y = Φ(G')/Ξ(s)` with `Φ` a function of the entries of `G'` not
depending on the denominators and `Ξ` the normalization as a function of time. The coefficients of `G'` are those of (6.5)
(`QD.resolventNoise`, `QD.resolventDrift`, all roots), conjugate-transposed in the orientation `G^*`. Then
`Y_d = (DΦ(G')[𝒲'] + ½∑_ι D²Φ(G')[G'_ι, G'_ι])/Ξ(s)` (Itô's formula with `fderiv`, the pattern of `QD.M2Cancellation.Stmt`) and
`d⟨Y_m⟩/ds = ∑_ι (DΦ(G')[G'_ι])²/Ξ(s)²`; `Φ` is asserted twice differentiable at `G'` so that `fderiv` is not a junk zero. The rate
`(log Ξ)' ≥ r` holds almost everywhere (`h_d` is a maximum, §8.5) and is stated integrated: `∫_{t₁}^{t₂} r ≤ log Ξ(t₂) - log Ξ(t₁)`
on `[s_in, s_fin]`, with `Ξ > 0` there.

Constants: `C`, `ε₂₀` depend on `I, c_*`; `C_q` on the order; "for `L` larger than a constant depending
on `I, c_*, q_pol, C_w, C_cor` and the tested families, their orders and constants": `∀ C_w ∀ q_pol q_* C_d fo fc ∃ L₀` (`C_cor`
does not enter pointwise).

Clause map (paper clause; Lean form; difference and reason):
* "`Y = ∑ₓpₓ²/𝗐`, so that `Ξ = 𝗐`": `Φ(Z) = ∑ₓ pₓ(Z)²` (`QD.M3.columnWeight` at `(x₀, ψ)`), `Ξ(t) = 𝗐(t)` (`h_dU(ψ)²` or
  `L^{-0.08}h(t)²`), for every site `x₀` and unit vector `ψ`; the family and `k` quantifiers are vacuous here (kept for the common
  form).
* "`(log Ξ)' ≥ (3/8)h²`": integrated rate.
* "`Y_d ≤ Cε₂h² + C(1 + C_w)(h_d/h)^{-2/5}h² + CR^{155}υ^{1/2}h²`, the middle term only for the continuation": `if cont`.
* "`d⟨Y_m⟩ ≤ CRM⁻¹υ^{1/2}h² ds`".

Uses: Proposition 8.11 (Steps on the fourth-power test ). Not vacuous: the hypotheses hold at `G = G₀` near `m_sc Id` for
large `L` (Examples of `QD/Defs/M4`).

Words of the paper's proof: `u₀ = GP_{x₀}ψ`, `u₁ = ∑ₓpₓPₓu₀`; Itô's formula for `∑ pₓ²`; Cauchy–Schwarz; (6.18) with
`Z = u₀u₀^*`; the walk bound and `‖X⁺ - K⁺‖ ≤ ε₂h²`; (8.17), (8.15); Hölder `(4, 4/3)` with the fourth-power test at
other sites; (8.26); (8.12); (8.14); rank-one (6.18); `(X⁺)ᵗ` in the reverse orientation. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ (C ε₂₀ : ℝ) (Cq : ℕ → ℝ), 0 < C ∧ 0 < ε₂₀ ∧ (∀ q, 0 < Cq q) ∧
  ∀ Cw : ℝ, 1 ≤ Cw →
  ∀ (qpol qstar : ℕ) (Cd : ℝ) (fo : List ℕ) (fc : List ℝ), ∃ L₀ : ℝ, 2 ≤ L₀ ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ s₀ sIn sFin s : ℝ, 1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → sFin ≤ 1 → (η = 0 → sFin < 1) → sIn ≤ s → s ≤ sFin →
  ∀ (H₀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ g : Λ → ℂ), H₀.IsHermitian → H'.IsHermitian →
    M4.IsStabilityBranch H₀ (walkMatrix c Λ) s₀ ⟨E, η⟩ g₀ → M4.IsStabilityBranch H' (walkMatrix c Λ) s ⟨E, η⟩ g →
  ∀ (cont : Bool) (J : ℝ) (qmax : ℕ),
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
    let h := hf s
    let hJ := hf (timeOf J)
    let hdf : ℝ → ℝ := fun t => M3.familyLength Cd M3.baseLengthExp J (hf t) hJ
    let hd := hdf s
    let wf : ℝ → ℝ → ℝ := fun t U => if cont then M4.wCont (hdf t) U else M4.wJump L (hf t)
    let υ := if cont then M4.upsilonCont R hd h else M4.upsilonJump L
    -- the families: `none` is the base family (or the family with jumps), `some F` a further family `(order, C_fam)`
    let Fams : Set (Option (ℕ × ℝ)) := {F | F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')}
    let ordOf : Option (ℕ × ℝ) → ℕ := fun F => match F with
      | none => qstar
      | some F' => F'.1
    -- the multi-indices tested by a family: `|k| = q` for the continuation, `q_* ≤ |k| ≤ q_max` with jumps
    let tk : Option (ℕ × ℝ) → (Fin 3 → ℕ) → Prop := fun F k =>
      if cont then multiIndexAbs k = ordOf F else qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax
    let U : Λ → (Fin M → ℂ) → ℝ := M4.testU G₀
    let tests : Prop := if cont then M4.ContinuationTests 1 S g₀ G₀ G n J η s sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ G L η s qpol qstar qmax
    let basic : Prop := M4.BasicBounds n L R h G₀ G ∧ (cont = true → M4.OffDiagonalBound R H')
    ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    (cont = true → M4.PersistP1 η J Cd Cw n S g₀ ∧ 100 ≤ Cd) →
    basic → M4.EvolutionCore S s η m n R ε₂ G g → (cont = true → M4.MomentHyp S s η m G) →
    (cont = false → M4.JumpWeightedHyp S L s η qstar g₀ G) → tests →
    ∀ F ∈ Fams, ∀ k : Fin 3 → ℕ, tk F k → ∀ adj : Bool,
    -- the orientation, and the coefficients of (6.5) (`dG = ∑_ι G'_ι dW_ι + 𝒲 ds`) in it
    let ori : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun Z => if adj then Zᴴ else Z
    let G' := ori G
    let Nf : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι => ori (resolventNoise S s G ι)
    let Df := ori (resolventDrift S s G)
    ∀ (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
    let Ξ : ℝ → ℝ := fun t => wf t (U x₀ ψ)
    let DΦ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fderiv ℝ (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ => ∑ x, M3.columnWeight (Matrix.of Z) x₀ ψ x ^ 2) (Matrix.of.symm G')
    let itoDrift : ℝ := DΦ (Matrix.of.symm Df) +
      (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ => ∑ x, M3.columnWeight (Matrix.of Z) x₀ ψ x ^ 2)) (Matrix.of.symm G') (Matrix.of.symm (Nf ι)) (Matrix.of.symm (Nf ι))
    let itoBracket : ℝ := ∑ ι, DΦ (Matrix.of.symm (Nf ι)) ^ 2
    ContDiffAt ℝ 2 (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ => ∑ x, M3.columnWeight (Matrix.of Z) x₀ ψ x ^ 2) (Matrix.of.symm G') ∧
      -- the damping rate, integrated
      (∀ t, sIn ≤ t → t ≤ sFin → 0 < Ξ t) ∧
      (∀ t₁ t₂, sIn ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun t => 3 / 8 * hf t ^ 2) volume t₁ t₂ ∧
        ∫ t in t₁..t₂, 3 / 8 * hf t ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      itoDrift / Ξ s ≤ C * ε₂ * h ^ 2 + (if cont then C * (1 + Cw) * (hd / h) ^ (-(2 / 5 : ℝ)) * h ^ 2 else 0) +
        C * R ^ 155 * υ ^ (1 / 2 : ℝ) * h ^ 2 ∧
      itoBracket / Ξ s ^ 2 ≤ C * R * (M : ℝ)⁻¹ * υ ^ (1 / 2 : ℝ) * h ^ 2

end QD.Fourth
