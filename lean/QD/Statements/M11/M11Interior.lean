module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Forms
public import QD.Defs.M10.Coupling
public import QD.Defs.Setting.Inputs

/-!
# Lemma 16.7 (Comparison in the interior): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.M11Interior

/-- **Lemma 16.7** (setting §16, §16.1, §16.4; proof Lemma 16.7).

Clause map (paper clause; Lean form; difference and reason):

* Setting (§16.2): the law of `c` does not occur (binders `μ, R_dep` dropped); "given the
  conductances satisfying (C3)": a deterministic field `cf` with (C3) and the Brownian family `W` (conditional probability given
  `c` is the probability over `W`); the cube input at `s_J` is `H' = QD.hermitianBM (walkMatrix cf Λ) W s_J` and the inputs of the
  stationary objects are `(cf, W(s_J)/√s_J)` (proof of Proposition 16.1). `E ∈ I` fixed, `J = J_j`, `J^{200} ≤ r ≤ J^{200B}`, `Λ`
  of side `⌈r⁴⌉`
  centred within one site of `0` (`QD.IsCubeCenteredNear 0`). `sol` any choice of upper solutions at `(s_J, E + iJ^{-10})`.
* Run parameters: the prefix of Theorem 3.3 through L1 item 15, as in `QD.M11Form` (`C_pr, C_bulk`, `p`, `C_emp`,
  `C_G`, with existential thresholds), placed after `c_*` and `I`. "Lemma 16.5 applies": the cube input is `Good` at these
  parameters for a datum `(Λ, E, 𝒢, ∅)` with error bounds `a ≤ M^{-0.45}`, `e ≤ M^{-0.41}` (the hypotheses of `QD.M11Form`).
* Constants: `∃ C` (structural) before `D`; `∀ D > 0, ∃ M₀
  C_D, ∀ M ≥ M₀`, uniformly in the field, `E`, `j`, `r`.
* "the real branch exists": `∃ g`, `QD.IsPositiveBranch H' S s_J E g`; the remaining clauses hold for every such `g` (unique).
* (16.19): `|⟨p', (B^Λ - B_J)p⟩| ≤ CJ^{-3}‖p'‖‖p‖` for every `p'` on the cube (supported in `Λ`; `‖p'‖` over its
  components) and every finitely supported `p` whose support is at `|·|_∞`-distance `≥ J^{102}` from the complement of `Λ` (§16.4
  "We identify the location of an edge with its initial vertex and extend cube fields by zero"); `B^Λ = QD.cubeB` at the positive
  branch, `B_J = QD.statFormB` at the inputs. `|ϖ_x - ϖ_J(x)| ≤ CJ^{-3}` for `x ∈ Λ` at distance `≥ J^{102}`, with `ϖ = Tᵗ𝟙` on
  the cube (`QD.transposeSum`, sliding average of radius `ℓ_J`) and `ϖ_J = QD.auxMass`.

Satisfiable: as for `QD.M10Strip` (Brownian families, admissible laws).

Uses: Proposition 16.3 (replacing `B^Λ` by `B_J` and `ϖ` by `ϖ_J` in the interior).

Words of the paper's proof: auxiliary cubes agree in the interior; common parameter `E + iJ^{-10}`; Theorem 3.3 with one
grid per cube and `Z = {E+iJ^{-10}}`, `90D_0 > k + 200BD + 1`; (14.1); block tail of Proposition 15.1; Proposition 12.1 at
`h_* = J`; Lemma 14.2; local contraction of the trace equations; (16.14); `CJ^{-4}` for a retained block. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ lo hi : ℝ, -2 < lo → lo ≤ hi → hi < 2 →
  -- L0 (Theorem 3.3 prefix)
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let q₀ := p.q₀
  let B := p.B
  let γ₃ := p.γ₃
  -- L1 item 15 (Theorem 3.3 prefix)
  ∃ CG₀ : ℝ, ∀ CG : ℝ, CG₀ ≤ CG →
  ∃ C : ℝ, ∀ D : ℝ, 0 < D → ∃ (M₀ : ℕ) (CD : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (r : ℝ),
    let J := lengthJ M B j
    J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) →
  ∀ (a₀ : Site), IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ (cube a₀ ⌈r ^ 4⌉₊) →
  ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    let n := ⌈r ^ 4⌉₊
    let Λ := cube a₀ n
    let S := walkMatrix cf Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal
    let far : Site → Prop := fun x => x ∈ Λ ∧ ∀ y : Site, y ∉ Λ → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)
    let cubeNorm : EdgeScalarField Site → ℝ := fun p =>
      √(∑ x ∈ Λ, (p x none ^ 2 + ∑ i : Fin 3, if x + coordVec i ∈ Λ then p x (some i) ^ 2 else 0))
    P {ω | ¬ (
      let H' := hermitianBM S W sJ ω
      let inp : Input M := (cf, fun ι => W ι sJ ω / √(sJ : ℝ))
      (∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g) ∧
      (∃ (𝒢 : Finpartition Λ) (a e : ℝ), 0 ≤ a ∧ a ≤ (M : ℝ) ^ (-(0.45 : ℝ)) ∧ 0 ≤ e ∧ e ≤ (M : ℝ) ^ (-(0.41 : ℝ)) ∧
        IsDatumAtLevel (Set.Icc lo hi) M B Cbulk j Λ n E 𝒢 [] ∧ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG cf j E 𝒢 [] a e H') ∧
      ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
        (∀ p p' : EdgeScalarField Site, (∀ x c, p x c ≠ 0 → far x) → (∀ x c, p' x c ≠ 0 → x ∈ Λ) →
          |cubeB cf a₀ n J E H' g p' p - statFormB sol E J inp p' p| ≤
            C * J ^ (-3 : ℝ) * cubeNorm p' * √(∑ᶠ x : Site, ∑ c, p x c ^ 2)) ∧
        ∀ x : Λ, far x.1 →
          |(transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E))) x).re -
            auxMass sol E J inp x.1| ≤ C * J ^ (-3 : ℝ))} ≤
      ENNReal.ofReal (CD * r ^ (-D))

end QD.M11Interior
