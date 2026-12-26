module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Coefficients
public import QD.Defs.M11.Response
public import QD.Defs.M10.Coupling

/-!
# Proposition 16.3 (Homogenized response): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Matrix ComplexConjugate

namespace QD.PHomresp

/-- **Proposition 16.3**, §16.1 (setting §16; proof Proposition 16.3).

Clause map (paper clause; Lean form; difference and reason):

* Setting (§16.2): `IsAdmissibleLaw μ c_* R_dep`; a random field `cr` of law `μ`, `ℱ₀`-measurable, and a Brownian family `W`
  (independent of `c`); the cube input at `s_J` is `H' = QD.hermitianBM (walkMatrix cr Λ) W s_J`. "for every fixed `E ∈ I`", `J =
  J_j`, "`r` in the window" `J^{200} ≤ r ≤ J^{200B}`, `Λ` of side `⌈r⁴⌉` centred within one site of `0`. `(a_J, ρ_J)` as in
  `QD.PHomog`. The Theorem 3.3 prefix restricted to the L1 block (`p.B`), before the law.
* Constants: "Fix `c_0 > 0`. There exist `ν_h, c > 0`": `∀ c₀ > 0, ∃ ν_h c > 0`; "The
  exponents are uniform in the level, the fixed energy and the law with the given `c_*` and `R_dep`": `ν_h, c` are chosen before
  the law `μ` (after `c_*, I` and the L1 prefix); "The constants … may depend on `c_0`": `∃ C` after them and before
  the law; then `∀ R_dep`, `∀ D > 0, ∃ M₀ C_D`, `∀ μ` admissible, `∀ M ≥ M₀`. The
  exponents and `C` do not depend on `R_dep` (only thresholds do; `c_st` and `C'` are uniform).
* "outside an event of probability at most `C_Dr^{-D}`": outer probability of the complement. On the event: "the real branch
  exists" (`∃ g`, positive branch at `E`); for every such `g` (unique) the real objects `υ, T, ϖ, 𝒞_s` of (16.1),
  (16.2) are defined: the inverse in (16.2) exists (added: `𝒞` presupposes it); and "simultaneously for `|ζ| ≤
  J^{ν_h}`, `Re ζ ≥ c_0J^{-ν_h}` and smooth tests `f, f_2` with support radii and `C^{12}` norms at most `J^{ν_h}`"
  (`QD.IsTestFunctionWithin`): "The cube equation has a unique solution" (`∃! u`, `QD.IsCubeResponse r τ 𝒞_s T ζ f u`), and for it
  and every decaying solution `ū` (`QD.IsDecayingSolution a_J ρ_J ζ f`): `‖u - ū_r‖_{(r)} + ‖Tu - υū_r‖_{(r)} ≤ CJ^{-c}`,
  `|r^{-3}∑_{x∈Λ}ϖ_x(f_2ū)_r(x) - ρ_J∫f_2ū| ≤ CJ^{-c}`, "also with `υ` in place of `ϖ`".

Satisfiable: admissible laws and Brownian families exist.

Uses: Proposition 17.1 (at `ζ = r²Δ/v_*`).

Words of the paper's proof: weak equation (16.16); Lemma 16.7; correctors and averages (Lemma 16.9,
Lemma 16.10); two-scale expansion; (16.32); coercivity (16.18); Proposition 16.2; Lemma 16.5; (16.12). -/
def Stmt : Prop :=
  ∀ (cstar : ℝ) (lo hi : ℝ), -2 < lo → lo ≤ hi → hi < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∀ c₀ : ℝ, 0 < c₀ → ∃ νh c : ℝ, 0 < νh ∧ 0 < c ∧
  ∃ C : ℝ, ∀ Rdep : ℕ, ∀ D : ℝ, 0 < D → ∃ (M₀ : ℕ) (CD : ℝ),
  ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep → ∀ M : ℕ, M₀ ≤ M →
  ∀ E ∈ Set.Icc lo hi, ∀ (j : ℕ) (r : ℝ) (a₀ : Site),
    let J := lengthJ M B j
    let n := ⌈r ^ 4⌉₊
    let Λ := cube a₀ n
    J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) → IsCubeCenteredNear 0 n Λ →
  ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μ) sol E J A →
    let ρJ := massJ (inputLaw μ) sol E J
    let vs := vStarReal E
    let τ := tauOf J
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (cr : Ω → Cond),
    IsBrownianFamily P ℱ W → Measurable[ℱ 0] cr → P.map cr = μ →
    P {ω | ¬ (
      let S := walkMatrix (cr ω) Λ
      let H' := hermitianBM S W (timeOf J).toNNReal ω
      (∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g) ∧
      ∀ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g →
        let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
        let 𝒬 := slidingAverage Λ (ellOf J)
        let υ := massRatio g vs
        let T := slidingTransform 𝒬 υ
        let ϖ := transposeSum T
        let Cs := symPart (slidingComparison S 𝒬 τ vs g G)
        IsUnit (1 + (τ : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) ∧
        ∀ (ζ : ℂ) (f f₂ : EuclideanSpace ℝ (Fin 3) → ℂ), ‖ζ‖ ≤ J ^ νh → c₀ * J ^ (-νh) ≤ ζ.re →
          IsTestFunctionWithin (J ^ νh) f → IsTestFunctionWithin (J ^ νh) f₂ →
          (∃! u : Λ → ℂ, IsCubeResponse r τ Cs T ζ f u) ∧
          ∀ (u : Λ → ℂ) (ubar : EuclideanSpace ℝ (Fin 3) → ℂ),
            IsCubeResponse r τ Cs T ζ f u → IsDecayingSolution A ρJ ζ f ubar →
            let ubr : Λ → ℂ := fun x => sampleScaled r ubar x.1
            let avg : (Λ → ℂ) → ℂ := fun m =>
              ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, m x * sampleScaled r (fun y => f₂ y * ubar y) x.1
            scaledNorm r (u - ubr) + scaledNorm r (T *ᵥ u - fun x => (υ x : ℂ) * ubr x) ≤ C * J ^ (-c) ∧
            ‖avg ϖ - (ρJ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-c) ∧
            ‖avg (fun x => (υ x : ℂ)) - (ρJ : ℂ) * ∫ y, f₂ y * ubar y‖ ≤ C * J ^ (-c))} ≤
      ENNReal.ofReal (CD * r ^ (-D))

end QD.PHomresp
