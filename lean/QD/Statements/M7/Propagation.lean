module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band
public import QD.Defs.M4.Setting

/-!
# Proposition 11.1 (The continuation estimate): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Propagation

/-- **Proposition 11.1** (setting §11, §11.1; proof Proposition 11.1).

Clause map (paper clause; Lean form; difference and reason):

* Standing setting: `0 < c_* ≤ 1/12`, (C3) for `c`, `I = [a, b] ⊂ (-2, 2)`; the cube `Λ` of side `n` with
  `S = walkMatrix c Λ`; `M6.IsInitialSetup ν₀ J n M` (`J ≥ 2`, `0 < ν₀ ≤ 10^{-16}`, `n ≥ J^{90}`, `M, log(n+M) ≤ R = J^{ν₀}`);
  the profile constant `C_pr ≥ 1` (§10.1) and a grid `𝒢` "fixed at `s_J`" with cells of diameter at most `C_grid J`
  (`M3.gridDiameter 𝒢 ≤ C_grid J`); the constants may depend on `C_pr` and `C_grid` (quantified first).
* Parameters (Definition 10.2 ): either `η = 0` and `U = [E]` with `E ∈ I` (`s_fin = 1 - n^{-2}`), or
  `M6.IsInitialParams J n U` at the height `η > 0` (one or two upper parameters, `n^{-2} ≤ η ≤ J^{-10}`, admissible second
  parameter; `s_fin = 1`), real parts in `I`. `s_fin = M7.finalTime n η`. "Adjoints, repetitions and all pairs": all pairs
  `z₁, z₂ ∈ U`; opposite signs `(z₁, z̄₂)`, equal signs `(z₁, z₂)` (the pairs of two lower parameters are conjugates).
  `m(z) = msc(z)` (`scStieltjes`, or `mscBoundary` at `η = 0`); the lower value is `scStieltjes z̄`, resp. `conj (mscBoundary E)`.
* The path: a probability space with a filtration and a Brownian lattice family (`IsBrownianFamily`), and
  `IsBrownianInterval ℱ S W H' s_J s_fin`: `H'_s = H'_{s_J} + ∑_ι V_ι (W_ι(s) - W_ι(s_J))`, with `H'_{s_J}` Hermitian, of range one,
  `ℱ_{s_J}`-measurable.
* Constants (Definition 10.2): `C_emp` first; `C_w`, `C_cor = 1`, `ε₂`, `q_pol = 10⁹` and `c_w` are
  internal to the proof and appear in no hypothesis or conclusion; "`q_*` ... sufficiently large", `10^{-6}q_* > 10^8`:
  `∃ q*₀, ∀ q_* ≥ q*₀`; "then `C_d` sufficiently large", `C_d ≥ 100`: `∃ C_d⁰, ∀ C_d ≥ C_d⁰`; "`q₀ > 10^{13}(q_*+1)`" (no other
  condition is put on `q₀`): `∀ q₀`, `10^{13}(q_*+1) < q₀`; "then `μ₀ > 0` sufficiently small": `∃ μ₀ ∈ (0, 1]`; "for each of
  finitely many further families choose `C_fam ≥ C_d` sufficiently large for its order": `∃ C_fam⁰ : ℕ → ℝ` (after `C_d`, before the
  families), and the families `(q, C_fam)` with `q ≥ q_*`, `C_fam ≥ max(C_d, C_fam⁰ q)`; "We may decrease `ν₀` afterwards":
  `∀ ν₀` after these choices (only `C`, `M₀`, `J₀` may depend on it); then `∃ C > 0` (the constant of the conclusions), the
  functions `δ, M₁` of the `o_M(1)` clause, and "for large `M, J`": `∃ M₀ J₀, ∀ M ≥ M₀, ∀ J ≥ J₀`. The coefficient `C_dist` of
  `μ` in the distance bounds is chosen before `q_*` and `μ₀` (`∃ C_dist` after `C_emp`): it comes from Proposition 5.9 and the
  chains of the proof and depends on `c_*, I, C_grid` only (Lemma 10.4 "take `μ₀` small compared with the distance threshold"), so
  users
  that need the data inside a fixed neighbourhood can make `C_dist μ₀` small. `[Nonempty Λ]` (needed by
  `normInfInf`; a cube of side `n ≥ J^{90}` is nonempty).
* "Assume the initial estimate of Definition 10.2 with `μ ≤ μ₀`": `0 < μ ≤ μ₀`; `Init ω`: `M6.InitialEstimateReal` (at `η = 0`) or
  `M6.InitialEstimateUpper` (at `η > 0`) for the input `H'_{s_J}(ω)` with `C_pr, ν₀, C_emp, q₀, J, μ, 𝒢`.
* "outside an event of conditional probability at most `exp(-J^{0.00003})`": for every `A ∈ ℱ_{s_J}`,
  `P(A ∩ {Init ∧ ¬ Good}) ≤ exp(-J^{0.00003}) P(A)` (the event `Init` is a function of the data at `s_J`).
* "the solutions exist throughout `[s_J, s_fin]`": `Good` contains, at every `s ∈ [s_J, s_fin]` and `z ∈ U`, a trace field on the
  branch of Proposition 5.1 (`M4.IsStabilityBranch`). All bounds below are stated for every choice of branch solutions at `s`, at
  `s_J` and at `s_a` (unique by Proposition 5.1).
* "The distance errors are at most `Cμ + CJ^{-0.1}`, and for equal signs at most `C(h(s_J)/h)²μ + CJ^{-0.1}`": for all
  `z₁, z₂ ∈ U`, `distFromWalk` of `(z₁, z̄₂)` `≤ C_dist μ + CJ^{-0.1}` and `distSame (τ, η)` of `(z₁, z₂)` from `K_s`
  `≤ C_dist(h_J/h)²μ + CJ^{-0.1}`, `h = (τ + η)^{-1/2}` (`heightLength`).
* Additional clauses of the common stop, which holds with `σ = s_fin` on the event (Proposition 10.3, §10.2; their users are
  Corollary 12.2,
  Proposition 11.6 §12.3 "on the event of Proposition 11.1"): at every
  `s ∈ [s_J, s_fin]` the path norms `M7.PathNormBound R H'_s` ((11.7)); for `s_J ≤ s₁ ≤ s₂ ≤ s_fin`, every `z ∈ U` and all
  sites, the block change `‖(G_{s₂} - G_{s₁})_{xy}‖ ≤ J^{0.00004} h(s₁)^{-1/2}` and `≤ J^{-1/4}` (Proposition 11.5 (a) summed
  over doubling intervals ); at every `s` and `z ∈ U`, (11.13): `IsUnit (1 - τX⁺⁺_sS)` and
  `‖(1 - τX⁺⁺_sS)⁻¹‖_{∞→∞} ≤ C R^{10}` (`traceSolve`, `normInfInf`).
* "At a real parameter the largest cell root mean square of `g_s - msc` is at most `Cμ + CJ^{-0.1}` and `e(s) ≤ e(s_J) +
  CJ^{-0.1}`": at `η = 0`, `rmsDeviation Q g (mscBoundary E) ≤ Cμ + CJ^{-0.1}` on every cell, and
  `relError S τ (realT 𝒬 s E g) X⁺_s ≤ relError S τ_J (realT 𝒬 s_J E g_J) X⁺_{s_J} + CJ^{-0.1}`. Added (the error is
  defined only then, §5.6, and `σ` includes "loss of a defining inverse", proof of Lemma 5.3): `T` and `1 + τX⁺(1 - S)` invertible.
* "The continuation error from `s_a` is at most `Ch_a^{-0.1}`" (proof of Lemma 5.2, "for a specified deterministic time `s_a`"): for
  every
  deterministic `s_a ∈ [s_J, s_fin]` (outside the probability; the event depends on `s_a`) and `s ∈ [s_a, s_fin]`:
  `M7.contErrorOpp` (`η > 0`, pairs `(z₁, z̄₂)`), `M7.contErrorSame` (pairs `(z₁, z₂)`), `M7.contErrorReal` (`η = 0`) at most
  `C h(s_a)^{-0.1}`. Added (the continuation must exist): `IsUnit (1 - (s - s_a) X_a S)` for each pair.
* "The displacement errors are below `1/2`": `displacementError τ η i X⁺ K⁺ < 1/2`, `i = 1, 2, 3`, every `z ∈ U`. "and are
  `o_M(1)` for `h ≥ J^{40}` if `μ = o_M(1)`": `∃ δ M₁ : ℝ → ℝ` (positive `δ`) such that on the event, for every `ε > 0`, if
  `μ ≤ δ ε` and `M ≥ M₁ ε`, the displacement errors are at most `ε` at every time with `h ≥ J^{40}`.
* "The orbital tests of Definition 8.5 for the continuation hold":
  `M4.ContinuationTests 1 S g_J G_J G_s n J η s s_J s_fin q_* C_d F`
  (both orientations, `q_pol = 10⁹`, the base family and the further families `F`), at every `s` and `z ∈ U`.

Uses (lines read): Corollary 12.2, Proposition 12.4, Proposition 11.6, Proposition 11.7,
`l.M9.*` (proof of Lemma 14.3), `l.M10.*`, Lemma 17.5, Lemma 19.9, `l.rows.*` (via `M7aListboundClaim`), Lemma 20.3,
Proposition 17.1, Proposition 18.2: the distance, relative-error, displacement and test bounds as stated, conditionally on
`ℱ_{s_J}`.

Not vacuous: the hypotheses hold for the path from zero on the event of Proposition 10.3 (Proposition 12.4); `A = ∅` is trivial.

Words of the paper's proof: common stop `σ`; Proposition 11.5 (a)-(c); Proposition 5.9 chains at doubling times;
Corollary 5.12; Lemma 5.17; Lemma 7.12 and damping `(2^{-202} + 10/91)`; Proposition 8.11 with Lemma 11.2;
strict inequalities and continuity; branch extension; conditional union bound. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ Cdist : ℝ, 0 < Cdist ∧
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∃ Cfam₀ : ℕ → ℝ,
  ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ C : ℝ, 0 < C ∧ ∃ δ M₁ : ℝ → ℝ, (∀ ε, 0 < ε → 0 < δ ε) ∧
  ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Set.Icc a b) →
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
  ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF → (∀ ω, IsRangeOne (H' sJ ω)) →
  ∀ sa : ℝ≥0, sJ ≤ sa → sa ≤ sF →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let R : ℝ := J ^ ν₀
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let mscLow : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun t H z g => shiftedResolvent H S t z g
    let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
      fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
    let Init : Ω → Prop := fun ω =>
      if η = 0 then ∃ E : ℝ, U = [(E : ℂ)] ∧ M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E (H' sJ ω)
      else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U (H' sJ ω)
    let Good : Ω → Prop := fun ω =>
      -- the solutions exist throughout
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H' s ω) S s z g) ∧
      -- the path norms (11.7)
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → M7.PathNormBound R (H' s ω)) ∧
      -- the block changes (Proposition 11.5 (a) summed, Proposition 11.6)
      (∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
        Br s₁ (H' s₁ ω) g₁ → Br s₂ (H' s₂ ω) g₂ → ∀ z ∈ U, ∀ x y : Λ,
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤
            J ^ (0.00004 : ℝ) * hgt s₁ ^ (-(1 / 2 : ℝ)) ∧
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ))) ∧
      ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ g₀ gs ga : ℂ → Λ → ℂ,
        Br sJ (H' sJ ω) g₀ → Br s (H' s ω) gs → Br sa (H' sa ω) ga →
        let G := fun z => Gof s (H' s ω) z (gs z)
        let G₀ := fun z => Gof sJ (H' sJ ω) z (g₀ z)
        let Ga := fun z => Gof sa (H' sa ω) z (ga z)
        -- distances, opposite and equal signs
        (∀ z₁ ∈ U, ∀ z₂ ∈ U,
          distFromWalk S 𝒬 s z₁ (conj z₂) (msc z₁) (mscLow z₂) (gs z₁) (fun x => conj (gs z₂ x))
              (twoRes (G z₁) (G z₂)ᴴ) ≤ ENNReal.ofReal (Cdist * μ + C * J ^ (-0.1 : ℝ)) ∧
          distSame (1 - s) η (twoRes (G z₁) (G z₂)) (walkKernel S s (msc z₁) (msc z₂)) ≤
            Cdist * (hgt sJ / hgt s) ^ 2 * μ + C * J ^ (-0.1 : ℝ)) ∧
        -- the inverse trace Jacobian (11.13)
        (∀ z ∈ U, IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (G z) (G z) * cplx S)) ∧
          normInfInf (traceSolve S s (G z)) ≤ C * R ^ 10) ∧
        -- at a real parameter: cell root mean squares and the relative error
        (η = 0 → ∀ E : ℝ, U = [(E : ℂ)] →
          IsUnit (realT 𝒬 s E (gs E)) ∧
          IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (G E) (G E)ᴴ * (1 - cplx S))) ∧
          (∀ Q ∈ 𝒢.parts, rmsDeviation Q (gs E) (mscBoundary E) ≤ C * μ + C * J ^ (-0.1 : ℝ)) ∧
          relError S (1 - s) (realT 𝒬 s E (gs E)) (twoRes (G E) (G E)ᴴ) ≤
            relError S (1 - sJ) (realT 𝒬 sJ E (g₀ E)) (twoRes (G₀ E) (G₀ E)ᴴ) +
              ENNReal.ofReal (C * J ^ (-0.1 : ℝ))) ∧
        -- the displacement errors
        (∀ z ∈ U, ∀ i : Fin 3,
          displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (msc z) (mscLow z)) < 1 / 2) ∧
        (∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → J ^ (40 : ℝ) ≤ hgt s → ∀ z ∈ U, ∀ i : Fin 3,
          displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (msc z) (mscLow z)) ≤ ε) ∧
        -- the orbital tests for the continuation
        (∀ z ∈ U, M4.ContinuationTests 1 S (g₀ z) (G₀ z) (G z) n J η s sJ sF qStar Cd further) ∧
        -- the continuation error from `s_a`
        (sa ≤ s → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
          let Xo := twoRes (G z₁) (G z₂)ᴴ
          let Xoa := twoRes (Ga z₁) (Ga z₂)ᴴ
          let Xs := twoRes (G z₁) (G z₂)
          let Xsa := twoRes (Ga z₁) (Ga z₂)
          IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xoa * cplx S)) ∧ IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xsa * cplx S)) ∧
          M7.contErrorSame S s sa η Xs Xsa ≤ C * hgt sa ^ (-0.1 : ℝ) ∧
          (0 < η → M7.contErrorOpp S 𝒬 s sa (specGap z₁ (conj z₂)) (vStarPair (msc z₁) (mscLow z₂))
              (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
            ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))) ∧
          (η = 0 →
            IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xo * (1 - cplx S))) ∧
            IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xoa * (1 - cplx S))) ∧
            M7.contErrorReal S 𝒬 s sa (vStarPair (msc z₁) (mscLow z₂))
                (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
              ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))))
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ {ω | Init ω ∧ ¬ Good ω}) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) * P A

end QD.Propagation
