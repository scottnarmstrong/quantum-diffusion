module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band

/-!
# Proposition 11.6 (Blocks and profiles at long lengths): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Longprofile

/-- **Proposition 11.6**.

Clause map (paper clause; Lean form; difference and reason):

* "On the event of Proposition 11.1": the constants, the order of their choice, the setting, the deterministic time
  `s_a` and the initial event `Init` are those of `QD.Propagation.Stmt` (see its clause map); the conclusion is a conditional
  failure bound of the same form, `P(A ∩ {Init ∧ ¬Good}) ≤ exp(-J^{0.00003}) P(A)` for `A ∈ ℱ_{s_J}`, where `Good = Good₁ ∧ Good₂`
  with `Good₁` the event of Proposition 11.1 (copied verbatim) and `Good₂` the clauses below. This is the paper's "on this event":
  one event carries both conclusions, so Corollary 12.2 gets its `2exp(-J^{0.00003})` from one bound per parameter. Its
  block-change clauses repeat those of `Good₁`.
* "Fix `q₁ ≥ 1` and include a further family of order `q ≥ q_*` with `2q ≥ q₁ + 2` and `C_fam ≥ C_d` sufficiently large for `q`":
  `(q, C_fam)` is a member of the list of further families (so `q ≥ q_*`, `C_fam ≥ max(C_d, C_fam⁰ q)` by the list hypothesis);
  `q₁` and the family are quantified after `ν₀` and the constants `C, δ, M₁` of Proposition 11.1 (which do not depend on them) and
  before `M₀, J₀` ("for large `M, J` depending also on `q₁, q`").
* "every block of `G_s` changes by at most `J^{0.00004} h_a^{-1/2}` between any two times of length at least `h_a`": for
  `s_J ≤ s₁ ≤ s₂ ≤ s_fin`, every `z ∈ U` and all sites, `‖(G_{s₂} - G_{s₁})_{xy}‖ ≤ J^{0.00004} h(s₁)^{-1/2}` (`h` increases in
  `s`, so `h(s₁)` is the least length; any `h_a ≤ h(s₁)` gives a weaker bound). "hence by at most `J^{-1/4}` on the entire
  interval": `‖(G_{s₂} - G_{s₁})_{xy}‖ ≤ J^{-1/4}`.
* "at every time with `h ≥ J^{40}`, `‖(G_s)_{xy}‖ ≤ J^{25} p_h(x, y)` with `p_h` of order `q₁`": `profile C_pr q₁ h`.
* The resolvents are those of every choice of branch solutions; existence is part of Proposition 11.1 and is repeated here so that
  the statement is not vacuous on a path without solutions.

Uses: Corollary 12.2, Proposition 12.4 (`q₁ = q₀`), Proposition 11.1's users in §§14-18 (proof of Lemma 14.3,
proof of Lemma 18.3, proof of Proposition 18.2), `l.M10.*`, Lemma 17.5, Lemma 19.9, Proposition 20.1.

Not vacuous: as Proposition 11.1.

Words of the paper's proof: summation of Proposition 11.5 (a); the further family's displacement length `C_fam h`; block test
at the largest coordinate; three distance ranges. -/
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
  ∀ q₁ : ℕ, 1 ≤ q₁ → ∀ q : ℕ, ∀ Cfam : ℝ, (q, Cfam) ∈ further → q₁ + 2 ≤ 2 * q →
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
    -- the event of Proposition 11.1 (`QD.Propagation.Stmt`, copied)
    let Good₁ : Ω → Prop := fun ω =>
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
    -- the clauses of this proposition
    let Good₂ : Ω → Prop := fun ω =>
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H' s ω) S s z g) ∧
      ∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
        Br s₁ (H' s₁ ω) g₁ → Br s₂ (H' s₂ ω) g₂ → ∀ z ∈ U, ∀ x y : Λ,
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤
            J ^ (0.00004 : ℝ) * hgt s₁ ^ (-(1 / 2 : ℝ)) ∧
          matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z) - Gof s₁ (H' s₁ ω) z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ)) ∧
          (J ^ (40 : ℝ) ≤ hgt s₂ →
            matOpNorm (block (Gof s₂ (H' s₂ ω) z (g₂ z)) x y) ≤ J ^ (25 : ℝ) * profile Cpr q₁ (hgt s₂) x.1 y.1)
    let Good : Ω → Prop := fun ω => Good₁ ω ∧ Good₂ ω
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ {ω | Init ω ∧ ¬ Good ω}) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) * P A

end QD.Longprofile
