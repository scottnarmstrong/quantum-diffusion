module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M7.Columns
public import QD.Defs.M3.Band

/-!
# Proposition 11.7 (Column tests persist): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Columns

/-- **Proposition 11.7** (objects §11.4; proof Proposition 11.7).

Clause map (paper clause; Lean form; difference and reason):

* "Fix an integer `m ≥ q_*` and use `m` as the base order in (11.5) before choosing `C_d, q₀, c_w, μ₀`": the
  base order of `QD.Propagation.Stmt` is `m` itself (the variable `qStar`, quantified as there, `∀ m ≥ q*₀`, before `C_d`, `q₀`,
  `μ₀`). "Under the hypotheses of Proposition 11.1": the setting, constants and initial event `Init` of `QD.Propagation.Stmt`
  (see its clause map), with "one prescribed upper parameter with its adjoint and repetition": `U` of length one (at
  `η = 0` or `η > 0`).
* "for large `M, J` depending also on `m`": `M₀, J₀` after `m`. The constant `C_m` (`Cm`) is chosen after all structural choices
  and before `M₀, J₀`; "with constants depending also on the shifts": `Csh b b'`.
* "outside conditional probability `exp(-J^{0.00003})`": for `A ∈ ℱ_{s_J}`, `P(A ∩ {Init ∧ ¬Good}) ≤ exp(-J^{0.00003}) P(A)`.
* "at all times with `J² ≤ h ≤ n`, for both orientations, every site `x₀`, unit vector `ψ` there and `0 ≤ q ≤ m`": `s ∈ [s_J,
  s_fin]` with `J² ≤ h(s) ≤ n`; `G' ∈ {G_s, G_sᴴ}`; `x₀ : Λ`; `IsUnitVec ψ`; `q ≤ m`.
* (11.18): `p_x = ‖G'_{x x₀} ψ‖²` (`M3.columnWeight`), `U(ψ) = ⟨ψ, Im (G_{s_J})_{x₀x₀} ψ⟩` (`M4.testU`, `s₀ = s_J`;
  unchanged in the reverse orientation, proof of Proposition 11.7), `W_x = 1 + (S Im g_{s_J})_x + u_x + (Su)_x`
  (`M7.columnWeightW`):
  `∑_x p_x² ≤ C_m h U(ψ)²` and `∑_x W_x (1 + |x - x₀|_∞/h)^q p_x ≤ C_m h² U(ψ)`.
* "The second estimate holds also with `u + Su` replaced by `u(·+b) + S(u(·+b))` or `u(·+b) + (Su)(·+b')` for fixed `b, b'`":
  `M7.columnWeightShift b` and `M7.columnWeightShift₂ b b'` (zero extension outside `Λ`, §11.4), with `C_sh b b'`.
* As in Proposition 11.1, the bounds are stated for every branch solution at `s` and `s_J`, and their existence is included.

Uses: Lemma 18.5, Lemma 18.4, Lemma 18.6, Proposition 18.2 (§18), with the shifted weights.

Not vacuous: as Proposition 11.1.

Words of the paper's proof: the four tests kept by the proof of Proposition 11.1 with `(P1)`; `h_d = C_d h` for `h ≥ J²`; item
(ii)
of Definition 10.2 on the boxes `Q_{r'}`; Jensen for `S`; Cauchy–Schwarz and Hölder on dyadic shells. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∃ Cfam₀ : ℕ → ℝ,
  ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ Cm : ℝ, 0 < Cm ∧ ∃ Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ, (∀ b b', 0 < Csh b b') ∧
  ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ (η : ℝ) (U : List ℂ),
    ((η = 0 ∧ ∃ E : ℝ, U = [(E : ℂ)]) ∨ (0 < η ∧ M6.IsInitialParams J n U ∧ ∀ z ∈ U, z.im = η)) →
    (∀ z ∈ U, z.re ∈ Set.Icc a b) → U.length = 1 →
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sJ sF : ℝ≥0), (sJ : ℝ) = timeOf J → (sF : ℝ) = M7.finalTime n η →
  ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF → (∀ ω, IsRangeOne (H' sJ ω)) →
    let S := walkMatrix c Λ
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun t H z g => shiftedResolvent H S t z g
    let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
      fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
    let Init : Ω → Prop := fun ω =>
      if η = 0 then ∃ E : ℝ, U = [(E : ℂ)] ∧ M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E (H' sJ ω)
      else M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U (H' sJ ω)
    let Good : Ω → Prop := fun ω =>
      (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (H' s ω) S s z g) ∧
      ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → J ^ 2 ≤ hgt s → hgt s ≤ n → ∀ g₀ gs : ℂ → Λ → ℂ,
        Br sJ (H' sJ ω) g₀ → Br s (H' s ω) gs → ∀ z ∈ U,
        let G₀ := Gof sJ (H' sJ ω) z (g₀ z)
        ∀ G' ∈ ({Gof s (H' s ω) z (gs z), (Gof s (H' s ω) z (gs z))ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
        ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
          ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ Cm * hgt s * M4.testU G₀ x₀ ψ ^ 2 ∧
          ∀ q : ℕ, q ≤ qStar →
            ∑ x, M7.columnWeightW S (g₀ z) G₀ x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
                M3.columnWeight G' x₀ ψ x ≤ Cm * hgt s ^ 2 * M4.testU G₀ x₀ ψ ∧
            ∀ b b' : Fin 3 → ℤ,
              ∑ x, M7.columnWeightShift S (g₀ z) G₀ b x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
                  M3.columnWeight G' x₀ ψ x ≤ Csh b b' * hgt s ^ 2 * M4.testU G₀ x₀ ψ ∧
              ∑ x, M7.columnWeightShift₂ S (g₀ z) G₀ b b' x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
                  M3.columnWeight G' x₀ ψ x ≤ Csh b b' * hgt s ^ 2 * M4.testU G₀ x₀ ψ
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ {ω | Init ω ∧ ¬ Good ω}) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) * P A

end QD.Columns
