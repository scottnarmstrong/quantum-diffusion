module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level
public import QD.Defs.M13.Solution
public import QD.Defs.M12.Coefficients
public import QD.Defs.Model.Conductance

/-!
# Lemma 18.7 (The coefficient at the start of the last interval): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix NNReal

namespace QD.RowsLeading

/-- **Lemma 18.7**, §18.4 (setting proof of Lemma 18.6; proof Lemma 18.7, §18.5).

"For the inputs of (18.6) with `U(ψ_i) = 1`, on the event of Lemma 18.6 including the preceding estimates,
intersected with that of Proposition 17.1, for opposite signs,
`r^{-2}Y₁f_r = ⟨ψ₂, (G_{s_b}(z₊) - G_{s_b}(z₋))/(2i) ψ₁⟩ Ψ_f(x₀/r) + O(J^{-ν₂/5})`. For equal signs, `|r^{-2}Y₁f_r| ≤ CJ^{-ν₂/5}`."

Clause map (paper clause; Lean form; difference and reason):

* "From here on we use the joint law": the law `μc` with `IsAdmissibleLaw μc c_* R_dep` first (its `c_*` is that of
  (C3)); then `I₀`, the prefix of Theorem 3.3, the exponents `c_D, ν, ν₁, ν₂` (`RowExponents`), the bulk interval, the constants `κ`
  of the
  event of §18, the constant `C_t` of (18.12) and the constants `C_r, c_r` of Proposition 17.1 with `c_D ≤ c_r` ("`c_D` a
  common lower bound for the powers in Proposition 17.1 and Proposition 17.2"); then `∃ C, μ₁ > 0, M₀`, and the data as in
  `QD.RowsInitial.Stmt`
  (a field satisfying (C3): the lemma is deterministic in the field and the path).
* "on the event of Lemma 18.6 including the preceding estimates, intersected with that of Proposition 17.1": the
  three Defs predicates `QD.M13.RowsEvent` (the preceding estimates), `QD.M13.RowsTestEvent` (constant `C_t`) and
  `QD.M13.RowsResponseEvent` (second line of (17.4) at the prescribed pairs and tests, for `X₁`, with `C_r, c_r`, the
  coefficients `(ρ_J, a_J)` of Proposition 16.1 at `E`: `A` with `IsCoeffMatrixJ`, `ρ_J = massJ`, for every choice `sol` of upper
  solutions at
  `(s_J, E + iJ^{-10})`). **Reading**: the lemma is deterministic on these events; their probabilities are Lemma 18.6,
  x.rows-event and Proposition 17.1.
* `Ψ_f = (r²Δ - ½∇·𝒟_{M,J}(E)∇)^{-1} f` (18.2): `QD.rowSolutionPair D r z₁ z₂ f` (`0` for equal signs) with `D = 𝒟_{M,J}(E)`
  (`IsDiffusionMatrixJ`, for every such `D`; **Added conclusion**: one exists), evaluated at `x₀/r`.
* "on the event of Lemma 18.6": its hypotheses on the data are kept: the listed tests
  of Proposition 18.2 (used at §18.4, 296: smooth, `ContDiff ℝ ∞`, support in the ball of radius `J^{ν₁}`, derivatives up to
  order 12 at most `J^{ν₁}`), and the prescribed comparison times contain `s_b` for every pair in range (the continuation error of
  Proposition 11.1 from `s_b`, used for (18.11), §18.3, proof of Lemma 18.7).
* "the inputs of (18.6) with `U(ψ_i) = 1`", the prescribed pairs of (18.1) (twice the range of the real parts,
  `J^{-ν₁} ≤ r²η ≤ J^{ν₁}`), signs, every choice of branch solutions at `s_b` and at time one, the listed tests (`f_r` on the sites).
* "`(G_{s_b}(z₊) - G_{s_b}(z₋))/(2i)`": `z₊` the parameter of upper sign; the bound `C J^{-ν₂/5}` for both sign cases.

Not vacuous: the three events hold together with positive probability (x.rows-event, Lemma 18.6, Proposition 17.1).

Uses: Proposition 18.2 (at `x₀ = x` and `y`).

Words of the paper's proof: the first term of (18.12) by (18.7); `X̄₁` replaced by `X₁` by (18.11); the
second estimate of (17.4) and `ū = v_*Ψ_f` give (18.18); `Ψ_f(x/r)` replaced by `Ψ_f(x₀/r)` by (18.16);
`v_b` and (18.3); the resolvent identity `(G(z₊) - G(z₋))/(2i) = G(z₂) diag(Δ𝟙 + τ_b S v_b) G(z₁)`. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ cD ν ν₁ ν₂ : ℝ, 0 < cD → 0 < ν → RowExponents cD ν ν₁ ν₂ →
  ∀ Ct Cr cr : ℝ, 0 < Ct → 0 < Cr → cD ≤ cr →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < μ₁ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal

    ∀ Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ f ∈ Lf, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
    (∀ e ∈ 𝓛, 0 < e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ → (lastTime r J ν₂ e.2.1).toNNReal ∈ Ta) →
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A →
    M13.RowsTestEvent p Ct ν₁ ν₂ c M j Λ r E 𝓛 Lf Hs →
    M13.RowsResponseEvent p Cr cr ν₁ A (massJ (inputLaw μc) sol E J) c M j Λ r E 𝓛 Lf Hs →
    (∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D) ∧
    ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D →
    ∀ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE →
    let GE := shiftedResolvent (Hs sJ) S sJ (E : ℂ) gE
    ∀ e ∈ 𝓛, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
    ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
    ∀ up₁ up₂ : Bool,
    let sb : ℝ≥0 := (lastTime r J ν₂ e.2.1).toNNReal
    ∀ gb g1 : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
      (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs 1) S 1 z (g1 z)) →
    let Gb₁ := M13.signedRes up₁ (shiftedResolvent (Hs sb) S sb z₁ (gb z₁))
    let Gb₂ := M13.signedRes up₂ (shiftedResolvent (Hs sb) S sb z₂ (gb z₂))
    let G1₁ := M13.signedRes up₁ (shiftedResolvent (Hs 1) S 1 z₁ (g1 z₁))
    let G1₂ := M13.signedRes up₂ (shiftedResolvent (Hs 1) S 1 z₂ (g1 z₂))
    ∀ f ∈ Lf, ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
    let fr : Λ → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
    let lhs : ℂ := ((r ^ 2)⁻¹ : ℂ) * M13.rowPair (rowVector G1₂ G1₁ ψ₂ ψ₁) fr
    (up₁ ≠ up₂ →
      let Dif := if up₁ then Gb₁ - Gb₂ else Gb₂ - Gb₁
      ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) *
          rowSolutionPair D r (M13.signedParam up₁ z₁) (M13.signedParam up₂ z₂) f (r⁻¹ • Site.toE x₀.1)‖ ≤
        C * J ^ (-(ν₂ / 5))) ∧
    (up₁ = up₂ → ‖lhs‖ ≤ C * J ^ (-(ν₂ / 5)))

end QD.RowsLeading
