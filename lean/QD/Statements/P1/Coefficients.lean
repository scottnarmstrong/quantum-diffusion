module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.M12.Coefficients
public import QD.Defs.Model.Homogenized
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 3.6 (The limit of the coefficients): the exact statement

Source: §3.4.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral

namespace QD.Coefficients

/-- **Proposition 3.6**.

Clause map (paper clause; Lean form; difference and reason):
* "In the setting of Proposition 3.5": (C1)–(C3) (`IsAdmissibleLaw μc cstar R`), a compact `I = Set.Icc a b ⊂
  (-2,2)`, the lengths `J_j = QD.lengthJ M B j` for the structural ratio `B` (`∀ᶠ B : ℝ in
  Filter.atTop` after `μc` and `I`, as in `QD.Onelength.Stmt` and `QD.PHomog.Stmt`), and the
  constants `c, C, M_0` of that setting, depending only on `I` and the law (`∃ c C M₀` after `μc, I, B`, `0 < c`), and the
  named coefficients `a_J, ρ_J` of Proposition 16.1.
* "for `M ≥ M_0` there are a symmetric matrix `a_M(E)` and `ρ_M(E) > 0`, Hölder continuous in `E ∈ I`":
  `∀ M ≥ M₀, ∃ aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ, ∃ ρM : ℝ → ℝ` with `(aM E).IsSymm`, `0 < ρM E` on `I`, `IsHolderMatOn aM I`
  (operator norm) and `IsHolderRealOn ρM I`. **deterministic.** `aM, ρM`
  are chosen after the law and before any probability space; the paper's Proposition 3.6 does not say it, the deduction needs it
  ("The matrix `𝒟_M` is deterministic", §4.1; Theorem 2 chooses `D_M` before the probability space), and Proposition 17.2 states
  it
.
* "such that for every `E ∈ I` and `J = J_j`, `‖a_J(E) - a_M(E)‖ + |ρ_J(E) - ρ_M(E)| ≤ CJ^{-c}`" (proof of Lemma 17.3): for every
  upper
  solution choice `sol` at `(s_J, E + iJ^{-10})`, `a_J` exists and every `A` with `IsCoeffMatrixJ (inputLaw μc) sol E J A`
  satisfies `matOpNorm (A - aM E) + |massJ (inputLaw μc) sol E J - ρM E| ≤ C * J^{-c}`.
* "Moreover, for `z = E + ir^{-2}` and all `f_1, f_2 ∈ C^∞_c(ℝ³)`, in probability as `r → ∞`, `r^{-5} ∑_{x,y∈ℤ³} f_2(x/r)
  ‖G_{xy}(z)‖²_HS/M f_1(y/r) → ρ_M ∫ f_2 ū`, where `ū` is the decaying solution of `-∇·a_M∇ū + v_*(E)⁻¹ρ_M ū = ρ_M f_1`"
  (§17.2): this is exactly `QD.AreLimitCoefficients P Φ E (aM E) (ρM E)` (which also records `a_M ≻ 0`, `ρ_M > 0`),
  for every probability space `(Ω, P)` (`Ω : Type`) carrying `(c, H)` with `P.map c = μc` and `IsConditionalHamiltonian M P c H`,
  every family `Φ` of Borel calculi of the closures of `H w` (a.s.), and every `E ∈ I`. Such families exist: a.s. `H w` is
  essentially self-adjoint (Proposition 3.4 (i), Proposition 15.1) and a calculus exists
  (`UnboundedSpectral.BorelCalculusExists`);
  choose one for each `w`. The tests are complex (reading, the stronger one).
* **Added (§4.1): `‖a_M(E) - ā‖ + |ρ_M(E) - 1| ≤ C M^{-0.38}` on `I`** for every `Ā` with
  `IsHomogenizedMatrix μc Ā`. The deduction obtains it by letting `J → ∞` in the first estimate of Proposition 3.5 together with
  the
  first estimate here, at the same lengths and the same `a_J`. The deduction would have to align the `B` of the two statements;
  the bound is therefore a clause of this statement, whose own proof has both estimates at one `B` (it is proved from
  Proposition 3.5, §3.4, or from `QD.PHomog.Stmt`), and Theorem 1, Theorem 2 need no `B`. The same constant
  `C` is used (take the larger).

Uses: Proposition 3.7 (`𝒟_M` of (3.4), through `QD.IsDiffusionMatrix`), Theorem 1, Theorem 2 (§4.1: on
the interval `I'` or `I' + [-δ_0, δ_0]`, `𝒟_M = 2v_* a_M/ρ_M` is deterministic, Hölder, between `½c_*√(4-E²)` and `4`, within
`6C_1M^{-0.38}` of `√(4-E²) ā`; the symmetry argument reads the second assertion).

Not vacuous: constant conductances (`QD.ModelExamples.const_isAdmissibleLaw`), `I = {0}`. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ᶠ B : ℝ in Filter.atTop, ∃ c C M₀ : ℝ, 0 < c ∧ ∀ M : ℕ, M₀ ≤ M →
  ∃ aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ, ∃ ρM : ℝ → ℝ,
    (∀ E ∈ Set.Icc a b, (aM E).IsSymm ∧ 0 < ρM E) ∧
    IsHolderMatOn aM (Set.Icc a b) ∧ IsHolderRealOn ρM (Set.Icc a b) ∧
    -- the first estimate: convergence of the coefficients at the lengths `J_j`
    (∀ E ∈ Set.Icc a b, ∀ j : ℕ,
      let J := lengthJ M B j
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A) ∧
        ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A →
          matOpNorm (A - aM E) + |massJ (inputLaw μc) sol E J - ρM E| ≤ C * J ^ (-c)) ∧
    -- the limit coefficients are within `C M^{-0.38}` of `(ā, 1)`
    (∀ Ā : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc Ā → ∀ E ∈ Set.Icc a b,
      matOpNorm (aM E - Ā) + |ρM E - 1| ≤ C * (M : ℝ) ^ (-0.38 : ℝ)) ∧
    -- the second assertion: the characterization of `(a_M, ρ_M)`
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
      P.map cf = μc → IsConditionalHamiltonian M P cf H →
      ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
        ∀ E ∈ Set.Icc a b, AreLimitCoefficients P Φ E (aM E) (ρM E)

end QD.Coefficients
