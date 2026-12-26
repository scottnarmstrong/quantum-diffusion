module

public import QD.Defs.M12.Coefficients
public import QD.Defs.M12.Packets
public import QD.Defs.M5.Linear
public import QD.Defs.Model.Homogenized

/-!
# Proposition 3.5 (Homogenization at one length): the exact statement

 .
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.Onelength

/-- **Proposition 3.5**.

Clause map (paper clause; Lean form; difference and reason):
* Standing assumptions of §3.4 ("From now on the conductances are random and satisfy (C1)–(C3)"; (H)):
  `IsAdmissibleLaw μc cstar R`. The probability is the joint law of `(c, H^Λ_1)`, realized on the canonical space of the inputs
  `QD.inputLaw μc = μc ⊗ N(0,1)^{⊗ directions}` (§16.2): the cube matrix at time one is
  `QD.cubeInputOf p.1 p.2 Λ 1 = ∑_ι w_ι V_ι` (`hermitianBM` at `s = 1` with `W_ι(1) = w_ι`), which has the law of
  `H^Λ_1` of §3.1 (the statement involves the cube matrix only through its law).
* "Let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b`, `-2 < a ≤ b < 2`.
* `J = J_j`: `QD.lengthJ M B j`, `J_0 = exp(M^{0.9})`, `J_{j+1} = J_j^B`, for the structural ratio `B`. The
  structural parameters are fixed in Part II depending only on `c_*`, `I` (and the orders of the application); `B` is
  the only one the statement reads. `1 < B` holds
  eventually and is not written.
* "There are `c, C, M_0 ∈ (0,∞)`, depending only on `I` and the law of `c`": `∃ c C M₀` after `μc`, `I`, `B`, with `0 < c`.
* "such that for `M ≥ M_0`, `E ∈ I` and `J = J_j` there are a deterministic symmetric matrix `a_J` and `ρ_J > 0`" — **reading:**
  `a_J, ρ_J` are the named pair of Proposition 16.1 (16.3), independent
  of `r` and of the event, because Proposition 3.6 ("in the setting of Proposition 3.5") and §4 use them as such: for every
  choice
  `sol` of upper solutions at `(s_J, E + iJ^{-10})` (`QD.IsUpperSolutionChoice`; all agree on Hermitian inputs), `a_J` exists
  (`∃ A, IsCoeffMatrixJ (inputLaw μc) sol E J A`), `ρ_J = QD.massJ (inputLaw μc) sol E J > 0`, and every statement about `a_J`
  is for every `A` with `IsCoeffMatrixJ` (symmetric by definition, unique). Deterministic: they are functions of the law.
* "with `‖a_J - ā‖ + |ρ_J - 1| ≤ CM^{-0.38}`": for every `Ā` with `IsHomogenizedMatrix μc Ā` (`ā` is characterized; it exists,
  `QD.AhomExists.Stmt`), `matOpNorm (A - Ā) + |ρ_J - 1| ≤ C * M^{-0.38}` (operator norm, §1.2; real power).
* "Let `J^{200} ≤ r ≤ J^{200B}`, let `Λ` be the cube of side `⌈r^4⌉` centered within one site of the origin": `r : ℝ` in that
  range, `IsCubeCenteredNear 0 ⌈r^4⌉₊ Λ`.
* "let `z_1 = E_1 + iη` and `z_2 = E_2 - iη` with `r²|E_i - E| ≤ J^c` and `J^{-c} ≤ r²η ≤ J^c`": literally.
* "and let `f_1, f_2 ∈ C^∞_c(ℝ³)`" with "`C'` depends only on `f_1, f_2, I` and the law of `c`": `∀ f₁ f₂ ∃ C'` before `M`
  (so `C'` does not depend on `M, E, j, r`, the cube or the parameters), in a second conjunct with the same `B, c, C, M₀`. The
  tests are complex-valued (the stronger reading, as in `AreLimitCoefficients`; the statement is bilinear).
* "Then, with probability at least `1 - C'r^{-1}`, `|r^{-5} ∑_{x,y∈Λ} f_2(x/r) X_1(z_1,z_2)_{xy} f_1(y/r) - ρ_J ∫ f_2 ū| ≤
  C'J^{-c}`": the outer measure of the failure set is `≤ C' r^{-1}` (equivalent to the existence of a measurable event of
  probability `≥ 1 - C'r^{-1}` on which the bound holds). The pairing is `QD.testPairing r f₂ X f₁`; at `s = 1` the shift
  in (2.2) vanishes (`τ = 0`), so `X_1(z_1, z_2) = 𝒳(G(z_1), G(z_2))` (`QD.twoRes`) with `G(z) = (H^Λ_1 - z)⁻¹`
  (`QD.matResolvent`; `H^Λ_1` is Hermitian and `Im z_i ≠ 0`, so the inverse is the true inverse).
* "where `ū` is the decaying solution of `-∇·a_J∇ū + r²Δ v_*(E)⁻¹ ρ_J ū = ρ_J f_1` with `Δ = (z_1 - z_2)/(2i)`": for every `ū`
  with `IsDecayingSolution A ρ_J (r²Δ/v_*(E)) f₁ ū` (with `ζ = r²Δ/v_*`; existence and uniqueness are
  Proposition 16.2). `∫ f₂ ū` is finite (`f₂` has compact support, `ū` is continuous).

Uses: Proposition 3.6 (its proof: "two successive lengths describe the same matrix `X_1` at
`r = J_{j+1}^{200}`", §3.4, with the same named `a_J, ρ_J`), Theorem 1, Theorem 2 (§4.1: the constant `C_1`; in this
formalization the resulting bound `‖a_M - ā‖ + |ρ_M - 1| ≤ CM^{-0.38}` is a clause of `QD.Coefficients.Stmt`, see there).

Not vacuous: constant conductances (`QD.ModelExamples.const_isAdmissibleLaw`), `I = {0}`; test functions exist. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ᶠ B : ℝ in Filter.atTop, ∃ c C M₀ : ℝ, 0 < c ∧
    -- the coefficients at length `J_j`
    (∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc a b, ∀ j : ℕ,
      let J := lengthJ M B j
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A) ∧
        0 < massJ (inputLaw μc) sol E J ∧
        ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A →
          ∀ Ā : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc Ā →
            matOpNorm (A - Ā) + |massJ (inputLaw μc) sol E J - 1| ≤ C * (M : ℝ) ^ (-0.38 : ℝ)) ∧
    -- homogenization of the two-resolvent matrix at time one
    ∀ f₁ f₂ : R3 → ℂ, ContDiff ℝ ∞ f₁ → HasCompactSupport f₁ → ContDiff ℝ ∞ f₂ → HasCompactSupport f₂ →
    ∃ C' : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ Set.Icc a b, ∀ j : ℕ,
      let J := lengthJ M B j
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsCoeffMatrixJ (inputLaw μc) sol E J A →
      ∀ r : ℝ, J ^ (200 : ℝ) ≤ r → r ≤ J ^ (200 * B) →
      ∀ Λ : Finset Site, IsCubeCenteredNear 0 ⌈r ^ 4⌉₊ Λ →
      ∀ E₁ E₂ η : ℝ, r ^ 2 * |E₁ - E| ≤ J ^ c → r ^ 2 * |E₂ - E| ≤ J ^ c → J ^ (-c) ≤ r ^ 2 * η → r ^ 2 * η ≤ J ^ c →
        let z₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * Complex.I
        let z₂ : ℂ := (E₂ : ℂ) - (η : ℂ) * Complex.I
        let ρJ : ℝ := massJ (inputLaw μc) sol E J
        ∀ u : R3 → ℂ, IsDecayingSolution A ρJ (((r ^ 2 : ℝ) : ℂ) * specGap z₁ z₂ / (vStarReal E : ℂ)) f₁ u →
          inputLaw (M := M) μc {p | C' * J ^ (-c) <
            ‖testPairing r f₂ (twoRes (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₁)
                (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₂)) f₁ - (ρJ : ℂ) * ∫ x, f₂ x * u x‖} ≤
            ENNReal.ofReal (C' * r⁻¹)

end QD.Onelength
