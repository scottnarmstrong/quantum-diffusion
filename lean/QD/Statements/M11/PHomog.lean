module

public import QD.Defs.M9.Parameters
public import QD.Defs.M11.Coefficients
public import QD.Defs.Model.Homogenized
public import QD.Defs.Observables.Laws

/-!
# Proposition 16.1 (Homogenized coefficients at length `J`): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.PHomog

/-- **Proposition 16.1** (setting §16, §16.1; proof Proposition 16.1).

Clause map (paper clause; Lean form; difference and reason):

* Setting: "(C1)–(C3) and (H)": `IsAdmissibleLaw μ c_* R_dep`; the inputs have the law `P = QD.inputLaw μ` (conductances and
  standardized Brownian values, §16.2). "a bulk energy … the enlarged bulk interval `I_sym`": `I = [a,b] ⊂ (-2,2)`, `E ∈
  QD.intervalSym I`. `a_J` is characterized (`QD.IsCoeffMatrixJ`), `ρ_J = QD.massJ`, both for every choice `sol` of upper
  solutions at `(s_J, E + iJ^{-10})` (`QD.IsUpperSolutionChoice`; unique where they exist, Proposition 5.1).
* "For admissible parameters": only `B` occurs (`J = J_j`); Theorem 3.3 prefix restricted to the L1 block (`p.B`)
  (reading of `QD.M10Finite`). "all sufficiently large `M`", "with `C` independent of `M` and `j`": `∃ C` after `I` and the L1
  prefix and before the law; then `∀ R_dep, ∃ M₀, ∀ μ` ("The constants
  `C,c>0` … depend only on `I`, `c_*` and the structural parameters … We allow the threshold on `M` to depend also on `R_dep`",
  §16).
* "the coefficients in (16.3) are deterministic, with `a_J` symmetric positive definite and `ρ_J > 0`": existence of
  `a_J` (the minimum of (16.3) is attained and is a quadratic form; an existence statement) and, for every `A`
  with `IsCoeffMatrixJ`, `A.PosDef`, `0 < ρ_J`. Determinism is built into the encoding (expectations under the law).
* (16.4): `‖a_J - ā‖ + |ρ_J - 1| ≤ CM^{-0.38}` and `c_* Id ⪯ ā ⪯ ¼ Id` for every `ā` with `QD.IsHomogenizedMatrix μ ā` (exists,
  `QD.Background.AhomExists`); `‖·‖ = matOpNorm`; `⪯` is `QD.IsLoewnerBetween`.
* (i) `ϖ_J(0)` is integrable (so `ρ_J = 𝔼ϖ_J(0)` is not a junk
  integral); (ii) for every `ξ` the minimum is attained, `QD.IsCoeffMinimizer` (proof of Proposition 16.1 "By coercivity the
  unique minimizer"),
  and every minimizer has `‖(ξ+u, w)‖_st ≤ C|ξ|` ("The norm of the minimizer is at most `C|ξ|`"); (iii) (16.22)
  for the minimizer `p^{(i)}` of `ξ = e_i`: the scalar flux vanishes (`(B_Jp^{(i)})_s = 0` a.e.), the edge flux is orthogonal to
  the stationary gradients (`𝒫B_Jp^{(i)} = 0`, tested against `∂f` for square integrable `f`), and `a_Je_i = 𝔼(B_Jp^{(i)})_e(0)`,
  with the components of `B_Jp^{(i)}` square integrable. (16.21) `p^{(i)} = ∑_k(𝒫𝒦)^k(e_i,0)` is not stated: `B_J` and `𝒫`
  as operators on the whole space `L²(P; ℝ⁴)` are not defined (reported); the minimizer is its limit.

Satisfiable: admissible laws exist (constant field `1/12`, `R_dep = 1`).

Uses: Proposition 3.5, Proposition 17.1, Proposition 16.3, Lemma 16.9 (`p^{(i)}`, (16.22), the norm bound),
Proposition 17.2, Proposition 3.6, Lemma 17.5, `M12rangeClaim` ((16.4) with `CM^{-0.38} ≤ c_*/2`), Lemma 21.2, Lemma 22.4,
Lemma 18.7, Proposition 21.1, Proposition 21.4, Proposition 3.8, Proposition 18.2, Proposition 22.3: the pair `(a_J, ρ_J)` and
(16.4).

Words of the paper's proof: (16.18) passes to the stationary space; conditional expectation given the inputs at `s_J`; `𝒦
= Id - 4B_J/(4+c_*)`, contraction `q < 1`; (16.21), (16.22); coercivity; Jensen; (1.3); clipping interval. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  ∃ C : ℝ, ∀ Rdep : ℕ, ∃ M₀ : ℕ, ∀ μ : Measure Cond, IsAdmissibleLaw μ cstar Rdep →
  ∀ M : ℕ, M₀ ≤ M → ∀ E ∈ intervalSym (Set.Icc a b), ∀ j : ℕ,
    let J := lengthJ M B j
    let P : Measure (Input M) := inputLaw μ
    ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
      Integrable (fun ω => auxMass sol E J ω 0) P ∧
      (∃ A, IsCoeffMatrixJ P sol E J A) ∧
      (∀ A, IsCoeffMatrixJ P sol E J A →
        A.PosDef ∧ 0 < massJ P sol E J ∧
        ∀ ahom, IsHomogenizedMatrix μ ahom →
          matOpNorm (A - ahom) + |massJ P sol E J - 1| ≤ C * (M : ℝ) ^ (-(0.38 : ℝ)) ∧
          IsLoewnerBetween cstar (1 / 4) ahom) ∧
      (∀ ξ : Fin 3 → ℝ, ∃ (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J ξ u w) ∧
      (∀ (ξ : Fin 3 → ℝ) (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J ξ u w →
        stNorm P (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w : Input M → ℝ)) ≤ C * √(dotProduct ξ ξ)) ∧
      ∀ (i : Fin 3) (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w →
        let p := edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w : Input M → ℝ)
        let Bp := statApply sol E J p
        (∀ c', MemLp (fun ω => Bp ω c') 2 P) ∧
        (fun ω => Bp ω none) =ᵐ[P] 0 ∧
        (∀ f : Input M → ℝ, MemLp f 2 P →
          ∫ ω, ∑ i' : Fin 3, Bp ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0) ∧
        ∀ A, IsCoeffMatrixJ P sol E J A → ∀ i' : Fin 3, (A *ᵥ Pi.single i 1) i' = ∫ ω, Bp ω (some i') ∂P

end QD.PHomog
