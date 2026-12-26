module

public import QD.Defs.M13.Solution
public import QD.Defs.M12.Coefficients
public import QD.Defs.M9.Parameters
public import QD.Defs.Model.Homogenized
public import QD.Defs.M11.Response

/-!
# Claim `RowsContinuumClaim` (ellipticity, `ū = v_*Ψ_f` and (18.16)): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.RowsContinuumClaim

/-- **Claim `RowsContinuumClaim`**, §18.4.

Paper: "By (1.3) and stationarity, `c_* Id ⪯ ā ⪯ ¼Id`. … By Proposition 16.1, `𝒟_{M,J}(E) = 2v_*(E)a_J(E)/ρ_J(E)` is
uniformly elliptic and bounded on `I'`, as is every matrix on the segment between two such matrices. For opposite signs, multiply
the first equation of (16.5) at `ζ = r²Δ/v_*(E)` by `v_*(E)/ρ_J(E)`. This gives `ū = v_*(E)Ψ_f`. … for `𝒟_{M,J}` on the
indicated segments, (18.16) `‖Ψ_f‖_∞ + ‖∇Ψ_f‖_∞ + r^{-2}‖∂_ΔΨ_f‖_∞ + ‖∂_{𝒟_{M,J}}Ψ_f‖_∞ ≤ CJ^{6ν₁}`. Indeed, the
denominator `r²Δ + ½ξ·𝒟_{M,J}ξ` has real part at least `J^{-ν₁} + c|ξ|²` …"

The statement is the conjunction of four clauses.

Clause map (paper clause; Lean form; difference and reason):

* (1) "`c_* Id ⪯ ā ⪯ ¼Id`": for every admissible law and every `A` with `IsHomogenizedMatrix μc A`, `IsLoewnerBetween c_* (1/4) A`.
* (2) "`𝒟_{M,J}(E)` is uniformly elliptic and bounded on `I'`": for the law, a bulk interval `I' = [a, b] ⊂ (-2,2)` and the
  structural parameters (the prefix of Theorem 3.3 restricted to the items used: `∃ ν₀max γ₂max > 0`,
  `∃ Cemp₀ qStar₀ m₀`, `∀ p` admissible, `∀ C_emp`, with the conditions of Theorem 3.3), `∃ lo hi > 0` and `∃ M₀` such that for `M ≥ M₀`, every
  level `j`, `E ∈ I'`, every choice `sol` of upper solutions at `(s_J, E + iJ^{-10})` and every `D` with `IsDiffusionMatrixJ`,
  `IsLoewnerBetween lo hi D`. ("as is every matrix on the segment" follows by convexity; not restated.)
* (3) "`ū = v_*(E)Ψ_f`": deterministic form: for a symmetric `a` with `IsLoewnerBetween lo hi a` (`lo > 0`), `ρ > 0`, `v > 0`,
  `κ = r²Δ` with `Re κ > 0`, a real test `f` (smooth, compact support), every decaying solution `ū` of
  `(-div a∇ + (κ/v)ρ)ū = ρf` (`IsDecayingSolution a ρ (κ/v) f ū`, the first equation of (16.5) at `ζ = κ/v`) equals
  `v · rowSolution (diffusionMatrixOf v ρ a) κ f` (`𝒟 = 2va/ρ`). This is the identity for every coefficient triple; the paper
  applies it to `(a_J, ρ_J, v_*(E))`.
* (4) (18.16): for ellipticity bounds `0 < lo ≤ hi` and `ν₁ > 0` there is `C` such that for `J ≥ 1`, every real test
  `f` with `tsupport f ⊆ B(0, J^{ν₁})` and `‖D^i f‖ ≤ J^{ν₁}` (`i ≤ 12`; the tests of Proposition 18.2), every symmetric `D` with
  `lo Id ⪯ D ⪯ hi Id` (the segments), every `κ = r²Δ` with `Re κ ≥ J^{-ν₁}` (`r²η ≥ J^{-ν₁}`), and every `u`: `Ψ = rowSolution D
  κ f` is differentiable at `u`, in `κ` and along every direction `W` of matrices (`deriv`/`fderiv` are junk `0`
  otherwise), and `|Ψ(u)| + ‖∇Ψ(u)‖ + |∂_κΨ(u)| ≤ CJ^{6ν₁}`, `|∂_t Ψ_{D+tW}(u)|_{t=0} ≤ CJ^{6ν₁}‖W‖`. `r^{-2}∂_Δ = ∂_κ`.

Not vacuous: (1) is satisfied by the constant laws; (3), (4) by `f = 0`; (2) by the existence of `𝒟_{M,J}` (Proposition 16.1).

Uses: Lemma 18.7 (`ū = v_*Ψ_f`, (18.16)), Proposition 18.2 (proof Step 3 : the
derivatives along the matrix segment and in `Δ`).

Words of the paper's proof: Jensen for the stationary potential and the zero potential; Proposition 16.1; Fourier multiplier
`(r²Δ + ½ξ·𝒟ξ)^{-1}`; `∫(1+|ξ|²)|f̂| ≤ CJ^{4ν₁}` by integration by parts. -/
def Stmt : Prop :=
  -- (1)
  (∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
    ∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → IsLoewnerBetween cstar (1 / 4) A) ∧
  -- (2)
  (∀ (μc : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μc cstar Rdep →
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
    ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
    ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible →
      (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
      p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
    ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ j : ℕ, ∀ E ∈ Set.Icc a b,
      let J := lengthJ M p.B j
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D → IsLoewnerBetween lo hi D) ∧
  -- (3)
  (∀ (a : Matrix (Fin 3) (Fin 3) ℝ) (lo hi ρ v : ℝ) (κ : ℂ), a.IsSymm → 0 < lo → IsLoewnerBetween lo hi a → 0 < ρ → 0 < v →
    0 < κ.re → ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ ub : R3 → ℂ, IsDecayingSolution a ρ (κ / v) (fun x => (f x : ℂ)) ub →
      ∀ x, ub x = (v : ℂ) * rowSolution (diffusionMatrixOf v ρ a) κ f x) ∧
  -- (4)
  ∀ lo hi ν₁ : ℝ, 0 < lo → lo ≤ hi → 0 < ν₁ →
  ∃ C : ℝ, ∀ J : ℝ, 1 ≤ J →
  ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) →
    (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
  ∀ D : Matrix (Fin 3) (Fin 3) ℝ, D.IsSymm → IsLoewnerBetween lo hi D →
  ∀ κ : ℂ, J ^ (-ν₁) ≤ κ.re → ∀ u : R3,
    DifferentiableAt ℝ (rowSolution D κ f) u ∧
    DifferentiableAt ℂ (fun κ' => rowSolution D κ' f u) κ ∧
    ‖rowSolution D κ f u‖ + ‖fderiv ℝ (rowSolution D κ f) u‖ + ‖deriv (fun κ' => rowSolution D κ' f u) κ‖ ≤
      C * J ^ (6 * ν₁) ∧
    ∀ W : Matrix (Fin 3) (Fin 3) ℝ, W.IsSymm →
      DifferentiableAt ℝ (fun t : ℝ => rowSolution (D + t • W) κ f u) 0 ∧
      ‖deriv (fun t : ℝ => rowSolution (D + t • W) κ f u) 0‖ ≤ C * J ^ (6 * ν₁) * matOpNorm W

end QD.RowsContinuumClaim
