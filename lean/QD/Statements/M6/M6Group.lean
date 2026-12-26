module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Ito
public import QD.Defs.M1.Walk

/-!
# Lemma 10.5 (the contribution of one site or bond): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M6Group

/-- **Lemma 10.5**.

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`, `C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; every admissible value is allowed (the paper's choice is one of them).

**Deterministic form.** "Up to the stopping time" is a statement at each time `s` at which the bounds (10.10) hold
(`QD.M6.StoppingBounds`, non-strict): for every Hermitian `H'` of range one (the path `H^Λ_s` at that time), every
`g` that is the upper solution (`η > 0`) or the positive branch (`η = 0`) of (2.2) with `H'` at `s`, and `G = G_s`. No
probability enters.

Coefficients (§10.3, `QD/Defs/M2/Ito.lean`): the directions `ι : CubeDirection Λ M` with `V_ι = QD.direction S ι`, the
groups `𝒜` are the roots `b : Root Λ` (a site or an unoriented bond) with chosen site `x₀ = b.site`, `ι ∈ 𝒜` iff `ι.root = b`;
`ξ_ι = QD.traceCoeff S s G V_ι`, `b_𝒜 = QD.rootTraceDrift S s G b`, `Φ_ι = QD.resolventNoise S s G ι`, `𝒲_𝒜 = QD.rootDrift S s G b`; for the
two-resolvent matrix `X = 𝒳(G, G₂)` with the second resolvent `G₂ = G` (repeated parameter, `X⁺⁺`) or `G₂ = G^*` (conjugate parameter,
`X⁺`; "these same coefficients for the repeated parameter and their adjoints for the conjugate parameter": the formulas evaluated at
`G^*` are the adjoints), `N_ι = QD.pairNoise S s G G₂ ι` and `Ψ_𝒜 = QD.pairRootDrift S s G G₂ b`.

Clause map (paper clause; Lean form; difference and reason):

* "Up to the stopping time, for either choice of the second resolvent and every group `𝒜` with chosen site `x₀`": `∀ G₂ ∈ {G, G^*}`,
  `∀ b : Root Λ`; `C_q` after all the choices ("`C_q` may depend on these choices").
* "`|ξ(x)|_𝒜 + M√h |b_𝒜(x)| ≤ C_q M⁻¹ f(x, x₀)`": `|·|_𝒜` the Euclidean norm over `ι ∈ 𝒜`.
* "`|N(x,y)|_𝒜 + M√h |Ψ_𝒜(x,y)| ≤ C_q M⁻¹ p(x,x₀)p(y,x₀)p(x,y)`".
* "`‖(𝒲_𝒜)_{xy}‖ ≤ C_q M^{-2} h^{-1/2} p(x,x₀)p(y,x₀)`": operator norm of the block.

Satisfiable and not vacuous: the stopping bounds hold at `s = 0` (`M6ToStopClaim`).

Uses: `M6EntriesClaim` (summing over groups), Lemma 10.6, Lemma 10.7 (via (10.20), (10.21)), Lemma 10.8
(`𝒲_𝒜`, the second bound of (10.36)).

Words of the paper's proof: `𝒮(x,y) = ∑_u f(x₀,u)p(x,u)p(u,y)` ((10.18)); the covariance of (H) and `‖G_{xy}‖ ≤ C_op p(x,y)`;
(10.12) and (10.6); the Gaussian contraction `∑_ι (V_ι)_{aa'} Tr(ZV_ι) = M⁻¹(S_𝒜)_{aa'}Z_{aa'}` ((10.19));
Cauchy–Schwarz in `ι`; `τh² ≤ 1`, `τ²h^{7/2} ≤ h^{-1/2}`. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq : ℝ, 0 < Cq ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (η = 0 → s < 1) → heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → IsRangeOne H' → ∀ g : Λ → ℂ,
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    (if 0 < η then IsUpperSolution H' S s z g else IsPositiveBranch H' S s E g) →
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop s η z m H' g →
    let G := shiftedResolvent H' S s z g
    let τ : ℝ := 1 - s
    let h : ℝ := heightLength τ η
    let f : Λ → Λ → ℝ := fun x y => M6.sqProfile Cpr q h x.1 y.1
    let p : Λ → Λ → ℝ := fun x y => profile Cpr q h x.1 y.1
    ∀ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G₂ = G ∨ G₂ = Gᴴ) → ∀ bA : Root Λ, ∀ x y : Λ,
      let dirs := Finset.univ.filter (fun ι : CubeDirection Λ M => ι.root = bA)
      let x₀ := bA.site
      √(∑ ι ∈ dirs, ‖traceCoeff S s G (direction S ι) x‖ ^ 2) + M * √h * ‖rootTraceDrift S s G bA x‖ ≤
          Cq * (M : ℝ)⁻¹ * f x x₀ ∧
      √(∑ ι ∈ dirs, ‖pairNoise S s G G₂ ι x y‖ ^ 2) + M * √h * ‖pairRootDrift S s G G₂ bA x y‖ ≤
          Cq * (M : ℝ)⁻¹ * p x x₀ * p y x₀ * p x y ∧
      matOpNorm (block (rootDrift S s G bA) x y) ≤ Cq * (M : ℝ) ^ (-2 : ℝ) * h ^ (-(1 / 2) : ℝ) * p x x₀ * p y x₀

end QD.M6Group
