module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Ito
public import QD.Defs.M1.Walk
public import QD.Defs.M2.Displacement

/-!
# Text claim `M6EntriesClaim` ((10.20), (10.21): summed coefficient bounds): the exact statement

Source: proof of Lemma 10.5, §10.3.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M6EntriesClaim

/-- **Text claim `M6EntriesClaim`** ((10.20), (10.21)), proof of Lemma 10.5, §10.3.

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

* ((10.20)) "`∑_ι |ξ_ι(x)|² ≤ C_q h/M²`, `∑_𝒜 |b_𝒜(x)| ≤ C_q h^{3/2}/M²`, `(∑_ι |N_ι(x,y)|²)^{1/2} ≤ C_q h f(x,y)/M`,
  `∑_𝒜 |Ψ_𝒜(x,y)| ≤ C_q h² f(x,y)/M²`": literally, sums over all directions and all groups, for both second resolvents.
* "For a family of matrices `(B_ι)` let `𝒱(B) = max(‖∑ B_ιB_ι^*‖, ‖∑ B_ι^*B_ι‖)`": `QD.familyVariance`.
* ((10.21)) "For every collection `ℬ` of groups, `𝒱(N)^{1/2} ≤ C_q h³/M`, `‖∑_{𝒜∈ℬ} Ψ_𝒜‖ ≤ C_q h⁴/M²`" and "also on restricting
  the noise to a subcollection": for every `ℬ : Finset (Root Λ)`, `𝒱` of the family `(N_ι)` over the directions of the groups in `ℬ`
  (written as the family over all directions with the coefficients outside `ℬ` replaced by `0`, which have no
  contribution to `𝒱`; the whole noise is `ℬ = univ`), and the norm of the sum of `Ψ_𝒜` over `ℬ` (operator norms of site matrices).

Satisfiable and not vacuous: as `QD.M6Group.Stmt`.

Uses: Lemma 10.6 (brackets and drifts of the entries), Lemma 10.7 ((10.21) for the noise of `𝒴` and the drift).

Words of the paper: at most seven groups with the same chosen site; Lemma 10.5 and Lemma 10.4; `f(x,y)(f*f)(x,y)` and
`p(x,y)(p*p)(x,y)`; the triangle inequality in the direction index; Schur's test. -/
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
    ∀ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (G₂ = G ∨ G₂ = Gᴴ) →
    (∀ x y : Λ,
      ∑ ι : CubeDirection Λ M, ‖traceCoeff S s G (direction S ι) x‖ ^ 2 ≤ Cq * h / (M : ℝ) ^ 2 ∧
      ∑ bA : Root Λ, ‖rootTraceDrift S s G bA x‖ ≤ Cq * h ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 ∧
      √(∑ ι : CubeDirection Λ M, ‖pairNoise S s G G₂ ι x y‖ ^ 2) ≤ Cq * h * f x y / M ∧
      ∑ bA : Root Λ, ‖pairRootDrift S s G G₂ bA x y‖ ≤ Cq * h ^ 2 * f x y / (M : ℝ) ^ 2) ∧
    ∀ ℬ : Finset (Root Λ),
      √(familyVariance (fun ι : CubeDirection Λ M => if ι.root ∈ ℬ then pairNoise S s G G₂ ι else 0)) ≤ Cq * h ^ 3 / M ∧
      matOpNorm (∑ bA ∈ ℬ, pairRootDrift S s G G₂ bA) ≤ Cq * h ^ 4 / (M : ℝ) ^ 2

end QD.M6EntriesClaim
