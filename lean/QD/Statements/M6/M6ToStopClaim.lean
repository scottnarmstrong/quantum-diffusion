module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Ito
public import QD.Defs.M1.Walk

/-!
# Text claim `M6ToStopClaim` (the solution and the Ward bounds up to the stopping time): the exact statement

Source: §10.2.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M6ToStopClaim

/-- **Text claim `M6ToStopClaim`**, §10.2, with the start of the path.

Setting of §10 "up to the stopping time" (`QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`,
`C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; every admissible value is allowed (the paper's choice is one of them).

**Deterministic form.** "Up to the stopping time" is a statement at each time `s` at which the bounds (10.10) hold
(`QD.M6.StoppingBounds`, non-strict): for every Hermitian `H'` of range one (the path `H^Λ_s` at that time), every
`g` that is the upper solution (`η > 0`) or the positive branch (`η = 0`) of (2.2) with `H'` at `s`, and `G = G_s`. No
probability enters.

Constants: "`C_q` may depend on these choices, whereas `C` is independent of them": `C, c` are chosen after `C_pr` and before
the stopping constants, the order and `b`; `C_q` and `M₀` after them.

Clause map (paper clause; Lean form; difference and reason):

* "the trace bound gives `ch^{-2}𝟙 ≤ η𝟙 + τS Im g ≤ Ch^{-2}𝟙`": at every site.
* ((10.11)) "`Im G = G^* diag(η𝟙 + τS Im g) G = G diag(η𝟙 + τS Im g) G^*`": with `QD.orbDiag`.
* "Thus `‖G‖ ≤ Ch²`, and (5.3) holds also with `(X_s^+)ᵗ`": `QD.WardPair S τ η (Im g) X⁺` (both Ward identities with `Δ = η`,
  `v = Im g`); "`‖X_s^+‖ ≤ Ch²`".
* ((10.12)) "`𝓘 = (Id - τX⁺⁺S)⁻¹`, `|𝓘_{xy}| ≤ Ce^{-c|x-y|_∞} + C_q τ M^{-0.49} f(x,y)`": the inverse exists (`IsUnit`; the
  paper's `𝓘` presupposes it) and `𝓘 = QD.traceSolve S s G`.
* ((10.13)) "`‖𝓘‖ + τ‖X⁺_s‖ ≤ C`" (for sufficiently large `M`): `M ≥ M₀`.
* (§10.2) "`-Im(G⁻¹) ⪰ ch^{-2} Id ⪰ cM^{-2b} Id`": `-Im(QD.shiftedArg …) - ch^{-2} ⪰ 0` (the second inequality is `h ≤ M^b`).
* "compactness in finite volume, the implicit function theorem and uniqueness … give continuation up to and including the first
  equality": second conjunct. For a path `t ↦ H_t` of Hermitian range-one matrices, continuous on `[0, s₁]`, starting at `H_0 = 0`, with
  `[0, s₁]` in the range: if at every `t < s₁` there is a solution satisfying the stopping bounds, then there is a solution path
  `t ↦ g_t`, continuous on `[0, s₁]`, with a solution at every `t ∈ [0, s₁]` (including the first equality `s₁`).
* "At `η = 0` the relative error is also defined throughout": the invertibility of `1 + τX⁺(1 - S)` is a clause of
  `QD.M6.StoppingBounds`, so it holds wherever the bounds hold; not restated.
* Added ("At `s = 0` all bounds are strict by `msc + 1/msc = -z` and `S𝟙 = 𝟙`", used by Proposition 10.1): at `s = 0`,
  `H' = 0`, the trace field `m𝟙` is the solution, `G_0 = m Id`, and the stopping bounds hold (strictness is read off `G_0 = m Id`:
  the distances and errors vanish).

Satisfiable and not vacuous: the stopping bounds hold at `s = 0` (the last clause).

Uses: Lemma 10.5, Lemma 10.8 ((10.13), (10.11)), Lemma 10.7 (`‖G‖ ≤ Ch²`, (10.12)), Lemma 10.11 ((5.3),
row sums), Proposition 10.1 (continuation to the first equality; strict start).

Words of the paper: the trace bound and `S𝟙 = 𝟙`; the resolvent identity; row and column sums; the reference inverse
`(Id - sm²S)(Id - m²S)⁻¹`, expansion in `2S - Id`, Neumann expansion with (10.6); compactness, the implicit function
theorem, Proposition 5.1. -/
def Stmt : Prop :=
  (∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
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
    let D : Λ → ℝ := fun x => η + τ * (S *ᵥ fun y => (g y).im) x
    (∀ x, c * h ^ (-2 : ℝ) ≤ D x ∧ D x ≤ C * h ^ (-2 : ℝ)) ∧
    matImPart G = Gᴴ * orbDiag (fun x => ((D x : ℝ) : ℂ)) * G ∧ matImPart G = G * orbDiag (fun x => ((D x : ℝ) : ℂ)) * Gᴴ ∧
    matOpNorm G ≤ C * h ^ 2 ∧
    WardPair S τ (η : ℂ) (fun x => ((g x).im : ℂ)) (twoRes G Gᴴ) ∧
    matOpNorm (twoRes G Gᴴ) ≤ C * h ^ 2 ∧
    IsUnit (1 - ((τ : ℝ) : ℂ) • (twoRes G G * cplx S)) ∧
    (∀ x y, ‖traceSolve S s G x y‖ ≤ C * Real.exp (-c * (supDist x.1 y.1 : ℝ)) + Cq * τ * (M : ℝ) ^ (-0.49 : ℝ) * f x y) ∧
    matOpNorm (traceSolve S s G) + τ * matOpNorm (twoRes G Gᴴ) ≤ C ∧
    (-matImPart (shiftedArg H' S s z g) - ((c * h ^ (-2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).PosSemidef) ∧
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A → ∀ Cpr : ℝ, 1 ≤ Cpr →
  ∀ CH Cpos Cmom Cop : ℝ, 0 < CH → 4 < Cpos → 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let Branch : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℝ → (Λ → ℂ) → Prop := fun H' s g =>
      if 0 < η then IsUpperSolution H' S s z g else IsPositiveBranch H' S s E g
    -- the start of the path
    (Branch 0 0 (fun _ => m) ∧ shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) =
        m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η z m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (fun _ => m)) ∧
    -- continuation up to and including the first equality
    ∀ (Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s₁ : ℝ), 0 ≤ s₁ → s₁ ≤ 1 → (η = 0 → s₁ < 1) →
      heightLength (1 - s₁) η ≤ min ((M : ℝ) ^ b) (A * n) →
      ContinuousOn Hp (Set.Icc 0 s₁) → Hp 0 = 0 → (∀ t, (Hp t).IsHermitian ∧ IsRangeOne (Hp t)) →
      (∀ t, 0 ≤ t → t < s₁ → ∃ g, Branch (Hp t) t g ∧ M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m (Hp t) g) →
      ∃ gp : ℝ → Λ → ℂ, ContinuousOn gp (Set.Icc 0 s₁) ∧ ∀ t ∈ Set.Icc 0 s₁, Branch (Hp t) t (gp t)

end QD.M6ToStopClaim
