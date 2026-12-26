module

public import QD.Defs.M6.Profiles
public import QD.Defs.M2.Directions

/-!
# Proposition 10.1 (The short lengths): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.Short

/-- **Proposition 10.1** (remarks §10.1; proof Proposition 10.3, proof of Lemma 10.11).

Setting (§10): conductances `c` with (C3) (`0 < c_* ≤ 1/12`, `c_* ≤ c_{x,j}`, degree at most `1/2`), the cube `Λ` of side
`n`, `S = QD.walkMatrix c Λ`, the path `H^Λ_s = QD.hermitianBM S W s` from zero driven by a Brownian family `W` on a filtered probability
space (`QD.IsBrownianFamily`; (H) conditionally on the fixed field, as in `QD.Everylength.Stmt`). The bulk interval `I = [a, b']`,
`-2 < a ≤ b' < 2`; "the fixed multiple of `n` allowed in the bound on `h`" is `A > 0`; the constants `C, c` depend on `I, c_*, A`.
`h = QD.heightLength (1 - s) η`, the profiles `f_h = QD.M6.sqProfile`, `p_h = QD.profile` (§10.1). "The upper solution … on the
positive branch if `η = 0`": `QD.IsUpperSolution` at `z = E + iη` (`η > 0`), `QD.IsPositiveBranch` at `E` (`η = 0`, `s < 1`), with
`G_s = QD.shiftedResolvent`, `m = msc(z)` (`QD.scStieltjes z`, resp. `QD.mscBoundary E`).

Constants (item 10.1): "`C_pr ≥ 1` depending only on the walk estimate": `∃ C_pr⁰ ≥ 1, ∀ C_pr ≥ C_pr⁰`
(a larger `C_pr` only weakens the profile bound). The constants `c, C` of (10.3) and the threshold `L₀` on `L` are
"independent of the order and the power `b`" (proof of Lemma 10.11) and of `D`: chosen before `b`, `q`, `D` (needed by §12.3, where
`C_emp` is chosen from them before the order). "Fix `b > 0`, `q ≥ 1` and `D > 0`"; "`C_q` may depend on `b`"; "the threshold on `M`
may also depend on `D`": `∀ b q, ∃ C_q, ∀ D, ∃ M₀`. `q` is real (`QD.profile` takes a real order).

Clause map (paper clause; Lean form; difference and reason):

* "Suppose that `log(n+1) ≤ M^{0.95}` and prescribe `z = E + iη` with `η = 0` or `n^{-2} ≤ η ≤ 1`": literally; `E ∈ I`.
* "For sufficiently large `M`, outside an event of probability at most `(n+M)^{-D}`": `P {ω | ¬ …} ≤ (n+M)^{-D}` (outer measure).
* "at every time `s` with `h ≤ min(M^b, Cn)`": every `s ∈ [0, 1]` (`s < 1` if `η = 0`, §10) with `h(s) ≤ min(M^b, An)`.
* "the upper solution exists, on the positive branch if `η = 0`": `∃ g, Branch`.
* ((10.2)) "for every `x, y ∈ Λ`, `‖(G_s)_{xy}‖ ≤ C_q p_h(x,y)`, `|g_x - msc| ≤ C_q M^{-0.50}`,
  `dist((Im g, X_s^+), (Im msc 𝟙, K_s^+)) ≤ M^{-0.49}`": for every `g` with `Branch` (the solution is unique, Proposition 5.1; stating
  the bounds for every such `g` avoids presupposing it); `‖·‖ = QD.matOpNorm` of `QD.block`; the distance is (5.28) on the
  singleton grid ("Here `dist` is the distance (5.28), also at `η = 0`", §10.1 "We use the singleton grid"):
  `QD.distFromWalk S (cellAverage (singletonGrid Λ)) s z z̄ m m̄ g ḡ (𝒳(G, G^*))`, as in `QD.M6.StoppingBounds`.
* "For each prescribed time `s_L = 1 - L^{-2}` with `L` sufficiently large, `η ≤ 2L^{-10}` and `h(s_L)` in the same range, outside a
  further event of probability at most `(n+M)^{-D}`, for every `x ∈ Λ`, `c Id ⪯ Im(G_{s_L})_{xx} ⪯ C Id`" ((10.3)): `L ≥ L₀`,
  for every `g` with `Branch` at `s_L`; Loewner order as `PosSemidef` of the differences.
* Added (proved at the proof of Lemma 10.11 "give (10.3) and `‖G_{xx}‖ ≤ C`, with constants independent of the order and the power
  `b`", used by Proposition 10.3 for `C_emp`): `‖(G_{s_L})_{xx}‖ ≤ C` on the same event.
* "By adjunction … lower parameter", "For a prescribed list … union of the exceptions" (§10.1): remarks, not restated.

Satisfiable and not vacuous: the bounds are nontrivial (the event has probability close to one for large `M`).

Uses: Proposition 10.3 (power `b + 1`, (10.3) at `s_J`), Proposition 12.4 and `M7bEveryJ0Claim` (the
diagonal constants chosen before `C_emp` and the order), Lemma 14.21 (§14.2), Lemma 15.5, Proposition 9.2 (its remark ).

Words of the paper's proof: the stopping time (10.10); Lemma 10.5, (10.20), (10.22), (10.23);
Lemma 10.6, Lemma 10.7 and Proposition 5.9 ((10.32)); Lemma 10.9, Lemma 10.10; Lemma 10.11; the near and far
entries; nets for `‖H‖`; for (10.3): `z_* = z + τ msc`, `G⁰`, (10.46), a cube of side `l`, Proposition 9.2. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ c₁ C₁ L₀ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 1 ≤ L₀ ∧
  ∀ b : ℝ, 0 < b → ∀ q : ℝ, 1 ≤ q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω => hermitianBM S W s ω
    let Branch : ℝ≥0 → Ω → (Λ → ℂ) → Prop := fun s ω g =>
      if 0 < η then IsUpperSolution (H s ω) S s z g else IsPositiveBranch (H s ω) S s E g
    let InRange : ℝ≥0 → Prop := fun s =>
      (s : ℝ) ≤ 1 ∧ (η = 0 → (s : ℝ) < 1) ∧ heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n)
    P {ω | ¬ ∀ s : ℝ≥0, InRange s → (∃ g, Branch s ω g) ∧ ∀ g, Branch s ω g →
        (∀ x y, matOpNorm (block (shiftedResolvent (H s ω) S s z g) x y) ≤
          Cq * profile Cpr q (heightLength (1 - s) η) x.1 y.1) ∧
        (∀ x, ‖g x - m‖ ≤ Cq * (M : ℝ) ^ (-0.5 : ℝ)) ∧
        distFromWalk S (cellAverage (M6.singletonGrid Λ)) s z (conj z) m (conj m) g (fun x => conj (g x))
            (twoRes (shiftedResolvent (H s ω) S s z g) (shiftedResolvent (H s ω) S s z g)ᴴ) ≤
          ENNReal.ofReal ((M : ℝ) ^ (-0.49 : ℝ))} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ sL : ℝ≥0, (sL : ℝ) = 1 - L ^ (-2 : ℝ) → η ≤ 2 * L ^ (-10 : ℝ) →
      heightLength (1 - sL) η ≤ min ((M : ℝ) ^ b) (A * n) →
      P {ω | ¬ ∀ g, Branch sL ω g → ∀ x,
          (matImPart (block (shiftedResolvent (H sL ω) S sL z g) x x) - ((c₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef ∧
          (((C₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart (block (shiftedResolvent (H sL ω) S sL z g) x x)).PosSemidef ∧
          matOpNorm (block (shiftedResolvent (H sL ω) S sL z g) x x) ≤ C₁} ≤ ENNReal.ofReal (((n : ℝ) + M) ^ (-D))

end QD.Short
