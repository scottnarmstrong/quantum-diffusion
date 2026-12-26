module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk

/-!
# Lemma 5.3: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1Path

/-- **Lemma 5.3**.

Standing assumptions of §5 as in `QD.Stability.Stmt` (`0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, `M ≥ 1`).

Clause map (paper clause; Lean form; difference and reason):
* "Let `(H', z, s)` vary continuously": a path `t ↦ (Hp t, zp t, sp t)` on `[0, 1]`, each component `ContinuousOn (Icc 0 1)`; each
  `Hp t` Hermitian and `sp t ∈ [0, 1]` (standing assumptions of (5.1)).
* "starting on the positive branch": `g₀` is the branch at `t = 0`: the upper solution if `Im zp 0 > 0`, the positive branch
  (`IsPositiveBranch`) at `E = Re zp 0` if `Im zp 0 = 0` (`Branch 0 g₀`).
* "with `Im z ≥ 0` and `s < 1` whenever `Im z = 0`": for every `t ∈ [0,1]`.
* "For fixed `c' > 0` and `C' < ∞`": `∀ c' C', 0 < c'`.
* The two inequalities, "`Im z 𝟙 + τ S Im g ≥ c' 𝟙`, `‖(Id - τ X_s^{++} S)⁻¹‖ ≤ C'`": `Ok t g`; the inverse is asserted to exist
  (`IsUnit`; the paper's norm presupposes it), `X_s^{++} = twoRes G G`, operator norm `matOpNorm`. `OkStrict t g`: both strict.
* "the branch continues uniquely along the path as long as [the inequalities hold]": two clauses.
  (Uniqueness) two continuous continuations from `g₀` that solve (5.1) at `(Hp t, zp t, sp t)` and satisfy the inequalities on
  `[0, t₁]` agree there.
  (Existence as long as) if the inequalities hold at `t = 0`, there are `T ∈ [0, 1]` and a continuous continuation `g` on `[0, T]`
  from `g₀`, on the branch (`Branch t (g t)`: upper solution or positive branch) and satisfying the inequalities at every
  `t ∈ [0, T]`, with `T = 1` or some inequality an equality at `T` (`¬ OkStrict T (g T)`): the continuation stops only at the end of
  the path or where an inequality becomes an equality.
* "If both inequalities are strict initially, the continuation includes the first point of equality": a consequence of the
  existence clause (the continuation found contains `[0, T]` with an equality at `T` or `T = 1`, hence every first point of equality
  is `≤ T`); not stated separately. The existence clause is stated also when an inequality is an equality at `t = 0` (then `T = 0`
  is allowed).

Uses: Definition 8.10 ("Between corrections the branch continues up to the stopping time by Lemma 5.3"). 

Not vacuous: the constant path at `H' = 0`, `s = 0`, `z = i` with `g₀ = msc(i)𝟙` satisfies the hypotheses; the inverse is read only
under `IsUnit`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 0 < M →
  ∀ (Hp : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (zp : ℝ → ℂ) (sp : ℝ → ℝ),
    ContinuousOn Hp (Set.Icc 0 1) → ContinuousOn zp (Set.Icc 0 1) → ContinuousOn sp (Set.Icc 0 1) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (Hp t).IsHermitian ∧ 0 ≤ sp t ∧ sp t ≤ 1 ∧ 0 ≤ (zp t).im ∧ ((zp t).im = 0 → sp t < 1)) →
  ∀ c' C' : ℝ, 0 < c' →
    let S := walkMatrix c Λ
    let Jac : ℝ → (Λ → ℂ) → Matrix Λ Λ ℂ := fun t g =>
      1 - ((1 - sp t : ℝ) : ℂ) • (twoRes (shiftedResolvent (Hp t) S (sp t) (zp t) g)
        (shiftedResolvent (Hp t) S (sp t) (zp t) g) * cplx S)
    let lower : ℝ → (Λ → ℂ) → Λ → ℝ := fun t g x => (zp t).im + (1 - sp t) * (S *ᵥ fun y => (g y).im) x
    let Ok : ℝ → (Λ → ℂ) → Prop := fun t g =>
      (∀ x, c' ≤ lower t g x) ∧ IsUnit (Jac t g) ∧ matOpNorm (Jac t g)⁻¹ ≤ C'
    let OkStrict : ℝ → (Λ → ℂ) → Prop := fun t g =>
      (∀ x, c' < lower t g x) ∧ IsUnit (Jac t g) ∧ matOpNorm (Jac t g)⁻¹ < C'
    let Branch : ℝ → (Λ → ℂ) → Prop := fun t g =>
      (0 < (zp t).im ∧ IsUpperSolution (Hp t) S (sp t) (zp t) g) ∨
        ((zp t).im = 0 ∧ IsPositiveBranch (Hp t) S (sp t) (zp t).re g)
    ∀ g₀ : Λ → ℂ, Branch 0 g₀ →
      -- uniqueness of the continuation while the inequalities hold
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ g g' : ℝ → Λ → ℂ,
        ContinuousOn g (Set.Icc 0 t₁) → ContinuousOn g' (Set.Icc 0 t₁) → g 0 = g₀ → g' 0 = g₀ →
        (∀ t ∈ Set.Icc 0 t₁, SolvesShifted (Hp t) S (sp t) (zp t) (g t) ∧ Ok t (g t)) →
        (∀ t ∈ Set.Icc 0 t₁, SolvesShifted (Hp t) S (sp t) (zp t) (g' t) ∧ Ok t (g' t)) →
        Set.EqOn g g' (Set.Icc 0 t₁)) ∧
      -- existence as long as the inequalities hold
      (Ok 0 g₀ → ∃ T ∈ Set.Icc (0 : ℝ) 1, ∃ g : ℝ → Λ → ℂ,
        ContinuousOn g (Set.Icc 0 T) ∧ g 0 = g₀ ∧ (∀ t ∈ Set.Icc 0 T, Branch t (g t) ∧ Ok t (g t)) ∧
          (T = 1 ∨ ¬ OkStrict T (g T)))

end QD.M1Path
