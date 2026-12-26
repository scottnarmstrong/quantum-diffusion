module

public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Walk

/-!
# Text claim `M6RefboundClaim` (the reference `K_s^+` is bounded by the squared profile): the exact statement

Source: §10.1.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M6RefboundClaim

/-- **Text claim `M6RefboundClaim`**, §10.1.

Setting (§10): conductances with (C3), the cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `E ∈ I = [a, b']` (bulk), `0 ≤ η ≤ 1`,
`s ∈ [0, 1]` with `1 - s + η > 0` (at `η = 0`, `s < 1`), `h = QD.heightLength (1 - s) η`, `m = msc(z)` at `z = E + iη` (`QD.scStieltjes`,
resp. `QD.mscBoundary E` at `η = 0`), `K_s^+ = K_s(z, z̄) = QD.walkKernel S s m m̄`. `A` is the multiple of `n` in `h ≤ Cn`; `C, c`
depend on `I, c_*, A`.

Clause map (paper clause; Lean form; difference and reason):

* "By (5.11), for `h ≤ Cn`, `0 ≤ (K_s^+)_{xy} ≤ C/(1+|x-y|_∞) exp(-c|x-y|_∞/h)`": the entries are real (`Im = 0`) and the real part
  lies between the bounds. Added (rule 3): `λ - sS` is invertible, so `K_s^+` is a genuine inverse.
* "`≤ C f_h(x,y)`. The last inequality holds for all `q` with the same `C` by taking `C_pr ≥ 1/c`": `∃ C_pr⁰ ≥ 1` (namely `max(1, 1/c)`),
  then for every `C_pr ≥ C_pr⁰` and every order `q ≥ 1`, `(K_s^+)_{xy} ≤ C f_h(x,y)` with `f_h = QD.M6.sqProfile C_pr q h`.

Satisfiable and not vacuous: `s = 0`, `η = 1`, `h = 1/√2 ≤ An` for `n ≥ 1/A`.

Uses: Proposition 10.1, Proposition 10.3 (the choice `C_pos ≥ 4C`, §10.2; the stopping bounds strict at `s = 0`), Lemma 10.11.

Words of the paper: (5.11) (Lemma 5.5); `(1 + a/q)^{-q} ≥ e^{-a}`. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η →
    let S := walkMatrix cd Λ
    let m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E
    let h := heightLength (1 - s) η
    h ≤ A * n →
    IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
    (∀ x y : Λ, (walkKernel S s m (conj m) x y).im = 0 ∧ 0 ≤ (walkKernel S s m (conj m) x y).re ∧
      (walkKernel S s m (conj m) x y).re ≤ C / (1 + (supDist x.1 y.1 : ℝ)) * Real.exp (-c * (supDist x.1 y.1 : ℝ) / h)) ∧
    ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∀ q : ℝ, 1 ≤ q → ∀ x y : Λ,
      (walkKernel S s m (conj m) x y).re ≤ C * M6.sqProfile Cpr q h x.1 y.1

end QD.M6RefboundClaim
