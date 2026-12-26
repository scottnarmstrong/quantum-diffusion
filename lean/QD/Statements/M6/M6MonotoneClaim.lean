module

public import QD.Defs.M6.Profiles

/-!
# Text claim `M6MonotoneClaim` (monotonicity of the profiles; one-step comparison): the exact statement

Source: §10.2.
-/

@[expose] public section

namespace QD.M6MonotoneClaim

/-- **Text claim `M6MonotoneClaim`**, §10.2.

`f_h = QD.M6.sqProfile C_pr q h`, `p_h = QD.profile C_pr q h` (§10.1), `C_pr ≥ 1`.

Clause map (paper clause; Lean form; difference and reason):

* "Since `(1 + a/q)^q` increases with `q` for `a ≥ 0`, it suffices to prove the bounds at a larger order": for `1 ≤ q ≤ q'` and `h > 0`,
  `f_h` and `p_h` of order `q'` are at most those of order `q` at every pair of sites.
* "Since `h ≥ 1/√2`, moving either site by one step changes the profile by a factor of at most `2exp(√2/C_pr)`, independently of `q`":
  for sites `x, x'` with `|x - x'|_∞ ≤ 1` (one step; a nearest-neighbour step is one) and every `y`, `f_h(x,y) ≤ 2exp(√2/C_pr) f_h(x',y)`
  and `f_h(y,x) ≤ 2exp(√2/C_pr) f_h(y,x')`; the same for `p_h` (the factor for `p_h = √f_h` is the square root of a number at least one,
  hence at most the same factor).
* Added ("using monotonicity of `f_h` in `h`", proof of Lemma 10.6, and "By monotonicity of (10.1) in the length", proof of Proposition
  10.3):
  for `0 < h ≤ h'`, `f_h ≤ f_{h'}` and `p_h ≤ p_{h'}`.

Satisfiable and not vacuous: `x = x'`.

Uses: Lemma 10.5, Lemma 10.8 (moving an endpoint by one step), Lemma 10.6 (monotonicity in `h`), Proposition 10.1 (decreasing the
working order to the prescribed one), Proposition 10.3 (length and order).

Words of the paper: `(1 + a/q)^q` increases in `q`; `(1 + ℓ)/(1 + ℓ') ≤ 2` and `(1 + 1/(C_pr qh))^q ≤ exp(√2/C_pr)` for `h ≥ 1/√2`. -/
def Stmt : Prop :=
  ∀ Cpr : ℝ, 1 ≤ Cpr →
    (∀ (q q' h : ℝ), 1 ≤ q → q ≤ q' → 0 < h → ∀ x y : Fin 3 → ℤ,
      M6.sqProfile Cpr q' h x y ≤ M6.sqProfile Cpr q h x y ∧ profile Cpr q' h x y ≤ profile Cpr q h x y) ∧
    (∀ (q h : ℝ), 1 ≤ q → 1 / √2 ≤ h → ∀ x x' y : Fin 3 → ℤ, supDist x x' ≤ 1 →
      M6.sqProfile Cpr q h x y ≤ 2 * Real.exp (√2 / Cpr) * M6.sqProfile Cpr q h x' y ∧
      M6.sqProfile Cpr q h y x ≤ 2 * Real.exp (√2 / Cpr) * M6.sqProfile Cpr q h y x' ∧
      profile Cpr q h x y ≤ 2 * Real.exp (√2 / Cpr) * profile Cpr q h x' y ∧
      profile Cpr q h y x ≤ 2 * Real.exp (√2 / Cpr) * profile Cpr q h y x') ∧
    ∀ (q h h' : ℝ), 1 ≤ q → 0 < h → h ≤ h' → ∀ x y : Fin 3 → ℤ,
      M6.sqProfile Cpr q h x y ≤ M6.sqProfile Cpr q h' x y ∧ profile Cpr q h x y ≤ profile Cpr q h' x y

end QD.M6MonotoneClaim
