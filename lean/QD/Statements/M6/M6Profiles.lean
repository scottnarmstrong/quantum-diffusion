module

public import QD.Defs.M6.Profiles

/-!
# Lemma 10.4 (sums and convolutions of profiles): the exact statement
-/

@[expose] public section

namespace QD.M6Profiles

/-- **Lemma 10.4**.

Setting (§10.1, §10.2): `f = f_h = QD.M6.sqProfile C_pr q h` and `p = p_h = QD.profile C_pr q h` of order `q` at the current length `h`;
"Since `h ≥ 1/√2`" (`h = (1 - s + η)^{-1/2}` with `1 - s + η ≤ 2`): hypothesis `1/√2 ≤ h`. `C_pr ≥ 1`. Powers of a profile act
on entries and `*` is summation over the intermediate site. The sites range over `ℤ³`; the sums are over an arbitrary finite
set `Λ` of sites (for the cube, and for every finite subset of `ℤ³`; uniform in `Λ`, which is the bound for the sum over `ℤ³`).

Constants: `C` depends on `C_pr` only and is independent of `q` ("with `C` independent of `q`" in (10.7); in (10.5) the profile
decreases in `q`, `M6MonotoneClaim`, and the proof sums at `q = 40`); `C_q` depends also on `q`: `∀ C_pr ≥ 1, ∃ C, ∀ q ≥ 40, ∃ C_q`.

Clause map (paper clause; Lean form; difference and reason):

* "For `q ≥ 40`, uniformly in the initial site, `∑_y f(x,y) ≤ Ch²`, `∑_y f(x,y)² ≤ Ch`, `∑_y p(x,y) ≤ Ch^{5/2}`" ((10.5)): for every
  `x ∈ ℤ³` and finite `Λ`.
* ((10.6)) "`f*f ≤ C_q min(h, h²f)`, `p*p ≤ C_q min(h², h^{5/2}p)`, `f²*f ≤ C_q hf`, `f^{3/2}*p ≤ C_q h^{3/2}p`": at every pair
  `(x, y)`, the intermediate site over `Λ`.
* ((10.7)) "For `|x-y|_∞ ≥ C_pr q²h` we have, with `C` independent of `q`, `(f*f)(x,y) ≤ Ch²f(x,y)`, `∂_s log f_h(x,y) ≥ qh²/4`": the
  first literally. For the second, `h = h(s) = QD.heightLength (1 - s) η` with `η ≥ 0` and `1 - s + η > 0`; the derivative is asserted
  to exist (`HasDerivAt`, so the paper's `∂_s` is not Lean's junk `deriv`) with value at least `qh²/4`, under
  `QD.M6.IsFarTime C_pr q η x y s`
  (`C_pr q² h(s) ≤ |x-y|_∞`). The hypothesis `h ≥ 1/√2` is not needed for this clause and is not assumed there.

Satisfiable and not vacuous: `Λ = {x}` (single terms); the far condition holds for distant pairs.

Uses: Lemma 10.5, Lemma 10.6, Lemma 10.7, Lemma 10.8, Lemma 10.9, Lemma 10.10, Lemma 10.11, Proposition 10.1, Proposition 10.3
(the sums with `q ≥ 40`, convolutions at the working order `q ≥ 10003`, (10.7) in the moment and pole arguments).

Words of the paper's proof: a shell of radius `r` has at most `C(1+r)²` sites; Cauchy–Schwarz; one leg of length at least `ℓ/2`; the
split at `ℓ ≤ h`; `(1 + r₁/(C_pr qh))(1 + r₂/(C_pr qh)) ≥ (1 + ℓ/(C_pr qh))(1 + r₁/(4C_pr qh))`; the derivative
`qh²ℓ/(2(C_pr qh + ℓ))`. -/
def Stmt : Prop :=
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 40 ≤ q → ∃ Cq : ℝ, 0 < Cq ∧
    (∀ (Λ : Finset (Fin 3 → ℤ)) (h : ℝ), 1 / √2 ≤ h →
      let f : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := M6.sqProfile Cpr q h
      let p : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := profile Cpr q h
      -- (10.5)
      (∀ x, ∑ y ∈ Λ, f x y ≤ C * h ^ 2 ∧ ∑ y ∈ Λ, f x y ^ 2 ≤ C * h ∧ ∑ y ∈ Λ, p x y ≤ C * h ^ (5 / 2 : ℝ)) ∧
      -- (10.6)
      (∀ x y,
        ∑ u ∈ Λ, f x u * f u y ≤ Cq * min h (h ^ 2 * f x y) ∧
        ∑ u ∈ Λ, p x u * p u y ≤ Cq * min (h ^ 2) (h ^ (5 / 2 : ℝ) * p x y) ∧
        ∑ u ∈ Λ, f x u ^ 2 * f u y ≤ Cq * h * f x y ∧
        ∑ u ∈ Λ, f x u ^ (3 / 2 : ℝ) * p u y ≤ Cq * h ^ (3 / 2 : ℝ) * p x y) ∧
      -- (10.7), first estimate
      ∀ x y, Cpr * q ^ 2 * h ≤ supDist x y → ∑ u ∈ Λ, f x u * f u y ≤ C * h ^ 2 * f x y) ∧
    -- (10.7), the growth of the profile in time
    ∀ (η s : ℝ) (x y : Fin 3 → ℤ), 0 ≤ η → 0 < 1 - s + η → M6.IsFarTime Cpr q η x y s →
      ∃ d : ℝ, HasDerivAt (fun s' => Real.log (M6.sqProfile Cpr q (heightLength (1 - s') η) x y)) d s ∧
        q * heightLength (1 - s) η ^ 2 / 4 ≤ d

end QD.M6Profiles
