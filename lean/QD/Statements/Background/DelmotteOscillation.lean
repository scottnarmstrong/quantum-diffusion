module

public import QD.Defs.M1.Lattice

/-!
# Decay of the oscillation of harmonic functions of the lazy conductance walk on `ℤ³` (Delmotte)
-/

@[expose] public section

namespace QD.DelmotteOscillation

/-- **Oscillation decay for `S`-harmonic functions on `ℤ³`: `osc_{Q_R} u ≤ θ osc_{Q_{4R}} u` with `θ < 1`, for large `R`.**

Source: T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat. Iberoam. 15 (1999),
Theorems 3.8 and 3.10 as cited by the paper (elliptic Harnack inequality for the lazy, uniformly elliptic walk on `ℤ³`); the
oscillation decay is the standard consequence of the Harnack inequality (De Giorgi–Nash–Moser), and it is the form in which
the paper uses Delmotte here.

The paper's sentences (proof of Lemma 5.6, Step 1 of Lemma 5.6): "For every sufficiently large integer
`R ≤ n/8` and every real `u` with `(Id - S)u = 0` on `Q_{4R-1}`, we show that `osc_{Q_R} u ≤ (1-c) osc_{Q_{4R}} u`
(5.17). With `φ` and `S̃` as in the proof of Lemma 5.5, the function `u∘φ` is `S̃`-harmonic within distance
`4R-1` of `x` … By Delmotte's theorems [3.8 and 3.10], applied to solutions constant in time, there is `C_H` depending only
on `c_*` such that, for `r ≥ 198`, a function that is nonnegative on the ball of radius `r+1` about `x` in the graph distance and
`S̃`-harmonic on the ball of radius `r` has supremum at most `C_H` times its infimum on the ball of radius `0.99r`. … Applying
this to `u∘φ - min_{Q_{4R}} u` and `max_{Q_{4R}} u - u∘φ` … gives (5.17) with `1-c = (C_H-1)/(C_H+1)`."

**Choice of form.** The Harnack inequality is, in the paper, only a means to (5.17) ("applied to … and adding the two
inequalities"). This statement is (5.17) for the walk on all of `ℤ³` (the walk `S̃` of the paper, folded back to the
cube `Λ` by `φ`), i.e. exactly what the paper deduces from Delmotte at this point and nothing more. It is implied by the
Harnack inequality as the paper shows, and it can be proved without the Harnack inequality . The
paper's Harnack sentence (with `0.99r`, `r ≥ 198`) is therefore not stated separately: no other proof uses it.

Clause map (source clause; Lean form; difference and reason):
* "constants depending only on `c_*`", "every sufficiently large integer `R`", "`1 - c`":
  `∀ cstar, 0 < cstar → ∃ (R₀ : ℕ) (θ : ℝ), θ < 1 ∧ ∀ cond … ∀ x R, R₀ ≤ R → …`; `θ` is the paper's `1 - c`, chosen with `R₀`
  before the conductances, the centre and the radius.
* the walk `S̃` (conductances at least `c_*`, holding probabilities at least `½`): `cond : Cond` with
  `∀ x j, cstar ≤ cond x j` and `∀ x, cond.degree x ≤ 1/2`, and `S = QD.walk cond`.
* "`Q_R = {y : |x - y|_∞ ≤ R}`": `QD.supDist x y ≤ R`. On `ℤ³` there are no faces; the restriction `R ≤ n/8` of the paper
  concerns the cube `Λ` and is handled there by the folding `φ` (which fixes `x` and does not increase `|· - x|_∞`).
* "`(Id - S)u = 0` on `Q_{4R-1}`": `∀ y, supDist x y + 1 ≤ 4R → ∑_{z ∈ box (y-1) (y+1)} S_yz u_z = u_y`; `S_yz` vanishes for
  `|y - z|₁ > 1`, so the finite sum over the `ℓ^∞` unit box is `(S u)_y`. Written with `+ 1` to avoid natural subtraction.
* "`osc_{Q_R} u ≤ (1-c) osc_{Q_{4R}} u`": for all bounds `lo ≤ u ≤ hi` on `Q_{4R}` and all `y, y' ∈ Q_R`,
  `u y - u y' ≤ θ (hi - lo)`; taking `lo = min_{Q_{4R}} u`, `hi = max_{Q_{4R}} u` and the extremal `y, y'` gives the oscillation
  form (`QD.osc`); conversely the oscillation form gives this. The bounded form avoids `Finset.sup'` and its nonemptiness
  proof.

Uses: proof of Lemma 5.6 ((5.17), Step 1 of Lemma 5.6), applied (Step 3,
to `u - w` at radius `⌊R/4⌋`); hence (5.16) and (5.18) (§5.4) and their uses in §§6–9.
No other proof cites Delmotte's Harnack inequality.

Satisfiable hypotheses: constant conductances `κ ∈ (0, 1/12]` (see `QD.DelmotteHeatKernel`); constant functions are
harmonic. Not vacuous: no junk value is read. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar →
    ∃ (R₀ : ℕ) (θ : ℝ), θ < 1 ∧
      ∀ cond : Cond, (∀ x : Site, ∀ j : Fin 3, cstar ≤ cond x j) → (∀ x : Site, cond.degree x ≤ 1 / 2) →
        ∀ (x : Site) (R : ℕ), R₀ ≤ R → ∀ u : Site → ℝ,
          (∀ y : Site, supDist x y + 1 ≤ 4 * R → ∑ z ∈ box (y - 1) (y + 1), walk cond y z * u z = u y) →
          ∀ lo hi : ℝ, (∀ y : Site, supDist x y ≤ 4 * R → lo ≤ u y ∧ u y ≤ hi) →
            ∀ y y' : Site, supDist x y ≤ R → supDist x y' ≤ R → u y - u y' ≤ θ * (hi - lo)

end QD.DelmotteOscillation
