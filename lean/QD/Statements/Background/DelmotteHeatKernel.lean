module

public import QD.Defs.Background.Walk
public import QD.Defs.M1.Lattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian upper bound for the lazy conductance walk on `ℤ³` (Delmotte)

* `QD.walkPow c k x y`: the `k`-step transition kernel `(S^k)_{xy}` of the walk `S = QD.walk c` on `ℤ³`.
* `QD.DelmotteHeatKernel.Stmt`: `(S^k)_{xy} ≤ C k^{-3/2} exp(-c |x-y|_∞² / k)` for `k ≥ 1`, with `C, c` depending
  only on `c_*`.
-/

@[expose] public section

namespace QD.DelmotteHeatKernel

/-- **Gaussian upper bound for the `k`-step kernel of a lazy, uniformly elliptic conductance walk on `ℤ³`.**

Source: T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*, Rev. Mat. Iberoam. 15 (1999),
Theorems 1.7 and 3.8 as cited by the paper (discrete time: on a graph with the laziness condition `Δ(α)`, volume doubling and
the Poincaré inequality give the Gaussian upper bound `p_n(x,y)/m(y) ≤ C V(x,√n)⁻¹ exp(-c d(x,y)²/n)`; for `ℤ³` with
conductances in `[c_*, ½]` doubling and Poincaré hold with constants depending only on `c_*`, by comparison with the simple
random walk, as the paper says); see also M. Barlow, *Random walks and heat kernels on graphs* (CUP, 2017). Here `m ≡ 1` (the
walk is symmetric and stochastic),
`V(x, √k) ≍ k^{3/2}` on `ℤ³`, and the graph distance `|x-y|₁` is comparable to `|x-y|_∞` (factor `3`).

The paper's sentence (proof of Lemma 5.5, proof of Lemma 5.5, Step 2): "The conductances of `S̃` are at least
`c_*` … Delmotte's theorems [1.7 and 3.8] then gives `(S̃^k)_{xỹ} ≤ C k^{-3/2} exp(-c|x-ỹ|_∞²/k)` for `k ≥ 1`, with `C, c`
depending only on `c_*`." The walk `S̃` there is the folded walk on `ℤ³` with holding probabilities at least `½`
(`QD.foldedConductance`), whose conductances are at least `c_*` and whose degrees are at most `½` by (C3).

Clause map (source clause; Lean form; difference and reason):
* "constants `C, c` depending only on `c_*`": `∀ cstar, 0 < cstar → ∃ C c, 0 < C ∧ 0 < c ∧ ∀ cond, …`; the constants are chosen
  before the conductances.
* "conductances on the nearest-neighbour bonds of `ℤ³`, at least `c_*`": `cond : Cond` (`cond x j = c_{x, x+e_j}`,
  symmetry and vanishing off bonds built in) with `∀ x j, cstar ≤ cond x j`.
* "holding probability at least `½`" (Delmotte's `Δ(α)`; the paper's "by (C3)"): `∀ x, cond.degree x ≤ 1/2`, i.e.
  `S_xx = 1 - ∑_y c_xy ≥ ½`. This also bounds every conductance by `½` (Delmotte's upper ellipticity).
* "`S̃^k`": `walkPow cond k` (the matrix power of `QD.walk cond`, defined in `QD/Defs/Background/Walk.lean`).
* "for `k ≥ 1`": `∀ k : ℕ, 1 ≤ k →`.
* "`(S̃^k)_{xỹ} ≤ C k^{-3/2} exp(-c|x-ỹ|_∞²/k)`": `walkPow cond k x y ≤ C * k ^ (-(3/2)) * exp (-(c * |x-y|_∞² / k))` with
  `|x-y|_∞ = QD.supDist x y`. No difference. Delmotte's bound is stated for `n ≥ d(x,y)`; for `|x - y|₁ > k` the kernel
  vanishes (the walk is nearest-neighbour), so the bound holds for every pair.
* Delmotte's lower bound and time regularity: not stated (no use).

Uses: proof of Lemma 5.5 (Step 2 of Lemma 5.5, applied to the folded walk `S̃`), from which
(5.10), (5.14), (5.11), (5.12) and the killed-walk bound in the
proof of Lemma 5.6 follow; (5.12) is also cited at the proof of Lemma 7.11. The sum
`∑_k k^{-3/2} e^{-cR²/k} ≤ C/(1+R)` needs the exact power `3/2`, which is kept.

Satisfiable hypotheses: constant conductances `κ ∈ (0, 1/12]` (example below). Not vacuous: the left side is the kernel itself,
defined by recursion, with no junk value. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ cond : Cond, (∀ x : Site, ∀ j : Fin 3, cstar ≤ cond x j) → (∀ x : Site, cond.degree x ≤ 1 / 2) →
        ∀ k : ℕ, 1 ≤ k → ∀ x y : Site,
          walkPow cond k x y ≤
            C * (k : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(c * (supDist x y : ℝ) ^ 2 / (k : ℝ)))

/-- The hypotheses are satisfiable: the constant field `κ = 1/12` has conductances `≥ 1/12` and degrees `6κ = ½`. -/
example : (∀ x : Site, ∀ j : Fin 3, (1 / 12 : ℝ) ≤ constCond (1 / 12) x j) ∧
    ∀ x : Site, (constCond (1 / 12)).degree x ≤ 1 / 2 := by
  refine ⟨fun _ _ => le_rfl, fun x => ?_⟩
  simp only [Cond.degree, constCond, Fin.sum_univ_three]
  norm_num

end QD.DelmotteHeatKernel
