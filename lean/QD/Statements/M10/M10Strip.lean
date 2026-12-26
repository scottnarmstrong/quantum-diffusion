module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 15.5 (One interval): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal

namespace QD.M10Strip

/-- **Lemma 15.5** (setting §15, definitions §15.2; proof
Lemma 15.5).

Clause map (paper clause; Lean form; difference and reason):

* Setting: as in `QD.M10Finite` (deterministic field with (C3), the Brownian realization, `H = QD.latticeBM cf W 1`, `I' = [a,b]`
  with `-2 < a ≤ b < 2`). `G^∞(z)` is read through every Borel calculus `Φ` of the closure of `hamOp H` (`QD.latticeResolventBlock
  Φ z y x'`, `Im z > 0` throughout).
* Run parameters: `ν₀` (15.7) and `B` (`J_j`, `η_{J^B}`) occur; Theorem 3.3 prefix restricted to the L1
  block (`p.ν₀`, `p.B`) (reading of `QD.M10Finite` "We use admissible parameters").
* Constants ∀j ∀x : P(fail) ≤ J^{-D}`): the constant `C` of (15.6), the "fixed positive
  constants" `C₀, c₀` of the base case and the `C` of (15.9) depend only on `c_*`, `I'` and the structural parameters: `∃`
  after the L1 prefix, before `D`. Then `∀ D > 0, ∃ M₀, ∀ M ≥ M₀` ("For each confidence exponent `D > 0` … take `M ≥ M_0(D)`" ),
  then the field, the probability space, `j`, `x`.
* "outside an event of probability at most `J^{-D}`, the following estimates hold for `E ∈ I'`, `η_{J^B} ≤ η ≤ η_J`, `x' ∈ 𝒜_J(x)`
  and `y`": outer probability of the complement `≤ J^{-D}` of the event "for every calculus `Φ`, `QD.StripBounds Φ I' B ν₀ C J
  x`", which contains (15.6), (15.7), (15.8) "also with the indices reversed" (both orientations, as the
  definition states them).
* "At `J = J_0` the two bounds in (15.7) can be replaced by fixed positive constants, and (15.9)": for `j = 0` the
  event also contains `QD.StripBoundsBase Φ I' B C₀ c₀ C' J x` (`0 < c₀`), in addition to `QD.StripBounds` (the general bounds
  remain true at `j = 0`; the proof gives both).
* Essential self-adjointness is not part of the event; it holds almost surely (Proposition 15.1), so the calculus exists almost
  surely.

Satisfiable: Brownian families exist; for large `M` the bounds are those of the paper.

Uses: Proposition 15.2 (the events `Ω_j(x)` "the bounds of Lemma 15.5 at `J_j` about `x`, including the
improved bounds when `j = 0`"), Proposition 15.3 ((15.8), (15.7), the fixed bounds and
(15.9) at `J_0`, with `D > 30B max{m,2} + 100`).

Words of the paper's proof: cube of side `⌈J^{100B}⌉` centred within one site of `x`; product mesh with `≤ CJ^{80B}` points; Lemma
15.4; (14.1); (11.17); resolvent identity (Lipschitz `J^{24B}`); (15.1) of Proposition 15.1 for the columns and
the adjoints; at `J_0`: `L_0 = M^b`, Proposition 10.3, Proposition 10.1, Proposition 11.1, Proposition 11.6, Proposition 5.1,
Proposition 12.4, `M7bEveryJ0Claim`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let B := p.B
  ∃ C C₀ c₀ C' : ℝ, 0 < c₀ ∧
  ∀ D : ℝ, 0 < D → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (j : ℕ) (x : Site),
    let J := lengthJ M B j
    P {ω | ¬ ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
        StripBounds Φ (Set.Icc a b) B ν₀ C J x ∧ (j = 0 → StripBoundsBase Φ (Set.Icc a b) B C₀ c₀ C' J x)} ≤
      ENNReal.ofReal (J ^ (-D))

end QD.M10Strip
