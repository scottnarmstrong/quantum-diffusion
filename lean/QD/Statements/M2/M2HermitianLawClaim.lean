module

public import QD.Defs.M2.Directions
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Claim "Law of the process `H^Λ_s`" (§6.1): the exact statement

The name follows the claim convention.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M2HermitianLawClaim

/-- **Claim: the law of `H^Λ_s`**, §6.1 ("By `e.variance-c` we may write `H^Λ_s = ∑_ι V_ι W_ι(s)`, where
the `W_ι` are independent standard real Brownian motions"), with §3.1 ("the Hermitian Brownian motion on
`Λ`, started at zero, whose law at time `s` is given by (H) with these variances multiplied by `s`") and (H),
§1.2.

Clause map (paper clause; Lean form; difference and reason):

* Setting: (C3) for the field, a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `M ≥ 1`; a Brownian family `W` on the lattice
  directions for some filtration (`QD.IsBrownianFamily`); `H_s = QD.hermitianBM S W s` (`∑_ι W_ι(s) V_ι`). Conditioning on `c` is
  implicit: `c` is a fixed field.
* "(H) … the entries of `H` on and above the diagonal": `H_s` is Hermitian (every `ω`); the entries on and above the diagonal
  are labelled by the cube directions `ι` (`QD.CubeDirection`): the real diagonal entry `(x,a),(x,a)`; the real and imaginary
  parts of the strictly upper site entry `(x,a),(x,b)`, `a < b`; the real and imaginary parts of the bond entry
  `(x,a),(x+eᵢ,a')` (bonds oriented from `x`, as in the Defs; the transposed entry is the conjugate).
* "are independent centered Gaussians, real on the diagonal and with independent real and imaginary parts of equal variance
  above it, with `E|⟨e_{x,o}, He_{y,o'}⟩|² = S_{xy}/M`", "multiplied by `s`": the coordinates are jointly independent
  (`iIndepFun`) and the coordinate `ι` has law `N(0, s S_{xx}/M)` on the diagonal and `N(0, s S_{xy}/(2M))` for each of the real
  and imaginary parts off the diagonal (so the complex entry has second moment `s S_{xy}/M`).
* (H) also says the entries vanish where `S_{xy} = 0` off the diagonal (`c_{xy} = 0` if `|x - y| ≠ 1`): the entries of `H_s` at
  sites that are neither equal nor nearest neighbours are `0`.

Satisfiable and not vacuous: a Brownian family exists (`QD.Background.BrownianFamilyExists`); the conclusions are about the
actual law (a pushforward equal to a probability measure forces measurability).

Uses: the paper's identification of `H^Λ_s` with the Brownian directions (§6.1), Lemma 16.4 (the law at
time one), proof of Proposition 15.1 (the variances of the blocks).

Words of the paper's justification: "By `e.variance-c` we may write". -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ s : ℝ≥0,
    let S := walkMatrix c Λ
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := hermitianBM S W s
    let coord : CubeDirection Λ M → Ω → ℝ := fun ι ω =>
      match ι with
      | .inl (x, a) => (H ω (x, a) (x, a)).re
      | .inr (.inl (p, im)) =>
          if im then (H ω (p.1.1, p.1.2.1) (p.1.1, p.1.2.2)).im else (H ω (p.1.1, p.1.2.1) (p.1.1, p.1.2.2)).re
      | .inr (.inr (b, a, a', im)) =>
          if im then (H ω (b.1.1, a) (b.upper, a')).im else (H ω (b.1.1, a) (b.upper, a')).re
    let var : CubeDirection Λ M → ℝ≥0 := fun ι =>
      match ι with
      | .inl (x, _) => Real.toNNReal (s * S x x / M)
      | .inr (.inl (p, _)) => Real.toNNReal (s * S p.1.1 p.1.1 / (2 * M))
      | .inr (.inr (b, _, _, _)) => Real.toNNReal (s * S b.1.1 b.upper / (2 * M))
    (∀ ω, (H ω).IsHermitian) ∧
    iIndepFun coord P ∧
    (∀ ι, P.map (coord ι) = gaussianReal 0 (var ι)) ∧
    ∀ ω (p q : Λ × Fin M), p.1 ≠ q.1 → ¬ IsNNBond p.1.1 q.1.1 → H ω p q = 0

end QD.M2HermitianLawClaim
