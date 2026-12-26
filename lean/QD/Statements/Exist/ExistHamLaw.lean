module

public import QD.Defs.Model.Hamiltonian
public import QD.Defs.M1.Lattice
public import QD.Defs.Observables.Position

/-!
# Claim `ExistHamLaw` (the law `hamLaw` is the law (H), and the position laws are probability measures): the exact statement

 (properties (N1)–(N7); "`posMeasure M (e^{-itH}ψ) r` is a probability measure for unit `ψ`".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.ExistHamLaw

/-- **Claim `ExistHamLaw`**, §1.2 ((H): "Conditionally on `c`, the entries of `H` on
and above the diagonal are independent centered Gaussians, real on the diagonal and with independent real and imaginary parts of
equal variance above it, with `𝔼[|⟨e_{x,o}, H e_{y,o'}⟩|² | c] = S_xy/M`"; `c_xy = 0` if `|x - y| ≠ 1`;
"The matrix `H` acts at first on the finitely supported vectors") and Theorem 1 (the position law `∑_x ‖P_x e^{-itH}ψ‖² δ_{x/√|t|}`
of
a unit vector, a probability measure). The definitions construct `QD.hamLaw M c` as the image of independent standard Gaussians;
this
claim says the construction has the properties (H) describes, so that `QD.IsConditionalHamiltonian` (which integrates
`c' ↦ hamLaw M c' B`) is assumption (H).

Clause map (paper clause; Lean form; difference and reason):
* the field: (C3) for a deterministic field, `c ≥ c_*` on every bond and degrees `≤ 1/2` (`c_* ∈ (0, 1/12]`), so that every
  `S_xy = QD.walk c x y` is `≥ 0`; `M ≥ 1`. Indices `a = (x, o)`, `b = (y, o')`.
* (N1) `H` is Hermitian: almost surely `H b a = conj (H a b)`.
* (N2) "real on the diagonal", variance `S_xx/M`: `Im H_aa = 0` almost surely and `Re H_aa` has law `N(0, S_xx/M)`.
* (N3) "independent real and imaginary parts of equal variance above it", `𝔼|H_ab|² = S_xy/M`: for `a ≠ b`, `Re H_ab` and
  `Im H_ab` are independent, each of law `N(0, S_xy/(2M))`.
* (N4) "the entries on and above the diagonal are independent": for every set `U` of index pairs that contains no pair together
  with its transpose (other than a diagonal pair), the entries `(H_p)_{p ∈ U}` are independent. This avoids an order on
  `ℤ³ × Fin M`; "on and above the diagonal" is one such `U`.
* (N5) "acts at first on the finitely supported vectors", `c_xy = 0` for `|x - y| ≠ 1`: almost surely `H_ab = 0` unless `x = y`
  or `x, y` are nearest neighbours, and every column of `H` is finitely supported (so `QD.hamOp H` is the paper's operator).
* (N6) `hamLaw M c` is a probability measure.
* (N7) "conditionally on `c`": for every measurable set `B` of matrices, `c' ↦ hamLaw M c' B` is measurable on all fields, so the
  integral in `QD.IsConditionalHamiltonian` is the integral of a measurable function (the conditional law is a kernel).
* (P) the position law: for every unit vector `v` of `𝓗` and every `r`, `QD.posMeasure M v r` is a probability measure (the paper
  applies it to `v = e^{-itH}ψ`, `r = √|t|`).

Not vacuous: the constant field `1/12` satisfies (C3); unit vectors exist for `M ≥ 1`.

Uses: every statement with `QD.IsConditionalHamiltonian` or `QD.IsWegnerHamiltonian` (`QD.Main.Stmt`, `QD.RandomLocal.Stmt`
and the random statements of Parts I–II) needs (N6), (N7) for (H) to mean the paper's assumption; proofs that read the entries'
law (Proposition 3.4, Proposition 15.1, Lemma 16.4 at time one, §3.1, proof of Proposition 15.1, §19 Step 1,
the variance identities of §§20–22) use (N1)–(N5); the deduction (§4) and Theorem 1, Theorem 2 read the position laws as
probability measures (weak convergence, `QD.TendstoWeakly`).

Words of the justification: `(Re, Im)` of `H_ab` is an orthogonal image of the independent pair `(g(a,b), g(b,a))` times
`σ_ab/√2`; disjoint unordered pairs use disjoint coordinates of the product measure; `S_xy = 0` off the nearest-neighbour bonds
gives `σ_ab = 0`; joint measurability of `(c, g) ↦ hamOfNoise M c g` and of sections of product measures; `∑_x ‖P_x v‖² = ‖v‖²`. -/
def Stmt : Prop :=
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M →
      let μH := hamLaw M c
      -- (N6)
      IsProbabilityMeasure μH ∧
      -- (N1)
      (∀ᵐ H ∂μH, ∀ a b : Site × Fin M, H b a = (starRingEnd ℂ) (H a b)) ∧
      -- (N2)
      (∀ a : Site × Fin M, (∀ᵐ H ∂μH, (H a a).im = 0) ∧
        μH.map (fun H => (H a a).re) = gaussianReal 0 (Real.toNNReal (walk c a.1 a.1 / M))) ∧
      -- (N3)
      (∀ a b : Site × Fin M, a ≠ b →
        μH.map (fun H => (H a b).re) = gaussianReal 0 (Real.toNNReal (walk c a.1 b.1 / (2 * M))) ∧
        μH.map (fun H => (H a b).im) = gaussianReal 0 (Real.toNNReal (walk c a.1 b.1 / (2 * M))) ∧
        IndepFun (fun H : Mat M => (H a b).re) (fun H : Mat M => (H a b).im) μH) ∧
      -- (N4)
      (∀ U : Set ((Site × Fin M) × (Site × Fin M)), (∀ p ∈ U, ∀ q ∈ U, q = p.swap → p = q) →
        iIndepFun (fun (p : U) (H : Mat M) => H p.1.1 p.1.2) μH) ∧
      -- (N5)
      (∀ᵐ H ∂μH, (∀ a b : Site × Fin M, a.1 ≠ b.1 → ¬ IsNNBond a.1 b.1 → H a b = 0) ∧
        ∀ b : Site × Fin M, (Function.support fun a => H a b).Finite)) ∧
  -- (N7)
  (∀ M : ℕ, ∀ B : Set (Mat M), MeasurableSet B → Measurable fun c' : Cond => hamLaw M c' B) ∧
  -- (P)
  ∀ M : ℕ, ∀ v : Hil M, ‖v‖ = 1 → ∀ r : ℝ, IsProbabilityMeasure (posMeasure M v r)

end QD.ExistHamLaw
