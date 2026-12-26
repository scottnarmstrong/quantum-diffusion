module

public import QD.Defs.Model.Conductance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The random Hamiltonian `H`: the matrix, its law (assumption (H)), and the operator on finitely supported vectors

Paper: §1 (Wegner's law (1.1)), §1.2:
"(H) Conditionally on `c`, the entries of `H` on and above the diagonal are independent centered Gaussians, real on the diagonal
and with independent real and imaginary parts of equal variance above it, with
`𝔼[|⟨e_{x,o}, H e_{y,o'}⟩|² | c] = S_xy / M`."
"The matrix `H` acts at first on the finitely supported vectors."

* `Mat M`: complex matrices indexed by `(ℤ³ × Fin M)²`; `H a b = ⟨e_a, H e_b⟩`.
* `hamLaw M c`: the law described by (H) given the field `c`, constructed: take independent standard real Gaussians
  `g(a, b)`, one for each ordered pair of indices, and set, with `σ_ab = √(S_xy / M)` for `a = (x, o)`, `b = (y, o')`,
  `H_ab = (σ_ab / 2) ((g(a,b) + g(b,a)) + i (g(a,b) - g(b,a)))`.
  Then `H` is Hermitian; `H_aa = σ_aa g(a,a)` is real with variance `S_xx / M`; for `a ≠ b`, `Re H_ab` and `Im H_ab` are the
  images of the independent standard pair `(g(a,b), g(b,a))` under an orthogonal map times `σ_ab / √2`, hence independent
  centred Gaussians of variance `σ_ab² / 2` each, so `𝔼|H_ab|² = S_xy / M`; entries on distinct unordered pairs use disjoint sets
  of `g`'s, hence are independent. This is exactly the law (H) describes (a law is determined by these data), without choosing
  an order on `ℤ³ × Fin M` to say "on and above the diagonal".
* `IsConditionalHamiltonian M P c H` (**assumption (H)** on a probability space carrying `(c, H)`): `c` and `H` are random
  variables and the conditional law of `H` given `c` is `hamLaw M c`: `P(c ∈ A, H ∈ B) = ∫_A hamLaw M c' (B) dLaw(c)(c')`.
* `IsWegnerHamiltonian κ M P H`: the law of `H` is (1.1), which is `hamLaw M (constCond κ)` (the walk of the constant field
  `κ` has `S_xx = 1 - 6κ`, `S_xy = κ` on bonds, `0` otherwise).
* `hamOp H`: the operator `H` on the finitely supported vectors, a `LinearPMap` with domain `finSupp M`:
  `H v = ∑_b v_b · (column b of H)`, a finite sum. A column that is not square summable is replaced by `0` (`column`); under (H)
  every column is finitely supported (the entries off the bonds have variance `0`, and `hamLaw` makes them exactly `0`), so this
  is the paper's operator and `⟨e_a, H e_b⟩ = H_ab`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD

/-- Complex matrices indexed by `(ℤ³ × Fin M)²`: `H a b = ⟨e_a, H e_b⟩`. -/
abbrev Mat (M : ℕ) : Type :=
  Site × Fin M → Site × Fin M → ℂ

/-- The column `b` of `H` as a vector of `𝓗`, and `0` if it is not square summable. -/
noncomputable def column {M : ℕ} (H : Mat M) (b : Site × Fin M) : Hil M :=
  open Classical in
  if h : Memℓp (fun a => H a b) 2 then ⟨fun a => H a b, h⟩ else 0

theorem support_smul_column_subset {M : ℕ} (H : Mat M) (v : Hil M) :
    Function.support (fun b => (v : Site × Fin M → ℂ) b • column H b) ⊆ Function.support (v : Site × Fin M → ℂ) := by
  intro b hb
  rw [Function.mem_support] at hb ⊢
  intro h
  exact hb (by rw [h, zero_smul])

/-- The action of the matrix `H` on finitely supported vectors: `v ↦ ∑_b v_b • column_b(H)`, a finite sum. -/
noncomputable def hamLin {M : ℕ} (H : Mat M) : finSupp M →ₗ[ℂ] Hil M where
  toFun v := ∑ᶠ b, (v : Hil M) b • column H b
  map_add' v w := by
    have hv : (Function.support fun b => (v : Hil M) b • column H b).Finite :=
      v.2.subset (support_smul_column_subset H v)
    have hw : (Function.support fun b => (w : Hil M) b • column H b).Finite :=
      w.2.subset (support_smul_column_subset H w)
    rw [← finsum_add_distrib hv hw]
    congr 1
    ext1 b
    simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, add_smul]
  map_smul' c v := by
    have hv : (Function.support fun b => (v : Hil M) b • column H b).Finite :=
      v.2.subset (support_smul_column_subset H v)
    rw [RingHom.id_apply, smul_finsum' c hv]
    congr 1
    ext1 b
    simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **The operator `H` on the finitely supported vectors** (paper, §1), as a densely defined operator on `𝓗`. -/
noncomputable def hamOp {M : ℕ} (H : Mat M) : LinearPMap (RingHom.id ℂ) (Hil M) (Hil M) where
  domain := finSupp M
  toFun := hamLin H

/-- The standard deviation `√(S_xy / M)` of the entry `H_ab`, `a = (x, o)`, `b = (y, o')`. -/
noncomputable def entrySd (M : ℕ) (c : Cond) (a b : Site × Fin M) : ℝ :=
  Real.sqrt (walk c a.1 b.1 / M)

/-- The Hermitian matrix built from a family `g` of real numbers, one for each ordered pair of indices:
`H_ab = (σ_ab / 2) ((g(a,b) + g(b,a)) + i (g(a,b) - g(b,a)))` with `σ_ab = entrySd M c a b`. -/
noncomputable def hamOfNoise (M : ℕ) (c : Cond) (g : (Site × Fin M) × (Site × Fin M) → ℝ) : Mat M :=
  fun a b => ((entrySd M c a b / 2 : ℝ) : ℂ) *
    (((g (a, b) + g (b, a) : ℝ) : ℂ) + Complex.I * ((g (a, b) - g (b, a) : ℝ) : ℂ))

/-- **The conditional law of `H` given the conductance field `c`** described by (H): the image of independent standard real
Gaussians under `hamOfNoise M c`. -/
noncomputable def hamLaw (M : ℕ) (c : Cond) : Measure (Mat M) :=
  (Measure.infinitePi fun _ : (Site × Fin M) × (Site × Fin M) => gaussianReal 0 1).map (hamOfNoise M c)

/-- **Assumption (H)** for random variables `c` (conductances) and `H` (matrix) on a measure space `(Ω, P)`: both are
measurable and, conditionally on `c`, `H` has the law `hamLaw M c`, i.e. `(c, H)` has the joint law
`P(c ∈ A, H ∈ B) = ∫_{A} hamLaw M c' (B) d(law of c)(c')` for all measurable `A`, `B`. -/
def IsConditionalHamiltonian (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M) :
    Prop :=
  Measurable c ∧ Measurable H ∧
    ∀ A : Set Cond, ∀ B : Set (Mat M), MeasurableSet A → MeasurableSet B →
      P (c ⁻¹' A ∩ H ⁻¹' B) = ∫⁻ c' in A, hamLaw M c' B ∂(P.map c)

/-- **Wegner's orbital model** (1.1) with parameter `κ`: `H` is a random variable with the law `hamLaw M (constCond κ)`. -/
def IsWegnerHamiltonian (κ : ℝ) (M : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → Mat M) : Prop :=
  Measurable H ∧ P.map H = hamLaw M (constCond κ)

end QD
