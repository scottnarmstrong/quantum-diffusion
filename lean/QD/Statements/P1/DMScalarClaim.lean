module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.Model.Hamiltonian
public import UnboundedSpectral.Defs.Calculus

/-!
# Text claim `DMScalarClaim` (for constant conductances `𝒟_M(E)` is a multiple of the identity): the exact statement

Source: §4.1.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral

namespace QD.DMScalarClaim

/-- **Text claim `DMScalarClaim`**, §4.1: "Let `Q` be a signed permutation matrix of
the coordinates such that `x ↦ Qx` preserves the law of `c`. It then preserves the law of `H`, so the random variable in the
second assertion of Proposition 3.6 has the same law for the pair `(f_1, f_2)` as for `(f_1∘Q⁻¹, f_2∘Q⁻¹)`. The two
limits are deterministic and therefore agree. … Hence the form determines `ρ_M` and the symmetric matrix `a_M`, so that
`Qᵗa_MQ = a_M` and `Q𝒟_MQᵗ = 𝒟_M`. In Theorem 1 every signed permutation is allowed. Reflections of one coordinate show
that `𝒟_M(E)` is diagonal, and exchanges of two coordinates that it is a multiple of the identity. Thus `𝒟_M(E) = d_M(E) Id_3`."

Reading and scope. The statement is the conclusion the proof of Theorem 1 uses (§4.1): for Wegner's orbital model (constant
conductances `κ`, law (1.1)), every matrix with characterization `QD.IsDiffusionMatrix` at a bulk energy is a
multiple of the identity. The general form (`Q𝒟_MQᵗ = 𝒟_M` for every signed permutation `Q` preserving the law of `c`; also
§1.2 and the proof of Proposition 17.2) is **not stated**: it needs the action of a signed permutation on conductance fields
(`Cond = Site → Fin 3 → ℝ`, one value per bond `{x, x + e_j}`), and no definition of it exists in `QD/Defs` (reported).

Clause map:
* "In Theorem 1": `0 < κ ≤ 1/12`, any `M`, a probability space with `IsWegnerHamiltonian κ M P H` (the law of `H` is
  (1.1)), a family `Φ` of Borel calculi of the closures (a.s.), a bulk energy `-2 < E < 2`.
* "`𝒟_M(E) = d_M(E) Id_3`": every `D` with `IsDiffusionMatrix P Φ E D` equals `D 0 0 • 1` (then `d_M(E) = D 0 0`). Since the
  probability space here has no conductance variable, `IsDiffusionMatrix` is read on it directly (it depends on the law of `H`
  only through `P` and `Φ`).

Uses: Theorem 1 (§4.1; `d_M` of Theorem 1). (The proof of Theorem 1 uses it.)

Not vacuous: the canonical space `(Mat M, hamLaw M (constCond κ), id)` (`QD.ModelExamples`). -/
def Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 12 →
  ∀ M : ℕ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M),
    IsWegnerHamiltonian κ M P H →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
    ∀ E : ℝ, -2 < E → E < 2 →
    ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrix P Φ E D → D = D 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)

end QD.DMScalarClaim
