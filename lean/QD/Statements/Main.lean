module

public import QD.Defs.Model.Hamiltonian
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Defs.Calculus

/-!
# Theorem 1 (Delocalization and quantum diffusion): the exact statement

Source: §1. 
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Main

/-- **Theorem 1**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `0 < κ ≤ 1/12`": `∀ κ : ℝ, 0 < κ → κ ≤ 1/12`.
* "let `I ⊂ (-2,2)` be a compact interval": `I = Set.Icc a b` with `-2 < a ≤ b < 2`. A compact interval is a closed
  bounded interval; a point is allowed (the deduction, §4, says "possibly a point").
* "There are `M_0, C < ∞`, depending only on `κ` and `I`" (proof of Theorem 1): `∃ M₀ C : ℝ` after `κ, a, b` and before everything else.
* "for every `M ≥ M_0`": `∀ M : ℕ, M₀ ≤ M`; `M` is the number of orbitals.
* "there is a deterministic Hölder continuous function `d_M : I → (0,∞)`": `∃ d : ℝ → ℝ` with `0 < d E` for `E ∈ I` and
  `IsHolderRealOn d I`; values off `I` are not used. Deterministic: `d` is chosen before the probability space.
* "`|d_M(E) - κ√(4-E²)| ≤ C M^{-1/3}` (`E ∈ I`)": literally, with `M^{-1/3}` the real power.
* "almost surely", with the law (1.1) of `H` (§4): for every probability space `(Ω, P)` (`Ω : Type`) and random
  matrix `H` with `IsWegnerHamiltonian κ M P H` (the law of `H` is `hamLaw M (constCond κ)`, which is (1.1): see
  `QD.Defs.Model.Hamiltonian`), `∀ᵐ w ∂P, …`.
* Added conclusion: every column of `H w` is finitely supported,
  `∀ b, (Function.support fun a => H w a b).Finite`. Then each column is square-summable, `column` never takes its `0`
  fallback, and `hamOp (H w)` is the matrix `H w` acting on `finSupp M`. It is a conclusion, not a hypothesis.
* "`H` is essentially self-adjoint on the finitely supported vectors" (proof of Theorem 1): `IsEssentiallySelfAdjoint (hamOp (H w))`, where
  `hamOp (H w)` is the matrix acting on `finSupp M`.
* Added conclusion: a Borel calculus of the closure exists,
  `∃ Φ, IsBorelCalculus (hamOp (H w)).closure Φ`, so the clauses below, stated for every such `Φ`, are not vacuous.
* "its closure, still denoted by `H`, has the following properties": the closure is `(hamOp (H w)).closure`; its functions
  `F(H)`, `1_B(H)`, `e^{-itH}` are read through its Borel functional calculus: `∀ Φ, IsBorelCalculus (hamOp (H w)).closure Φ → …`
  (the calculus is characterized by its property; it exists and is unique, separate statements), with `F(H) = Φ F`,
  `1_B(H) = Φ (B.indicator 1)`, `e^{-itH} = evol Φ t = Φ (s ↦ e^{-its})`. The spectral measure `μ_ψ(B) := ‖1_B(H)ψ‖²` is
  read as `∀ μ, IsSpectralMeasureOfCalculus Φ ψ μ → …` (that is the paper's definition verbatim; such `μ` is unique).
* (i) "The spectrum of `H` contains `I`": `∀ E ∈ I, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure`.
  "and is purely absolutely continuous in `I`": `IsPurelyACOn Φ I` (`1_N(H) = 0` for Lebesgue-null Borel `N ⊆ I`, the form, equivalent to the standard
  definition). "with infinite multiplicity at almost every energy of `I`":
  `HasInfiniteMultiplicityAE Φ (siteBasis M) I`, in rank form; the equivalence with the direct-integral multiplicity is a separate statement.
* (ii) "For every unit vector `ψ` in the range of `1_I(H)`" (§4.1): `∀ ψ, (∃ v, Φ (I.indicator 1) v = ψ) → ‖ψ‖ = 1 → …`.
  "as `|t| → ∞`, `∑_x ‖P_x e^{-itH}ψ‖² δ_{x/√|t|} → ∫_I N(0, 2 d_M(λ) Id_3) μ_ψ(dλ)` weakly":
  `TendstoWeakly (fun t => posMeasure M (evol Φ t ψ) √|t|) (comap |·| atTop) (gaussianMixture μ I (s ↦ d s • 1))`, where
  `posMeasure M v r = ∑_x ‖P_x v‖² δ_{x/r}` and `gaussianMixture μ I D = ∫_I N(0, 2 D(λ)) μ(dλ)`. Weak convergence is tested
  against bounded continuous functions (equivalent to Mathlib's topology on probability measures).
* (iii) "For every `F ∈ C^∞_c(ℝ)` supported in the interior of `I`": `∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Ioo a b`
  (compact support follows from `tsupport F ⊆ Ioo a b`). `F` is complex-valued: the paper does not say
  real, the complex reading is standard and stronger, and the proof (proof of Theorem 1, with `μ_φ = |F|² μ_ψ`) covers it.
  "and every finitely supported `ψ`": `ψ ∈ finSupp M`. "`φ := F(H)ψ`": `Φ F ψ`. "`lim_{|t|→∞} (1/|t|) ∑_x |x|² ‖P_x e^{-itH} φ‖² = 6 ∫_I d_M dμ_φ`":
  `Tendsto (fun t => |t|⁻¹ * sqDisplacement M (evol Φ t φ) 0) (comap |·| atTop) (𝓝 (6 * ∫ s in I, d s ∂μ))` for every `μ` with
  `IsSpectralMeasureOfCalculus Φ φ μ`. Difference: the conclusion has the added conjunct "eventually in `|t| → ∞` the
  sum is finite" (`HasFiniteSqDisplacement`), because `sqDisplacement` is a `tsum` with junk value `0` on non-summable families;
  the paper's limit of these sums presupposes that they are finite for large `|t|` (a conclusion, never a
  hypothesis).
-/
def Stmt : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ M₀ C : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∃ d : ℝ → ℝ,
    (∀ E ∈ Set.Icc a b, 0 < d E) ∧ IsHolderRealOn d (Set.Icc a b) ∧
    (∀ E ∈ Set.Icc a b, |d E - κ * Real.sqrt (4 - E ^ 2)| ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M),
      IsWegnerHamiltonian κ M P H →
      ∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        IsEssentiallySelfAdjoint (hamOp (H w)) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          -- clause (i)
          ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure) ∧
            IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
          -- clause (ii)
          (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop)
                (gaussianMixture μ (Set.Icc a b) fun s => d s • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
          -- clause (iii)
          (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (6 * ∫ s in Set.Icc a b, d s ∂μ)))

end QD.Main
