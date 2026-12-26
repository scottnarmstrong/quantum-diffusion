module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The rank form of infinite multiplicity is the standard one 
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.MultiplicityEquivalence

/-- **Infinite multiplicity a.e., rank form ⟺ standard form.** For a self-adjoint `A` whose spectrum is purely absolutely
continuous in a Borel set `I`, and a countable total family `b` (e.g. a Hilbert basis), the rank form
`HasInfiniteMultiplicityAE Φ b I` holds iff `A` restricted to
`Ran 1_I(A)` is unitarily equivalent to multiplication by the variable on `L²(I, dE; ℓ²(ℕ))`.

The standard notion. By the spectral theorem in Hahn–Hellinger form (Halmos, *Introduction to Hilbert Space and the
Theory of Spectral Multiplicity*; Dixmier's direct integrals of Hilbert spaces), `A` on `Ran 1_I(A)` (purely a.c.) is multiplication by `E` on a direct integral
`∫^⊕_I 𝔥_E dE`, unique up to unitary equivalence, and the multiplicity at `E` is `dim 𝔥_E`. "Infinite multiplicity at almost
every energy of `I`" (Theorem 1) means `dim 𝔥_E = ∞` for a.e. `E ∈ I`. A measurable field of separable
Hilbert spaces of infinite dimension a.e. is isomorphic to the constant field `ℓ²(ℕ)`, so this is exactly: `A|_{Ran 1_I(A)}` is
unitarily equivalent to multiplication by `E` on `L²(I; ℓ²(ℕ))`. That form needs no direct-integral theory: Mathlib's
`Lp (ℓ²(ℕ)) 2 (volume.restrict I)` is the space, and the equivalence is a bounded `W : E →L[ℂ] L²(I; ℓ²)` which is a
partial isometry with initial space `Ran 1_I(A)` (`‖W v‖ = ‖1_I(A) v‖`), onto, and intertwines every `f(A)` with
multiplication by `f` (intertwining all bounded Borel `f` is equivalent to intertwining `A`, through the resolvents).

Clause map (clause; Lean form; difference and reason):
* "`A` self-adjoint, `Φ` its calculus": `IsBorelCalculus A Φ`. "spectrum purely a.c. in `I`" (the setting of
  the proof of Theorem 1): `IsPurelyACOn Φ I`, `MeasurableSet I`.
* "the site basis": a family `b : ι → E` with `ι` countable and dense span (the main statements use `siteBasis M`, indexed by the
  countable `ℤ³ × Fin M`). Orthonormality is not needed: the rank of the density matrix of any countable total family is
  `dim 𝔥_E` a.e. Countability is needed: the densities are unique only up to a null set per pair.
* rank form: `HasInfiniteMultiplicityAE Φ b I`.
* standard form: `∃ W : E →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 (volume.restrict I), Function.Surjective W ∧ (∀ v, ‖W v‖ =
  ‖Φ (I.indicator 1) v‖) ∧ ∀ f bounded Borel, ∀ v, W (Φ f v) =ᵐ[volume.restrict I] fun s => f s • W v s`.

Uses: gives, in the standard form, the clause "with infinite multiplicity at almost every energy of `I`"
of Theorem 1, Theorem 2; the paper's proof (proof of Theorem 1) uses the direction
rank ⇒ standard ("the Gram matrix in `𝔥_E` of the components of the `kM` basis vectors … is positive definite, so that
`dim 𝔥_E ≥ kM`"). Smallest cases: `volume I = 0` (both sides hold, `W = 0`); `E = 0`, `volume I > 0` (both fail).

Standard ⇒ rank: `⟪b i, 1_B(A) b j⟫ = ∫_B ⟨(W b i)(s), (W b j)(s)⟩ ds`, so the Gram field is a
density matrix; `W` onto and `b` total make `{(W b i)(s)}` total in `ℓ²` for a.e. `s`, hence of infinite rank. Rank ⇒ standard:
measurable Gram–Schmidt of the a.e. defined fibre vectors (the square root of the density matrix, column by column) builds
`W` on the span of `{1_I b i}` isometrically, extended by density; surjectivity because infinite rank a.e. makes the fibre
images total. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ (ι : Type) [Countable ι] (b : ι → E), Dense (Submodule.span ℂ (Set.range b) : Set E) →
    ∀ I : Set ℝ, MeasurableSet I → IsPurelyACOn Φ I →
      (HasInfiniteMultiplicityAE Φ b I ↔
        ∃ W : E →L[ℂ] Lp (lp (fun _ : ℕ => ℂ) 2) 2 (volume.restrict I),
          Function.Surjective W ∧ (∀ v : E, ‖W v‖ = ‖Φ (I.indicator 1) v‖) ∧
          ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
            ∀ v : E, (W (Φ f v) : ℝ → lp (fun _ : ℕ => ℂ) 2) =ᵐ[volume.restrict I]
              fun s => f s • (W v : ℝ → lp (fun _ : ℕ => ℂ) 2) s)

end UnboundedSpectral.MultiplicityEquivalence
