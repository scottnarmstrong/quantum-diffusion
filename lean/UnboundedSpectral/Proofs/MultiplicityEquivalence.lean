module

public import UnboundedSpectral.Statements.MultiplicityEquivalence
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.PurelyACCriterion
import UnboundedSpectral.Proofs.MultiplicityEquivalence.Surjective
import UnboundedSpectral.Proofs.MultiplicityEquivalence.Forward
import UnboundedSpectral.Proofs.MultiplicityEquivalence.Reindex

/-!
# Infinite multiplicity: rank form ⟺ standard form (`UnboundedSpectral.MultiplicityEquivalence.Stmt`)

Helpers in `MultiplicityEquivalence/*.lean`, bottom-up:

* `Density`: set-integral facts on `volume.restrict I`; measurable versions of a density matrix; a.e. every finite block of
  a density matrix over `b : ℕ → E` is positive semidefinite (`‖1_B(A) Σ c_j b_j‖² ≥ 0`, then hermitian by uniqueness).
* `Cholesky`: the Cholesky factor `chol` by forward substitution (zero column at a zero pivot), measurable and local in the
  entries; via Gram–Schmidt on a realization `star B * B` of each block, `Σ_m conj (L n m) L n' m = a n n'`.
* `Fibre`: fibre vectors `fib a n = Σ_k L n k • e (pos a k)` in `ℓ²(ℕ)` with Gram matrix `a`; finitely many pivots bound
  the block ranks; infinitely many make the fibre vectors total.
* `Calculus`: `⟪W u, W v⟫ = ⟪u, 1_I(A) v⟫`; `⟪u, Φ (1_I g) v⟫ = ∫_I g h_uv` through the spectral measure (diagonal) and
  polarization.
* `Construct`, `Intertwine`, `Surjective` (rank ⇒ standard, index `ℕ`): `W = (Σ c_n X n).extendOfNorm (Σ c_n b n)` with
  `X n = [fib (ρ · · s) n]`; `‖W v‖ = ‖1_I(A) v‖`; `W (Φ f v) = f • W v`; closed range and trivial orthogonal complement.
* `FibreRank`, `Forward` (standard ⇒ rank): the Gram field of `W b` is a density matrix; totality of the fibre vectors a.e.
  from the density of `W (span b)`; linearly independent subfamilies have full-rank Gram blocks.
* `Reindex`: a countable index set is carried into `ℕ` by an injection.

Inputs used: BorelCalculusAlgebra (products, adjoints, norm bound), BorelCalculusMeasures (projections, spectral measures).
PurelyACCriterion and the hypothesis `IsPurelyACOn Φ I` are not used: densities over a total family already force it.
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.MultiplicityEquivalence

/-- **Infinite multiplicity a.e.: the rank form is the standard form.** -/
theorem proof : UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.BorelCalculusMeasures.Stmt →
    UnboundedSpectral.PurelyACCriterion.Stmt → UnboundedSpectral.MultiplicityEquivalence.Stmt := by
  intro hAlg hMeas _ E _ _ _ A Φ hΦ ι _ b hb I hI _
  constructor
  · intro h
    obtain ⟨ρ₀, hρ₀⟩ := h.1
    obtain ⟨ρ, hρm, hρ⟩ := exists_measurable_density hρ₀
    obtain ⟨j, hj⟩ := Countable.exists_injective_nat ι
    have H : CoreHyp A Φ (extFam j b) I (extMat j ρ) := by
      refine ⟨hΦ, hAlg, hMeas, dense_extFam hj hb, hI, isSpectralDensityOn_ext hj hρ, measurable_extMat hρm, ?_⟩
      filter_upwards [h.2 ρ hρ] with s hs
      exact rank_extMat hj hs
    exact H.standard
  · rintro ⟨W, hsurj, hnorm, hcalc⟩
    exact rank_of_standard hAlg hMeas hΦ b hb hI W hsurj hnorm hcalc

end UnboundedSpectral.MultiplicityEquivalence
