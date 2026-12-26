module

public import QD.Defs.M10.Coupling
public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Lemma 15.6 (Spectral measures in the bulk): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal ComplexOrder

namespace QD.M10Density

/-- **Lemma 15.6**.

Clause map (paper clause; Lean form; difference and reason):

* Setting of Proposition 15.2 (`QD.PBoundary`): `c_*`, `I' = [a,b]` and `I = [a',b']` in its interior, `H = latticeBM cf W 1`. No
  run
  parameter occurs in the conclusion, so the structural parameters are chosen in the proof: the order `∃M_0 ∀M≥M_0: a.s.
  ∀F ∀x,y ∀E∈I`. (`I'` is kept as the paper's datum; the conclusion is about `I`.)
* "Almost surely": `∀ᵐ ω`, every Borel calculus `Φ` of the closure of `hamOp (H ω)`.
* "every finitely supported `ψ` satisfies `μ_ψ(dE) = π^{-1}⟨ψ, Im G(E+i0)ψ⟩ dE` on `I`, with continuous density": for `ψ ∈ finSupp
  M` there is `d : ℝ → ℝ`, continuous on `I`, with `π^{-1} Im⟨ψ, G(E+iη)ψ⟩ → d(E)` as `η ↓ 0` for `E ∈ I` (this is `π^{-1}⟨ψ, Im
  G(E+i0)ψ⟩`: for finitely supported `ψ` it is a finite sum of boundary blocks, and `⟨ψ, Im G ψ⟩ = Im⟨ψ, Gψ⟩`), and for every
  spectral measure `μ` of `ψ` (`IsSpectralMeasureOfCalculus`, the paper's `μ_ψ(B) = ‖1_B(H)ψ‖²`) the restriction to `I` is `d ·
  Lebesgue` restricted to `I`. `d ≥ 0` on `I` follows (it is the density of a measure) and is also the last clause.
* (15.11) "For every bounded Borel function `F` supported in `I` and all sites `x, y`, `P_xF(H)P_y = π^{-1}∫_I F(E)[Im
  G]_xy(E+i0) dE`": `F : ℝ → ℂ` measurable, bounded, zero off `I`; for every choice `Bf` of the boundary blocks on `I` (they exist
  almost surely, `BoundaryAsClaim`; the clause asserts their existence too), `siteBlock (Φ F) x y = π^{-1} ∫_I F(E)
  (2i)^{-1}(Bf_xy(E) - Bf_yx(E)^*) dE`, entrywise (matrices carry no norm instance; the integral of a matrix function is the
  matrix of the integrals), with each entry of the integrand integrable on `I` (added: no junk integral).
* "For each `E ∈ I` the form `Im G(E+i0)` is positive semidefinite on finitely supported vectors": for every finite set `S` of
  sites, every matrix `QD.IsImBoundaryMatrix Φ E S A` is positive semidefinite (a finitely supported vector is supported in some
  `S`).

Satisfiable: as for `QD.PBoundary`.

Uses: Proposition 15.3 (the density at a site), Proposition 3.4 (ii) (spectral measures), Proposition 21.1, Proposition 22.2,
Proposition 21.4, Proposition 22.3, Proposition 19.4, Proposition 20.1 ((15.11) and the positivity of the form).

Words of the paper's proof: uniform convergence on `I'`; spectral theorem with the Poisson kernel; approximate identity;
identification on the interior of `I'`; polarization; positivity of finite compressions. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a a' b' b : ℝ, -2 < a → a < a' → a' ≤ b' → b' < b → b < 2 →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
      let I := Set.Icc a' b'
      -- the spectral measures of finitely supported vectors
      (∀ ψ ∈ finSupp M, ∃ d : ℝ → ℝ, ContinuousOn d I ∧
        (∀ E ∈ I, Tendsto (fun η : ℝ =>
            Real.pi⁻¹ * (inner ℂ ψ (Φ (fun s => ((s : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹) ψ)).im)
          (𝓝[>] 0) (𝓝 (d E))) ∧
        ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
          μ.restrict I = (volume.restrict I).withDensity fun E => ENNReal.ofReal (d E)) ∧
      -- (15.11)
      (∀ x y : Site, ∀ E ∈ I, ∃ Bxy, IsBoundaryBlock Φ E x y Bxy) ∧
      (∀ F : ℝ → ℂ, Measurable F → (∃ K : ℝ, ∀ s, ‖F s‖ ≤ K) → (∀ s ∉ I, F s = 0) →
        ∀ Bf : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ, (∀ x y, ∀ E ∈ I, IsBoundaryBlock Φ E x y (Bf x y E)) →
        ∀ x y : Site,
          let integrand : ℝ → Matrix (Fin M) (Fin M) ℂ := fun E =>
            F E • ((2 * Complex.I)⁻¹ • (Bf x y E - (Bf y x E).conjTranspose))
          ∀ o o' : Fin M, IntegrableOn (fun E => integrand E o o') I ∧
            siteBlock M (Φ F) x y o o' = ((Real.pi⁻¹ : ℝ) : ℂ) * ∫ E in I, integrand E o o') ∧
      -- positivity of the boundary form
      ∀ E ∈ I, ∀ S : Finset Site, ∀ A, IsImBoundaryMatrix Φ E S A → A.PosSemidef

end QD.M10Density
