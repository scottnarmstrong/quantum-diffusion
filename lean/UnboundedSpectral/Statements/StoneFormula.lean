module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stone's formula, polarized: matrix elements of `F(A)` from boundary values of `Im G`
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace UnboundedSpectral.StoneFormula

/-- **Stone's formula with uniform boundary values, polarized** (Reed–Simon I, Theorem VII.13, for the operator; the
polarized measure form `⟪φ, F(A)ψ⟫ = π⁻¹ ∫ F(E) ⟪φ, Im G(E + i0) ψ⟫ dE`): if the form `⟪φ, Im G(E + iη) ψ⟫`, where
`Im G := (G - G*)/(2i)`, converges uniformly on `[a, b]` as `η ↓ 0` to `L(E)`, then for every bounded Borel `F` vanishing
off `[a, b]`, `⟪φ, F(A)ψ⟫ = π⁻¹ ∫_{[a,b]} F(E) L(E) dE`.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint with calculus `Φ` and resolvent `G`": `IsBorelCalculus A Φ` (which contains `IsSelfAdjoint A`) and
  `IsResolventFamily A G`.
* "`⟪φ, [Im G](E + iη) ψ⟫ → L(E)` uniformly on `[a, b]`": with `⟪φ, Im G(z) ψ⟫ = (⟪φ, G z ψ⟫ - conj ⟪ψ, G z φ⟫)/(2i)` (the
  paper's `[Im G]_{xy} = (G_xy - G_yx*)/(2i)`, Proposition 3.4, applied between `φ` and `ψ`),
  `TendstoUniformlyOn (fun η x => (⟪φ, G (x + ηi) ψ⟫ - starRingEnd ℂ ⟪ψ, G (x + ηi) φ⟫) / (2i)) L (𝓝[>] 0) (Icc a b)`.
* "for bounded Borel `F` supported in `[a, b]`": `Measurable F`, `∃ C, ∀ s, ‖F s‖ ≤ C`, `∀ s ∉ Icc a b, F s = 0`.
* "`⟪φ, F(A)ψ⟫ = π⁻¹ ∫_I F L dE`": `⟪φ, Φ F ψ⟫_ℂ = (π : ℂ)⁻¹ * ∫ x in Icc a b, F x * L x`. `L` is continuous on `[a, b]`
  (uniform limit), so the integral is a genuine Lebesgue integral; the closed interval is included as in
  `StieltjesInversion`.

Uses: Lemma 15.6, proof of Lemma 15.6 ((15.11): "`P_x F(H) P_y = π⁻¹ ∫_I F(E) [Im G^∞]_{xy}(E + i0) dE`", "Polarization
gives (15.11)", with `φ, ψ` site orbitals, and "the spectral projection of every Lebesgue null subset of `I`
annihilates each site orbital"); proof of Theorem 1 (Gram matrix "by polarization of (4.2)", the
multiplicity proof, i.e. densities `ρ` of `IsSpectralDensityOn`); proof of Proposition 19.4 ("Stieltjes inversion, as in the
proof of
Lemma 15.6, and polarization show … `⟨v, 1_{(·)}(H)v'⟩` is `π⁻¹⟨v, Y(λ)v'⟩ dλ`"); proof of Proposition 21.4.

The four Poisson
integrals need not converge separately, so `StieltjesInversion` is not applied to them; instead, for continuous `g` with
compact support in `(a, b)`, `∫ g (P_η ∗ ν) → ∫ g dν` term by term (`tendsto_integral_im_stieltjes`) and
`→ π⁻¹ ∫ g L` by the hypothesis; hence `⟪φ, Φ F ψ⟫ = π⁻¹ ∫ F L` for such `F`, then for bounded Borel `F` supported in
`(a, b)` by `BorelCalculusConvergence` and a monotone-class argument; the endpoints carry no atom (`η · (P_η ∗ ν)(a) → 0`).
-/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ G : ℂ → E →L[ℂ] E, IsResolventFamily A G →
    ∀ (φ ψ : E) (a b : ℝ) (L : ℝ → ℂ),
      TendstoUniformlyOn
          (fun (η : ℝ) (x : ℝ) =>
            (⟪φ, G ((x : ℂ) + (η : ℂ) * Complex.I) ψ⟫_ℂ -
                starRingEnd ℂ ⟪ψ, G ((x : ℂ) + (η : ℂ) * Complex.I) φ⟫_ℂ) / (2 * Complex.I))
          L (𝓝[>] 0) (Icc a b) →
        ∀ F : ℝ → ℂ, Measurable F → (∃ C : ℝ, ∀ s, ‖F s‖ ≤ C) → (∀ s, s ∉ Icc a b → F s = 0) →
          ⟪φ, Φ F ψ⟫_ℂ = ((Real.pi : ℝ) : ℂ)⁻¹ * ∫ x in Icc a b, F x * L x

end UnboundedSpectral.StoneFormula
