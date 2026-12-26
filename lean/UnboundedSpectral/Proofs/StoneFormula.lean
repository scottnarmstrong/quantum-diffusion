module

public import UnboundedSpectral.Statements.StoneFormula
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.BorelCalculusConvergence
import UnboundedSpectral.Proofs.StoneFormula.Pair
import UnboundedSpectral.Proofs.StoneFormula.Polarization
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Stone's formula, polarized (`UnboundedSpectral.StoneFormula.Stmt`)

Let `μ₁, μ₂, μ₃, μ₄` be the spectral measures (given by the calculus) of `φ + ψ`, `φ - ψ`, `φ + iψ`, `φ - iψ`. The resolvent
characterization of a spectral measure gives `S_{μ_k}(z) = ⟪v_k, G z v_k⟫` (Stieltjes transform), so by polarization the real
and imaginary parts of the form `(⟪φ, G ψ⟫ - conj ⟪ψ, G φ⟫)/(2i)` are `(Im S₁ - Im S₂)/4` and `(Im S₄ - Im S₃)/4`, and they
converge uniformly on `[a, b]` to `Re L` and `Im L`. `stone_pair` (`StoneFormula/Pair.lean`) turns each into
`(∫ F dμ₁ - ∫ F dμ₂)/4 = π⁻¹ ∫_{[a,b]} F Re L` (and the same for `μ₄, μ₃` and `Im L`), and polarization of `Φ F` with
`⟪v_k, Φ F v_k⟫ = ∫ F dμ_k` assembles `⟪φ, Φ F ψ⟫ = π⁻¹ ∫_{[a,b]} F L`.

The proof uses only `IsBorelCalculus` and `IsResolventFamily`; the two input statements are not needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace

namespace UnboundedSpectral.StoneFormula

open SpectralMeasureUnique (stieltjes)

/-- The Stieltjes transform of a spectral measure of `v` is the matrix element of the resolvent. -/
private theorem stieltjes_eq_inner_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : E →ₗ.[ℂ] E} {G : ℂ → E →L[ℂ] E} (hG : IsResolventFamily A G) {v : E} {μ : Measure ℝ}
    (hμ : IsSpectralMeasure A v μ) {z : ℂ} (hz : z.im ≠ 0) : stieltjes μ z = ⟪v, G z v⟫_ℂ := by
  obtain ⟨hmem, heq⟩ := (hG z hz).1 v
  exact hμ.2 z hz ⟨G z v, hmem⟩ heq

theorem proof : UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.BorelCalculusConvergence.Stmt →
    UnboundedSpectral.StoneFormula.Stmt := by
  intro _ _ E _ _ _ A Φ hΦ G hG φ ψ a b L hL F hFm hFb hF0
  obtain ⟨C, hC⟩ := hFb
  obtain ⟨μ₁, hμ₁, hΦ₁⟩ := hΦ.2 (φ + ψ)
  obtain ⟨μ₂, hμ₂, hΦ₂⟩ := hΦ.2 (φ - ψ)
  obtain ⟨μ₃, hμ₃, hΦ₃⟩ := hΦ.2 (φ + I • ψ)
  obtain ⟨μ₄, hμ₄, hΦ₄⟩ := hΦ.2 (φ - I • ψ)
  have := hμ₁.1
  have := hμ₂.1
  have := hμ₃.1
  have := hμ₄.1
  have hz : ∀ x η : ℝ, η ∈ Ioi (0 : ℝ) → ((x : ℂ) + (η : ℂ) * I).im ≠ 0 := fun x η hη => by
    rw [im_line]
    exact ne_of_gt hη
  have hre : TendstoUniformlyOn (fun (η : ℝ) (x : ℝ) => ((stieltjes μ₁ ((x : ℂ) + (η : ℂ) * I)).im -
      (stieltjes μ₂ ((x : ℂ) + (η : ℂ) * I)).im) / 4) (fun x => (L x).re) (𝓝[>] 0) (Icc a b) := by
    refine ((Complex.reCLM.uniformContinuous.comp_tendstoUniformlyOn hL).congr ?_).congr_right
      fun x _ => Complex.reCLM_apply _
    filter_upwards [self_mem_nhdsWithin] with η hη x _
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [re_imPart_eq, stieltjes_eq_inner_resolvent hG hμ₁ (hz x η hη),
      stieltjes_eq_inner_resolvent hG hμ₂ (hz x η hη)]
  have him : TendstoUniformlyOn (fun (η : ℝ) (x : ℝ) => ((stieltjes μ₄ ((x : ℂ) + (η : ℂ) * I)).im -
      (stieltjes μ₃ ((x : ℂ) + (η : ℂ) * I)).im) / 4) (fun x => (L x).im) (𝓝[>] 0) (Icc a b) := by
    refine ((Complex.imCLM.uniformContinuous.comp_tendstoUniformlyOn hL).congr ?_).congr_right
      fun x _ => Complex.imCLM_apply _
    filter_upwards [self_mem_nhdsWithin] with η hη x _
    simp only [Function.comp_apply, Complex.imCLM_apply]
    rw [im_imPart_eq, stieltjes_eq_inner_resolvent hG hμ₄ (hz x η hη),
      stieltjes_eq_inner_resolvent hG hμ₃ (hz x η hη)]
  have h1 := stone_pair hre hFm hC hF0
  have h2 := stone_pair him hFm hC hF0
  have hFi : IntegrableOn F (Icc a b) :=
    Integrable.of_bound hFm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hi1 : IntegrableOn (fun x => F x * ((L x).re : ℂ)) (Icc a b) :=
    hFi.mul_continuousOn (continuous_ofReal.comp_continuousOn
      (continuousOn_of_tendstoUniformlyOn_stieltjes hre)) isCompact_Icc
  have hi2 : IntegrableOn (fun x => F x * ((L x).im : ℂ)) (Icc a b) :=
    hFi.mul_continuousOn (continuous_ofReal.comp_continuousOn
      (continuousOn_of_tendstoUniformlyOn_stieltjes him)) isCompact_Icc
  have hsplit : ∫ x in Icc a b, F x * L x =
      (∫ x in Icc a b, F x * ((L x).re : ℂ)) + I * ∫ x in Icc a b, F x * ((L x).im : ℂ) := by
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    conv_lhs => rw [← re_add_im (L x)]
    ring
  rw [inner_apply_right_polarization, hΦ₁ F hFm ⟨C, hC⟩, hΦ₂ F hFm ⟨C, hC⟩, hΦ₃ F hFm ⟨C, hC⟩,
    hΦ₄ F hFm ⟨C, hC⟩, hsplit]
  linear_combination h1 + I * h2

end UnboundedSpectral.StoneFormula
