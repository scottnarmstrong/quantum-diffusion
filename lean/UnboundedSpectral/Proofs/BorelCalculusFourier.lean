module

public import UnboundedSpectral.Statements.BorelCalculusFourier
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusUnique
import UnboundedSpectral.Proofs.BorelCalculusExists.WeakLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof that the Borel functional calculus commutes with integrals of the unitary group

Only the characterizing property of `IsBorelCalculus` is used. Let `U a = Φ (e^{-ia·})`. The quadratic forms `⟪x, U a x⟫` are Fourier
transforms of the spectral measures, so they are continuous in `a` and bounded by `‖Φ 1‖ ‖x‖²`. Hence `a ↦ U a ψ` is bounded and weakly
continuous; a weakly continuous map lies in the closed span of its values at the rationals, so it is a pointwise limit of continuous
finite-rank projections and is strongly measurable. Then `T ψ = ∫ g(a) U a ψ da` is a linear map, and Fubini on `da × μ_ψ` gives
`⟪ψ, T ψ⟫ = ⟪ψ, Φ F ψ⟫`.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A weakly continuous family of vectors indexed by `ℝ` is strongly measurable. -/
lemma stronglyMeasurable_of_continuous_inner (v : ℝ → E) (hv : ∀ y : E, Continuous fun a => ⟪y, v a⟫_ℂ) :
    StronglyMeasurable v := by
  let K : ℕ → Submodule ℂ E := fun n =>
    Submodule.span ℂ ((fun k => v (TopologicalSpace.denseSeq ℝ k)) '' Set.Iio n)
  have hfin : ∀ n, FiniteDimensional ℂ (K n) := fun n =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image _)
  have hmono : Monotone K := fun m n hmn =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  set S := (⨆ n, K n).topologicalClosure with hSdef
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem : ∀ a, v a ∈ S := by
    intro a
    have horth : ∀ w ∈ Sᗮ, ⟪w, v a⟫_ℂ = 0 := by
      intro w hw
      have hdense : (fun b => ⟪w, v b⟫_ℂ) = fun _ => 0 := by
        refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ) (hv w) continuous_const ?_
        rintro _ ⟨k, rfl⟩
        have hk : v (TopologicalSpace.denseSeq ℝ k) ∈ S :=
          Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (k + 1)
            (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩))
        exact Submodule.inner_left_of_mem_orthogonal hk hw
      exact congrFun hdense a
    have : v a ∈ Sᗮᗮ := (Submodule.mem_orthogonal _ _).2 horth
    rwa [Submodule.orthogonal_orthogonal] at this
  have hcont : ∀ n, Continuous fun a => (K n).starProjection (v a) := by
    intro n
    have := hfin n
    let b := stdOrthonormalBasis ℂ (K n)
    have heq : (fun a => (K n).starProjection (v a)) = fun a => ∑ i, ⟪((b i : K n) : E), v a⟫_ℂ • ((b i : K n) : E) := by
      funext a
      rw [b.starProjection_eq_sum_rankOne]
      simp [InnerProductSpace.rankOne_apply]
    rw [heq]
    exact continuous_finsetSum _ fun i _ => (hv _).smul continuous_const
  refine stronglyMeasurable_of_tendsto atTop (fun n => (hcont n).stronglyMeasurable) (tendsto_pi_nhds.2 fun a => ?_)
  have h := Submodule.starProjection_tendsto_closure_iSup K hmono (v a)
  rwa [Submodule.starProjection_eq_self_iff.2 (hmem a)] at h

/-- The character `s ↦ e^{-ias}`. -/
noncomputable def character (a s : ℝ) : ℂ := Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ)))

lemma norm_character (a s : ℝ) : ‖character a s‖ = 1 := by
  simp [character, Complex.norm_exp]

lemma continuous_character : Continuous (Function.uncurry character) := by
  unfold character Function.uncurry
  fun_prop

/-- The calculus commutes with the superposition `∫ g(a) e^{-ia·} da`. -/
lemma apply_integral_character {A : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus A Φ)
    (g : ℝ → ℂ) (hg : Integrable g) (ψ : E) :
    Φ (fun s => ∫ a, g a * character a s) ψ = ∫ a, g a • Φ (character a) ψ := by
  have hspec : ∀ x : E, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → ⟪x, Φ f x⟫_ℂ = ∫ s, f s ∂μ := by
    intro x
    obtain ⟨μ, hμ, h⟩ := hΦ.2 x
    exact ⟨μ, hμ.1, h⟩
  have hmeas : ∀ a, Measurable (character a) := fun a =>
    (continuous_character.comp (Continuous.prodMk_right a)).measurable
  have hbdd : ∀ a, ∃ C : ℝ, ∀ s, ‖character a s‖ ≤ C := fun a => ⟨1, fun s => (norm_character a s).le⟩
  -- uniform bound on `Φ (e^{-ia·})`
  have hquad : ∀ a x, ‖⟪x, Φ (character a) x⟫_ℂ‖ ≤ ‖Φ 1‖ * ‖x‖ ^ 2 := by
    intro a x
    obtain ⟨μ, hμ, h⟩ := hspec x
    have h1 : ⟪x, Φ 1 x⟫_ℂ = (μ.real Set.univ : ℂ) := by
      rw [h 1 measurable_const ⟨1, fun _ => by simp⟩]
      simp
    calc ‖⟪x, Φ (character a) x⟫_ℂ‖ = ‖∫ s, character a s ∂μ‖ := by rw [h _ (hmeas a) (hbdd a)]
      _ ≤ 1 * μ.real Set.univ := norm_integral_le_of_norm_le_const (ae_of_all _ fun s => (norm_character a s).le)
      _ = ‖⟪x, Φ 1 x⟫_ℂ‖ := by rw [h1, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, one_mul]
      _ ≤ ‖x‖ * (‖Φ 1‖ * ‖x‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((Φ 1).le_opNorm x) (norm_nonneg _))
      _ = ‖Φ 1‖ * ‖x‖ ^ 2 := by ring
  have hnorm : ∀ a x, ‖Φ (character a) x‖ ≤ 2 * ‖Φ 1‖ * ‖x‖ := fun a x =>
    (Φ (character a)).le_of_opNorm_le
      (BorelCalculusExists.opNorm_le_of_quadratic (norm_nonneg _) (hquad a)) x
  -- weak continuity
  have hdiag : ∀ x : E, Continuous fun a => ⟪Φ (character a) x, x⟫_ℂ := by
    intro x
    obtain ⟨μ, hμ, h⟩ := hspec x
    have hc : Continuous fun a => ∫ s, character a s ∂μ :=
      continuous_of_dominated (bound := fun _ => 1) (fun a => (hmeas a).aestronglyMeasurable)
        (fun a => ae_of_all _ fun s => (norm_character a s).le) (integrable_const _)
        (ae_of_all _ fun s => continuous_character.comp (Continuous.prodMk_left s))
    have heq : (fun a => ⟪Φ (character a) x, x⟫_ℂ) = fun a => conj (∫ s, character a s ∂μ) := by
      funext a
      rw [← h _ (hmeas a) (hbdd a), inner_conj_symm]
    rw [heq]
    exact Complex.continuous_conj.comp hc
  have hweak : ∀ x y : E, Continuous fun a => ⟪y, Φ (character a) x⟫_ℂ := by
    intro x y
    have h : Continuous fun a => ⟪Φ (character a) x, y⟫_ℂ := by
      rw [funext fun a => BorelCalculusExists.inner_apply_polarization (Φ (character a)) x y]
      exact ((((hdiag _).sub (hdiag _)).sub (continuous_const.mul (hdiag _))).add
        (continuous_const.mul (hdiag _))).div_const _
    simpa only [Function.comp_def, inner_conj_symm] using Complex.continuous_conj.comp h
  have hint : ∀ x : E, Integrable fun a => g a • Φ (character a) x := fun x =>
    hg.smul_bdd (2 * ‖Φ 1‖ * ‖x‖)
      (stronglyMeasurable_of_continuous_inner _ (hweak x)).aestronglyMeasurable (ae_of_all _ fun a => hnorm a x)
  let T : E →ₗ[ℂ] E :=
    { toFun := fun x => ∫ a, g a • Φ (character a) x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (hint x) (hint y)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm (_ : ℂ) c, RingHom.id_apply]
        exact integral_smul c _ }
  -- the symbol `F`
  set F : ℝ → ℂ := fun s => ∫ a, g a * character a s with hF
  have hFcont : Continuous F :=
    continuous_of_dominated (bound := fun a => ‖g a‖)
      (fun s => hg.aestronglyMeasurable.mul
        (continuous_character.comp (Continuous.prodMk_left s)).aestronglyMeasurable)
      (fun s => ae_of_all _ fun a => by rw [norm_mul, norm_character, mul_one]) hg.norm
      (ae_of_all _ fun a => continuous_const.mul (continuous_character.comp (Continuous.prodMk_right a)))
  have hFbdd : ∀ s, ‖F s‖ ≤ ∫ a, ‖g a‖ := fun s =>
    norm_integral_le_of_norm_le hg.norm (ae_of_all _ fun a => by rw [norm_mul, norm_character, mul_one])
  have hforms : ∀ x : E, ⟪x, Φ F x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    intro x
    obtain ⟨μ, hμ, h⟩ := hspec x
    have hprod : Integrable (Function.uncurry fun a s => g a * character a s) (volume.prod μ) :=
      (hg.comp_fst μ).mul_bdd (c := 1) continuous_character.aestronglyMeasurable
        (ae_of_all _ fun p => (norm_character p.1 p.2).le)
    calc ⟪x, Φ F x⟫_ℂ = ∫ s, ∫ a, g a * character a s ∂volume ∂μ :=
          h F hFcont.measurable ⟨_, hFbdd⟩
      _ = ∫ a, ∫ s, g a * character a s ∂μ := (integral_integral_swap hprod).symm
      _ = ∫ a, ⟪x, g a • Φ (character a) x⟫_ℂ := by
          refine integral_congr_ae (ae_of_all _ fun a => ?_)
          dsimp only
          rw [inner_smul_right, h _ (hmeas a) (hbdd a), integral_const_mul]
      _ = ⟪x, T x⟫_ℂ := integral_inner (hint x) x
  have hT : (Φ F : E →ₗ[ℂ] E) = T := by
    refine (ext_inner_map _ _).1 fun x => ?_
    simpa only [inner_conj_symm, ContinuousLinearMap.coe_coe] using congrArg conj (hforms x)
  exact LinearMap.congr_fun hT ψ

/-- **The calculus commutes with integrals of the unitary group**: `(∫ g(a) e^{-ia·} da)(A) ψ = ∫ g(a) e^{-iaA} ψ da`. -/
theorem proof : UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.BorelCalculusFourier.Stmt := by
  intro _ _ E _ _ _ A Φ hΦ g hg ψ
  exact apply_integral_character hΦ g hg ψ

end UnboundedSpectral.BorelCalculusFourier
