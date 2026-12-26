module

public import QD.Proofs.Blocks.FreezeUse
public import QD.Lib.OpNormBilin
public import Mathlib.Topology.Instances.Matrix

/-!
# Proposition 21.1: the integrand of the conclusion

The blocks `G_{xy}(λ + iη)` are continuous in `λ` for `η > 0` (the calculus is bounded and linear), so `λ ↦ G_{xy}(λ + i0)`
is a pointwise limit on `[a, b]` and the integrand `g` of Proposition 21.1 (zero off `[a,b]`, bounded) is integrable. Its
form
against unit vectors is the integral of the forms, and the operator norm of the conclusion is bounded through forms.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Filter Topology
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma continuous_siteBlock {T : ℝ → Hil M →L[ℂ] Hil M} (hT : Continuous T) (x y : Site) :
    Continuous fun s => siteBlock M (T s) x y := by
  unfold siteBlock
  refine continuous_pi fun o => continuous_pi fun o' => ?_
  exact continuous_const.inner ((hT.clm_apply continuous_const))

lemma continuous_resOp (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {η : ℝ} (hη : 0 < η) :
    Continuous fun s : ℝ => Φ (resFn ((s : ℂ) + (η : ℂ) * I)) := by
  have hm : ∀ s : ℝ, Measurable (resFn ((s : ℂ) + (η : ℂ) * I)) := fun s => measurable_resFn _
  have hb : ∀ s : ℝ, ∃ C : ℝ, ∀ u, ‖resFn ((s : ℂ) + (η : ℂ) * I) u‖ ≤ C := fun s => ⟨η⁻¹, norm_resFn_le hη⟩
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (η⁻¹ ^ 2)) fun s s' => ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  refine norm_calc_sub_le hAlg hΦ (hm s) (hm s') (hb s') fun u => ?_
  have h1 := norm_resFn_le hη (c := s) u
  have h2 := norm_resFn_le hη (c := s') u
  have hz : ∀ c : ℝ, (u : ℂ) - ((c : ℂ) + (η : ℂ) * I) ≠ 0 := by
    intro c h
    have := congrArg Complex.im h
    simp at this
    exact hη.ne' this
  have e : resFn ((s : ℂ) + (η : ℂ) * I) u - resFn ((s' : ℂ) + (η : ℂ) * I) u =
      resFn ((s : ℂ) + (η : ℂ) * I) u * resFn ((s' : ℂ) + (η : ℂ) * I) u * ((s : ℂ) - s') := by
    unfold resFn
    field_simp [hz s, hz s']
    ring
  have h3 : ‖((s : ℂ) - (s' : ℂ))‖ = dist s s' := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
  rw [e, norm_mul, norm_mul, h3, sq]
  have := dist_nonneg (x := s) (y := s')
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) this

lemma tendsto_block_seq {E₀ : ℝ} {x y : Site} {B : Matrix (Fin M) (Fin M) ℂ} (hB : IsBoundaryBlock Φ E₀ x y B) :
    Tendsto (fun n : ℕ => latticeResolventBlock Φ ((E₀ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) x y) atTop (𝓝 B) := by
  refine hB.comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

/-- The integrand `g = c • (G_{xy} - G_{yx}^*)/(2i)` is integrable. -/
lemma integrable_target (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {a b : ℝ} {c : ℝ → ℝ}
    (hc0 : ∀ s ∉ Set.Icc a b, c s = 0)
    (hcm : AEStronglyMeasurable (fun s => ((c s : ℝ) : ℂ)) (volume.restrict (Set.Icc a b))) {Cc : ℝ} (hcb : ∀ s, |c s| ≤ Cc)
    {x y : Site} {Gxy Gyx : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ s ∈ Set.Icc a b, IsBoundaryBlock Φ s x y (Gxy s) ∧ IsBoundaryBlock Φ s y x (Gyx s)) {CB : ℝ}
    (hbd : ∀ s ∈ Set.Icc a b, ∀ o o', ‖((2 * I)⁻¹ • (Gxy s - (Gyx s)ᴴ)) o o'‖ ≤ CB) (o o' : Fin M) :
    Integrable fun s => (((c s : ℝ) : ℂ) • ((2 * I)⁻¹ • (Gxy s - (Gyx s)ᴴ))) o o' := by
  set g : ℝ → ℂ := fun s => (((c s : ℝ) : ℂ) • ((2 * I)⁻¹ • (Gxy s - (Gyx s)ᴴ))) o o' with hg
  have hsupp : Function.support g ⊆ Set.Icc a b := by
    intro s hs
    by_contra h
    apply hs
    simp only [hg, hc0 s h, Complex.ofReal_zero, zero_smul, Matrix.zero_apply]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  -- the approximants
  set hn : ℕ → ℝ → ℂ := fun n s => (((c s : ℝ) : ℂ) • ((2 * I)⁻¹ •
    (latticeResolventBlock Φ ((s : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) x y -
      (latticeResolventBlock Φ ((s : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) y x)ᴴ))) o o' with hhn
  have hcont : ∀ n, AEStronglyMeasurable (hn n) (volume.restrict (Set.Icc a b)) := by
    intro n
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 := continuous_siteBlock (continuous_resOp hAlg hΦ hη) x y
    have h2 := continuous_siteBlock (continuous_resOp hAlg hΦ hη) y x
    have h3 : Continuous fun s : ℝ => ((2 * I)⁻¹ •
        (siteBlock M (Φ (resFn ((s : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))) x y -
          (siteBlock M (Φ (resFn ((s : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))) y x)ᴴ)) o o' :=
      (((h1.sub h2.matrix_conjTranspose).const_smul ((2 * I)⁻¹)).matrix_elem o o')
    refine (hcm.mul h3.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [hhn, Matrix.smul_apply, smul_eq_mul, latticeResolventBlock]
    rfl
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), Tendsto (fun n => hn n s) atTop (𝓝 (g s)) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
    obtain ⟨h1, h2⟩ := hG s hs
    have t1 := tendsto_block_seq h1
    have t2 := tendsto_block_seq h2
    have t2' := ((continuous_id (X := Matrix (Fin M) (Fin M) ℂ)).matrix_conjTranspose).continuousAt.tendsto.comp t2
    have t3 := (t1.sub t2').const_smul ((2 * I)⁻¹)
    have t4 := t3.const_smul ((c s : ℝ) : ℂ)
    exact ((continuous_apply o').comp (continuous_apply o)).continuousAt.tendsto.comp t4
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      hcont hlim
  have _ : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := isFiniteMeasure_restrict.2 (by simp)
  refine Integrable.of_bound hmeas (|Cc| * |CB|) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
  have e : ‖g s‖ = |c s| * ‖((2 * I)⁻¹ • (Gxy s - (Gyx s)ᴴ)) o o'‖ := by
    change ‖(((c s : ℝ) : ℂ) • ((2 * I)⁻¹ • (Gxy s - (Gyx s)ᴴ))) o o'‖ = _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [e]
  exact mul_le_mul ((hcb s).trans (le_abs_self _)) ((hbd s hs o o').trans (le_abs_self _)) (norm_nonneg _)
    (abs_nonneg _)

/-- The form of the integrated matrix. -/
lemma form_integral {g : ℝ → Matrix (Fin M) (Fin M) ℂ} (hg : ∀ o o', Integrable fun s => g s o o')
    (u v : Fin M → ℂ) :
    star u ⬝ᵥ ((Matrix.of fun o o' => ∫ s, g s o o') *ᵥ v) = ∫ s, star u ⬝ᵥ (g s *ᵥ v) := by
  symm
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun o' _ => ?_
      rw [integral_const_mul, integral_mul_const]
    · intro o' _
      exact ((hg o o').mul_const _).const_mul _
  · intro o _
    exact integrable_finsetSum _ fun o' _ => ((hg o o').mul_const _).const_mul _

end QD.Blocks
