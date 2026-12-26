module

public import QD.Defs.Observables.Position
public import QD.Defs.M10.Coupling
public import QD.Defs.M14.Shells
public import QD.Lib.PosMeasureSum
public import QD.Lib.SiteProjectionNorm
public import QD.Lib.DistanceMultiplier
public import QD.Lib.RandomTwo.PosMeasure
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Library: matrix elements between vectors on finite sets of sites, site multipliers and the position measure

proof of Proposition 22.2 (`⟨φ_t, f_r φ_t⟩ = ∑_{k,k'} ∑_{x,y} ⟨P_x w_k, (…)_{xy} P_y w_{k'}⟩`) and the proof of Theorem 1:
* `⟪ext u, T ext v⟫ = u* B v` with the matrix `B` of the blocks `T_{xy}`, `x, y ∈ S`;
* `|u* N v| ≤ e |S × Fin M| ‖u‖ ‖v‖` when every entry of `N` is at most `e`;
* `⟪v, g v⟫ = ∑_x g(x) ‖P_x v‖²` for a site multiplier `g` bounded by one, and `∫ f d(∑_x ‖P_x v‖² δ_{x/r}) = ∑_x ‖P_x v‖² f(x/r)`
  for a measurable `0 ≤ f ≤ 1`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix InnerProductSpace ComplexConjugate

namespace QD.Lib.BlockForm

open QD.Lib.PosMeasureSum QD.Lib.SiteProjectionNorm QD.Lib.DistanceMultiplier

variable {M : ℕ} {S : Finset Site}

/-- The matrix of the blocks `T_{xy}`, `x, y ∈ S`, indexed by the orbitals of `S`. -/
noncomputable def blockMat (S : Finset Site) (T : Hil M →L[ℂ] Hil M) : Matrix (S × Fin M) (S × Fin M) ℂ :=
  fun p q => siteBlock M T p.1.1 q.1.1 p.2 q.2

/-- `⟪ext u, T ext v⟫ = u* B v`. -/
theorem inner_extend_blockMat (T : Hil M →L[ℂ] Hil M) (u v : S × Fin M → ℂ) :
    ⟪extendCubeVec u, T (extendCubeVec v)⟫_ℂ = star u ⬝ᵥ (blockMat S T *ᵥ v) := by
  simp only [extendCubeVec, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct,
    Matrix.mulVec, Finset.mul_sum, blockMat, siteBlock, Matrix.of_apply, Pi.star_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- `(∑_p |u_p|)² ≤ |S × Fin M| ‖u‖²`, in the form `∑_p |u_p| ≤ √|S × Fin M| ‖u‖`. -/
lemma sum_norm_le (u : S × Fin M → ℂ) :
    ∑ p, ‖u p‖ ≤ √(Fintype.card (S × Fin M) : ℝ) * vecNorm2 u := by
  rw [vecNorm2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (S × Fin M))) (f := fun p => ‖u p‖)
  simpa [Finset.card_univ] using h

/-- An entrywise bound `e` on `N` gives `|u* N v| ≤ e |S × Fin M| ‖u‖ ‖v‖`. -/
theorem norm_dotProduct_mulVec_le (N : Matrix (S × Fin M) (S × Fin M) ℂ) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ p q, ‖N p q‖ ≤ e) (u v : S × Fin M → ℂ) :
    ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * Fintype.card (S × Fin M) * vecNorm2 u * vecNorm2 v := by
  have h1 : ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * ((∑ p, ‖u p‖) * ∑ q, ‖v q‖) := by
    have hr : e * ((∑ p, ‖u p‖) * ∑ q, ‖v q‖) = ∑ p, ∑ q, ‖u p‖ * (e * ‖v q‖) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hr, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, Pi.star_apply, norm_star, Matrix.mulVec, dotProduct, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    refine Finset.sum_le_sum fun q _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (he p q) (norm_nonneg _)
  have hu := sum_norm_le u
  have hv := sum_norm_le v
  have hc : √(Fintype.card (S × Fin M) : ℝ) * √(Fintype.card (S × Fin M) : ℝ) = Fintype.card (S × Fin M) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h2 : (∑ p, ‖u p‖) * ∑ q, ‖v q‖ ≤ Fintype.card (S × Fin M) * vecNorm2 u * vecNorm2 v := by
    rw [← hc]
    calc (∑ p, ‖u p‖) * ∑ q, ‖v q‖ ≤ (√(Fintype.card (S × Fin M) : ℝ) * vecNorm2 u) *
          (√(Fintype.card (S × Fin M) : ℝ) * vecNorm2 v) :=
          mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by ring
  calc ‖star u ⬝ᵥ (N *ᵥ v)‖ ≤ e * ((∑ p, ‖u p‖) * ∑ q, ‖v q‖) := h1
    _ ≤ e * (Fintype.card (S × Fin M) * vecNorm2 u * vecNorm2 v) := mul_le_mul_of_nonneg_left h2 he0
    _ = _ := by ring

/-- `⟪v, g v⟫ = ∑_x g(x) ‖P_x v‖²` for a site multiplier bounded by one. -/
theorem inner_siteMultiplier {g : Site → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (v : Hil M) :
    HasSum (fun x : Site => g x * ((‖siteProjection M x v‖ ^ 2 : ℝ) : ℂ)) ⟪v, siteMultiplier M g v⟫_ℂ := by
  have hterm : ∀ a : Site × Fin M, ⟪v a, (siteMultiplier M g v) a⟫_ℂ = g a.1 * ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [siteMultiplier_apply hg, RCLike.inner_apply, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (v a)]
    ring
  have h := lp.hasSum_inner (𝕜 := ℂ) v (siteMultiplier M g v)
  simp only [hterm] at h
  refine h.prod_fiberwise fun x => ?_
  rw [sq_norm_siteProjection, Complex.ofReal_sum, Finset.mul_sum]
  exact hasSum_fintype _

/-- `∫ f d(∑_x ‖P_x v‖² δ_{x/r}) = ∑_x ‖P_x v‖² f(x/r)` for a measurable `0 ≤ f ≤ 1`. -/
theorem hasSum_integral_posMeasure (v : Hil M) (r : ℝ) {f : R3 → ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∀ y, f y ≤ 1) :
    HasSum (fun x : Site => ‖siteProjection M x v‖ ^ 2 * f (r⁻¹ • Site.toE x)) (∫ y, f y ∂posMeasure M v r) := by
  have hs : Summable fun x : Site => ‖siteProjection M x v‖ ^ 2 * f (r⁻¹ • Site.toE x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (h0 _))
      (fun x => mul_le_of_le_one_right (sq_nonneg _) (h1 _)) (hasSum_sq_norm_siteProjection v).summable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable, lintegral_posMeasure]
  have he : ∀ x : Site, ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) * ENNReal.ofReal (f (r⁻¹ • Site.toE x)) =
      ENNReal.ofReal (‖siteProjection M x v‖ ^ 2 * f (r⁻¹ • Site.toE x)) := fun x =>
    (ENNReal.ofReal_mul (sq_nonneg _)).symm
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (h0 _)) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (h0 _))]
  exact hs.hasSum

/-- `⟪v, f(·/r) v⟫ = ∫ f d(posMeasure v r)` for a measurable `0 ≤ f ≤ 1`. -/
theorem inner_siteMultiplier_eq_integral (v : Hil M) (r : ℝ) {f : R3 → ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∀ y, f y ≤ 1) :
    ⟪v, siteMultiplier M (fun x => ((f (r⁻¹ • Site.toE x) : ℝ) : ℂ)) v⟫_ℂ = ((∫ y, f y ∂posMeasure M v r : ℝ) : ℂ) := by
  have hg : ∀ x : Site, ‖((f (r⁻¹ • Site.toE x) : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
    exact h1 _
  refine (inner_siteMultiplier hg v).unique ?_
  have h := (hasSum_integral_posMeasure v r hf h0 h1).mapL Complex.ofRealCLM
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at h
  refine h.congr_fun fun x => ?_
  ring

end QD.Lib.BlockForm
