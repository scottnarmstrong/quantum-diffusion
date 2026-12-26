module

public import QD.Statements.M4.M4BasicconsClaim
import QD.Lib.Walk
import QD.Lib.OrbitalNorms

/-!
# Proof of the claim `M4BasicconsClaim`

§8.1. The diagonal entries of `Im (G_{s₀})_{xx}` lie in `[R⁻¹, R]`, hence so does their average
`Im g_{s₀,x}`; the walk matrix is stochastic; and the average of the diagonal entries of `G_{xx} - (G_{s₀})_{xx}` is bounded by its
operator norm.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QD.M4BasicconsClaim

variable {M : ℕ}

/-- The imaginary part of a normalized trace is the average of the imaginary parts of the diagonal entries. -/
lemma im_siteTrace {σ : Type*} (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    (siteTrace Z x).im = (M : ℝ)⁻¹ * ∑ a, (block Z x x a a).im := by
  rw [siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  rfl

/-- An average of `M ≥ 1` numbers in an interval lies in the interval. -/
lemma average_mem (hM : 1 ≤ M) (f : Fin M → ℝ) (l u : ℝ) (hf : ∀ a, l ≤ f a ∧ f a ≤ u) :
    l ≤ (M : ℝ)⁻¹ * ∑ a, f a ∧ (M : ℝ)⁻¹ * ∑ a, f a ≤ u := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hf a).1
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hf a).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  rw [le_inv_mul_iff₀ hM', inv_mul_le_iff₀ hM']
  exact ⟨h1, h2⟩

theorem proof : QD.M4BasicconsClaim.Stmt := by
  intro cstar hcs _ a b _ _ _ qpol qstar Cd fo ν₀ hν _ L hL n Λ _ c hc hdeg M hM E η _ _ _ s₀ sIn sFin s _ _ _ _ _ _ _
    H₀ H' g₀ g _ _ hg₀ hg cont J fc qmax further _ _ _ S z R G₀ G hf h W U hB x
  have hc0 : ∀ x j, 0 ≤ c x j := fun x j => le_trans hcs.le (hc x j)
  have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) hν.le
  have hR0 : 0 < R := by linarith
  have solves : ∀ (K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (k : Λ → ℂ), M4.IsStabilityBranch K S t z k →
      ∀ y, k y = siteTrace (shiftedResolvent K S t z k) y := by
    rintro K t k (h1 | ⟨him, h1⟩) y
    · exact h1.2.1.2 y
    · have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
      have h2 := h1.2.1.2
      rw [hz] at h2
      exact h2 y
  have him : ∀ y, (g₀ y).im = (M : ℝ)⁻¹ * ∑ i, (block G₀ y y i i).im := fun y => by
    rw [solves H₀ s₀ g₀ hg₀ y, im_siteTrace]
  have hdiag : ∀ y i, R⁻¹ ≤ (block G₀ y y i i).im ∧ (block G₀ y y i i).im ≤ R := by
    intro y i
    have h1 := (hB.2.2 y).1.diag_nonneg (i := i)
    have h2 := (hB.2.2 y).2.1.diag_nonneg (i := i)
    rw [Matrix.sub_apply, QD.Lib.matImPart_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_nonneg,
      Complex.real_le_real] at h1 h2
    exact ⟨h1, h2⟩
  have hg0 : ∀ y, R⁻¹ ≤ (g₀ y).im ∧ (g₀ y).im ≤ R := fun y => by
    rw [him y]
    exact average_mem hM _ _ _ (hdiag y)
  have hS0 : ∀ y, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc0 hdeg x
  have hS1 : ∑ y, S x y = 1 := QD.Lib.Walk.walkMatrix_row_sum x
  have hW : W x = ∑ y, S x y * (g₀ y).im := rfl
  have hWl : R⁻¹ ≤ W x := by
    calc R⁻¹ = ∑ y, S x y * R⁻¹ := by rw [← Finset.sum_mul, hS1, one_mul]
      _ ≤ W x := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg0 y).1 (hS0 y)
  have hWu : W x ≤ R := by
    calc W x ≤ ∑ y, S x y * R := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg0 y).2 (hS0 y)
      _ = R := by rw [← Finset.sum_mul, hS1, one_mul]
  refine ⟨(hg0 x).1, (hg0 x).2, hWl, hWu, fun ψ hψ => ?_, ?_⟩
  · have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
      have h1 : ∑ i, ‖ψ i‖ ^ 2 = 1 := hψ
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      exact_mod_cast h1
    have h1 := (hB.2.2 x).1.re_dotProduct_nonneg ψ
    have h2 := (hB.2.2 x).2.1.re_dotProduct_nonneg ψ
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, hψ1, smul_eq_mul,
      mul_one, map_sub] at h1 h2
    simp only [RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg] at h1 h2
    exact ⟨h1, h2⟩
  · have hdiff : (g x).im - (g₀ x).im = (M : ℝ)⁻¹ * ∑ i, ((block G x x - block G₀ x x) i i).im := by
      rw [solves H' s g hg x, im_siteTrace, him x, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    have hent : ∀ i, -((R ^ 2)⁻¹ / 10) ≤ ((block G x x - block G₀ x x) i i).im ∧
        ((block G x x - block G₀ x x) i i).im ≤ (R ^ 2)⁻¹ / 10 := fun i =>
      abs_le.1 (((Complex.abs_im_le_norm _).trans (QD.Lib.Walk.norm_entry_le_norm _ i i)).trans (hB.2.2 x).2.2)
    rw [hdiff]
    refine (abs_le.2 (average_mem hM _ _ _ hent)).trans ?_
    calc (R ^ 2)⁻¹ / 10 = R⁻¹ / (10 * R) := by field_simp
      _ ≤ (g₀ x).im / (10 * R) := div_le_div_of_nonneg_right (hg0 x).1 (by positivity)

end QD.M4BasicconsClaim
