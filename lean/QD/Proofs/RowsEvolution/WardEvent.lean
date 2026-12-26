module

public import QD.Proofs.RowsEvolution.Ward
public import QD.Lib.M9RemovalBlocks
public import QD.Lib.DiagonalBound
public import QD.Lib.HeightLength

/-!
# The Ward bounds at one parameter of the event (§18.1)

From the crude bounds at `s_J` (`R⁻¹ ⪯ Im G⁰_{xx}`, so `Im g⁰ₓ ≥ R⁻¹`) and a block change `‖G_{xx} - G⁰_{xx}‖ ≤ R⁻²/10`
(Proposition 11.1): `|Im gₓ - Im g⁰ₓ| ≤ Im g⁰ₓ/(10R)`, so `QD.Lib.shiftedArg_ward` gives the Ward identities with
`D ≥ δ = (9/10) R⁻¹ h⁻²`, and `ward_bounds` gives `‖G Pₓ‖, ‖Pₓ G‖ ≤ √(c/δ)` and `‖G‖ ≤ δ⁻¹` (`ward_event`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|Im tr_x G - Im tr_x G'| ≤ ‖G_{xx} - G'_{xx}‖`. -/
lemma abs_im_siteTrace_sub_le (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    |(siteTrace G x).im - (siteTrace G' x).im| ≤ ‖block (G - G') x x‖ := by
  have e : (siteTrace G x).im - (siteTrace G' x).im = (siteTrace (G - G') x).im := by
    simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub, Complex.sub_im]
  rw [e]
  exact (Complex.abs_im_le_norm _).trans (QD.Lib.M9RemovalBlocks.norm_siteTrace_le _ x)

/-- **The Ward bounds at one parameter**: for a branch `g` at an upper `z`, with `Im g⁰ ≥ R⁻¹`, `|Im g - Im g⁰| ≤ R⁻²/10` and
`‖G_{xx}‖ ≤ c`: `‖G Pₓ‖, ‖Pₓ G‖ ≤ √(c/δ)` and `‖G‖ ≤ δ⁻¹`, `δ = (9/10) R⁻¹ h⁻²`. -/
theorem ward_event {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2)
    {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H'.IsHermitian) {s : ℝ} (hs : s ≤ 1) {z : ℂ} (hz : 0 < z.im)
    {g g₀ : Λ → ℂ} (hg : M4.IsStabilityBranch H' (walkMatrix cf Λ) s z g) {R : ℝ} (hR : 1 ≤ R)
    (hg₀ : ∀ x, R⁻¹ ≤ (g₀ x).im) (hclose : ∀ x, |(g x).im - (g₀ x).im| ≤ (R ^ 2)⁻¹ / 10) {c : ℝ}
    (hc : ∀ x, ‖block (shiftedResolvent H' (walkMatrix cf Λ) s z g) x x‖ ≤ c) :
    (∀ x, ‖shiftedResolvent H' (walkMatrix cf Λ) s z g * siteProj M x‖ ≤
        √(c / (9 / 10 * R⁻¹ * (heightLength (1 - s) z.im ^ 2)⁻¹)) ∧
      ‖siteProj M x * shiftedResolvent H' (walkMatrix cf Λ) s z g‖ ≤
        √(c / (9 / 10 * R⁻¹ * (heightLength (1 - s) z.im ^ 2)⁻¹))) ∧
    ‖shiftedResolvent H' (walkMatrix cf Λ) s z g‖ ≤ (9 / 10 * R⁻¹ * (heightLength (1 - s) z.im ^ 2)⁻¹)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hS0 := QD.Lib.Walk.walkMatrix_nonneg (Λ := Λ) hcf hdeg
  have hW : ∀ x, R⁻¹ ≤ (walkMatrix cf Λ *ᵥ fun y => (g₀ y).im) x := by
    intro x
    calc R⁻¹ = ∑ y, walkMatrix cf Λ x y * R⁻¹ := by rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]
      _ ≤ ∑ y, walkMatrix cf Λ x y * (g₀ y).im :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg₀ y) (hS0 x y)
  have hcl : ∀ x, |(g x).im - (g₀ x).im| ≤ (g₀ x).im / (10 * R) := by
    intro x
    refine (hclose x).trans ?_
    rw [show (R ^ 2)⁻¹ / 10 = R⁻¹ / (10 * R) by field_simp]
    exact div_le_div_of_nonneg_right (hg₀ x) (by positivity)
  obtain ⟨hU, hD, -, hδ⟩ := QD.Lib.shiftedArg_ward H' hH (walkMatrix cf Λ) hS0 hs hz.le g₀ g hg hR hW hcl
  obtain ⟨w₁, w₂⟩ := QD.Lib.ward_matrix _ _ hU hD
  have hpos : 0 < 1 - s + z.im := by linarith
  have hδ0 : 0 < 9 / 10 * R⁻¹ * (heightLength (1 - s) z.im ^ 2)⁻¹ := by
    rw [QD.Lib.HeightLength.heightLength_sq hpos, inv_inv]
    positivity
  exact ward_bounds _ _ hδ0 hδ w₁ w₂ hc

end QD.RowsEvolution
