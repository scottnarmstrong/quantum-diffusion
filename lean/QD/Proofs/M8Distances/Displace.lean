module

public import QD.Lib.CutoffMultiplier
public import QD.Lib.Schur
public import QD.Defs.Setting.Inputs

/-!
# Lemma 13.8: the change of a normalized displacement error

"For the normalized pure displacement errors when `h̃ ≤ 2h`, apply a smooth cutoff to the displacement at radius
`Ch̃_in ℓ_in^{4·10⁻⁸}`. The multiplier norm is bounded by the Fourier `L¹` norm of the cutoff times the monomial ... Rescaling gives
a factor at most `Cℓ_in^{1000·10⁻⁸}`. On the complement, Step 1 absorbs even `n^{200}` and the sum over entries."

Deterministic core. Write `D_h Z = (((xᵢ - yᵢ)/h)^{200} Z_{xy})`. With a cube cutoff `χ` at radius `r`, `h^{-2} D_h Z` is the cut-off
part `chiPart` of `QD.Lib.CutoffMultiplier`, of norm `≤ K(r/h)^{200}h^{-2}‖Z‖` (the input `M7aFourierCutoffClaim`), plus the
complement, whose entries vanish unless `|x - y|_∞ > r`; there `|Z_{xy}| ≤ δ` and `|xᵢ - yᵢ| ≤ L` give the Schur bound
`|Λ| L^{200} h^{-202} δ` (`norm_dispMat_le`). The displacement error then changes by at most this amount (`displacementError_le`).
A cube cutoff with values in `[0, 1]` is `QD.Lib.CubeCutoff.exists_cubeCutoff`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.CutoffMultiplier

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The displaced matrix `D_h Z = (((xᵢ - yᵢ)/h)^{200} Z_{xy})` of `displacementError`. -/
noncomputable def dispMat (i : Fin 3) (h : ℝ) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * Z x y)

/-- `h^{-2} D_h Z` is the cut-off part plus the complement `h^{-202}(1 - χ(d/r)) dᵢ^{200} Z`. -/
lemma dispMat_split (χ : (Fin 3 → ℝ) → ℝ) (r : ℝ) {h : ℝ} (hh : 0 < h) (i : Fin 3) (Z : Matrix Λ Λ ℂ) :
    (((h ^ 2)⁻¹ : ℝ) : ℂ) • dispMat i h Z = chiPart χ r h i Z + Matrix.of fun x y : Λ =>
      (((h ^ 202)⁻¹ * (1 - χ (fun j => ((x.1 - y.1) j : ℝ) / r)) * (((x.1 - y.1) i : ℝ)) ^ 200 : ℝ) : ℂ) * Z x y := by
  ext x y
  rw [Matrix.add_apply, chiPart_entry]
  simp only [dispMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Numbers.displacementPower, Pi.sub_apply]
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_intCast]
  field_simp
  ring

/-- **The displaced matrix.** With `‖Z‖ ≤ A`, `|Z_{xy}| ≤ δ` for `|x - y|_∞ > r` and `|xᵢ - yᵢ| ≤ L`:
`h^{-2}‖D_h Z‖ ≤ K(r/h)^{200}h^{-2}A + |Λ| L^{200} h^{-202} δ`. -/
lemma norm_dispMat_le {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) {i : Fin 3} {K : ℝ}
    (hK : MultBound χ i K) {r h L δ : ℝ} (hr : 0 < r) (hh : 0 < h) (hδ : 0 ≤ δ) (Z : Matrix Λ Λ ℂ)
    (hfar : ∀ x y : Λ, r < ‖(fun j => ((x.1 - y.1) j : ℝ))‖ → ‖Z x y‖ ≤ δ)
    (hdiam : ∀ x y : Λ, |(((x.1 - y.1) i : ℤ) : ℝ)| ≤ L) :
    (h ^ 2)⁻¹ * ‖dispMat i h Z‖ ≤ K * (r / h) ^ 200 * (h ^ 2)⁻¹ * ‖Z‖ + Λ.card * (L ^ 200 * (h ^ 202)⁻¹ * δ) := by
  have e := dispMat_split χ r hh i Z
  have hn : (h ^ 2)⁻¹ * ‖dispMat i h Z‖ = ‖(((h ^ 2)⁻¹ : ℝ) : ℂ) • dispMat i h Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn, e]
  refine (norm_add_le _ _).trans (add_le_add (norm_chiPart_le hK hr hh Z) ?_)
  have hent : ∀ x y : Λ, ‖(Matrix.of fun x y : Λ =>
      (((h ^ 202)⁻¹ * (1 - χ (fun j => ((x.1 - y.1) j : ℝ) / r)) * (((x.1 - y.1) i : ℝ)) ^ 200 : ℝ) : ℂ) * Z x y) x y‖ ≤
      L ^ 200 * (h ^ 202)⁻¹ * δ := by
    intro x y
    rw [Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hxy : r < ‖(fun j => ((x.1 - y.1) j : ℝ))‖
    · have h1 : |1 - χ (fun j => ((x.1 - y.1) j : ℝ) / r)| ≤ 1 := by
        obtain ⟨h0, h1⟩ := hχ01 (fun j => ((x.1 - y.1) j : ℝ) / r)
        rw [abs_le]; constructor <;> linarith
      have h2 : |(((x.1 - y.1) i : ℝ)) ^ 200| ≤ L ^ 200 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hdiam x y) 200
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (h ^ 202)⁻¹)]
      have hp : 0 ≤ (h ^ 202)⁻¹ := by positivity
      have hm := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hp) h2 (abs_nonneg _) (by positivity))
        (hfar x y hxy) (norm_nonneg _) (by positivity)
      linarith
    · have hin : ‖fun j => ((x.1 - y.1) j : ℝ) / r‖ ≤ 1 := by
        rw [not_lt] at hxy
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hr, div_le_one hr]
        exact (le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fun j => ((x.1 - y.1) j : ℝ)) j) hxy)
      rw [hχ.2.1 _ hin, sub_self, mul_zero, zero_mul, abs_zero, zero_mul]
      positivity
  have hB : 0 ≤ Λ.card * (L ^ 200 * (h ^ 202)⁻¹ * δ) := by positivity
  have hsum : ∀ s : Λ → ℝ, (∀ y, s y ≤ L ^ 200 * (h ^ 202)⁻¹ * δ) → ∑ y, s y ≤ Λ.card * (L ^ 200 * (h ^ 202)⁻¹ * δ) := by
    intro s hs
    calc ∑ y, s y ≤ ∑ _y : Λ, L ^ 200 * (h ^ 202)⁻¹ * δ := Finset.sum_le_sum fun y _ => hs y
      _ = Λ.card * (L ^ 200 * (h ^ 202)⁻¹ * δ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact QD.Lib.Schur.norm_le_of_row_col_sum _ hB (fun x => hsum _ fun y => hent x y) (fun y => hsum _ fun x => hent x y)

/-- `displacementError` in terms of `dispMat`. -/
lemma displacementError_eq (τ η : ℝ) (i : Fin 3) (X K : Matrix Λ Λ ℂ) :
    displacementError τ η i X K = heightLength τ η ^ (-2 : ℝ) * ‖dispMat i (heightLength τ η) (X - K)‖ := rfl

/-- **The change of a displacement error**: `e(X') ≤ e(X) + h^{-2}‖D_h(X' - X)‖`. -/
lemma displacementError_le {τ η : ℝ} (hpos : 0 ≤ τ + η) (i : Fin 3) (X X' K : Matrix Λ Λ ℂ) :
    displacementError τ η i X' K ≤
      displacementError τ η i X K + heightLength τ η ^ (-2 : ℝ) * ‖dispMat i (heightLength τ η) (X' - X)‖ := by
  rw [displacementError_eq, displacementError_eq, ← mul_add]
  have e : X' - K = (X - K) + (X' - X) := by abel
  have hd : dispMat i (heightLength τ η) (X' - K) = dispMat i (heightLength τ η) (X - K) + dispMat i (heightLength τ η) (X' - X) := by
    rw [e]; ext x y
    simp only [dispMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [hd]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (Real.rpow_nonneg hpos _) _)

end QD.M8Distances
