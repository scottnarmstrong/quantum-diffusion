module

public import QD.Proofs.M8Distances.CircDeriv
public import QD.Proofs.M8Distances.CDelta
public import QD.Lib.PairBounds
public import QD.Lib.CellAverage
public import QD.Lib.FContinuationShared
public import QD.Lib.ModDirection

/-!
# Lemma 13.8: the norm of a group derivative of `C°`

"By (13.17) and (13.18) each such derivative has norm at most `ℓ_in^{-800}`, since `τh² ≤ 1`, the coefficient of the
trace in `T_τ` of (5.25) is bounded and the distance bounds `‖T_τ - Id‖` by `Cμ`."

`norm_circDeriv_le`: with `‖S‖ ≤ 1`, the cell average `𝒬` (`‖𝒬‖ ≤ 1`, `𝒬ᵗ = 𝒬`, sup norm preserved), `‖T_τ‖ ≤ b`,
`‖1 - τXS‖ ≤ a`, the trace coefficient `|τ/(Δ + τv_*)| ≤ κ`, `|α_τ| ≤ α₀` and `|dvₓ| ≤ δ` at every site,
`‖circDeriv G D‖ ≤ ((2 + 2b)a + α₀)κδ + (2 + b)b|τ|‖dX‖`, `dX = 𝒳(D, G^*) + 𝒳(G, D^*)`. All factors are bounded by fixed
constants at a reached time (no power of `ℓ_in`), so the orders of (13.17) (`δ ≤ ℓ_in^{-1000}`) and (13.18)
(`‖dX‖ ≤ ℓ_in^{-900}h²`, `τh² ≤ 1`) pass to the group derivatives of `C°`. `norm_pairGap_le`: `|dvₓ| ≤ |⟨D⟩ₓ|`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The trace-direction factor `dT = τ/(Δ + τv_*) diag(dv)𝒬` is bounded by `κδ`. -/
lemma norm_dT_le (𝒢 : Finpartition Λ) {c : ℂ} {w : Λ → ℂ} {κ δ : ℝ} (hc : ‖c‖ ≤ κ) (hδ : 0 ≤ δ)
    (hw : ∀ x, ‖w x‖ ≤ δ) : ‖c • (Matrix.diagonal w * cellAverage 𝒢)‖ ≤ κ * δ := by
  rw [norm_smul]
  have h1 : ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ δ := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (QD.Lib.PairBounds.norm_cellAverage_le 𝒢) (norm_nonneg _)).trans ?_
    rw [mul_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hδ).2 hw
  exact mul_le_mul hc h1 (norm_nonneg _) ((norm_nonneg _).trans hc)

/-- The diagonal of the column sums of `dT` is bounded by `κδ`: `dTᵗ𝟙 = c 𝒬 dv`. -/
lemma norm_diag_dT_le (𝒢 : Finpartition Λ) {c : ℂ} {w : Λ → ℂ} {κ δ : ℝ} (hc : ‖c‖ ≤ κ) (hδ : 0 ≤ δ)
    (hw : ∀ x, ‖w x‖ ≤ δ) :
    ‖Matrix.diagonal ((c • (Matrix.diagonal w * cellAverage 𝒢))ᵀ *ᵥ fun _ => 1)‖ ≤ κ * δ := by
  have e : (c • (Matrix.diagonal w * cellAverage 𝒢))ᵀ *ᵥ (fun _ => 1) = c • (cellAverage 𝒢 *ᵥ w) := by
    have hd : Matrix.diagonal w *ᵥ (fun _ => (1 : ℂ)) = w := by
      funext x
      simp [Matrix.mulVec_diagonal]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, QD.Lib.cellAverage_transpose, Matrix.diagonal_transpose,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hd]
  rw [e, Matrix.l2_opNorm_diagonal]
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hc
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hκ hδ)).2 fun x => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul hc (QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 hw x) (norm_nonneg _) hκ

/-- **The norm of a group derivative of `C°`.** -/
theorem norm_circDeriv_le {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) (𝒢 : Finpartition Λ) (τ : ℝ) (Δ vs : ℂ)
    (G D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a b κ α₀ δ : ℝ}
    (hT : ‖transformT (cellAverage 𝒢) τ Δ vs (pairGap G)‖ ≤ b) (hA : ‖1 - (τ : ℂ) • (twoRes G Gᴴ * cplx S)‖ ≤ a)
    (hκ : ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ κ) (hα : ‖alphaTau τ Δ vs‖ ≤ α₀) (hδ : 0 ≤ δ) (hw : ∀ x, ‖pairGap D x‖ ≤ δ) :
    ‖circDeriv S (cellAverage 𝒢) τ Δ vs G D‖ ≤
      ((2 + 2 * b) * a + α₀) * (κ * δ) + (2 + b) * b * (|τ| * ‖twoRes D Gᴴ + twoRes G Dᴴ‖) := by
  set T := transformT (cellAverage 𝒢) τ Δ vs (pairGap G)
  set A := 1 - (τ : ℂ) • (twoRes G Gᴴ * cplx S)
  set dX := twoRes D Gᴴ + twoRes G Dᴴ
  set dT := ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (pairGap D) * cellAverage 𝒢)
  have hdT : ‖dT‖ ≤ κ * δ := norm_dT_le 𝒢 hκ hδ hw
  have hdg : ‖Matrix.diagonal (dTᵀ *ᵥ fun _ => 1)‖ ≤ κ * δ := norm_diag_dT_le 𝒢 hκ hδ hw
  have h𝒮 := norm_transformS_le hS T
  have tr := fun B : Matrix Λ Λ ℂ => QD.Lib.MatrixBasics.norm_transpose_le_self B
  have hb : 0 ≤ b := (norm_nonneg _).trans hT
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hα0 : 0 ≤ α₀ := (norm_nonneg _).trans hα
  have hκδ : 0 ≤ κ * δ := (norm_nonneg _).trans hdT
  have hX := mul_nonneg (abs_nonneg τ) (norm_nonneg dX)
  have h1 : ‖(cplx S * dT)ᵀ * A * T‖ ≤ κ * δ * a * b := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ?_ hA (norm_nonneg _)
      (by positivity))) hT (norm_nonneg _) (by positivity))
    refine (tr _).trans ((norm_mul_le _ _).trans ?_)
    nlinarith [norm_nonneg (cplx S), norm_nonneg dT]
  have h2 : ‖(transformS S T)ᵀ * ((τ : ℂ) • (dX * cplx S)) * T‖ ≤ (2 + b) * (|τ| * ‖dX‖) * b := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((tr _).trans (by linarith)) ?_
      (norm_nonneg _) (by positivity))) hT (norm_nonneg _) (by positivity))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
    nlinarith [norm_nonneg (cplx S), norm_nonneg dX]
  have h3 : ‖(transformS S T)ᵀ * A * dT‖ ≤ (2 + b) * a * (κ * δ) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((tr _).trans (by linarith)) hA
      (norm_nonneg _) (by positivity))) hdT (norm_nonneg _) (by positivity))
  have h4 : ‖alphaTau τ Δ vs • Matrix.diagonal (dTᵀ *ᵥ fun _ => 1)‖ ≤ α₀ * (κ * δ) := by
    rw [norm_smul]
    exact mul_le_mul hα hdg (norm_nonneg _) hα0
  have e : circDeriv S (cellAverage 𝒢) τ Δ vs G D =
      (cplx S * dT)ᵀ * A * T - (transformS S T)ᵀ * ((τ : ℂ) • (dX * cplx S)) * T + (transformS S T)ᵀ * A * dT -
        alphaTau τ Δ vs • Matrix.diagonal (dTᵀ *ᵥ fun _ => 1) := rfl
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans (le_of_eq (by ring)))

/-- The trace gap of a direction is bounded by its site traces: `|dvₓ| ≤ |⟨D⟩ₓ|`. -/
lemma norm_pairGap_le (D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : ‖pairGap D x‖ ≤ ‖siteTrace D x‖ := by
  have e : pairGap D x = (siteTrace D x - conj (siteTrace D x)) / (2 * Complex.I) := by
    have h := congrFun (QD.Lib.siteTraces_conjTranspose D) x
    simp only [pairGap, traceGap]
    rw [h]
    rfl
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ‖siteTrace D x - conj (siteTrace D x)‖ ≤ ‖siteTrace D x‖ + ‖conj (siteTrace D x)‖ := norm_sub_le _ _
    _ = ‖siteTrace D x‖ * 2 := by rw [Complex.norm_conj]; ring

end QD.M8Distances
