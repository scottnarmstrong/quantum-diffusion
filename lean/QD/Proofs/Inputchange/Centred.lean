module

public import QD.Proofs.Inputchange.Factors

/-!
# Proposition 12.3: the change of the centred comparison matrix is localized

"The transform and the left factor in (11.2) have bounded norms on the segment ... Thus the product rule and
(12.7) give a bound `J^{60}` for either centered derivative per site or bond ... Thus both indices of each centered
derivative lie within `CJ⁸` of the site or bond."

For one step of the telescoping, `C°_τ = 𝒮ᵗ(1 - τXS)T - α diag(Tᵗ𝟙)` changes by (`circ_sub_eq`)
`(δ𝒮)ᵗ(1 - τX'S)T' + 𝒮ᵗ(-τ δX S)T' + 𝒮ᵗ(1 - τXS)δT - α diag(δTᵗ𝟙)`, with `δT = c diag(δv)𝒬`, `c = τ/(Δ + τv_*)`,
`δ𝒮 = SδT`. Each term has one localized factor (`δv`, `δX`) and conjugation bounded factors, so the change is localized at
the root (`circ_loc`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The change of the transform. -/
lemma transformT_sub (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' : Λ → ℂ) :
    transformT 𝒬 τ Δ vs v' - transformT 𝒬 τ Δ vs v =
      ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (v' - v) * 𝒬) := by
  have e : Matrix.diagonal (fun x => v' x - vs) - Matrix.diagonal (fun x => v x - vs) = Matrix.diagonal (v' - v) := by
    rw [Matrix.diagonal_sub]
    congr 1
    funext x
    simp
  rw [transformT, transformT, add_sub_add_left_eq_sub, ← smul_sub, ← Matrix.sub_mul, e]

/-- The change of the diagonal of the column sums of the transform. -/
lemma diag_colsum_sub (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' : Λ → ℂ) :
    Matrix.diagonal ((transformT 𝒬 τ Δ vs v')ᵀ *ᵥ fun _ => 1) - Matrix.diagonal ((transformT 𝒬 τ Δ vs v)ᵀ *ᵥ fun _ => 1) =
      ((τ : ℂ) / (Δ + τ * vs)) • Matrix.diagonal (𝒬ᵀ *ᵥ (v' - v)) := by
  rw [Matrix.diagonal_sub]
  change Matrix.diagonal ((transformT 𝒬 τ Δ vs v')ᵀ *ᵥ (fun _ => 1) - (transformT 𝒬 τ Δ vs v)ᵀ *ᵥ fun _ => 1) = _
  rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub, transformT_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.diagonal_smul]
  congr 2
  funext x
  congr 2
  funext y
  simp [Matrix.mulVec_diagonal]

/-- **The algebra of the change of `C°`.** -/
lemma circ_sub_eq (S : Matrix Λ Λ ℝ) (τ : ℝ) (Δ vs : ℂ) (X X' T T' : Matrix Λ Λ ℂ) :
    centredCirc S τ Δ vs X' T' - centredCirc S τ Δ vs X T =
      (transformS S T' - transformS S T)ᵀ * (1 - (τ : ℂ) • (X' * cplx S)) * T' +
        (transformS S T)ᵀ * ((1 - (τ : ℂ) • (X' * cplx S)) - (1 - (τ : ℂ) • (X * cplx S))) * T' +
        (transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * (T' - T) -
        alphaTau τ Δ vs • (Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1) - Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)) := by
  have h3 : ∀ A A' B B' T T' : Matrix Λ Λ ℂ,
      A' * B' * T' - A * B * T = (A' - A) * B' * T' + A * (B' - B) * T' + A * B * (T' - T) := fun _ _ _ _ _ _ => by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [centredCirc, centredCirc, centredC, centredC, Matrix.transpose_sub, smul_sub]
  rw [sub_sub_sub_comm, h3]

/-- **The change of `C°` in one step is localized at the root.** -/
theorem circ_loc {S : Matrix Λ Λ ℝ} {𝒬 X X' : Matrix Λ Λ ℂ} {τ : ℝ} {Δ vs : ℂ} {v v' : Λ → ℂ} {κ : ℝ} {o : Λ}
    {LS LQ LT LA LB K₁ K₂ K₃ : ℝ} (hS : CB κ LS (cplx S)) (hQ : CB κ LQ 𝒬)
    (hT' : CB κ LT (transformT 𝒬 τ Δ vs v')) (hA : CB κ LA (transformS S (transformT 𝒬 τ Δ vs v)))
    (hB : CB κ LB (1 - (τ : ℂ) • (X * cplx S))) (hB' : CB κ LB (1 - (τ : ℂ) • (X' * cplx S)))
    (hdv : SLoc κ o K₁ (Matrix.diagonal (v' - v))) (hdX : SLoc κ o K₂ (X' - X))
    (hdq : SLoc κ o K₃ (Matrix.diagonal (𝒬ᵀ *ᵥ (v' - v)))) :
    SLoc κ o (LS * (‖(τ : ℂ) / (Δ + τ * vs)‖ * (K₁ * LQ)) * LB * LT + LA * (‖(τ : ℂ)‖ * (K₂ * LS)) * LT +
        LA * (LB * (‖(τ : ℂ) / (Δ + τ * vs)‖ * (K₁ * LQ))) + ‖alphaTau τ Δ vs‖ * (‖(τ : ℂ) / (Δ + τ * vs)‖ * K₃))
      (centredCirc S τ Δ vs X' (transformT 𝒬 τ Δ vs v') - centredCirc S τ Δ vs X (transformT 𝒬 τ Δ vs v)) := by
  set c : ℂ := (τ : ℂ) / (Δ + τ * vs)
  set T := transformT 𝒬 τ Δ vs v
  set T' := transformT 𝒬 τ Δ vs v'
  have hδT : SLoc κ o (‖c‖ * (K₁ * LQ)) (T' - T) := by
    rw [transformT_sub]
    exact (hdv.mul_right (hQ.right o)).smul c
  have hδA : transformS S T' - transformS S T = cplx S * (T' - T) := by
    rw [transformS, transformS, add_sub_add_left_eq_sub, ← Matrix.mul_sub, sub_sub_sub_cancel_right]
  have hδB : (1 - (τ : ℂ) • (X' * cplx S)) - (1 - (τ : ℂ) • (X * cplx S)) = (-(τ : ℂ)) • ((X' - X) * cplx S) := by
    rw [Matrix.sub_mul, smul_sub, neg_smul, neg_smul]
    abel
  have hAt := hA.transpose
  have t1 : SLoc κ o (LS * (‖c‖ * (K₁ * LQ)) * LB * LT)
      ((transformS S T' - transformS S T)ᵀ * (1 - (τ : ℂ) • (X' * cplx S)) * T') := by
    rw [hδA]
    exact ((hδT.mul_left (hS.left o)).transpose.mul_right (hB'.right o)).mul_right (hT'.right o)
  have t2 : SLoc κ o (LA * (‖(τ : ℂ)‖ * (K₂ * LS)) * LT)
      ((transformS S T)ᵀ * ((1 - (τ : ℂ) • (X' * cplx S)) - (1 - (τ : ℂ) • (X * cplx S))) * T') := by
    rw [hδB]
    have h := (hdX.mul_right (hS.right o)).smul (-(τ : ℂ))
    rw [norm_neg] at h
    exact (h.mul_left (hAt.left o)).mul_right (hT'.right o)
  have t3 : SLoc κ o (LA * (LB * (‖c‖ * (K₁ * LQ))))
      ((transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * (T' - T)) := by
    rw [Matrix.mul_assoc]
    exact (hδT.mul_left (hB.left o)).mul_left (hAt.left o)
  have t4 : SLoc κ o (‖alphaTau τ Δ vs‖ * (‖c‖ * K₃))
      (alphaTau τ Δ vs • (Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1) - Matrix.diagonal (Tᵀ *ᵥ fun _ => 1))) := by
    rw [diag_colsum_sub]
    exact (hdq.smul c).smul _
  rw [circ_sub_eq]
  exact ((t1.add t2).add t3).sub t4

end QD.Inputchange
