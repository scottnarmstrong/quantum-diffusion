module

public import QD.Proofs.M8Distances.MatDeriv
public import QD.Defs.M1.Transforms
public import QD.Lib.ResidualBox.Decomp

/-!
# Lemma 13.8: the derivative of `C°` of the conjugate pair

"For `u ∈ [0, 1]`, write the derivative of `C°` along `H + uỸ'` as a sum of group derivatives."

For the conjugate pair `(G, G^*)`, `v = (⟨G⟩ - ⟨G^*⟩)/2i` (`pairGap`), `X = 𝒳(G, G^*)`, `T = T_τ(v)` and
`C° = 𝒮ᵗ(1 - τXS)T - α diag(Tᵗ𝟙)` (`circOf`). Along a path `G(u)` with derivative `D` (entrywise), `C°` has the derivative
`circDeriv G D` (`hasMDeriv_circOf`): with `dX = 𝒳(D, G^*) + 𝒳(G, D^*)` and `dT = τ/(Δ + τv_*) diag(dv)𝒬`,
`(S dT)ᵗ(1 - τXS)T - 𝒮ᵗ(τ dX S)T + 𝒮ᵗ(1 - τXS)dT - α diag(dTᵗ𝟙)`. It is additive in `D` (`circDeriv_add`).
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `v = (⟨G⟩ - ⟨G^*⟩)/2i`, the trace gap of the conjugate pair. -/
noncomputable def pairGap (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Λ → ℂ :=
  traceGap (siteTraces G) (siteTraces Gᴴ)

/-- `C°_τ` of the conjugate pair `(G, G^*)`. -/
noncomputable def circOf (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  centredCirc S τ Δ vs (twoRes G Gᴴ) (transformT 𝒬 τ Δ vs (pairGap G))

/-- The derivative of `circOf` at `G` in the direction `D`. -/
noncomputable def circDeriv (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    (G D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  let X := twoRes G Gᴴ
  let T := transformT 𝒬 τ Δ vs (pairGap G)
  let dX := twoRes D Gᴴ + twoRes G Dᴴ
  let dT := ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (pairGap D) * 𝒬)
  (cplx S * dT)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * T - (transformS S T)ᵀ * ((τ : ℂ) • (dX * cplx S)) * T +
    (transformS S T)ᵀ * (1 - (τ : ℂ) • (X * cplx S)) * dT - alphaTau τ Δ vs • Matrix.diagonal (dTᵀ *ᵥ fun _ => 1)

variable {u : ℝ}

lemma hasDerivAt_pairGap {G : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hG : HasMDeriv G D u) : HasDerivAt (fun v => pairGap (G v)) (pairGap D) u :=
  hasDerivAt_pi.2 fun x => by
    simp only [pairGap, traceGap]
    exact ((hasDerivAt_pi.1 (hasDerivAt_siteTraces hG) x).sub
      (hasDerivAt_pi.1 (hasDerivAt_siteTraces hG.conjTranspose) x)).div_const _

/-- **The derivative of `C°` along a path of resolvents.** -/
theorem hasMDeriv_circOf (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ)
    {G : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : HasMDeriv G D u) :
    HasMDeriv (fun v => circOf S 𝒬 τ Δ vs (G v)) (circDeriv S 𝒬 τ Δ vs (G u) D) u := by
  have hX := hasMDeriv_twoRes hG hG.conjTranspose
  have hw : HasDerivAt (fun v x => pairGap (G v) x - vs) (pairGap D) u :=
    hasDerivAt_pi.2 fun x => (hasDerivAt_pi.1 (hasDerivAt_pairGap hG) x).sub_const vs
  have hT := (hasMDeriv_const (1 : Matrix Λ Λ ℂ)).add
    (((hasMDeriv_diagonal hw).mul (hasMDeriv_const 𝒬)).const_smul ((τ : ℂ) / (Δ + τ * vs)))
  have hS := ((hasMDeriv_const (1 : Matrix Λ Λ ℂ)).add
    ((hasMDeriv_const (cplx S)).mul (hT.sub (hasMDeriv_const 1)))).transpose
  have hQ := (hasMDeriv_const (1 : Matrix Λ Λ ℂ)).sub ((hX.mul (hasMDeriv_const (cplx S))).const_smul (τ : ℂ))
  have hdiag := (hasMDeriv_diagonal (hT.transpose.mulVec fun _ => 1)).const_smul (alphaTau τ Δ vs)
  refine ((hS.mul hQ).mul hT |>.sub hdiag).congr ?_
  simp only [circDeriv, zero_add, zero_mul, sub_zero, mul_zero, add_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.add_mul, transformS, transformT, Matrix.mul_smul]
  abel

lemma pairGap_add (D₁ D₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : pairGap (D₁ + D₂) = pairGap D₁ + pairGap D₂ := by
  funext x
  simp only [pairGap, traceGap, Matrix.conjTranspose_add, QD.Lib.ResidualBox.siteTraces_add, Pi.add_apply]
  ring

lemma circCore_add (P Q T R : Matrix Λ Λ ℂ) (c α : ℂ) (a₁ a₂ b₁ b₂ : Matrix Λ Λ ℂ) :
    let core : Matrix Λ Λ ℂ → Matrix Λ Λ ℂ → Matrix Λ Λ ℂ := fun dX dT =>
      (R * dT)ᵀ * Q * T - P * (c • (dX * R)) * T + P * Q * dT - α • Matrix.diagonal (dTᵀ *ᵥ fun _ => 1)
    core (a₁ + a₂) (b₁ + b₂) = core a₁ b₁ + core a₂ b₂ := by
  intro core
  have hd : (Matrix.diagonal (b₁ᵀ *ᵥ (fun _ => (1 : ℂ)) + b₂ᵀ *ᵥ fun _ => 1) : Matrix Λ Λ ℂ) =
      Matrix.diagonal (b₁ᵀ *ᵥ fun _ => 1) + Matrix.diagonal (b₂ᵀ *ᵥ fun _ => 1) := (Matrix.diagonal_add _ _).symm
  simp only [core, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.add_mulVec, hd, smul_add]
  abel

/-- `circDeriv` is additive in the direction. -/
lemma circDeriv_add (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) (G D₁ D₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    circDeriv S 𝒬 τ Δ vs G (D₁ + D₂) = circDeriv S 𝒬 τ Δ vs G D₁ + circDeriv S 𝒬 τ Δ vs G D₂ := by
  have hd : (Matrix.diagonal (pairGap D₁ + pairGap D₂) : Matrix Λ Λ ℂ) =
      Matrix.diagonal (pairGap D₁) + Matrix.diagonal (pairGap D₂) := (Matrix.diagonal_add _ _).symm
  have hX : twoRes (D₁ + D₂) Gᴴ + twoRes G (D₁ + D₂)ᴴ = (twoRes D₁ Gᴴ + twoRes G D₁ᴴ) + (twoRes D₂ Gᴴ + twoRes G D₂ᴴ) := by
    rw [Matrix.conjTranspose_add, QD.Lib.ResidualBox.twoRes_add_left, QD.Lib.ResidualBox.twoRes_add_right]
    abel
  have hT : ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (pairGap (D₁ + D₂)) * 𝒬) =
      ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (pairGap D₁) * 𝒬) +
        ((τ : ℂ) / (Δ + τ * vs)) • (Matrix.diagonal (pairGap D₂) * 𝒬) := by
    rw [pairGap_add, hd, Matrix.add_mul, smul_add]
  simp only [circDeriv]
  rw [hX, hT]
  exact circCore_add _ _ _ _ _ _ _ _ _ _

end QD.M8Distances
