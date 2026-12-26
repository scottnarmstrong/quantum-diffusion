module

public import QD.Proofs.FContinuation.BMesh
public import QD.Lib.TransferSums
public import QD.Lib.WardContinuation
public import QD.Lib.CellAverage

/-!
# Proposition 11.5, part (b): the zero sums at a real parameter from the Ward pairs

proof of Proposition 11.5 ("The two centered differences still have zero sums"), through (5.19)
(§5.4, `WardPairClaim`). At a real parameter (`Δ = 0`, so `α_τ = 0`) a datum `(v, X)` with the Ward pair at `τ`
has `C°_τ = C_τ` with both sums `α_τ T_τᵗ𝟙 = 0` (`sums_centredC`), and `𝒞_τ = T_τᵗ𝓕_τT_τ` with both sums zero, since
`T_τ𝟙 = v/v_*` and `𝓕_τ(τv) = 𝓕_τᵗ(τv) = 0` (`transfer_mulVec_gap`). The Ward pair passes to the continuation
(`wardPair_continuation`). So the four zero sums of `MeshZeroSums` hold for every `s₂`, with no limit in the final time.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The four zero sums of `MeshRealHyp` (at a real parameter, the centred differences `[C°]` and `[𝒞]` at `τ₂` and `τ'`). -/
def MeshZeroSums (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ₂ τ' : ℝ) (vs : ℂ) (v₂ v₁ : Λ → ℂ)
    (Y₂ Y₁ 𝒴₂ 𝒴₁ : Matrix Λ Λ ℂ) : Prop :=
  HasZeroSums (circDiff S 𝒬 τ₂ 0 vs v₂ Y₂ v₁ Y₁) ∧ HasZeroSums (circDiff S 𝒬 τ' 0 vs v₂ 𝒴₂ v₁ 𝒴₁) ∧
  HasZeroSums (comparisonC (transformT 𝒬 τ₂ 0 vs v₂) (transfer S τ₂ Y₂) -
    comparisonC (transformT 𝒬 τ₂ 0 vs v₁) (transfer S τ₂ Y₁)) ∧
  HasZeroSums (comparisonC (transformT 𝒬 τ' 0 vs v₂) (transfer S τ' 𝒴₂) -
    comparisonC (transformT 𝒬 τ' 0 vs v₁) (transfer S τ' 𝒴₁))

/-- `HasZeroSums` from the two sums in the form `Z𝟙 = 0`, `Zᵀ𝟙 = 0`. -/
lemma hasZeroSums_of {Z : Matrix Λ Λ ℂ} (h1 : Z *ᵥ 1 = 0) (h2 : Zᵀ *ᵥ 1 = 0) : HasZeroSums Z := by
  refine ⟨h1, ?_⟩
  rw [← Matrix.mulVec_transpose]
  exact h2

/-- **The zero sums of one datum at a real parameter**: `C°_τ` and `𝒞_τ` at `Δ = 0` for `(v, X)` with the Ward pair. -/
lemma zeroSums_real {S : Matrix Λ Λ ℝ} {𝒬 X : Matrix Λ Λ ℂ} {τ : ℝ} {vs : ℂ} {v : Λ → ℂ}
    (hS : (cplx S)ᵀ = cplx S) (hS1 : cplx S *ᵥ 1 = 1) (hQ1 : 𝒬 *ᵥ 1 = 1) (hd : (τ : ℂ) * vs ≠ 0)
    (hW : WardPair S τ 0 v X) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    HasZeroSums (centredCirc S τ 0 vs X (transformT 𝒬 τ 0 vs v)) ∧
      HasZeroSums (comparisonC (transformT 𝒬 τ 0 vs v) (transfer S τ X)) := by
  have hd' : (0 : ℂ) + τ * vs ≠ 0 := by rwa [zero_add]
  have hα : alphaTau τ 0 vs = 0 := by simp [alphaTau]
  have hC := TransferSums.sums_centredC hS hS1 hQ1 hd' hW
  rw [hα, zero_smul] at hC
  refine ⟨?_, ?_⟩
  · rw [centredCirc, hα, zero_smul, sub_zero]
    exact hasZeroSums_of hC.1 hC.2
  set T := transformT 𝒬 τ 0 vs v with hT
  have hF := WardContinuation.transfer_mulVec_gap hS hW hN
  rw [zero_smul, zero_add] at hF
  have hT1 : T *ᵥ 1 = vs⁻¹ • v := by
    have h : (Matrix.diagonal fun x => v x - vs) *ᵥ 1 = fun x => v x - vs := by
      funext x
      simp [Matrix.mulVec_diagonal]
    have hvs : vs ≠ 0 := right_ne_zero_of_mul hd
    have hτ : (τ : ℂ) ≠ 0 := left_ne_zero_of_mul hd
    simp only [hT, transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ1,
      h]
    funext x
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, zero_add]
    field_simp
    ring
  have hTv : ∀ F : Matrix Λ Λ ℂ, F *ᵥ ((τ : ℂ) • v) = 0 → Tᵀ *ᵥ (F *ᵥ (T *ᵥ 1)) = 0 := by
    intro F hF0
    have hτ : (τ : ℂ) ≠ 0 := left_ne_zero_of_mul hd
    have e : vs⁻¹ • v = (vs⁻¹ * (τ : ℂ)⁻¹) • ((τ : ℂ) • v) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hτ, mul_one]
    rw [hT1, e, Matrix.mulVec_smul, hF0, smul_zero, Matrix.mulVec_zero]
  refine hasZeroSums_of ?_ ?_
  · rw [comparisonC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hTv _ hF.1
  · rw [comparisonC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    exact hTv _ hF.2

/-- The walk is symmetric and stochastic, the cell average fixes `𝟙`. -/
lemma walk_cplx_facts {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    (cplx (walkMatrix c Λ))ᵀ = cplx (walkMatrix c Λ) ∧ cplx (walkMatrix c Λ) *ᵥ 1 = 1 := by
  obtain ⟨hs, hr, -⟩ := walk_facts (Λ := Λ) hc hdeg
  refine ⟨?_, ?_⟩
  · ext x y
    simp [cplx, hs y x]
  · funext x
    have h := congrArg Complex.ofReal (hr x)
    simpa [Matrix.mulVec, dotProduct, cplx] using h

/-- **The four zero sums of `MeshZeroSums`** from the Ward pairs of the four data at their times, and the transfer inverses. -/
lemma meshZeroSums_of_ward {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {τ₂ τ' : ℝ} {vs : ℂ} {v₂ v₁ : Λ → ℂ} {Y₂ Y₁ 𝒴₂ 𝒴₁ : Matrix Λ Λ ℂ} (h₂ : (τ₂ : ℂ) * vs ≠ 0) (h' : (τ' : ℂ) * vs ≠ 0)
    (w₂ : WardPair (walkMatrix c Λ) τ₂ 0 v₂ Y₂) (w₁ : WardPair (walkMatrix c Λ) τ₂ 0 v₁ Y₁)
    (w₂' : WardPair (walkMatrix c Λ) τ' 0 v₂ 𝒴₂) (w₁' : WardPair (walkMatrix c Λ) τ' 0 v₁ 𝒴₁)
    (u₂ : IsUnit (1 + (τ₂ : ℂ) • (Y₂ * (1 - cplx (walkMatrix c Λ)))))
    (u₁ : IsUnit (1 + (τ₂ : ℂ) • (Y₁ * (1 - cplx (walkMatrix c Λ)))))
    (u₂' : IsUnit (1 + (τ' : ℂ) • (𝒴₂ * (1 - cplx (walkMatrix c Λ)))))
    (u₁' : IsUnit (1 + (τ' : ℂ) • (𝒴₁ * (1 - cplx (walkMatrix c Λ))))) :
    MeshZeroSums (walkMatrix c Λ) (cellAverage 𝒢) τ₂ τ' vs v₂ v₁ Y₂ Y₁ 𝒴₂ 𝒴₁ := by
  obtain ⟨hS, hS1⟩ := walk_cplx_facts (Λ := Λ) hc hdeg
  have hQ1 : cellAverage 𝒢 *ᵥ 1 = 1 := cellAverage_mulVec_one 𝒢
  have a₂ := zeroSums_real (𝒬 := cellAverage 𝒢) (vs := vs) hS hS1 hQ1 h₂ w₂ u₂
  have a₁ := zeroSums_real (𝒬 := cellAverage 𝒢) (vs := vs) hS hS1 hQ1 h₂ w₁ u₁
  have b₂ := zeroSums_real (𝒬 := cellAverage 𝒢) (vs := vs) hS hS1 hQ1 h' w₂' u₂'
  have b₁ := zeroSums_real (𝒬 := cellAverage 𝒢) (vs := vs) hS hS1 hQ1 h' w₁' u₁'
  exact ⟨hasZeroSums_sub a₂.1 a₁.1, hasZeroSums_sub b₂.1 b₁.1, hasZeroSums_sub a₂.2 a₁.2, hasZeroSums_sub b₂.2 b₁.2⟩

end QD.FContinuation
