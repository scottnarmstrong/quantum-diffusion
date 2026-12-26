module

public import QD.Proofs.Initial.PathForms
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.WardContinuation
public import QD.Lib.SmoothCompare
public import QD.Lib.M8TailShared

/-!
# Proposition 10.3: the constants are in the kernel of the compared forms at a real energy (§5.6, proof of Proposition
10.3)

At `η = 0` the Ward identity `X⁺τSv = v` (`v = Im g`), `T𝟙 = v/v_*` and `K_s𝟙 = τ⁻¹𝟙` (`|m| = 1`) give that the matrices
compared in the distance and in the relative error annihilate `𝟙` on both sides.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma cplx_walk_one (c : Cond) : cplx (walkMatrix c Λ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  funext x
  have h := congrArg (fun t : ℝ => (t : ℂ)) (QD.Lib.Walk.walkMatrix_row_sum (cf := c) x)
  simpa [cplx, Matrix.mulVec, dotProduct] using h

/-- `T𝟙 = v/v_*` at `Δ = 0`. -/
lemma transformT_mulVec_one {𝒬 : Matrix Λ Λ ℂ} (h𝒬 : 𝒬 *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ} (hτ : τ ≠ 0) {vs : ℂ}
    (hvs : vs ≠ 0) (v : Λ → ℂ) : transformT 𝒬 τ 0 vs v *ᵥ (fun _ => 1) = vs⁻¹ • v := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  rw [transformT, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h𝒬]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, mul_one]
  field_simp
  ring

/-- The transform of the constant datum is the identity. -/
lemma transformT_const (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) : transformT 𝒬 τ Δ vs (fun _ => vs) = 1 := by
  rw [transformT]
  simp

/-- `K_s𝟙 = τ⁻¹𝟙` and `𝟙K_s = τ⁻¹𝟙` for `|m| = 1`. -/
lemma walkKernel_one {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) {m : ℂ} (hm : ‖m‖ = 1) :
    walkKernel (walkMatrix c Λ) s m (conj m) *ᵥ (fun _ => 1) = (((1 - s : ℝ) : ℂ)⁻¹) • (fun _ => 1) ∧
      (fun _ => 1) ᵥ* walkKernel (walkMatrix c Λ) s m (conj m) = (((1 - s : ℝ) : ℂ)⁻¹) • (fun _ => 1) := by
  obtain ⟨B, hSB, hB, -, -, -, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  have hlam : walkLambda m (conj m) = 1 := by
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm]
    norm_num
  set A : Matrix Λ Λ ℂ := (1 : ℂ) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ) with hA
  have hK : walkKernel (walkMatrix c Λ) s m (conj m) = A⁻¹ := by rw [walkKernel, hlam]
  have hu := QD.Lib.BranchRegularity.isUnit_one_sub_walk hSB hB hs0 hs1
  have hud := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hτ : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h1 : A *ᵥ (fun _ => 1) = ((1 - s : ℝ) : ℂ) • (fun _ => 1) := by
    rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, cplx_walk_one]
    funext x
    simp
  have h2 : (fun _ => (1 : ℂ)) ᵥ* A = ((1 - s : ℝ) : ℂ) • (fun _ => 1) := by
    rw [← Matrix.mulVec_transpose, hA, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, QD.Lib.M8TailShared.walk_symm, ← hA, h1]
  rw [hK]
  constructor
  · calc A⁻¹ *ᵥ (fun _ => 1) = A⁻¹ *ᵥ ((((1 - s : ℝ) : ℂ)⁻¹) • (A *ᵥ fun _ => 1)) := by
          rw [h1, smul_smul, inv_mul_cancel₀ hτ, one_smul]
      _ = _ := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hud, Matrix.one_mulVec]
  · calc (fun _ => (1 : ℂ)) ᵥ* A⁻¹ = ((((1 - s : ℝ) : ℂ)⁻¹) • ((fun _ => 1) ᵥ* A)) ᵥ* A⁻¹ := by
          rw [h2, smul_smul, inv_mul_cancel₀ hτ, one_smul]
      _ = _ := by rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hud, Matrix.vecMul_one]

/-- The Ward pair at a real energy, as used by `QD.Initial.centredC_kill`. -/
lemma ward_zero {S : Matrix Λ Λ ℝ} {τ : ℝ} {v : Λ → ℂ} {X : Matrix Λ Λ ℂ} (hW : WardPair S τ 0 v X) :
    X *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v ∧ Xᵀ *ᵥ ((τ : ℂ) • (cplx S *ᵥ v)) = v := by
  have e : (fun x => (0 : ℂ) + ((τ : ℂ) • (cplx S *ᵥ v)) x) = (τ : ℂ) • (cplx S *ᵥ v) := by
    funext x; simp
  have hW' := hW
  unfold WardPair at hW'
  rw [e] at hW'
  exact hW'

/-- The transfer annihilates `v` on both sides at a real energy. -/
lemma transfer_kill {S : Matrix Λ Λ ℝ} (hS : (cplx S)ᵀ = cplx S) {τ : ℝ} (hτ : τ ≠ 0) {v : Λ → ℂ}
    {X : Matrix Λ Λ ℂ} (hW : WardPair S τ 0 v X) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    transfer S τ X *ᵥ v = 0 ∧ (transfer S τ X)ᵀ *ᵥ v = 0 := by
  have hτ' : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  obtain ⟨h1, h2⟩ := QD.Lib.WardContinuation.transfer_mulVec_gap hS hW hN
  simp only [zero_smul, zero_add, Matrix.mulVec_smul] at h1 h2
  exact ⟨(smul_eq_zero.1 h1).resolve_left hτ', (smul_eq_zero.1 h2).resolve_left hτ'⟩

end QD.Initial
