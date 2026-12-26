module

public import QD.Statements.M1.M1TransfersumsClaim
public import QD.Proofs.M2Cancellation.Good
public import QD.Lib.TransformLine
public import QD.Lib.CellAverage
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The three matrix functions of `(v, 𝒴)` near the datum

proof of Lemma 6.3: the comparison matrix `𝒞 - α diag(Tᵗ𝟙)` (`M1TransfersumsClaim`) and the reference form
`𝒰` (from `S𝟙 = 𝟙`), their smoothness near the datum and their vanishing sums there.
-/

public section

open Filter
open scoped Topology Matrix ComplexConjugate ComplexOrder NNReal Matrix.Norms.L2Operator

namespace QD.M2Cancellation

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The reference form annihilates the constants wherever its inverse exists. -/
lemma hasZeroSums_formU {S : Matrix Λ Λ ℝ} (hS : S.IsSymm) (hS1 : cplx S *ᵥ (fun _ => 1) = fun _ => 1) {τ : ℝ}
    (hτ : τ ≠ 0) (T : Matrix Λ Λ ℂ) (hu : IsUnit (1 - cplx S + (τ : ℂ) • (Tᵀ * T))) :
    HasZeroSums (formU S τ T) := by
  obtain ⟨P, hP⟩ : ∃ P, P = Tᵀ * T := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 - cplx S + (τ : ℂ) • P := ⟨_, rfl⟩
  have hf : formU S τ T = P - (τ : ℂ) • (P * B⁻¹ * P) := by
    rw [hB, hP]
    rfl
  rw [← hP, ← hB] at hu
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  have hBd := (Matrix.isUnit_iff_isUnit_det B).1 hu
  have hB1 : B *ᵥ (fun _ => 1) = (τ : ℂ) • (P *ᵥ fun _ => 1) := by
    rw [hB, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hS1, sub_self, zero_add, Matrix.smul_mulVec]
  have hinv : B⁻¹ *ᵥ (P *ᵥ fun _ => 1) = (τ : ℂ)⁻¹ • fun _ => 1 := by
    have h := congrArg (fun u => B⁻¹ *ᵥ u) hB1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBd, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul, inv_mul_cancel₀ hτc, one_smul]
  have h1 : formU S τ T *ᵥ (fun _ => 1) = 0 := by
    rw [hf, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv,
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hτc, one_smul, sub_self]
  have hPs : Pᵀ = P := by rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSs : (cplx S)ᵀ = cplx S := by rw [← QD.Lib.Cplx.cplx_transpose, hS.eq]
  have hBs : Bᵀ = B := by
    rw [hB, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hPs, hSs]
  have h2 : (formU S τ T)ᵀ = formU S τ T := by
    rw [hf, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, hPs, hBs, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  rw [← Matrix.mulVec_transpose, h2]
  exact h1

/-- With no site there is nothing to prove. -/
lemma empty_good [IsEmpty Λ] (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) (p : (Λ → ℂ) × (Λ → Λ → ℂ)) :
    ContDiffAt ℝ 2 Φ p ∧ ∀ A : Matrix Λ Λ ℂ, HasZeroSums A := by
  refine ⟨?_, fun A => ⟨funext fun x => isEmptyElim x, funext fun x => isEmptyElim x⟩⟩
  have e : Φ = fun _ => Φ p := funext fun _ => Subsingleton.elim _ _
  rw [e]
  exact contDiffAt_const

/-- **The comparison matrix** `𝒞 - α diag(Tᵗ𝟙)` near the datum. -/
lemma comparison_data (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ' : ℝ) (hτ'0 : 0 ≤ τ') (Δ vs : ℂ) (hden : Δ + τ' * vs ≠ 0)
    (htr : 0 < τ' → ∀ (u : Λ → ℂ) (Z : Matrix Λ Λ ℂ), WardPair S τ' Δ u Z → IsUnit (1 + (τ' : ℂ) • (Z * (1 - cplx S))) →
      comparisonC (transformT 𝒬 τ' Δ vs u) (transfer S τ' Z) *ᵥ (fun _ => 1) =
          alphaTau τ' Δ vs • ((transformT 𝒬 τ' Δ vs u)ᵀ *ᵥ fun _ => 1) ∧
        (comparisonC (transformT 𝒬 τ' Δ vs u) (transfer S τ' Z))ᵀ *ᵥ (fun _ => 1) =
          alphaTau τ' Δ vs • ((transformT 𝒬 τ' Δ vs u)ᵀ *ᵥ fun _ => 1))
    (p₀ : (Λ → ℂ) × (Λ → Λ → ℂ)) (hu₀ : IsUnit (1 + (τ' : ℂ) • (Matrix.of p₀.2 * (1 - cplx S))))
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ)
    (hΦ : Φ = fun p => Matrix.of.symm (comparisonC (transformT 𝒬 τ' Δ vs p.1) (transfer S τ' (Matrix.of p.2)) -
      alphaTau τ' Δ vs • Matrix.diagonal ((transformT 𝒬 τ' Δ vs p.1)ᵀ *ᵥ fun _ => 1))) :
    ContDiffAt ℝ 2 Φ p₀ ∧ ∀ᶠ p in 𝓝 p₀, WardPair S τ' Δ p.1 (Matrix.of p.2) → HasZeroSums (Matrix.of (Φ p)) := by
  subst hΦ
  have hM' : IsUnit (QD.Lib.TransformLine.facM S τ' p₀) := hu₀
  have hMc : Continuous fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => QD.Lib.TransformLine.facM S τ' p := by
    have hY : Continuous fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => Matrix.of p.2 := continuous_snd
    exact continuous_const.add ((hY.mul continuous_const).const_smul (τ' : ℂ))
  constructor
  · have h1 := QD.Lib.TransformLine.contDiffAt_comparisonMap S 𝒬 τ' Δ vs (m := 2) hM'
    have h2 : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => QD.Lib.TransformLine.ofSymmL
        (alphaTau τ' Δ vs • QD.Lib.TransformLine.diagL (QD.Lib.TransformLine.colSumL
          (transformT 𝒬 τ' Δ vs p.1))) :=
      QD.Lib.TransformLine.ofSymmL.contDiff.comp ((QD.Lib.TransformLine.diagL.contDiff.comp
        (QD.Lib.TransformLine.colSumL.contDiff.comp
          (QD.Lib.TransformLine.contDiff_transformT 𝒬 τ' Δ vs))).const_smul (alphaTau τ' Δ vs))
    exact h1.sub h2.contDiffAt
  · have hu : ∀ᶠ p in 𝓝 p₀, IsUnit (QD.Lib.TransformLine.facM S τ' p) :=
      hMc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hM')
    filter_upwards [hu] with p hp hW
    change HasZeroSums (comparisonC (transformT 𝒬 τ' Δ vs p.1) (transfer S τ' (Matrix.of p.2)) -
      alphaTau τ' Δ vs • Matrix.diagonal ((transformT 𝒬 τ' Δ vs p.1)ᵀ *ᵥ fun _ => 1))
    rcases hτ'0.eq_or_lt with h0 | h0
    · have hΔ0 : Δ ≠ 0 := by
        rw [← h0, Complex.ofReal_zero, zero_mul, add_zero] at hden
        exact hden
      have hT : transformT 𝒬 τ' Δ vs p.1 = 1 := by
        rw [transformT, ← h0, Complex.ofReal_zero, zero_div, zero_smul, add_zero]
      have hF : transfer S τ' (Matrix.of p.2) = 1 := by
        rw [transfer, ← h0, Complex.ofReal_zero, zero_smul, zero_smul, Matrix.mul_zero, sub_zero]
      have hα : alphaTau τ' Δ vs = 1 := by
        rw [alphaTau, ← h0, Complex.ofReal_zero, zero_mul, add_zero, div_self hΔ0]
      have hd1 : Matrix.diagonal ((1 : Matrix Λ Λ ℂ)ᵀ *ᵥ fun _ => 1) = 1 := by
        rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.diagonal_one]
      rw [hT, hF, hα, hd1, one_smul, comparisonC, Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, sub_self]
      exact ⟨Matrix.zero_mulVec _, Matrix.vecMul_zero _⟩
    · obtain ⟨h1, h2⟩ := htr h0 p.1 (Matrix.of p.2) hW hp
      have hd1 : ∀ u : Λ → ℂ, Matrix.diagonal u *ᵥ (fun _ => 1) = u := fun u => by
        funext x
        rw [Matrix.mulVec_diagonal, mul_one]
      refine ⟨?_, ?_⟩
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hd1]
        exact sub_eq_zero.2 h1
      · rw [← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.diagonal_transpose,
          Matrix.sub_mulVec, Matrix.smul_mulVec, hd1]
        exact sub_eq_zero.2 h2

/-- At a real datum the matrix `T` is real, so that `1 - S + τ'TᵗT` is positive definite. -/
lemma isUnit_reference (S : Matrix Λ Λ ℝ) (hpsd : (1 - cplx S).PosSemidef) (𝒢 : Finpartition Λ) (τ' : ℝ) (hτ' : 0 < τ')
    (vs : ℂ) (hvs : conj vs = vs) (v : Λ → ℂ) (hv : ∀ x, conj (v x) = v x)
    (hT : IsUnit (transformT (cellAverage 𝒢) τ' 0 vs v)) :
    IsUnit (1 - cplx S + (τ' : ℂ) • ((transformT (cellAverage 𝒢) τ' 0 vs v)ᵀ *
      transformT (cellAverage 𝒢) τ' 0 vs v)) := by
  have hent : ∀ i j, conj (transformT (cellAverage 𝒢) τ' 0 vs v i j) = transformT (cellAverage 𝒢) τ' 0 vs v i j := by
    intro i j
    have hQ : conj (cellAverage 𝒢 i j) = cellAverage 𝒢 i j := by
      rw [QD.Lib.cellAverage_eq_cplx]
      exact Complex.conj_ofReal _
    have h1 : conj ((1 : Matrix Λ Λ ℂ) i j) = (1 : Matrix Λ Λ ℂ) i j := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    simp only [transformT, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul, map_add,
      map_mul, map_div₀, map_sub, h1, hQ, hv, hvs, Complex.conj_ofReal, map_zero]
  have hTreal : (transformT (cellAverage 𝒢) τ' 0 vs v)ᵀ = (transformT (cellAverage 𝒢) τ' 0 vs v)ᴴ := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact (hent j i).symm
  have hPD : ((transformT (cellAverage 𝒢) τ' 0 vs v)ᵀ * transformT (cellAverage 𝒢) τ' 0 vs v).PosDef := by
    rw [hTreal]
    exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.2 hT)
  exact (Matrix.PosDef.posSemidef_add hpsd (hPD.smul (Complex.zero_lt_real.2 hτ'))).isUnit

/-- **The reference form** `𝒰` near a datum at which its inverse exists. -/
lemma formU_data (S : Matrix Λ Λ ℝ) (hS : S.IsSymm) (hS1 : cplx S *ᵥ (fun _ => 1) = fun _ => 1) (𝒬 : Matrix Λ Λ ℂ)
    (τ' : ℝ) (hτ' : τ' ≠ 0) (Δ vs : ℂ) (p₀ : (Λ → ℂ) × (Λ → Λ → ℂ))
    (hu : IsUnit (1 - cplx S + (τ' : ℂ) • ((transformT 𝒬 τ' Δ vs p₀.1)ᵀ * transformT 𝒬 τ' Δ vs p₀.1)))
    (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ)
    (hΦ : Φ = fun p => Matrix.of.symm (formU S τ' (transformT 𝒬 τ' Δ vs p.1))) :
    ContDiffAt ℝ 2 Φ p₀ ∧ ∀ᶠ p in 𝓝 p₀, HasZeroSums (Matrix.of (Φ p)) := by
  subst hΦ
  have hT : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformT 𝒬 τ' Δ vs p.1 :=
    QD.Lib.TransformLine.contDiff_transformT 𝒬 τ' Δ vs
  have hP : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) =>
      (transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1 :=
    (QD.Lib.TransformLine.trL.contDiff.comp hT).mul hT
  have hB : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) =>
      1 - cplx S + (τ' : ℂ) • ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1) :=
    contDiff_const.add (hP.const_smul (τ' : ℂ))
  constructor
  · have hinv : ContDiffAt ℝ 2 (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => Ring.inverse
        (1 - cplx S + (τ' : ℂ) • ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1))) p₀ := by
      obtain ⟨y, hy⟩ := hu
      have h1 : ContDiffAt ℝ 2 Ring.inverse
          (1 - cplx S + (τ' : ℂ) • ((transformT 𝒬 τ' Δ vs p₀.1)ᵀ * transformT 𝒬 τ' Δ vs p₀.1)) :=
        hy ▸ contDiffAt_ringInverse ℝ y
      exact h1.comp p₀ hB.contDiffAt
    have e : (fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => Matrix.of.symm (formU S τ' (transformT 𝒬 τ' Δ vs p.1))) = fun p =>
        QD.Lib.TransformLine.ofSymmL ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1 - (τ' : ℂ) •
          (((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1) * Ring.inverse (1 - cplx S + (τ' : ℂ) •
            ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1)) *
            ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1))) := by
      funext p
      rw [← Matrix.nonsing_inv_eq_ringInverse]
      rfl
    rw [e]
    exact QD.Lib.TransformLine.ofSymmL.contDiff.contDiffAt.comp p₀
      (hP.contDiffAt.sub (((hP.contDiffAt.mul hinv).mul hP.contDiffAt).const_smul (τ' : ℂ)))
  · have hune : ∀ᶠ p in 𝓝 p₀, IsUnit
        (1 - cplx S + (τ' : ℂ) • ((transformT 𝒬 τ' Δ vs p.1)ᵀ * transformT 𝒬 τ' Δ vs p.1)) :=
      hB.continuous.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
    filter_upwards [hune] with p hp
    exact hasZeroSums_formU hS hS1 hτ' _ hp

end QD.M2Cancellation
