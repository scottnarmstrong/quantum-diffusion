module

public import QD.Proofs.M14Exterior.BallBound
public import QD.Proofs.M14Exterior.Frames
public import QD.Lib.GaussMatrix

/-!
# Lemma 19.6, Step 4: one column of the coupling is far from a line

Let `B` act on the coordinates outside `D`, with `B^*B` at least `τ` on `m ≥ 2`
orthonormal eigenvectors supported on `K`, and let `c ∈ D`. Resample the column `c` of the Gaussian matrix: its entries
outside `D` are `sd_{rc} ξ_r` with `ξ` standard circular. The probability that `B` maps this column within squared distance
`ε` of the line through a fixed vector `B h` is at most `(eε/((m-1)s₀²τ))^{m-1}`, where `s₀ ≤ sd_{rc}` on `K`
(`measure_col_le`). Project orthogonally to `B h` (one direction lost, `exists_ball_frame`) and apply (19.3)
(`ball_bound`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The column `c` of the Gaussian matrix of the noise `g`, outside `D`, is `sd_{rc}` times the normalized column. -/
lemma gaussMatOfNoise_col (sd : ι → ι → ℝ) (c : ι) (D : Finset ι) (g : ι × ι → ℝ) :
    (fun r : (Dᶜ : Finset ι) => gaussMatOfNoise sd g r c) =
      Matrix.diagonal (fun r : (Dᶜ : Finset ι) => (sd r c : ℂ)) *ᵥ fun r => circOf (g ((r : ι), c)) (g (c, (r : ι))) := by
  funext r
  rw [Matrix.mulVec_diagonal, gaussMatOfNoise, circOf]
  push_cast
  ring

/-- **The column bound.** -/
lemma measure_col_le (hGB : QD.GaussBallClaim.Stmt) (sd : ι → ι → ℝ) {c : ι} {D : Finset ι} (hc : c ∈ D)
    (B : Matrix (Dᶜ : Finset ι) (Dᶜ : Finset ι) ℂ) (K : Finset (Dᶜ : Finset ι)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hsd : ∀ r ∈ K, s₀ ≤ sd r c) {m : ℕ} (hm : 2 ≤ m) (F : Matrix K (Fin m) ℂ) (hF : Fᴴ * F = 1) (dv : Fin m → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hdv : ∀ i, τ ≤ dv i)
    (hAF : compress (Bᴴ * B) K * F = F * Matrix.diagonal fun i => (dv i : ℂ)) (h : (Dᶜ : Finset ι) → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    gaussMatLaw sd {H' | ∃ t : ℂ, ∑ i, ‖(B *ᵥ fun r => H' r c + t * h r) i‖ ^ 2 < ε} ≤
      ENNReal.ofReal ((Real.exp 1 * ε / ((m - 1 : ℕ) * (s₀ ^ 2 * τ))) ^ (m - 1)) := by
  classical
  obtain ⟨V, hV, hVy, hVP⟩ := exists_ball_frame B K (by omega) F hF dv hτ hdv hAF (B *ᵥ h)
  set Dsd : Matrix (Dᶜ : Finset ι) (Dᶜ : Finset ι) ℂ := Matrix.diagonal fun r => (sd r c : ℂ) with hDsd
  set Y := B * Dsd with hY
  set col : Matrix ι ι ℂ → (Dᶜ : Finset ι) → ℂ := fun H' r => H' r c with hcol
  set T : Set (Matrix ι ι ℂ) := {H' | ∑ i, ‖(Vᴴ *ᵥ (B *ᵥ col H')) i‖ ^ 2 < ε} with hT
  set Tξ : Set ((Dᶜ : Finset ι) → ℂ) := {ξ | ∑ i, ‖(Vᴴ *ᵥ (Y *ᵥ ξ)) i‖ ^ 2 < ε} with hTξ
  -- the event lies in a `t`-free event
  have hsub : {H' : Matrix ι ι ℂ | ∃ t : ℂ, ∑ i, ‖(B *ᵥ fun r => H' r c + t * h r) i‖ ^ 2 < ε} ⊆ T := by
    rintro H' ⟨t, ht⟩
    have e : Vᴴ *ᵥ (B *ᵥ fun r => H' r c + t * h r) = Vᴴ *ᵥ (B *ᵥ col H') := by
      have e1 : (fun r : (Dᶜ : Finset ι) => H' r c + t * h r) = col H' + t • h := by
        funext r
        simp [hcol]
      rw [e1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hVy, smul_zero, add_zero]
    change ∑ i, ‖(Vᴴ *ᵥ (B *ᵥ col H')) i‖ ^ 2 < ε
    rw [← e]
    exact (sum_norm_sq_adjoint_le hV _).trans_lt ht
  -- measurability
  have hcolc : Continuous col := continuous_pi fun r => (continuous_apply c).comp (continuous_apply (r : ι))
  have hTm : MeasurableSet T := by
    refine measurableSet_lt ?_ measurable_const
    have h1 : Continuous fun H' : Matrix ι ι ℂ => Vᴴ *ᵥ (B *ᵥ col H') :=
      Continuous.matrix_mulVec continuous_const (Continuous.matrix_mulVec continuous_const hcolc)
    have : Continuous fun H' : Matrix ι ι ℂ => ∑ i, ‖(Vᴴ *ᵥ (B *ᵥ col H')) i‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1).norm.pow 2
    exact this.measurable
  have hTξm : MeasurableSet Tξ := by
    refine measurableSet_lt ?_ measurable_const
    fun_prop
  set noise : (ι × ι → ℝ) → (Dᶜ : Finset ι) → ℂ := fun g r => circOf (g ((r : ι), c)) (g (c, (r : ι))) with hnoise
  have hnm : Measurable noise := by
    refine Measurable.of_eval fun r => ?_
    simp only [hnoise, circOf]
    fun_prop
  have hpre : gaussMatOfNoise sd ⁻¹' T = noise ⁻¹' Tξ := by
    ext g
    simp only [Set.mem_preimage, hT, hTξ, Set.mem_ofPred_eq]
    have e : col (gaussMatOfNoise sd g) = Dsd *ᵥ noise g := gaussMatOfNoise_col sd c D g
    rw [e, hY, ← Matrix.mulVec_mulVec]
  have hlaw : (stdGaussianVec (ι × ι)).map noise = Measure.pi fun _ : (Dᶜ : Finset ι) => circLaw := by
    have hcD : c ∉ (Dᶜ : Finset ι) := by simpa using hc
    exact map_colNoise c Dᶜ hcD
  have hμT : gaussMatLaw sd T = (Measure.pi fun _ : (Dᶜ : Finset ι) => circLaw) Tξ := by
    rw [gaussMatLaw, Measure.map_apply (QD.Lib.GaussMatrix.continuous_gauss sd).measurable hTm, hpre, ← hlaw,
      Measure.map_apply hnm hTξm, stdGaussianVec]
  refine (measure_mono hsub).trans ?_
  rw [hμT]
  -- the covariance bound on the frame
  have hk : 1 ≤ m - 1 := by omega
  have hv : 0 < s₀ ^ 2 * τ := by positivity
  set Q : Matrix (Dᶜ : Finset ι) (Dᶜ : Finset ι) ℂ :=
    Matrix.diagonal fun r => (((sd r c) ^ 2 - s₀ ^ 2 * (if r ∈ K then 1 else 0) : ℝ) : ℂ) with hQ
  have hDD : Dsd * Dsdᴴ = ((s₀ ^ 2 : ℝ) : ℂ) • projOn K + Q := by
    rw [hDsd, hQ, projOn, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul,
      Matrix.diagonal_add]
    congr 1
    funext r
    by_cases hr : r ∈ K
    · simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, hr, ite_true, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, hr, ite_false, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  have hQpos : Q.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun r => Complex.zero_le_real.2 ?_
    by_cases hr : r ∈ K
    · have h1 := hsd r hr
      simp only [hr, ite_true, mul_one, sub_nonneg]
      nlinarith
    · simp only [hr, ite_false, mul_zero, sub_zero]
      positivity
  have hYY : (Vᴴ * Y * Yᴴ * V - ((s₀ ^ 2 * τ : ℝ) : ℂ) • 1).PosSemidef := by
    have e : Vᴴ * Y * Yᴴ * V - ((s₀ ^ 2 * τ : ℝ) : ℂ) • 1 =
        ((s₀ ^ 2 : ℝ) : ℂ) • (Vᴴ * B * projOn K * Bᴴ * V - (τ : ℂ) • 1) + (Bᴴ * V)ᴴ * Q * (Bᴴ * V) := by
      have e1 : Vᴴ * Y * Yᴴ * V = Vᴴ * B * (Dsd * Dsdᴴ) * Bᴴ * V := by
        rw [hY, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [e1, hDD, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub,
        smul_smul]
      push_cast
      abel
    rw [e]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.smul hVP ?_) (hQpos.conjTranspose_mul_mul_same _)
    exact Complex.zero_le_real.2 (by positivity)
  exact ball_bound hGB hk hV Y hv hYY hε

end QD.M14Exterior
