module

public import QD.Statements.M6.M6MaximumClaim
public import QD.Lib.Ito
public import QD.Lib.FamilyVariance

/-!
# Library: the maximal inequality for a scalar integral (proof of Lemma 10.9, (10.22))

The martingales of the proof are real (the transition of the ratio on the far interval, `Y` on the near interval).
`M6MaximumClaim` is stated for matrices; a real integral is read as a `1 × 1` matrix `scal r = diag(r)`, for which
`𝒱 = ∑_ι b_ι²` and `‖scal r‖ = |r|`. With `u = v/(∫a)^{1/2}`: `P[sup_{[s₀,s₁]} |N_s - N_{s₀}| ≥ v] ≤ 2 exp(-v²/(2∫a))`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.Lib.BlockRun

/-- A real number as a `1 × 1` complex matrix. -/
noncomputable def scal : ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ :=
  LinearMap.toSpanSingleton ℝ _ 1

lemma scal_apply (r : ℝ) : scal r = Matrix.diagonal fun _ => (r : ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [scal, Complex.real_smul]

lemma norm_scal (r : ℝ) : ‖scal r‖ = |r| := by
  rw [scal_apply, Matrix.l2_opNorm_diagonal, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]

lemma sum_scal_mul {κ : Type*} [Fintype κ] (b : κ → ℝ) :
    ∑ i, scal (b i) * (scal (b i))ᴴ = scal (∑ i, b i ^ 2) ∧ ∑ i, (scal (b i))ᴴ * scal (b i) = scal (∑ i, b i ^ 2) := by
  have h : ∀ i, scal (b i) * (scal (b i))ᴴ = scal (b i ^ 2) ∧ (scal (b i))ᴴ * scal (b i) = scal (b i ^ 2) := fun i => by
    simp only [scal_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    constructor <;> congr 1 <;> funext j <;> simp [sq]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => (h i).1, map_sum]
  · rw [Finset.sum_congr rfl fun i _ => (h i).2, map_sum]

lemma familyVariance_scal {κ : Type*} [Fintype κ] (b : κ → ℝ) :
    familyVariance (fun i => scal (b i)) = ∑ i, b i ^ 2 := by
  obtain ⟨h1, h2⟩ := sum_scal_mul b
  have hpos : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : matOpNorm (scal (∑ i, b i ^ 2)) = ∑ i, b i ^ 2 := by
    change ‖scal (∑ i, b i ^ 2)‖ = _
    rw [norm_scal, abs_of_nonneg hpos]
  unfold familyVariance
  rw [h1, h2, e, max_self]

/-- **The maximal inequality for a real Itô integral.** -/
theorem scalar_maximal (hMax : QD.M6MaximumClaim.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {κ : Type} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {b : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W b N) {s₀ s₁ : ℝ≥0} {a : ℝ≥0 → ℝ}
    (h01 : s₀ ≤ s₁) (ha : IntervalIntegrable (fun s : ℝ => a s.toNNReal) volume s₀ s₁) (hpos : 0 < timeIntegral a s₀ s₁)
    (hba : ∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ → ∑ i, b i s ω ^ 2 ≤ a s) {v : ℝ} (hv : 0 < v) :
    P {ω | ∃ s ∈ Set.Icc s₀ s₁, v ≤ |N s ω - N s₀ ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(v ^ 2 / timeIntegral a s₀ s₁) / 2)) := by
  have hI := QD.Lib.Ito.isItoIntegral_linearMap hN scal
  have hsq : 0 < √(timeIntegral a s₀ s₁) := Real.sqrt_pos.2 hpos
  have hu : 0 < v / √(timeIntegral a s₀ s₁) := div_pos hv hsq
  have hba' : ∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => scal (b i s ω)) ≤ a s := by
    filter_upwards [hba] with ω hω s hs hs'
    rw [familyVariance_scal]
    exact hω s hs hs'
  have h := hMax Ω mΩ P ℱ κ W hW (Fin 1) (Fin 1) (fun i t ω => scal (b i t ω)) (fun t ω => scal (N t ω)) hI s₀ s₁ a
    h01 ha hpos hba' _ hu
  have e1 : v / √(timeIntegral a s₀ s₁) * √(timeIntegral a s₀ s₁) = v := div_mul_cancel₀ v hsq.ne'
  have e2 : (v / √(timeIntegral a s₀ s₁)) ^ 2 = v ^ 2 / timeIntegral a s₀ s₁ := by
    rw [div_pow, Real.sq_sqrt hpos.le]
  rw [e1, e2] at h
  have e3 : ((Fintype.card (Fin 1) : ℝ) + Fintype.card (Fin 1)) = 2 := by
    simp only [Fintype.card_fin]
    norm_num
  rw [e3] at h
  refine (measure_mono fun ω hω => ?_).trans h
  obtain ⟨s, hs, hv'⟩ := hω
  have e4 : ‖scal (N s ω) - scal (N s₀ ω)‖ₑ = ENNReal.ofReal |N s ω - N s₀ ω| := by
    rw [← map_sub, ← ofReal_norm, norm_scal]
  change ENNReal.ofReal v ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖scal (N s ω) - scal (N s₀ ω)‖ₑ
  refine le_trans ?_ (le_iSup₂_of_le s hs le_rfl)
  rw [e4]
  exact ENNReal.ofReal_le_ofReal hv'

end QD.Lib.BlockRun
