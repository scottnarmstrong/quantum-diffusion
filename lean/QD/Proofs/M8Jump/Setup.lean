module

public import QD.Statements.M1.M1Inverse
public import QD.Defs.M8.Weight
public import QD.Defs.M2.Ito
public import QD.Lib.MomentKernel
public import QD.Lib.Walk
public import QD.Lib.WalkKernelSame
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 13.7: the operator `𝓘 = (1 - τ X⁺⁺ S)⁻¹` and the domination `Ψ_j ≤ Ψ₋`

proof of Lemma 13.7: `‖τ X⁺⁺ S‖ ≤ 1/2` from the walk kernel and the bounds on `G`, and the row sums of `𝓘` from
Lemma 5.4.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Jump

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `‖τ X⁺⁺ S‖ ≤ 1/2` at a late time, when `X⁺⁺` is near the walk kernel. -/
lemma norm_tau_X_S_le {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 < z.im) (him1 : z.im ≤ 1)
    {cf : Cond} (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {t L μ h : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1)
    (hL : 1 ≤ L) (hτL : 1 - t ≤ L ^ (-2 : ℝ)) (hCK : 4 * (256 / (4 - A ^ 2)) ≤ L) (hμ : 0 < μ) (hμ16 : μ ≤ 1 / 16)
    (hτh : (1 - t) * h ^ 2 ≤ 1) (X : Matrix Λ Λ ℂ)
    (hXK : ‖X - walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)‖ ≤ μ * h ^ 2) :
    ‖((1 - t : ℝ) : ℂ) • (X * cplx (walkMatrix cf Λ))‖ ≤ 1 / 2 := by
  have hL0 : 0 < L := by linarith
  have hτ0 : 0 ≤ 1 - t := by linarith
  have hS1 : ‖cplx (walkMatrix cf Λ)‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hcf hdeg
  have hKK : ‖walkKernel (walkMatrix cf Λ) t (scStieltjes z) (scStieltjes z)‖ ≤ 256 / (4 - A ^ 2) :=
    QD.Lib.WalkKernelSame.norm_walkKernel_same_le hA hre him him1 hcf hdeg ht ht1
  have hXn : ‖X‖ ≤ 256 / (4 - A ^ 2) + μ * h ^ 2 :=
    (norm_le_norm_add_norm_sub' X _).trans (add_le_add hKK hXK)
  have hCK0 : 0 ≤ 256 / (4 - A ^ 2) := le_trans (norm_nonneg _) hKK
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0]
  have h3 : ‖X * cplx (walkMatrix cf Λ)‖ ≤ 256 / (4 - A ^ 2) + μ * h ^ 2 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS1).trans hXn)
  refine (mul_le_mul_of_nonneg_left h3 hτ0).trans ?_
  have h4 : (1 - t) * (256 / (4 - A ^ 2)) ≤ 1 / 4 := by
    have h5 : L ^ (-2 : ℝ) ≤ L⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    refine (mul_le_mul_of_nonneg_right (hτL.trans h5) hCK0).trans ?_
    rw [inv_mul_le_iff₀ hL0]
    linarith
  have h5 : (1 - t) * (μ * h ^ 2) ≤ 1 / 16 := by
    have e : (1 - t) * (μ * h ^ 2) = μ * ((1 - t) * h ^ 2) := by ring
    rw [e]
    exact (mul_le_of_le_one_right hμ.le hτh).trans hμ16
  rw [mul_add]
  linarith

/-- The row sums of `𝓘` (proof of Lemma 13.7), from Lemma 5.4 with `ϱ = R⁴`. -/
lemma isUnit_and_rows_le (inv : QD.M1Inverse.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {cf : Cond} (hcf : ∀ x j, cstar ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    (hz : 0 < z.im) {g : Λ → ℂ} (hup : IsUpperSolution H (walkMatrix cf Λ) t z g)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hG : G = shiftedResolvent H (walkMatrix cf Λ) t z g) {R L Cvol : ℝ}
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hCvol : 0 < Cvol) (hlog : Cvol * Real.log L ≤ R) (hcard : (Fintype.card Λ : ℝ) ≤ L ^ Cvol)
    (hIm : ∀ x, (R ^ 2)⁻¹ ≤ (g x).im ∧ (g x).im ≤ R ^ 2)
    (hhalf : ‖((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))‖ ≤ 1 / 2) :
    IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ))) ∧
      ∀ x, ∑ y, ‖(1 - ((1 - t : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix cf Λ)))⁻¹ x y‖ ≤ 5 * R ^ 5 := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith
  have h := inv cstar hc0 hc12 Λ hbox cf hcf hdeg M hM H hH t ht0 ht1 z.re z.im hz.le g (Or.inl ⟨hz, hup⟩)
  change matOpNorm (((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix cf Λ) t z g)
    (shiftedResolvent H (walkMatrix cf Λ) t z g) * cplx (walkMatrix cf Λ))) ≤ 1 / 2 → _ at h
  rw [← hG] at h
  obtain ⟨hKu, -, hrows⟩ := h hhalf
  refine ⟨hKu, fun x => ?_⟩
  have hratio : ∀ x y : Λ, (g x).im ≤ R ^ 4 * (g y).im := by
    intro x y
    refine (hIm x).2.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hIm y).1 (pow_nonneg hR0.le 4)
    have e : R ^ 4 * (R ^ 2)⁻¹ = R ^ 2 := by
      have := hR0.ne'
      field_simp
    rwa [e] at h1
  refine ((hrows (R ^ 4) hratio).1 x).trans ?_
  have hceil : (⌈Real.logb 2 ((Fintype.card Λ : ℝ) + 1)⌉ : ℝ) ≤ 4 * R := by
    have h2 : (1 : ℝ) ≤ L ^ Cvol := Real.one_le_rpow hL hCvol.le
    have h3 : Real.log ((Fintype.card Λ : ℝ) + 1) ≤ Real.log 2 + R := by
      refine (Real.log_le_log (by positivity) (show (Fintype.card Λ : ℝ) + 1 ≤ 2 * L ^ Cvol by linarith)).trans ?_
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hL0]
      exact add_le_add le_rfl hlog
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h4 : Real.logb 2 ((Fintype.card Λ : ℝ) + 1) ≤ 1 + 2 * R := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      have h5 := mul_le_mul_of_nonneg_right hl2.le (show 0 ≤ 2 * R by linarith)
      linear_combination h3 + h5
    have := Int.ceil_lt_add_one (Real.logb 2 ((Fintype.card Λ : ℝ) + 1))
    linarith
  have h5 := mul_le_mul_of_nonneg_right hceil (pow_nonneg hR0.le 4)
  have h6 : (1 : ℝ) ≤ R ^ 5 := one_le_pow₀ hR
  have e : 4 * R * R ^ 4 = 4 * R ^ 5 := by ring
  linarith

/-- `Ψ_j ≤ Ψ₋`: the order zero at the parameters `j, …, j_fin` is among the retained terms (§13.3). -/
lemma weightFrom_le_retained {K : Finset (Fin 3 → ℕ)} (h0 : (0 : Fin 3 → ℕ) ∈ K) (j jfin : ℕ) (L : ℝ) (γ h : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (((1 : ℝ) : ℂ) • M8.weightMatrix (Finset.range (jfin + 1)) K L γ h G -
      M8.weightMatrix (Finset.Icc j jfin) {0} L γ h G).PosSemidef := by
  rw [Complex.ofReal_one, one_smul]
  set F : ℕ × (Fin 3 → ℕ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun p => ((h p.1 ^ (-2 : ℝ) : ℝ) : ℂ) •
    ((orbDisplaceNorm γ p.2 (G p.1))ᴴ * orbDisplaceNorm γ p.2 (G p.1) +
      orbDisplaceNorm γ p.2 (G p.1) * (orbDisplaceNorm γ p.2 (G p.1))ᴴ) with hF
  have hsubset : Finset.Icc j jfin ×ˢ ({0} : Finset (Fin 3 → ℕ)) ⊆ Finset.range (jfin + 1) ×ˢ K := by
    refine Finset.product_subset_product (fun i hi => ?_) (Finset.singleton_subset_iff.2 h0)
    exact Finset.mem_range.2 (Nat.lt_succ_iff.2 (Finset.mem_Icc.1 hi).2)
  have e : M8.weightMatrix (Finset.range (jfin + 1)) K L γ h G - M8.weightMatrix (Finset.Icc j jfin) {0} L γ h G =
      ∑ p ∈ (Finset.range (jfin + 1) ×ˢ K) \ (Finset.Icc j jfin ×ˢ ({0} : Finset (Fin 3 → ℕ))), F p := by
    rw [Finset.sum_sdiff_eq_sub hsubset, Finset.sum_product, Finset.sum_product, M8.weightMatrix, M8.weightMatrix,
      add_sub_add_left_eq_sub]
  rw [e]
  refine Matrix.posSemidef_sum _ fun p _ => ?_
  refine ((Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.posSemidef_self_mul_conjTranspose _)).smul ?_
  exact Complex.zero_le_real.2 (Real.rpow_nonneg (hh _).le _)

end QD.M8Jump
