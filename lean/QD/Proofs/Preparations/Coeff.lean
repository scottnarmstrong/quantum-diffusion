module

public import QD.Lib.DMGood
public import QD.Lib.RandomLocalCore
public import QD.Lib.CoeffLimitTools
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 3.8: the diffusion matrix `𝒟_M = 2v_*a_M/ρ_M` on `I₁`

Source: ("Hölder continuity of `𝒟_M`"): the bound of Proposition 16.1 passes to the limit pair of
Proposition 17.2; with Proposition 17.2's Hölder bound on `a_M, ρ_M` and the Lipschitz bound on `v_*`, `𝒟_M` is Hölder
continuous on `I₁`
with an exponent independent of `M`, hence continuous there.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace QD.Preparations

/-- The bound of Proposition 16.1 at every length passes to the limit pair `(a_M, ρ_M)` of
`QD.IsCoeffLimit`. -/
theorem close_of_coeffLimit {μ : Measure Cond} {M : ℕ} {B E e : ℝ} {aM ahom : Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ}
    (hlim : IsCoeffLimit μ M B E aM ρM)
    (hPH : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
        matOpNorm (A - ahom) + |massJ (inputLaw μ) sol E (lengthJ M B j) - 1| ≤ e) :
    matOpNorm (aM - ahom) + |ρM - 1| ≤ e := by
  classical
  have hsol : ∀ j, ∃ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol :=
    fun j => QD.Lib.DMGood.exists_upperSolutionChoice M _ _
  choose sol hsol using hsol
  obtain ⟨hex, hconv⟩ := hlim sol hsol
  choose A hA using hex
  obtain ⟨hAlim, hmlim⟩ := hconv A hA
  set m : ℕ → ℝ := fun j => massJ (inputLaw μ) (sol j) E (lengthJ M B j) with hm
  have h1 : Tendsto (fun j => matOpNorm (A j - ahom)) atTop (𝓝 (matOpNorm (aM - ahom))) :=
    (QD.Lib.CoeffLimitTools.continuous_matOpNorm'.tendsto (aM - ahom)).comp (hAlim.sub_const ahom)
  have h2 : Tendsto (fun j => |m j - 1|) atTop (𝓝 |ρM - 1|) :=
    (continuous_abs.tendsto (ρM - 1)).comp (hmlim.sub_const 1)
  exact le_of_tendsto' (h1.add h2) fun j => hPH j (sol j) (hsol j) (A j) (hA j)

/-- **Hölder bound for `(2v_*/ρ) a`** with the explicit exponent `min (min α 1) α_v`, at distances at most one. -/
theorem holder_diffusionMatrixOf {I : Set ℝ} {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ} {K α Cv αv Ka : ℝ}
    (hα : 0 < α) (hαv : 0 < αv) (hK : 0 ≤ K) (hCv : 0 ≤ Cv) (hKa : 0 ≤ Ka)
    (hL : ∀ s ∈ I, ∀ s' ∈ I, matOpNorm (aM s - aM s') + |ρM s - ρM s'| ≤ K * |s - s'| ^ α)
    (hv : ∀ s ∈ I, ∀ s' ∈ I, |2 * vStarReal s - 2 * vStarReal s'| ≤ Cv * |s - s'| ^ αv)
    (hρ : ∀ s ∈ I, 1 / 2 ≤ ρM s) (ha : ∀ s ∈ I, matOpNorm (aM s) ≤ Ka) :
    ∀ s ∈ I, ∀ s' ∈ I, |s - s'| ≤ 1 →
      matOpNorm (diffusionMatrixOf (vStarReal s) (ρM s) (aM s) - diffusionMatrixOf (vStarReal s') (ρM s') (aM s')) ≤
        (2 * Cv * Ka + 8 * K * Ka + 4 * K) * |s - s'| ^ min (min α 1) αv := by
  intro s hs s' hs' hss
  set x := |s - s'| with hxd
  set ϑ := min (min α 1) αv with hϑd
  have hx0 : 0 ≤ x := abs_nonneg _
  have hϑ0 : 0 ≤ ϑ := le_min (le_min hα.le zero_le_one) hαv.le
  have hxα : x ^ α ≤ x ^ ϑ :=
    Real.rpow_le_rpow_of_exponent_ge' hx0 hss hϑ0 ((min_le_left _ _).trans (min_le_left _ _))
  have hxv : x ^ αv ≤ x ^ ϑ := Real.rpow_le_rpow_of_exponent_ge' hx0 hss hϑ0 (min_le_right _ _)
  have hρs := hρ s hs
  have hρs' := hρ s' hs'
  have hρ0 : 0 < ρM s := by linarith
  have hρ0' : 0 < ρM s' := by linarith
  have hv0 := QD.Lib.DMGood.vStarReal_nonneg s'
  have hv1 := QD.Lib.DMGood.vStarReal_le_one s'
  have hLs := hL s hs s' hs'
  have hna := QD.Lib.RandomLocalCore.matOpNorm_nonneg_re (aM s - aM s')
  have hΔa : matOpNorm (aM s - aM s') ≤ K * x ^ α := by linarith [abs_nonneg (ρM s - ρM s')]
  have hΔρ : |ρM s - ρM s'| ≤ K * x ^ α := by linarith
  have hg' : |2 * vStarReal s' / ρM s'| ≤ 4 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hρ0']
    linarith
  have hg : |2 * vStarReal s / ρM s - 2 * vStarReal s' / ρM s'| ≤
      2 * |2 * vStarReal s - 2 * vStarReal s'| + 8 * |ρM s - ρM s'| := by
    have e : 2 * vStarReal s / ρM s - 2 * vStarReal s' / ρM s' =
        (2 * vStarReal s - 2 * vStarReal s') / ρM s + 2 * vStarReal s' * (ρM s' - ρM s) / (ρM s * ρM s') := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
      nlinarith [abs_nonneg (2 * vStarReal s - 2 * vStarReal s')]
    · rw [abs_div, abs_mul, abs_of_pos (mul_pos hρ0 hρ0'), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * vStarReal s'),
        div_le_iff₀ (mul_pos hρ0 hρ0'), abs_sub_comm]
      have h1 : 2 * vStarReal s' ≤ 2 := by linarith
      have h2 : 1 / 4 ≤ ρM s * ρM s' := by nlinarith
      nlinarith [abs_nonneg (ρM s - ρM s')]
  have hsplit : diffusionMatrixOf (vStarReal s) (ρM s) (aM s) - diffusionMatrixOf (vStarReal s') (ρM s') (aM s') =
      (2 * vStarReal s / ρM s - 2 * vStarReal s' / ρM s') • aM s + (2 * vStarReal s' / ρM s') • (aM s - aM s') := by
    simp only [diffusionMatrixOf, sub_smul, smul_sub]
    abel
  rw [hsplit]
  refine (QD.Lib.RandomLocalCore.matOpNorm_add_le_re _ _).trans ?_
  rw [QD.Lib.RandomLocalCore.matOpNorm_smul_re, QD.Lib.RandomLocalCore.matOpNorm_smul_re]
  have hvs := hv s hs s' hs'
  have hgn := abs_nonneg (2 * vStarReal s / ρM s - 2 * vStarReal s' / ρM s')
  have hxϑ : 0 ≤ x ^ ϑ := Real.rpow_nonneg hx0 _
  have hxα0 : 0 ≤ x ^ α := Real.rpow_nonneg hx0 _
  have e1 : |2 * vStarReal s / ρM s - 2 * vStarReal s' / ρM s'| ≤ 2 * (Cv * x ^ αv) + 8 * (K * x ^ α) := by
    linarith
  have e2 := mul_le_mul e1 (ha s hs) (QD.Lib.RandomLocalCore.matOpNorm_nonneg_re _) (by positivity)
  have e3 := mul_le_mul hg' hΔa hna (by norm_num)
  have e4 : (2 * (Cv * x ^ αv) + 8 * (K * x ^ α)) * Ka + 4 * (K * x ^ α) ≤
      (2 * (Cv * x ^ ϑ) + 8 * (K * x ^ ϑ)) * Ka + 4 * (K * x ^ ϑ) := by gcongr
  calc _ ≤ (2 * (Cv * x ^ αv) + 8 * (K * x ^ α)) * Ka + 4 * (K * x ^ α) := add_le_add e2 e3
    _ ≤ _ := e4
    _ = (2 * Cv * Ka + 8 * K * Ka + 4 * K) * x ^ ϑ := by ring

/-- A Hölder bound at distances at most one gives continuity. -/
theorem continuousOn_of_holder {I : Set ℝ} {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {C ϑ : ℝ} (hϑ : 0 < ϑ)
    (h : ∀ s ∈ I, ∀ s' ∈ I, |s - s'| ≤ 1 → matOpNorm (F s - F s') ≤ C * |s - s'| ^ ϑ) : ContinuousOn F I := by
  intro s₀ hs₀
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun s : ℝ => C * |s - s₀| ^ ϑ :=
    continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr hϑ.le)
  have ht : Tendsto (fun s : ℝ => C * |s - s₀| ^ ϑ) (𝓝[I] s₀) (𝓝 0) := by
    have := (hc.tendsto s₀).mono_left (nhdsWithin_le_nhds (s := I))
    simpa [Real.zero_rpow hϑ.ne'] using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have hb : ∀ᶠ s in 𝓝[I] s₀, |s - s₀| ≤ 1 := by
    have : ∀ᶠ s in 𝓝 s₀, |s - s₀| < 1 := by
      have hcont : Continuous fun s : ℝ => |s - s₀| := continuous_abs.comp (continuous_id.sub continuous_const)
      simpa using hcont.continuousAt.eventually_lt continuousAt_const (by simp : |s₀ - s₀| < 1)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs => hs.le
  filter_upwards [hb, self_mem_nhdsWithin] with s hs hsI
  exact h s hsI s₀ hs₀ hs

end QD.Preparations
