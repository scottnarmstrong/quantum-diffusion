module

public import QD.Lib.MomentDuhamel

/-!
# Lemma 10.6: the pathwise identity for `Ξ_s Z_s Ξ_s`

With `Ξ_u = 1 - uμS`, `ΞK = KΞ = μ` and `X_u = μ + ∫_0^u XSX + E_u`, the function `φ_u = Ξ_u(μ + ∫_0^u XSX)Ξ_u - μΞ_u` has
derivative `ΞZSZΞ + μSEΞ + μΞES`, `Z = X - K`: the terms linear in `Z` cancel. Hence
`Ξ_s Z_s Ξ_s = Ξ_s E_s Ξ_s + ∫_0^s (ΞZSZΞ + μSEΞ + μΞES)`. No stochastic calculus enters: `E` is only continuous.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace QD.M6Repeated

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Ξ_u = 1 - uμS`. -/
noncomputable def xi (μ : ℂ) (S : Matrix n n ℂ) (u : ℝ) : Matrix n n ℂ :=
  1 - ((u : ℂ) * μ) • S

/-- The algebra of the cancellation. -/
lemma cancel_alg (μ : ℂ) (Ξ K Z E S : Matrix n n ℂ) (h1 : Ξ * K = μ • 1) (h2 : K * Ξ = μ • 1) :
    (-(μ • S)) * (Z + K - E) * Ξ + Ξ * ((Z + K) * S * (Z + K)) * Ξ + Ξ * (Z + K - E) * (-(μ • S)) - μ • (-(μ • S)) =
      Ξ * Z * S * Z * Ξ + μ • (S * E * Ξ) + μ • (Ξ * E * S) := by
  have h1' : ∀ R : Matrix n n ℂ, Ξ * (K * R) = μ • R := fun R => by rw [← mul_assoc, h1, smul_mul_assoc, one_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc, h1',
    h2, mul_one, smul_neg, smul_smul]
  module

lemma hasDerivAt_xi (μ : ℂ) (S : Matrix n n ℂ) (u : ℝ) : HasDerivAt (xi μ S) (-(μ • S)) u := by
  have h : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have h2 := (h.mul_const μ).smul_const S
  have h3 := h2.const_sub (1 : Matrix n n ℂ)
  simp only [one_mul] at h3
  exact h3

/-- **The pathwise identity.** -/
theorem xi_identity (μ : ℂ) (S : Matrix n n ℂ) {s : ℝ} (hs : 0 ≤ s) {X K : ℝ → Matrix n n ℂ}
    (hX : ContinuousOn X (Icc 0 s)) (hK : ∀ u ∈ Icc 0 s, xi μ S u * K u = μ • 1 ∧ K u * xi μ S u = μ • 1) :
    let E : ℝ → Matrix n n ℂ := fun u => X u - μ • 1 - ∫ v in (0 : ℝ)..u, X v * S * X v
    let Z : ℝ → Matrix n n ℂ := fun u => X u - K u
    IntervalIntegrable (fun u => xi μ S u * Z u * S * Z u * xi μ S u + μ • (S * E u * xi μ S u) +
        μ • (xi μ S u * E u * S)) volume 0 s ∧
    xi μ S s * Z s * xi μ S s = xi μ S s * E s * xi μ S s +
      ∫ u in (0 : ℝ)..s, (xi μ S u * Z u * S * Z u * xi μ S u + μ • (S * E u * xi μ S u) +
        μ • (xi μ S u * E u * S)) := by
  intro E Z
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
  set F : ℝ → Matrix n n ℂ := fun v => X v * S * X v with hF
  have hFc : ContinuousOn F (Icc 0 s) := (hX.mul continuousOn_const).mul hX
  set P : ℝ → Matrix n n ℂ := fun u => ∫ v in (0 : ℝ)..u, F v with hP
  have hPc : ContinuousOn P (Icc 0 s) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hFc.intervalIntegrable_of_Icc (μ := volume) hs)
      left_mem_uIcc
    rwa [uIcc_of_le hs] at h
  set φ : ℝ → Matrix n n ℂ := fun u => xi μ S u * (μ • 1 + P u) * xi μ S u - μ • xi μ S u with hφ
  set φ' : ℝ → Matrix n n ℂ := fun u => (-(μ • S)) * (μ • 1 + P u) * xi μ S u + xi μ S u * F u * xi μ S u +
    xi μ S u * (μ • 1 + P u) * (-(μ • S)) - μ • (-(μ • S)) with hφ'
  have hxc : ContinuousOn (xi μ S) (Icc 0 s) := by
    unfold xi
    fun_prop
  have hφc : ContinuousOn φ (Icc 0 s) :=
    ((hxc.mul (continuousOn_const.add hPc)).mul hxc).sub (hxc.const_smul μ)
  have hφ'c : ContinuousOn φ' (Icc 0 s) := by
    refine (((continuousOn_const.mul (continuousOn_const.add hPc)).mul hxc).add ((hxc.mul hFc).mul hxc)).add
      ((hxc.mul (continuousOn_const.add hPc)).mul continuousOn_const) |>.sub continuousOn_const
  have hderiv : ∀ u ∈ Ioo 0 s, HasDerivAt φ (φ' u) u := by
    intro u hu
    have hPd : HasDerivAt P (F u) u := QD.Lib.Moment.hasDerivAt_primitive hFc hu
    have hxd := hasDerivAt_xi μ S u
    have h1 := ((hxd.mul ((hasDerivAt_const u (μ • (1 : Matrix n n ℂ))).add hPd)).mul hxd).sub (hxd.const_smul μ)
    convert h1 using 1
    simp only [hφ', zero_add, add_mul, mul_add, Pi.add_apply, Pi.mul_apply]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hφc hderiv
    (hφ'c.intervalIntegrable_of_Icc hs)
  have hφ0 : φ 0 = 0 := by
    simp [hφ, hP, xi]
  rw [hφ0, sub_zero] at hFTC
  have hpt : ∀ u ∈ Icc 0 s, φ' u = xi μ S u * Z u * S * Z u * xi μ S u +
      μ • (S * E u * xi μ S u) + μ • (xi μ S u * E u * S) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hK u hu
    have hPE : μ • 1 + P u = Z u + K u - E u := by
      simp only [Z, E, hP]
      abel
    have hXZ : X u = Z u + K u := by
      simp only [Z]
      abel
    simp only [hφ', hF]
    rw [hPE, hXZ]
    exact cancel_alg μ (xi μ S u) (K u) (Z u) (E u) S h1 h2
  have hcongr : ∫ u in (0 : ℝ)..s, φ' u = ∫ u in (0 : ℝ)..s, (xi μ S u * Z u * S * Z u * xi μ S u +
      μ • (S * E u * xi μ S u) + μ • (xi μ S u * E u * S)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs] at hu
    exact hpt u hu
  refine ⟨(hφ'c.intervalIntegrable_of_Icc hs).congr ?_, ?_⟩
  · intro u hu
    rw [uIoc_of_le hs] at hu
    exact hpt u ⟨hu.1.le, hu.2⟩
  rw [← hcongr, hFTC]
  have hPs : μ • 1 + P s = Z s + K s - E s := by
    simp only [Z, E, hP]
    abel
  obtain ⟨h1, h2⟩ := hK s ⟨hs, le_rfl⟩
  simp only [hφ]
  rw [hPs]
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, h2, mul_smul_comm, mul_one]
  abel

end QD.M6Repeated
