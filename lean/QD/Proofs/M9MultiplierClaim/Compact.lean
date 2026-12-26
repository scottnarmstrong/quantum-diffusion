module

public import QD.Statements.M9.M9MultiplierClaim
public import QD.Lib.SchurFourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Claim `M9MultiplierClaim`, compactly supported profiles

§14.13: for smooth compactly supported `ψ`, multiplication by `ψ((xᵢ - yᵢ)/a)` has operator norm at most
`‖ψ̂‖₁` (constant `1`). Fourier inversion writes `ψ(t) = ∫ 𝐞(ξ t) ψ̂(ξ) dξ`, and `𝐞(ξ (xᵢ - yᵢ)/a)` splits into a row and a column
phase, so the multiplier is an integral of diagonal unitary conjugations (`QD.Lib.SchurFourier.norm_schur_integral_le`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator FourierTransform ContDiff RealInnerProductSpace

namespace QD.M9MultiplierClaim

/-- Fourier inversion for a smooth compactly supported real profile: its Fourier transform is integrable and represents it. -/
lemma fourier_rep (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (𝓕 (fun t : ℝ => (ψ t : ℂ))) ∧
      ∀ t : ℝ, (ψ t : ℂ) = ∫ ξ, (Real.fourierChar (ξ * t) : ℂ) * 𝓕 (fun s : ℝ => (ψ s : ℂ)) ξ := by
  have hcc : HasCompactSupport (fun t : ℝ => (ψ t : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ (fun t : ℝ => (ψ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  let g : SchwartzMap ℝ ℂ := hcc.toSchwartzMap hcd
  have hint : Integrable (𝓕 (fun t : ℝ => (ψ t : ℂ))) := (𝓕 g).integrable
  refine ⟨hint, fun t => ?_⟩
  have h := congrFun (hcd.continuous.fourierInv_fourier_eq g.integrable hint) t
  rw [Real.fourierInv_eq] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [Circle.smul_def, mul_comm]

/-- `matOpNorm` is the Euclidean operator norm of matrices. -/
lemma matOpNorm_eq_l2 {Λ : Finset (Fin 3 → ℤ)} (A : Matrix Λ Λ ℂ) : matOpNorm A = ‖A‖ := rfl

/-- The row phase `𝐞(ξ xᵢ/a)` (sign `σ = 1`) or the column phase `𝐞(-ξ yᵢ/a)` (sign `σ = -1`) of a site. -/
noncomputable def phase {Λ : Finset (Fin 3 → ℤ)} (σ a : ℝ) (i : Fin 3) (ξ : ℝ) (x : Λ) : ℂ :=
  (Real.fourierChar (σ * (ξ * ((x.1 i : ℝ) / a))) : ℂ)

lemma continuous_phase {Λ : Finset (Fin 3 → ℤ)} (σ a : ℝ) (i : Fin 3) :
    Continuous fun ξ => (phase σ a i ξ : Λ → ℂ) :=
  continuous_pi fun _ => (continuous_subtype_val.comp Real.continuous_fourierChar).comp (by fun_prop)

lemma norm_phase_le {Λ : Finset (Fin 3 → ℤ)} (σ a : ℝ) (i : Fin 3) (ξ : ℝ) (x : Λ) : ‖phase σ a i ξ x‖ ≤ 1 :=
  (Circle.norm_coe _).le

/-- The entries of the multiplier as integrals of products of a row and a column phase. -/
lemma entryMultiplier_eq_integral (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) :
    entryMultiplier ψ a i Y = Matrix.of fun x y =>
      (∫ ξ, 𝓕 (fun s : ℝ => (ψ s : ℂ)) ξ * phase 1 a i ξ x * phase (-1) a i ξ y) * Y x y := by
  ext x y
  rw [entryMultiplier, Matrix.of_apply, Matrix.of_apply, (fourier_rep ψ hψ hc).2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have ht : ξ * (((x.1 i - y.1 i : ℤ) : ℝ) / a) = 1 * (ξ * ((x.1 i : ℝ) / a)) + -1 * (ξ * ((y.1 i : ℝ) / a)) := by
    push_cast
    ring
  beta_reduce
  rw [ht, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp only [phase]
  ring

/-- **The compactly supported case** of `M9MultiplierClaim`, with constant `1`. -/
theorem compact_bound (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) :
    matOpNorm (entryMultiplier ψ a i Y) ≤ 1 * (∫ ξ, ‖𝓕 (fun t : ℝ => (ψ t : ℂ)) ξ‖) * matOpNorm Y := by
  rw [matOpNorm_eq_l2, matOpNorm_eq_l2, one_mul, entryMultiplier_eq_integral ψ hψ hc]
  exact QD.Lib.SchurFourier.norm_schur_integral_le _ (fourier_rep ψ hψ hc).1 _ _ (continuous_phase 1 a i)
    (continuous_phase (-1) a i) (norm_phase_le 1 a i) (norm_phase_le (-1) a i) Y

end QD.M9MultiplierClaim
