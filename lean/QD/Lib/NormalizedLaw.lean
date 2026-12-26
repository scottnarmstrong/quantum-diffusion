module

public import QD.Lib.CubeLaw
public import QD.Lib.GaussMatrix

/-!
# Library: the normalized input `s^{-1/2} H^Λ_s` has the time-one law

§14.3: "Dividing `H^Λ_{s_J}` by `√s_J` gives the time-one law". By `QD.Lib.CubeLaw.map_hermitianBM`
the law of `H^Λ_s` is the Gaussian matrix law with the standard deviations `√(s S_{xy}/M)`; multiplying the matrix by
`s^{-1/2}` multiplies every standard deviation by `s^{-1/2}`, which gives the standard deviations `√(S_{xy}/M)` of time one.
Consequently the two matrices give the same probability to every measurable set of matrices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.Lib.NormalizedLaw

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Multiplying the matrix built from the noise by a real number multiplies the standard deviations by it. -/
lemma real_smul_gaussMatOfNoise {ι : Type*} (k : ℝ) (sd : ι → ι → ℝ) (g : ι × ι → ℝ) :
    (k : ℂ) • gaussMatOfNoise sd g = gaussMatOfNoise (fun a b => k * sd a b) g := by
  funext a b
  rw [Matrix.smul_apply, smul_eq_mul, gaussMatOfNoise, gaussMatOfNoise, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, mul_div_assoc]

/-- **The law of `s^{-1/2} H^Λ_s` is the law of `H^Λ_1`** (§14.3), for every `s > 0` and every symmetric `S` vanishing away
from the diagonal and the nearest-neighbour bonds. -/
lemma map_hermitianBM_normalized {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) {s : ℝ≥0} (hs : 0 < s) :
    Measurable (fun ω => (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM S W s ω) ∧
      P.map (fun ω => (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM S W s ω) = P.map (fun ω => hermitianBM S W 1 ω) := by
  obtain ⟨hms, hlaws⟩ := QD.Lib.CubeLaw.map_hermitianBM (M := M) hW S hsymm hfar s
  obtain ⟨-, hlaw1⟩ := QD.Lib.CubeLaw.map_hermitianBM (M := M) hW S hsymm hfar 1
  set k : ℝ := (√(s : ℝ))⁻¹ with hk
  have hsc : Measurable fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (k : ℂ) • A := measurable_const_smul _
  refine ⟨hsc.comp hms, ?_⟩
  have hspos : (0 : ℝ) < s := hs
  have hsd : (fun p q : Λ × Fin M => k * √((s : ℝ) * S p.1 q.1 / M)) = fun p q => √(((1 : ℝ≥0) : ℝ) * S p.1 q.1 / M) := by
    funext p q
    rw [mul_div_assoc, Real.sqrt_mul hspos.le, hk, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hspos).ne', one_mul,
      NNReal.coe_one, one_mul]
  have hnoise : (fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (k : ℂ) • A) ∘
      gaussMatOfNoise (fun p q : Λ × Fin M => √((s : ℝ) * S p.1 q.1 / M)) =
      gaussMatOfNoise (fun p q : Λ × Fin M => √(((1 : ℝ≥0) : ℝ) * S p.1 q.1 / M)) := by
    funext g
    rw [Function.comp_apply, real_smul_gaussMatOfNoise, hsd]
  rw [show (fun ω => (k : ℂ) • hermitianBM S W s ω) = (fun A => (k : ℂ) • A) ∘ fun ω => hermitianBM S W s ω from rfl,
    ← Measure.map_map hsc hms, hlaws, hlaw1, gaussMatLaw, gaussMatLaw,
    Measure.map_map hsc (QD.Lib.GaussMatrix.continuous_gauss _).measurable, hnoise]

/-- Every measurable set of matrices has the same probability under `s^{-1/2} H^Λ_s` and under `H^Λ_1`. -/
lemma prob_normalized_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ)
    (hsymm : ∀ x y, S x y = S y x) (hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0) {s : ℝ≥0} (hs : 0 < s)
    {B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)} (hB : MeasurableSet B) :
    P {ω | (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM S W s ω ∈ B} = P {ω | hermitianBM S W 1 ω ∈ B} := by
  obtain ⟨hm, hmap⟩ := map_hermitianBM_normalized hW S hsymm hfar hs
  have hm1 := (QD.Lib.CubeLaw.map_hermitianBM (M := M) hW S hsymm hfar 1).1
  have h1 := Measure.map_apply (μ := P) hm hB
  have h2 := Measure.map_apply (μ := P) hm1 hB
  rw [hmap] at h1
  exact h1.symm.trans h2

end QD.Lib.NormalizedLaw
