module

public import QD.Lib.NormalizedLaw
public import QD.Lib.CubeLaw
public import QD.Lib.Walk
public import QD.Lib.GaussMatrix

/-!
# Lemma 14.8: the normalized cube matrix has the time-one law

§14.3: "Dividing `H^Λ_{s_J}` by `√s_J` gives the time-one law". The law of `H^Λ_s` is the Gaussian
matrix law with the standard deviations `√(s S_{xy}/M)` (`QD.Lib.CubeLaw.map_hermitianBM`); multiplying by `s^{-1/2}` scales the
standard deviations to those of time one. So the two matrices give the same probability to every measurable set of matrices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.M9Transport

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `s^{-1/2} H^Λ_s` and `H^Λ_1` have the same law. -/
lemma map_scaled_hermitianBM {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ≥0} (hs : 0 < s) :
    Measurable (fun ω => (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω) ∧
    P.map (fun ω => (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω) =
      P.map (fun ω => hermitianBM (walkMatrix c Λ) W 1 ω) := by
  set S := walkMatrix c Λ with hS
  have hsymm : ∀ x y, S x y = S y x := fun x y => QD.Lib.Walk.walkMatrix_symm x y
  have hfar : ∀ x y, x ≠ y → ¬ (nnGraph Λ).Adj x y → S x y = 0 := fun x y hxy h =>
    QD.Lib.CubeLaw.walk_far c hc hdeg hxy h
  obtain ⟨hm, hmap⟩ := QD.Lib.CubeLaw.map_hermitianBM (M := M) hW S hsymm hfar s
  obtain ⟨-, hmap1⟩ := QD.Lib.CubeLaw.map_hermitianBM (M := M) hW S hsymm hfar 1
  set k : ℝ := (√(s : ℝ))⁻¹ with hk
  have hsm : Measurable fun A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => (k : ℂ) • A := measurable_const_smul _
  refine ⟨hsm.comp hm, ?_⟩
  have e : (fun ω => (k : ℂ) • hermitianBM S W s ω) = (fun A => (k : ℂ) • A) ∘ fun ω => hermitianBM S W s ω := rfl
  rw [e, ← Measure.map_map hsm hm, hmap, hmap1, gaussMatLaw, gaussMatLaw,
    Measure.map_map hsm (QD.Lib.GaussMatrix.continuous_gauss _).measurable]
  congr 1
  funext g
  change (k : ℂ) • gaussMatOfNoise _ g = _
  rw [QD.Lib.NormalizedLaw.real_smul_gaussMatOfNoise]
  congr 1
  funext a b
  have hs0 : (0 : ℝ) < s := hs
  rw [NNReal.coe_one, one_mul, hk, mul_div_assoc, Real.sqrt_mul hs0.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 hs0).ne', one_mul]

/-- Every measurable set of matrices has the same probability under `s^{-1/2} H^Λ_s` and `H^Λ_1`. -/
lemma prob_scaled_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (c : Cond) (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ≥0} (hs : 0 < s) {B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)}
    (hB : MeasurableSet B) :
    P {ω | (((√(s : ℝ))⁻¹ : ℝ) : ℂ) • hermitianBM (walkMatrix c Λ) W s ω ∈ B} =
      P {ω | hermitianBM (walkMatrix c Λ) W 1 ω ∈ B} := by
  obtain ⟨hm, hmap⟩ := map_scaled_hermitianBM (Λ := Λ) hW c hc hdeg hs
  have hm1 := (QD.Lib.CubeLaw.map_hermitianBM (M := M) hW (walkMatrix c Λ) (fun x y => QD.Lib.Walk.walkMatrix_symm x y)
    (fun x y hxy h => QD.Lib.CubeLaw.walk_far c hc hdeg hxy h) 1).1
  have h1 := Measure.map_apply (μ := P) hm hB
  have h2 := Measure.map_apply (μ := P) hm1 hB
  rw [hmap] at h1
  exact h1.symm.trans h2

end QD.M9Transport
