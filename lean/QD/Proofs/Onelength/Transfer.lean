module

public import QD.Statements.Background.BrownianFamilyExists
public import QD.Defs.M12.Packets
public import QD.Defs.M5.Linear
public import QD.Lib.LatticeNoise
public import QD.Lib.UpperMeasurable
public import QD.Lib.MeasurableFrame

/-!
# Proposition 3.5: from a Brownian realization to the law of the inputs

Proposition 17.1 bounds a failure probability on every Brownian realization `(Ω, P, ℱ, W, c)` of the model; Proposition 3.5 is
stated
under the law `QD.inputLaw μ` of the inputs `(c, w)`, `w_ι = W_ι(1)`. A realization exists (`QD.BrownianFamilyExists.Stmt`) and
pushes `P` forward to `QD.inputLaw μ` (`QD.Lib.LatticeNoise.map_field_noise` at `s = 1`), so a measurable failure set of inputs
has the probability of its preimage. The failure set of the target is measurable: the cube matrix is measurable in the inputs,
and the pairing is built from it by the matrix inverse and finite sums of products.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.Onelength

variable {M : ℕ}

/-- The cube matrix of the inputs at time one is the Hermitian Brownian matrix of the paths at time one. -/
lemma cubeInputOf_one {Ω : Type*} (c : Cond) (Λ : Finset Site) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    cubeInputOf c (fun ι => W ι 1 ω) Λ 1 = hermitianBM (walkMatrix c Λ) W 1 ω := by
  simp only [cubeInputOf, hermitianBM, Real.sqrt_one, Complex.ofReal_one, one_smul]

/-- **The transfer**: a measurable set of inputs whose preimage has probability at most `b` on every Brownian realization
with conductances of law `μ` has `QD.inputLaw μ`-probability at most `b`. -/
lemma inputLaw_le_of_realizations (hBF : QD.BrownianFamilyExists.Stmt) {μ : Measure Cond} [IsProbabilityMeasure μ]
    {S : Set (Input M)} (hS : MeasurableSet S) {b : ℝ≥0∞}
    (h : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : MeasureTheory.Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (X : Ω → Cond), IsBrownianFamily P ℱ W → Measurable[ℱ 0] X → P.map X = μ →
        P ((fun ω => ((X ω, fun ι => W ι 1 ω) : Input M)) ⁻¹' S) ≤ b) :
    inputLaw μ S ≤ b := by
  obtain ⟨Ω, mΩ, P, ℱ, W, X, hW, -, hX, hlaw⟩ := hBF (LatticeDirection M) Cond μ inferInstance
  have hmap := QD.Lib.LatticeNoise.map_field_noise (M := M) hW hX hlaw (s := 1) one_pos
  simp only [NNReal.coe_one, Real.sqrt_one, div_one] at hmap
  have hXm : Measurable X := hX.mono (ℱ.le 0) le_rfl
  have hWm : Measurable fun ω => fun ι => W ι 1 ω :=
    Measurable.of_eval fun ι => (hW.2.2.2.1 ι 1).mono (ℱ.le 1) le_rfl
  rw [← hmap, Measure.map_apply (hXm.prodMk hWm) hS]
  exact h Ω mΩ P ℱ W X hW hX hlaw

/-- The pairing of the target is measurable in the inputs. -/
lemma measurable_pairing (Λ : Finset Site) (r : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ) (z₁ z₂ : ℂ) :
    Measurable fun p : Input M => testPairing r f₂ (twoRes (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₁)
      (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₂)) f₁ := by
  have hH := QD.Lib.UpperMeasurable.measM_cubeInput (Λ := Λ) (M := M) measurable_fst measurable_snd 1
  have hG : ∀ z : ℂ, Measurable fun p : Input M => matResolvent (cubeInputOf p.1 p.2 Λ 1) z := by
    intro z
    refine QD.Lib.MeasurableFrame.measurable_inv (QD.Lib.MeasurableFrame.measurable_matrix fun i j => ?_)
    simp only [Matrix.sub_apply]
    exact (hH i j).sub_const _
  have hT : ∀ x y : Λ, Measurable fun p : Input M => twoRes (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₁)
      (matResolvent (cubeInputOf p.1 p.2 Λ 1) z₂) x y := by
    intro x y
    simp only [twoRes]
    exact measurable_const.mul (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
      (QD.Lib.MeasurableFrame.measurable_entry (hG z₁) _ _).mul (QD.Lib.MeasurableFrame.measurable_entry (hG z₂) _ _))
  simp only [testPairing]
  exact measurable_const.mul (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (measurable_const.mul (hT x y)).mul measurable_const)

end QD.Onelength
