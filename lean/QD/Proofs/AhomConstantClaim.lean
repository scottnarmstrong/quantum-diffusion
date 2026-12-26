module

public import QD.Statements.P1.AhomConstantClaim
public import QD.Statements.Background.AhomExists
public import QD.Defs.Model.Examples

/-!
# Claim `AhomConstantClaim`: constant conductances give Wegner's model and `ā = κ Id_3`

Paper: §4.

* Constant conductances `κ ∈ (0, 1/12]` satisfy (C1)–(C3) with `c_* = κ` for every range `R ≥ 1`: the law is a point mass,
  so it is stationary and every two functions of it are independent.
* With the constant field `c ≡ κ`, assumption (H) says exactly that `H` has the law `hamLaw M (constCond κ)`, i.e. (1.1):
  the joint law `P(c ∈ A, H ∈ B)` is `P(H ∈ B)` or `0` according as `κ ∈ A`.
* The stationary gradients of a point mass vanish, so `ā = κ Id_3` (`QD.ModelExamples.const_isHomogenizedMatrix`).
-/

@[expose] public section

open MeasureTheory

namespace QD.AhomConstantClaim

/-- Constant conductances satisfy (C1)–(C3) with `c_* = κ` for every range of dependence `R ≥ 1`. -/
theorem const_isAdmissibleLaw_of_le {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 12) {R : ℕ} (hR : 1 ≤ R) :
    IsAdmissibleLaw (Measure.dirac (constCond κ)) κ R :=
  ⟨inferInstance, h0, h1, hR, ModelExamples.const_isStationary κ, ModelExamples.const_hasFiniteRange κ R,
    ModelExamples.const_isElliptic h1⟩

/-- The law of the constant field `κ` on a probability space is the point mass at `κ`. -/
theorem map_const_eq_dirac (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    P.map (fun _ : Ω => constCond κ) = Measure.dirac (constCond κ) := by
  rw [Measure.map_const, measure_univ, one_smul]

/-- With the constant field `κ`, assumption (H) is Wegner's law (1.1). -/
theorem isWegnerHamiltonian_iff (κ : ℝ) (M : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → Mat M) :
    IsWegnerHamiltonian κ M P H ↔ IsConditionalHamiltonian M P (fun _ : Ω => constCond κ) H := by
  classical
  constructor
  · rintro ⟨hH, hlaw⟩
    refine ⟨measurable_const, hH, fun A B _ hB => ?_⟩
    rw [map_const_eq_dirac, restrict_dirac]
    by_cases h : constCond κ ∈ A
    · simp only [h, Set.preimage_const_of_mem, Set.univ_inter, ite_true, lintegral_dirac]
      rw [← Measure.map_apply hH hB, hlaw]
    · simp [h]
  · rintro ⟨-, hH, hjoint⟩
    refine ⟨hH, Measure.ext fun B hB => ?_⟩
    have h := hjoint Set.univ B MeasurableSet.univ hB
    rw [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ, map_const_eq_dirac, lintegral_dirac] at h
    rw [Measure.map_apply hH hB, h]

theorem proof : QD.AhomExists.Stmt → QD.AhomConstantClaim.Stmt := by
  intro _ κ h0 h1
  refine ⟨fun R hR => const_isAdmissibleLaw_of_le h0 h1 hR, fun M Ω _ P _ H => ?_,
    ModelExamples.const_isHomogenizedMatrix κ⟩
  rw [isWegnerHamiltonian_iff]
  exact ⟨fun h => ⟨map_const_eq_dirac κ P, h⟩, fun h => h.2⟩

end QD.AhomConstantClaim
