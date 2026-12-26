module

public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# Lemma 14.7: the increments after `s_{J_-}` are fresh noise

Source: ("Given the earlier matrix, condition on all later increments except the real diagonal increments
on these coordinates"). The coordinates at time `s` and the increments from `s` to time one have the product law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.M9Imaginary

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The joint law of the coordinates at time `s ≤ 1` and of the increments from `s` to `1`. -/
lemma noise_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) {s : ℝ≥0} (hs : s ≤ 1) :
    Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω) ∧
      Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω - W ι.toLattice s ω) ∧
      P.map (fun ω => (fun ι : CubeDirection Λ M => W ι.toLattice s ω,
          fun ι : CubeDirection Λ M => W ι.toLattice 1 ω - W ι.toLattice s ω)) =
        (P.map fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω).prod
          (Measure.pi fun _ : CubeDirection Λ M => gaussianReal 0 (1 - s)) := by
  obtain ⟨hP, hB, hi, hm, hind⟩ :=
    QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  have huF : Measurable[ℱ s] (fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω) :=
    @Measurable.of_eval _ _ _ (ℱ s) _ _ fun ι => hm ι s
  have hu : Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω) := huF.mono (ℱ.le s) le_rfl
  have hd : Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω - W ι.toLattice s ω) :=
    Measurable.of_eval fun ι => ((hm ι 1).mono (ℱ.le 1) le_rfl).sub ((hm ι s).mono (ℱ.le s) le_rfl)
  refine ⟨hu, hd, ?_⟩
  have hindep : IndepFun (fun ω (ι : CubeDirection Λ M) => W ι.toLattice s ω)
      (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω - W ι.toLattice s ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hind s).symm ?_) huF.comap_le
    have hφ : Measurable fun (p : CubeDirection Λ M → ℝ≥0 → ℝ) (ι : CubeDirection Λ M) => p ι (1 - s) :=
      Measurable.of_eval fun ι => (measurable_pi_apply _).comp (measurable_pi_apply ι)
    have e : (fun ω (ι : CubeDirection Λ M) => W ι.toLattice 1 ω - W ι.toLattice s ω) =
        (fun (p : CubeDirection Λ M → ℝ≥0 → ℝ) (ι : CubeDirection Λ M) => p ι (1 - s)) ∘
          fun ω (i : CubeDirection Λ M) (v : ℝ≥0) => W i.toLattice (s + v) ω - W i.toLattice s ω := by
      funext ω ι
      change W ι.toLattice 1 ω - W ι.toLattice s ω = W ι.toLattice (s + (1 - s)) ω - W ι.toLattice s ω
      rw [add_tsub_cancel_of_le hs]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  rw [(indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hd.aemeasurable).1 hindep]
  congr 1
  have h1 : iIndepFun (fun (ι : CubeDirection Λ M) ω => W ι.toLattice 1 ω - W ι.toLattice s ω) P :=
    hi.comp (fun _ (f : ℝ≥0 → ℝ) => f 1 - f s) fun _ => (measurable_pi_apply 1).sub (measurable_pi_apply s)
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun ι => (((hm ι 1).mono (ℱ.le 1) le_rfl).sub
    ((hm ι s).mono (ℱ.le s) le_rfl)).aemeasurable).1 h1).trans ?_
  refine congrArg Measure.pi (funext fun ι => ?_)
  refine ((hB ι).toIsPreBrownianReal.hasLaw_sub 1 s).map_eq.trans (congrArg _ (NNReal.eq ?_))
  rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hs]
  exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hs))

end QD.M9Imaginary
