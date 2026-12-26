module

/-
Adapted from DirectedLandscapeDOV (scottnarmstrong/KPZ-directed-landscape, contrib/DirectedLandscapeDOV,
commit 8161c07f773f84cf28ac802f5cd94ade7542357f), file
`PathLaws/Measure/FiniteEvaluationExt.lean`;
contributed by Chris Janjigian. Licensed under the Apache License, Version 2.0 (see that repository's LICENSE).
Changes: module and namespace renamed into `QD.Lib.Wiener`.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Topology.Sequences
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.DenseEmbedding

/-! Evaluation criteria for continuous-path measurability and equality in law. -/

@[expose] public section

open MeasureTheory Filter

namespace QD.Lib.Wiener

/-- Finite evaluation laws on a dense set determine a finite continuous-path measure.
This is the evaluation uniqueness step used in `prop:polyexist`. -/
theorem eq_of_finset_eval_map_eq_on_dense
    {I S : Type*} [TopologicalSpace I] [LocallyCompactSpace I]
    [SecondCountableTopology I] [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (μ ν : Measure C(I, S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : Set I)
    (hD : Dense D)
    (h : ∀ F : Finset ↥D, μ.map (fun f (u : F) => f u.1.1) =
      ν.map (fun f (u : F) => f u.1.1)) : μ = ν := by
  let e : C(I, S) → (D → S) := fun f u => f u.1
  have he : Measurable e := .of_eval fun u => ContinuousMap.measurable_eval u.1
  -- Recover every evaluation as a sequential limit of evaluations on D.
  have hcomap : (MeasurableSpace.pi : MeasurableSpace (D → S)).comap e =
      (inferInstance : MeasurableSpace C(I, S)) := by
    apply le_antisymm he.comap_le
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    apply measurable_iff_comap_le.mp
    let : MeasurableSpace C(I, S) := MeasurableSpace.comap e MeasurableSpace.pi
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.mp (hD x)
    apply measurable_of_tendsto_metrizable
      (f := fun n (f : C(I, S)) => f (u n))
    · intro n
      exact (measurable_pi_apply (⟨u n, huD n⟩ : D)).comp (comap_measurable e)
    · exact tendsto_pi_nhds.mpr fun f => f.continuous.continuousAt.tendsto.comp hu
  -- Projective uniqueness includes the empty marginal and hence the total mass.
  let P : (F : Finset D) → Measure (F → S) :=
    fun F => μ.map (fun f (u : F) => f u.1.1)
  have hμ : IsProjectiveLimit (μ.map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) he]
    rfl
  have hν : IsProjectiveLimit (ν.map e) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) he]
    exact (h F).symm
  have hmap := hμ.unique hν
  -- Pull equality back through the evaluation-generated sigma-algebra.
  apply Measure.ext
  intro A hA
  have hAc : MeasurableSet[MeasurableSpace.comap e MeasurableSpace.pi] A :=
    hcomap.symm ▸ hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  rw [← Measure.map_apply he hB, ← Measure.map_apply he hB, hmap]

end QD.Lib.Wiener
