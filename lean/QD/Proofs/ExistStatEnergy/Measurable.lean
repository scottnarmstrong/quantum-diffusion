module

public import QD.Lib.BranchMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix

/-!
# Measurability of countable sums and of the upper solution over a random walk

The bookkeeping which §16.3 leaves implicit: the sums over the sites and over the pairs of boxes in
`B_J` are measurable, and so is the upper solution of (5.1) when the walk matrix is random as well as the input. The
latter is unique on every sample, and its graph is closed inside an open set.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Matrix

namespace QD.ExistStatEnergy

/-- A sum over a countable index set of measurable functions, `0` where infinitely many terms do not vanish, is measurable. -/
lemma measurable_finsum_countable {α ι : Type*} [MeasurableSpace α] [Countable ι] {f : ι → α → ℝ}
    (hf : ∀ i, Measurable (f i)) : Measurable fun a => ∑ᶠ i, f i a := by
  classical
  set A : Set α := {a | (Function.support fun i => f i a).Finite}
  have hA : MeasurableSet A := by
    have e : A = ⋃ t : Finset ι, ⋂ i, ⋂ (_ : i ∉ t), {a | f i a = 0} := by
      ext a
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨h.toFinset, fun i hi => by simpa using hi⟩
      · rintro ⟨t, ht⟩
        refine t.finite_toSet.subset fun i hi => ?_
        by_contra hit
        exact hi (ht i hit)
    rw [e]
    exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      hf i (measurableSet_singleton 0)
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun s => A.indicator fun a => ∑ i ∈ s, f i a)
    (fun s => (Finset.measurable_sum s fun i _ => hf i).indicator hA) (tendsto_pi_nhds.2 fun a => ?_)
  by_cases ha : a ∈ A
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ha.toFinset] with s hs
    rw [indicator_of_mem ha]
    exact finsum_eq_sum_of_support_subset _ fun i hi => hs (ha.mem_toFinset.2 hi)
  · have h0 : (∑ᶠ i, f i a) = 0 := finsum_of_infinite_support ha
    simp only [indicator_of_notMem ha, h0]
    exact tendsto_const_nhds

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The upper solution over a random walk is measurable**: if on every sample `g a` is the only upper solution for the walk
`S a` and the input `H a`, and `S`, `H` are measurable, then `g` is measurable. -/
lemma measurable_upper {α : Type*} [MeasurableSpace α] {s : ℝ} {z : ℂ} {S : α → Matrix Λ Λ ℝ}
    {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : α → Λ → ℂ} (hS : ∀ x y, Measurable fun a => S a x y)
    (hH : ∀ p q, Measurable fun a => H a p q) (hg : ∀ a, IsUpperSolution (H a) (S a) s z (g a))
    (huniq : ∀ a g', IsUpperSolution (H a) (S a) s z g' → g' = g a) : Measurable g := by
  refine measurable_of_isOpen fun O hO => ?_
  let X := (Λ → Λ → ℝ) × ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ → ℂ))
  let arg : X → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun p => shiftedArg (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2
  have harg : Continuous arg := by
    have h1 : Continuous fun p : X => (Matrix.of p.2.1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
      continuous_fst.comp continuous_snd
    have h2 : Continuous fun p : X => (cplx (Matrix.of p.1) : Matrix Λ Λ ℂ) :=
      (show Continuous fun p : X => (Matrix.of p.1 : Matrix Λ Λ ℝ) from continuous_fst).matrix_map
        Complex.continuous_ofReal
    have h3 : Continuous fun p : X => (orbDiag (cplx (Matrix.of p.1) *ᵥ p.2.2) :
        Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
      have h4 : Continuous fun p : X => cplx (Matrix.of p.1) *ᵥ p.2.2 :=
        h2.matrix_mulVec (continuous_snd.comp continuous_snd)
      exact Continuous.matrix_diagonal (continuous_pi fun q => (continuous_apply q.1).comp h4)
    exact (h1.sub continuous_const).sub (Continuous.const_smul h3 (((1 - s : ℝ)) : ℂ))
  let V : Set X := {p | IsUnit (arg p)} ∩ {p | p.2.2 ∈ O}
  let A : Set X := {p | IsUpperSolution (Matrix.of p.2.1) (Matrix.of p.1) s z p.2.2 ∧ p.2.2 ∈ O}
  have hV : IsOpen V := by
    refine IsOpen.inter ?_ (hO.preimage (continuous_snd.comp continuous_snd))
    have e : {p | IsUnit (arg p)} = (fun p => (arg p).det) ⁻¹' {0}ᶜ := by
      ext p
      rw [mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rfl
    rw [e]
    exact isOpen_compl_singleton.preimage harg.matrix_det
  let π : X → (Λ → Λ → ℝ) × (Λ × Fin M → Λ × Fin M → ℂ) := fun p => (p.1, p.2.1)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hA : MeasurableSet (π '' A) := by
    refine QD.Lib.BranchMeasurable.measurableSet_image_of_seqClosed hV (fun p hp => ⟨hp.1.2.1.1, hp.2⟩) ?_ hπ
    intro x p hx hxp hpV
    refine ⟨⟨(hx 0).1.1, ⟨hpV.1, fun y => ?_⟩, fun y => ?_⟩, hpV.2⟩
    · have hinv : ContinuousAt (fun q => (arg q)⁻¹) p := by
        have hdet : (arg p).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hpV.1).ne_zero
        refine (continuousAt_matrix_inv _ ?_).comp harg.continuousAt
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet
      have htr : ContinuousAt (fun q => siteTrace ((arg q)⁻¹) y) p := by
        have hc : Continuous fun G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ => siteTrace G y := by
          unfold siteTrace
          exact continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_id.matrix_elem _ _))
        exact hc.continuousAt.comp hinv
      have hgy : Continuous fun q : X => q.2.2 y := (continuous_apply y).comp (continuous_snd.comp continuous_snd)
      exact tendsto_nhds_unique ((hgy.tendsto p).comp hxp)
        ((htr.tendsto.comp hxp).congr fun k => ((hx k).1.2.1.2 y).symm)
    · have hgy : Continuous fun q : X => (q.2.2 y).im :=
        Complex.continuous_im.comp ((continuous_apply y).comp (continuous_snd.comp continuous_snd))
      exact ge_of_tendsto' ((hgy.tendsto p).comp hxp) fun k => (hx k).1.2.2 y
  have hφ : Measurable fun a => ((Matrix.of.symm (S a) : Λ → Λ → ℝ),
      (Matrix.of.symm (H a) : Λ × Fin M → Λ × Fin M → ℂ)) :=
    (Measurable.of_eval fun x => Measurable.of_eval fun y => hS x y).prodMk
      (Measurable.of_eval fun p => Measurable.of_eval fun q => hH p q)
  refine (hφ hA).congr ?_
  ext a
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨p, ⟨hp, hpO⟩, hpe⟩
    have e1 : Matrix.of p.1 = S a := congrArg (fun q => Matrix.of q.1) hpe
    have e2 : Matrix.of p.2.1 = H a := congrArg (fun q => Matrix.of q.2) hpe
    rw [e1, e2] at hp
    rwa [huniq a _ hp] at hpO
  · intro h
    exact ⟨(Matrix.of.symm (S a), (Matrix.of.symm (H a), g a)), ⟨hg a, h⟩, rfl⟩

end QD.ExistStatEnergy
