module

public import QD.Proofs.ItoIntegralExists.Dyadic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Progressive versions of almost surely continuous processes

The filtration is not assumed complete, so an adapted process with almost surely continuous paths need not be progressive.
`progVersion X t ω = limsup_n X n (⌊2ⁿ t⌋ / 2ⁿ) ω` is progressive whenever every `X n` is adapted (each sampled process is
a step function of time with adapted values), and it equals `Z t ω` for every `t` at each `ω` where `X n · ω` converges
locally uniformly to a continuous path `Z · ω`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.ItoIntegralExists

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The progressive version: `limsup` of the sampled values at the dyadic floors. -/
noncomputable def progVersion (X : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun n ↦ X n (dyadicFloor n t) ω) atTop

theorem measurable_coe_dyadicFloor_index (n : ℕ) (i : ℝ≥0) :
    Measurable fun p : Set.Iic i ↦ ⌊(2 ^ n : ℝ) * ((p : ℝ≥0) : ℝ)⌋₊ :=
  (measurable_const.mul (measurable_subtype_coe.coe_nnreal_real)).nat_floor

/-- The process sampled at the level-`n` dyadic floors is measurable on `Iic i × Ω` once its values at the grid points up
to `i` are (stated for an arbitrary σ-algebra `m` on `Ω`). -/
theorem measurable_sampled_aux {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} (n : ℕ) (i : ℝ≥0)
    (hY : ∀ k, dyadicGrid n k ≤ i → Measurable (Y (dyadicGrid n k))) :
    Measurable fun p : Set.Iic i × Ω ↦ Y (dyadicFloor n p.1) p.2 := by
  let g : ℕ × Ω → ℝ := fun q ↦ if dyadicGrid n q.1 ≤ i then Y (dyadicGrid n q.1) q.2 else 0
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right fun k ↦ ?_
    by_cases hk : dyadicGrid n k ≤ i
    · simp only [g, hk, ite_true]
      exact hY k hk
    · simp only [g, hk, ite_false]
      exact measurable_const
  have hmap : Measurable fun p : Set.Iic i × Ω ↦ (⌊(2 ^ n : ℝ) * ((p.1 : ℝ≥0) : ℝ)⌋₊, p.2) :=
    ((measurable_coe_dyadicFloor_index n i).comp measurable_fst).prodMk measurable_snd
  have heq : (fun p : Set.Iic i × Ω ↦ Y (dyadicFloor n p.1) p.2) = g ∘ fun p : Set.Iic i × Ω ↦
      (⌊(2 ^ n : ℝ) * ((p.1 : ℝ≥0) : ℝ)⌋₊, p.2) := by
    funext p
    have hle : dyadicGrid n ⌊(2 ^ n : ℝ) * ((p.1 : ℝ≥0) : ℝ)⌋₊ ≤ i :=
      (dyadicFloor_le n p.1).trans p.1.2
    simp only [Function.comp_apply, g, hle, ite_true]
    rfl
  rw [heq]
  exact hg.comp hmap

theorem measurable_limsup_sampled_aux {m : MeasurableSpace Ω} {X : ℕ → ℝ≥0 → Ω → ℝ} (i : ℝ≥0)
    (hX : ∀ n k, dyadicGrid n k ≤ i → Measurable (X n (dyadicGrid n k))) :
    Measurable fun p : Set.Iic i × Ω ↦ progVersion X p.1 p.2 :=
  Measurable.limsup fun n ↦ measurable_sampled_aux n i (hX n)

/-- The progressive version of a sequence of adapted processes is progressive. -/
theorem isStronglyProgressive_progVersion {ℱ : Filtration ℝ≥0 mΩ} {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n, StronglyAdapted ℱ (X n)) : IsStronglyProgressive ℱ (progVersion X) := fun i ↦
  (measurable_limsup_sampled_aux (m := ℱ i) i fun n _ hk ↦
    ((hX n _).mono (ℱ.mono hk)).measurable).stronglyMeasurable

/-- At a sample point where `X n` converges locally uniformly to a continuous path, the progressive version is that path. -/
theorem progVersion_eq_of_tendstoUniformlyOn {X : ℕ → ℝ≥0 → Ω → ℝ} {Z : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hconv : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t ↦ X n t ω) (fun t ↦ Z t ω) atTop (Set.Iic T))
    (hcont : Continuous fun t ↦ Z t ω) (t : ℝ≥0) : progVersion X t ω = Z t ω := by
  have hg : Tendsto (fun n ↦ dyadicFloor n t) atTop (𝓝[Set.Iic t] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicFloor t)
      (Eventually.of_forall fun n ↦ Set.mem_Iic.mpr (dyadicFloor_le n t))
  exact ((hconv t).tendsto_comp hcont.continuousWithinAt hg).limsup_eq

/-- At a sample point with a continuous path, the progressive version of a single process is that process. -/
theorem progVersion_const_eq {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    progVersion (fun _ ↦ X) t ω = X t ω :=
  ((hcont.tendsto t).comp (tendsto_dyadicFloor t)).limsup_eq

/-- An adapted process with almost surely continuous paths has a progressive version, indistinguishable from it. -/
theorem exists_progressive_version {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsStronglyProgressive ℱ Y ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω :=
  ⟨progVersion fun _ ↦ X, isStronglyProgressive_progVersion fun _ ↦ hX,
    hc.mono fun _ hω t ↦ (progVersion_const_eq hω t).symm⟩

end QD.ItoIntegralExists
