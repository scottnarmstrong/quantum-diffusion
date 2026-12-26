module

public import QD.Defs.Observables.Laws
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Library: the bounded-Lipschitz distance between probability measures

proof of Proposition 3.8 (proof of Proposition 3.8): `d_BL` satisfies the triangle inequality, is at most
the mean distance under a coupling, does not grow under a `1`-Lipschitz map, and the distance from a mixture `∫ κ_s w(ds)` to
a law `ν` is at most a bound on the distances `d_BL(κ_s, ν)`. All measures are probability measures (for them the supremum
defining `QD.dBL` is bounded by `2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Lib.BLDistance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The supremum defining `d_BL` is bounded above (by `2`) for probability measures. -/
lemma bddAbove_dBL (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range fun f : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f} =>
      |∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν|) :=
  ⟨2, by
    rintro _ ⟨f, rfl⟩
    have hm : ∀ m : Measure X, IsProbabilityMeasure m → ‖∫ x, f.1 x ∂m‖ ≤ 1 := fun m _ =>
      (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact f.2.1 x)).trans (by simp)
    have h1 := hm μ inferInstance
    have h2 := hm ν inferInstance
    rw [Real.norm_eq_abs] at h1 h2
    change |∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν| ≤ 2
    calc |∫ x, f.1 x ∂μ - ∫ x, f.1 x ∂ν| ≤ |∫ x, f.1 x ∂μ| + |∫ x, f.1 x ∂ν| := abs_sub _ _
      _ ≤ 2 := by linarith⟩

/-- A test bounded by one with Lipschitz constant one is controlled by `d_BL`. -/
lemma le_dBL {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hL : LipschitzWith 1 f) : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ dBL μ ν :=
  le_ciSup (bddAbove_dBL μ ν) (⟨f, hf, hL⟩ : {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f})

/-- `d_BL` is at most a common bound for all tests. -/
lemma dBL_le {μ ν : Measure X} {B : ℝ}
    (h : ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) → LipschitzWith 1 f → |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ B) : dBL μ ν ≤ B := by
  have : Nonempty {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f} :=
    ⟨⟨fun _ => 0, fun _ => by simp, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩⟩
  exact ciSup_le fun f => h f.1 f.2.1 f.2.2

/-- `d_BL` is symmetric. -/
lemma dBL_comm (μ ν : Measure X) : dBL μ ν = dBL ν μ := by
  unfold dBL
  simp_rw [abs_sub_comm]

/-- **The triangle inequality** for `d_BL`. -/
lemma dBL_triangle (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    dBL μ ρ ≤ dBL μ ν + dBL ν ρ :=
  dBL_le fun f hf hL => by
    have h1 := le_dBL (μ := μ) (ν := ν) hf hL
    have h2 := le_dBL (μ := ν) (ν := ρ) hf hL
    have h3 := abs_sub_le (∫ x, f x ∂μ) (∫ x, f x ∂ν) (∫ x, f x ∂ρ)
    linarith

variable [OpensMeasurableSpace X]

/-- `d_BL` does not grow under a measurable `1`-Lipschitz map. -/
lemma dBL_map_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {g : X → Y}
    (hg : LipschitzWith 1 g) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    dBL (μ.map g) (ν.map g) ≤ dBL μ ν :=
  dBL_le fun f hf hL => by
    have hgm : Measurable g := hg.continuous.measurable
    have hfm : Measurable f := hL.continuous.measurable
    rw [integral_map hgm.aemeasurable hfm.aestronglyMeasurable, integral_map hgm.aemeasurable hfm.aestronglyMeasurable]
    have hL' : LipschitzWith 1 (f ∘ g) := by simpa using hL.comp hg
    exact le_dBL (f := f ∘ g) (fun x => hf (g x)) hL'

/-- **A coupling bounds `d_BL`**: if `π` has marginals `μ, ν` and `dist x y ≤ g(x, y)` with `g` integrable, then
`d_BL(μ, ν) ≤ ∫ g dπ`. -/
lemma dBL_le_of_coupling {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (X × X)}
    (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν) {g : X × X → ℝ} (hg : Integrable g π)
    (hdom : ∀ q : X × X, dist q.1 q.2 ≤ g q) : dBL μ ν ≤ ∫ q, g q ∂π := by
  subst h1 h2
  have hπ : IsProbabilityMeasure π := by
    constructor
    have h := measure_univ (μ := π.map Prod.fst)
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  refine dBL_le fun f hf hL => ?_
  have hfm : Measurable f := hL.continuous.measurable
  have hb : ∀ k : X × X → X, Measurable k → Integrable (fun q => f (k q)) π := fun k hk =>
    Integrable.of_bound (hfm.comp hk).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      exact hf (k q))
  rw [integral_map measurable_fst.aemeasurable hfm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable,
    ← integral_sub (hb _ measurable_fst) (hb _ measurable_snd)]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hb _ measurable_fst).sub (hb _ measurable_snd)).abs hg
    fun q => ?_)
  have h := hL.dist_le_mul q.1 q.2
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h.trans (hdom q)

/-- **A coupling with a mean square distance at most `B²` gives `d_BL ≤ B`.** -/
lemma dBL_le_of_coupling_sq {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Measure (X × X)}
    (h1 : π.map Prod.fst = μ) (h2 : π.map Prod.snd = ν) {g : X × X → ℝ} (hg : Integrable g π)
    (hdom : ∀ q : X × X, dist q.1 q.2 ^ 2 ≤ g q) {B : ℝ} (hB : 0 ≤ B) (hgB : ∫ q, g q ∂π ≤ B ^ 2) :
    dBL μ ν ≤ B := by
  have hπ : IsProbabilityMeasure π := by
    constructor
    have h := measure_univ (μ := μ)
    rwa [← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  have key : ∀ ε : ℝ, 0 < ε → dBL μ ν ≤ (B ^ 2 + ε ^ 2) / (2 * ε) := by
    intro ε hε
    have hint : Integrable (fun q => (g q + ε ^ 2) / (2 * ε)) π :=
      (hg.add (integrable_const _)).div_const _
    refine (dBL_le_of_coupling h1 h2 hint fun q => ?_).trans ?_
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (dist q.1 q.2 - ε), hdom q]
    · rw [integral_div, integral_add hg (integrable_const _), integral_const, probReal_univ, one_smul]
      gcongr
  rcases hB.eq_or_lt with h | h
  · subst h
    by_contra hlt
    push Not at hlt
    have := key (dBL μ ν) hlt
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  · have := key B h
    rwa [show (B ^ 2 + B ^ 2) / (2 * B) = B by field_simp; ring] at this

/-- **The distance from a mixture**: for a Markov kernel `κ`, a probability measure `w` and a probability measure `ν`, if
`d_BL(κ_s, ν) ≤ B` for `w`-almost every `s`, then `d_BL(∫ κ_s w(ds), ν) ≤ B`. -/
lemma dBL_comp_le {α : Type*} [MeasurableSpace α] (κ : Kernel α X) [IsMarkovKernel κ] (w : Measure α)
    [IsProbabilityMeasure w] (ν : Measure X) [IsProbabilityMeasure ν] {B : ℝ} (h : ∀ᵐ s ∂w, dBL (κ s) ν ≤ B) :
    dBL (κ ∘ₘ w) ν ≤ B :=
  dBL_le fun f hf hL => by
    have hfm : Measurable f := hL.continuous.measurable
    have hint : Integrable (fun p : α × X => f p.2) (w ⊗ₘ κ) :=
      Integrable.of_bound (hfm.comp measurable_snd).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact hf p.2)
    have hcomp : ∫ x, f x ∂(κ ∘ₘ w) = ∫ s, ∫ x, f x ∂(κ s) ∂w := by
      rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable,
        Measure.integral_compProd hint]
    have hsm : StronglyMeasurable fun s => ∫ x, f x ∂(κ s) :=
      StronglyMeasurable.integral_kernel (κ := κ) hfm.stronglyMeasurable
    have hk : Integrable (fun s => ∫ x, f x ∂(κ s)) w :=
      Integrable.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, ← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun x => ?_)).trans ?_
        · rw [Real.norm_eq_abs]
          exact hf x
        · simp)
    have hν : ∫ x, f x ∂ν = ∫ _s, ∫ x, f x ∂ν ∂w := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hcomp, hν, ← integral_sub hk (integrable_const _)]
    refine abs_integral_le_integral_abs.trans ?_
    have hB : ∫ _s, B ∂w = B := by rw [integral_const, probReal_univ, one_smul]
    rw [← hB]
    refine integral_mono_ae (hk.sub (integrable_const _)).abs (integrable_const _) ?_
    filter_upwards [h] with s hs
    exact (le_dBL (μ := κ s) (ν := ν) hf hL).trans hs

end QD.Lib.BLDistance
