module

public import QD.Lib.AnnealedLaw
public import QD.Lib.BrownianProd

/-!
# Library: annealed bounds from fixed-field bounds and one annealed bound on a product space

proof of Proposition 3.4 ("Integrating the conditional statements over the law of `c`"). Let `T` be a measurable set of
matrices. On a product space `Cond × Ω₁` carrying the law `μc` of the field and a family `W₁` of paths on `Ω₁`, suppose the
realization `latticeBM c W₁ 1 ω` lies in `T` outside a set `R` of the product (an annealed bad event, of small outer measure)
and outside a set `bad c ⊆ Ω₁` of small outer measure for almost every field `c` (the fixed-field bad events). Then for every
probability space carrying `(c, H)` with assumption (H) and `c` of law `μc`, `P(H ∉ T)` is at most the sum of the two bounds.
The measurability the paper leaves implicit is that of `T` only: the bad sets need not be measurable.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.Lib.AnnealedTransfer

variable {M : ℕ}

/-- The realization at time `s` is the lattice matrix of the values of the paths at time `s`. -/
lemma latticeBM_eq_noiseMatrix {Ω₁ : Type*} (c : Cond) (W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ) (s : ℝ≥0) (ω : Ω₁) :
    latticeBM c W₁ s ω = QD.Lib.LatticeNoise.noiseMatrix c (fun ι => W₁ ι s ω) :=
  rfl

lemma measurable_noiseMatrix_comp {Ω₁ : Type*} [MeasurableSpace Ω₁] {f : Ω₁ → Cond × (LatticeDirection M → ℝ)}
    (hf : Measurable f) : Measurable fun p => QD.Lib.LatticeNoise.noiseMatrix (f p).1 (f p).2 :=
  (QD.Lib.LatticeNoise.measurable_noiseMatrix (M := M)).comp hf

/-- The realization `latticeBM c W s ω` is jointly measurable in the field and the sample. -/
lemma measurable_latticeBM_prod {Ω₁ : Type*} [MeasurableSpace Ω₁] {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : ∀ i t, Measurable (W₁ i t)) (s : ℝ≥0) :
    Measurable fun p : Cond × Ω₁ => latticeBM p.1 W₁ s p.2 := by
  have e : (fun p : Cond × Ω₁ => latticeBM p.1 W₁ s p.2) =
      fun p => QD.Lib.LatticeNoise.noiseMatrix p.1 (fun ι => W₁ ι s p.2) :=
    funext fun p => latticeBM_eq_noiseMatrix p.1 W₁ s p.2
  rw [e]
  exact measurable_noiseMatrix_comp (f := fun p : Cond × Ω₁ => ((p.1, fun ι => W₁ ι s p.2) : Cond × (LatticeDirection M → ℝ)))
    (measurable_fst.prodMk (measurable_pi_iff.2 fun ι => (hW₁ ι s).comp measurable_snd))

/-- The realization `latticeBM c W s ·` at a fixed field is measurable. -/
lemma measurable_latticeBM_section {Ω₁ : Type*} [MeasurableSpace Ω₁] {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : ∀ i t, Measurable (W₁ i t)) (s : ℝ≥0) (cf : Cond) : Measurable fun ω => latticeBM cf W₁ s ω := by
  have e : (fun ω => latticeBM cf W₁ s ω) = fun ω => QD.Lib.LatticeNoise.noiseMatrix cf (fun ι => W₁ ι s ω) :=
    funext fun ω => latticeBM_eq_noiseMatrix cf W₁ s ω
  rw [e]
  exact (QD.Lib.LatticeNoise.measurable_noiseMatrix_right cf).comp (measurable_pi_iff.2 fun ι => hW₁ ι s)

/-- **The transfer**: `P(H ∉ T) ≤ a + b` from an annealed bad set of outer measure `≤ a` on the product and fixed-field bad
sets of outer measure `≤ b`. -/
lemma measure_not_mem_le {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›}
    {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ} (hW₁ : IsBrownianFamily P₁ ℱ₁ W₁) {μc : Measure Cond}
    [IsProbabilityMeasure μc] {T : Set (Mat M)} (hT : MeasurableSet T) {R : Set (Cond × Ω₁)} {bad : Cond → Set Ω₁}
    {a b : ℝ≥0∞} (hR : (μc.prod P₁) R ≤ a) (hbad : ∀ᵐ cf ∂μc, P₁ (bad cf) ≤ b)
    (hgood : ∀ cf ω, (cf, ω) ∉ R → ω ∉ bad cf → latticeBM cf W₁ 1 ω ∈ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Cond} {H : Ω → Mat M}
    (hH : IsConditionalHamiltonian M P c H) (hc : P.map c = μc) :
    P {ω | H ω ∉ T} ≤ a + b := by
  have : IsProbabilityMeasure P₁ := hW₁.1
  have hWm : ∀ i t, Measurable (W₁ i t) := fun i t => (hW₁.2.2.2.1 i t).mono (ℱ₁.le t) le_rfl
  have hm := measurable_latticeBM_prod hWm 1
  obtain ⟨X, hX⟩ : ∃ X : Set (Cond × Ω₁), X = (fun p : Cond × Ω₁ => latticeBM p.1 W₁ 1 p.2) ⁻¹' Tᶜ := ⟨_, rfl⟩
  have hXm : MeasurableSet X := hX ▸ hm hT.compl
  have hsec : ∀ cf, Prod.mk cf ⁻¹' X = (fun ω => latticeBM cf W₁ 1 ω) ⁻¹' Tᶜ := fun cf => by
    rw [hX]
    rfl
  have e1 : P {ω | H ω ∉ T} = (μc.prod P₁) X := by
    change P (H ⁻¹' Tᶜ) = _
    rw [QD.Lib.AnnealedLaw.measure_preimage_eq_mixture hH hT.compl, hc, Measure.prod_apply hXm]
    refine lintegral_congr fun cf => ?_
    rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW₁ cf,
      Measure.map_apply (measurable_latticeBM_section hWm 1 cf) hT.compl, hsec]
  set R' := toMeasurable (μc.prod P₁) R
  have hsub : X ⊆ R' ∪ (X \ R') := fun p hp => by
    by_cases h : p ∈ R'
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩
  have h2 : (μc.prod P₁) (X \ R') ≤ b := by
    rw [Measure.prod_apply (hXm.diff (measurableSet_toMeasurable _ _))]
    refine (lintegral_mono_ae (hbad.mono fun cf hcf => ?_)).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    refine (measure_mono fun ω hω => ?_).trans hcf
    obtain ⟨h1, h2⟩ := hω
    have h1' : ω ∈ Prod.mk cf ⁻¹' X := h1
    rw [hsec] at h1'
    by_contra hb
    exact h1' (hgood cf ω (fun k => h2 (subset_toMeasurable _ _ k)) hb)
  rw [e1]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ h2))
  rw [measure_toMeasurable]
  exact hR

end QD.Lib.AnnealedTransfer
