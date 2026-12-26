module

public import QD.Defs.M13.Level
public import QD.Lib.AnnealedTransfer

/-!
# Proposition 18.2, piece (c): from a set of matrices to "with high probability"

proof of Proposition 18.2 and Definition 18.1. The assertion of the proposition depends on `H` only. It is
proved outside the event that `H` leaves a set `T` of matrices or that the lag event fails: the lag event holds with high
probability by `LagEventClaim`, and `P(H ∉ T)` is bounded by the transfer of `QD.Lib.AnnealedTransfer`. The model on the
product
space `Cond × Ω₁` (field independent of the Brownian family) satisfies assumption (H), so annealed inputs apply there as well.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.Rowslattice

variable {M : ℕ}

/-- **Assembly of "with high probability"**: outside the event `H ∉ T` (bounded for every model) and the failure of an
assertion `Lag` holding with high probability, the assertion `A` holds. -/
lemma holdsWHP_of_set
    {Model : ∀ M : ℕ, ∀ (Ω : Type), [MeasurableSpace Ω] → Measure Ω → (Ω → Cond) → (Ω → Mat M) → Prop}
    {A Lag : ∀ M : ℕ, ℕ → Cond → Mat M → Prop} (hLag : HoldsWHP Model Lag)
    (hT : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C₁ : ℝ, ∀ r : ℕ, C₁ ≤ r → ∃ T : Set (Mat M),
      (∀ cf h, h ∈ T → Lag M r cf h → A M r cf h) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M), Model M Ω P c H →
        P {ω | H ω ∉ T} ≤ ENNReal.ofReal (C₁ * (r : ℝ) ^ (-3 : ℝ))) :
    HoldsWHP Model A := by
  obtain ⟨M₀, hM₀⟩ := hLag
  obtain ⟨M₁, hM₁⟩ := hT
  refine ⟨max M₀ M₁, fun M hM => ?_⟩
  obtain ⟨CL, hCL⟩ := hM₀ M ((le_max_left _ _).trans hM)
  obtain ⟨C₁, hC₁⟩ := hM₁ M ((le_max_right _ _).trans hM)
  refine ⟨|C₁| + |CL|, fun Ω _ P c H hmod r hr => ?_⟩
  have hr1 : C₁ ≤ r := (le_abs_self C₁).trans (le_add_of_le_of_nonneg le_rfl (abs_nonneg _) |>.trans hr)
  have hr2 : CL ≤ r := (le_abs_self CL).trans (le_add_of_nonneg_left (abs_nonneg _) |>.trans hr)
  obtain ⟨T, himp, hbound⟩ := hC₁ r hr1
  have hsub : {ω | ¬ A M r (c ω) (H ω)} ⊆ {ω | H ω ∉ T} ∪ {ω | ¬ Lag M r (c ω) (H ω)} := by
    intro ω hω
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at k
    exact hω (himp _ _ k.1 k.2)
  have hrpos : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg r) _
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hbound Ω P c H hmod) (hCL Ω P c H hmod r hr2)).trans ?_
  have k1 : ENNReal.ofReal (C₁ * (r : ℝ) ^ (-3 : ℝ)) ≤ ENNReal.ofReal (|C₁| * (r : ℝ) ^ (-3 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hrpos)
  have k2 : ENNReal.ofReal (CL * (r : ℝ) ^ (-3 : ℝ)) ≤ ENNReal.ofReal (|CL| * (r : ℝ) ^ (-3 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hrpos)
  refine (add_le_add k1 k2).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hrpos) (mul_nonneg (abs_nonneg _) hrpos), add_mul]

/-- **The product model satisfies assumption (H)**: on `Cond × Ω₁` with `μc ⊗ P₁`, the field `Prod.fst` and the matrix
`latticeBM c W₁ 1 ω` of a Brownian family `W₁` on `Ω₁`. -/
lemma isConditionalHamiltonian_prod {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    {ℱ₁ : Filtration ℝ≥0 ‹MeasurableSpace Ω₁›} {W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ} (hW₁ : IsBrownianFamily P₁ ℱ₁ W₁)
    (μc : Measure Cond) [IsProbabilityMeasure μc] :
    IsProbabilityMeasure (μc.prod P₁) ∧ (μc.prod P₁).map Prod.fst = μc ∧
      IsConditionalHamiltonian M (μc.prod P₁) Prod.fst (fun p : Cond × Ω₁ => latticeBM p.1 W₁ 1 p.2) := by
  have : IsProbabilityMeasure P₁ := hW₁.1
  have hWm : ∀ i t, Measurable (W₁ i t) := fun i t => (hW₁.2.2.2.1 i t).mono (ℱ₁.le t) le_rfl
  have hm := QD.Lib.AnnealedTransfer.measurable_latticeBM_prod hWm 1
  have hfst : (μc.prod P₁).map Prod.fst = μc := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨inferInstance, hfst, measurable_fst, hm, fun A B hA hB => ?_⟩
  rw [hfst, Measure.prod_apply (measurable_fst hA |>.inter (hm hB)), ← lintegral_indicator hA]
  refine lintegral_congr fun cf => ?_
  by_cases hcf : cf ∈ A
  · rw [Set.indicator_of_mem hcf, QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW₁ cf,
      Measure.map_apply (QD.Lib.AnnealedTransfer.measurable_latticeBM_section hWm 1 cf) hB]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun k => k.2, fun k => ⟨hcf, k⟩⟩
  · rw [Set.indicator_of_notMem hcf]
    convert measure_empty (μ := P₁)
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun k => absurd k hcf


/-- The sectionwise data of piece (c) at one scale, on a product space `Cond × Ω₁`: a measurable set `T` of matrices, an
annealed bad set `R` of the product, fixed-field bad sets `bad c ⊆ Ω₁` (almost every field), the realization in `T` outside
them, and the total bound `C r⁻³`. -/
def CoreAt (M : ℕ) {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ)
    (μc : Measure Cond) (C : ℝ) (r : ℕ) (T : Set (Mat M)) : Prop :=
  MeasurableSet T ∧ ∃ (R : Set (Cond × Ω₁)) (bad : Cond → Set Ω₁) (a b : ℝ),
    (μc.prod P₁) R ≤ ENNReal.ofReal a ∧ (∀ᵐ cf ∂μc, P₁ (bad cf) ≤ ENNReal.ofReal b) ∧ 0 ≤ a ∧ 0 ≤ b ∧
    a + b ≤ C * (r : ℝ) ^ (-3 : ℝ) ∧ ∀ cf ω, (cf, ω) ∉ R → ω ∉ bad cf → latticeBM cf W₁ 1 ω ∈ T

/-- **Piece (c)**: the assertion holds with high probability under assumption (H) for the law `μc`, given the lag assertion
with high probability and, on every product space carrying an independent Brownian family, the sectionwise data `CoreAt` of a set
`T` on which the lag assertion implies the assertion. -/
lemma holdsWHP_of_core {μc : Measure Cond} [IsProbabilityMeasure μc] {A Lag : ∀ M : ℕ, ℕ → Cond → Mat M → Prop}
    (hLag : HoldsWHP (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H) Lag)
    (hcore : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C₁ : ℝ,
      ∀ (Ω₁ : Type) (mΩ₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (ℱ₁ : Filtration ℝ≥0 mΩ₁)
        (W₁ : LatticeDirection M → ℝ≥0 → Ω₁ → ℝ) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Cond × Ω₁))),
        IsBrownianFamily P₁ ℱ₁ W₁ → IsBrownianFamily (μc.prod P₁) ℱ (fun i t ω => W₁ i t ω.2) →
        Measurable[ℱ 0] (Prod.fst : Cond × Ω₁ → Cond) →
        ∀ r : ℕ, C₁ ≤ r → ∃ T : Set (Mat M), CoreAt M P₁ W₁ μc C₁ r T ∧ ∀ cf h, h ∈ T → Lag M r cf h → A M r cf h) :
    HoldsWHP (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧ IsConditionalHamiltonian M P c' H) A := by
  refine holdsWHP_of_set hLag ?_
  obtain ⟨M₁, hM₁⟩ := hcore
  refine ⟨M₁, fun M hM => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hM₁ M hM
  obtain ⟨Ω₁, mΩ₁, P₁, ℱ₁, W₁, ℱ, hW₁, -, hW, hX⟩ :=
    QD.Lib.BrownianProd.exists_brownian_prod_of μc (LatticeDirection M)
  refine ⟨C₁, fun r hr => ?_⟩
  obtain ⟨T, ⟨hTm, R, bad, a, b, hR, hbad, ha, hb, hab, hgood⟩, himp⟩ := hC₁ Ω₁ mΩ₁ P₁ ℱ₁ W₁ ℱ hW₁ hW hX r hr
  refine ⟨T, himp, fun Ω _ P c H hmod => ?_⟩
  refine (QD.Lib.AnnealedTransfer.measure_not_mem_le hW₁ hTm hR hbad hgood hmod.2.2 hmod.2.1).trans ?_
  rw [← ENNReal.ofReal_add ha hb]
  exact ENNReal.ofReal_le_ofReal hab

end QD.Rowslattice
