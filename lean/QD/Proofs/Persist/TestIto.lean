module

public import QD.Proofs.Persist.ItoParam
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.ItoTools
public import QD.Defs.M2.Ito

/-!
# Persistence: Itô's formula for a test of the resolvent on a piece

Proposition 8.11, §8.5 ((8.24)) and Lemma 8.20 (inputs). On a piece `[a, b]`, Lemma 6.1
(`QD.Persist.piece_ito`) gives `G_t = G_a + NG_t - NG_a + ∫_a^t 𝒲` on the live times `a ≤ t ≤ min(σ, b)`, where `NG` is the Itô
integral of the noise coefficients `G'_ι = QD.resolventNoise` and `G` is the resolvent of progressive versions of the input and
the trace field. A test is `φ(ori G, p)`, with `ori` the identity or the adjoint (the two orientations of the tests, ℝ-linear)
and a parameter `p` known at `a`; Itô's formula (`QD.Persist.ito_param`) gives its noise `fderiv φ (ori G'_ι, 0)` and its drift
`fderiv φ (ori 𝒲, 0) + ½ ∑_ι fderiv² φ (ori G'_ι, 0) (ori G'_ι, 0)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The orientation of a test: the matrix or its adjoint. -/
def ori (adj : Bool) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if adj then Zᴴ else Z

/-- The orientation, as an ℝ-linear map to the entry functions. -/
def oriL (adj : Bool) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ →ₗ[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) where
  toFun Z := Matrix.of.symm (ori adj Z)
  map_add' Z Z' := by
    cases adj <;> simp only [ori, Matrix.conjTranspose_add, Bool.false_eq_true, ite_false, ite_true] <;> rfl
  map_smul' r Z := by
    cases adj
    · rfl
    · funext i j
      simp [ori, Matrix.conjTranspose_apply]

/-- The orientation map, unfolded. -/
lemma oriL_apply (adj : Bool) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    oriL adj Z = Matrix.of.symm (if adj then Zᴴ else Z) := by
  simp only [oriL, ori, LinearMap.coe_mk, AddHom.coe_mk]

lemma continuous_ori (adj : Bool) : Continuous (ori (Λ := Λ) (M := M) adj) := by
  cases adj
  · exact continuous_id
  · exact continuous_id.matrix_conjTranspose

/-- The oriented resolvent of progressive versions of the input and the trace field is progressive. -/
lemma isStronglyProgressive_oriResolvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₀ : IsStronglyProgressive ℱ g₀) (adj : Bool)
    (S : Matrix Λ Λ ℝ) (z : ℂ) :
    IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (ori adj (shiftedResolvent (H₀ t ω) S t z (g₀ t ω)))) := by
  intro i
  let F : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) → ((Λ × Fin M) → (Λ × Fin M) → ℂ) := fun q =>
    Matrix.of.symm (ori adj (shiftedArg (Matrix.of q.1) S q.2.1 z q.2.2)⁻¹)
  have h1 : Continuous fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) =>
      shiftedArg (Matrix.of q.1) S q.2.1 z q.2.2 :=
    (continuous_shiftedArg S z).comp (continuous_id (X := Matrix (Λ × Fin M) (Λ × Fin M) ℂ × ℝ × (Λ → ℂ)))
  have h2 : Measurable fun q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × ℝ × (Λ → ℂ) =>
      (shiftedArg (Matrix.of q.1) S q.2.1 z q.2.2)⁻¹ :=
    QD.Lib.ItoTools.measurable_matinv h1.measurable
  have hF : Measurable F := (continuous_ori adj).measurable.comp h2
  have hin : @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (ℱ i)) fun q : Set.Iic i × Ω =>
      (Matrix.of.symm (H₀ q.1 q.2), ((q.1 : ℝ≥0) : ℝ), g₀ q.1 q.2) :=
    (hH₀ i).prodMk (((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hg₀ i))
  exact (hF.comp hin.measurable).stronglyMeasurable

/-- The oriented resolvent of progressive versions, through `oriL`, is progressive. -/
lemma isStronglyProgressive_oriL {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₀ : IsStronglyProgressive ℱ g₀) (adj : Bool)
    (S : Matrix Λ Λ ℝ) (z : ℂ) :
    IsStronglyProgressive ℱ (fun t ω => oriL adj (shiftedResolvent (H₀ t ω) S t z (g₀ t ω))) :=
  isStronglyProgressive_oriResolvent hH₀ hg₀ adj S z

/-- The orientation on the entry functions, as a continuous ℝ-linear map. -/
noncomputable def oriE (adj : Bool) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => oriL (Λ := Λ) (M := M) adj (Matrix.of Z)
      map_add' := fun Z Z' => (oriL adj).map_add (Matrix.of Z) (Matrix.of Z')
      map_smul' := fun r Z => (oriL adj).map_smul r (Matrix.of Z) }

lemma oriE_apply (adj : Bool) (Z : (Λ × Fin M) → (Λ × Fin M) → ℂ) : oriE adj Z = oriL adj (Matrix.of Z) := by
  unfold oriE
  rfl

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- **Itô's formula for a test of the resolvent on a piece** (a real test, or the vector-valued linear image of the
Schatten test). -/
theorem test_ito (hIto : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice))
    {S : Matrix Λ Λ ℝ} {z : ℂ} {a b : ℝ≥0} (ha0 : 0 < a) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    {H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₀ : IsStronglyProgressive ℱ g₀)
    {NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (adj : Bool)
    {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set (((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm)} {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → F}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) {p : Ω → Pm} (hp : @StronglyMeasurable _ _ _ (ℱ a) p) :
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H₀ t ω) S t z (g₀ t ω)
    let live : ℝ≥0 → Ω → Prop := fun t ω => a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω
    let X : ℝ≥0 → Ω → ((Λ × Fin M) → (Λ × Fin M) → ℂ) := fun t ω => oriL adj (G t ω)
    IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
      (fun ι s ω => {ω' | live s ω'}.indicator (fun ω' => resolventNoise S s (G s ω') ι) ω) NG →
    (∀ᵐ ω ∂P, ∀ t, live t ω →
      IntervalIntegrable (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω))) volume a t ∧
      G t ω = G a ω + (NG t ω - NG a ω) +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (G s ω))) a t)) →
    (∀ᵐ ω ∂P, ∀ t, live t ω → (X t ω, p ω) ∈ U) →
    ∃ N : ℝ≥0 → Ω → F,
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι s ω => {ω' | live s ω'}.indicator
          (fun ω' => fderiv ℝ φ (X s ω', p ω') (oriL adj (resolventNoise S s (G s ω') ι), 0)) ω) N ∧
      ∀ᵐ ω ∂P, ∀ t, live t ω →
        φ (X t ω, p ω) = φ (X a ω, p ω) + N t ω +
          timeIntegral (fun s => fderiv ℝ φ (X s ω, p ω) (oriL adj (resolventDrift S s (G s ω)), 0) +
            (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ φ) (X s ω, p ω) (oriL adj (resolventNoise S s (G s ω) ι), 0)
              (oriL adj (resolventNoise S s (G s ω) ι), 0)) a t := by
  intro G live X hNG hform hmem
  let τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (b : WithTop ℝ≥0)
  have hτ : IsStoppingTime ℱ τ := hσ.min_const b
  have hlive : ∀ s ω, (a ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω) ↔ live s ω := by
    intro s ω
    simp only [τ, live, le_min_iff, WithTop.coe_le_coe]
    tauto
  have hX : IsStronglyProgressive ℱ X := isStronglyProgressive_oriResolvent hH₀ hg₀ adj S z
  have hN0 := QD.Lib.Ito.isItoIntegral_linearMap hNG (oriL adj)
  let D : ℝ≥0 → Ω → ((Λ × Fin M) → (Λ × Fin M) → ℂ) := fun s ω =>
    {ω' | live s ω'}.indicator (fun ω' => oriL adj (resolventDrift S s (G s ω'))) ω
  -- the live times of a real time
  have hreal : ∀ ω (s : ℝ) (T : ℝ≥0), (T : WithTop ℝ≥0) = τ ω →
      (live s.toNNReal ω ↔ s ∈ Icc (a : ℝ) T) := by
    intro ω s T hT
    rw [← hlive, ← hT, WithTop.coe_le_coe]
    constructor
    · rintro ⟨h1, h2⟩
      have hs0 : (0 : ℝ) ≤ s := by
        by_contra hneg
        push Not at hneg
        have : s.toNNReal = 0 := Real.toNNReal_of_nonpos hneg.le
        rw [this] at h1
        exact (lt_irrefl _ (ha0.trans_le h1))
      refine ⟨?_, ?_⟩
      · rw [← Real.coe_toNNReal _ hs0]; exact NNReal.coe_le_coe.2 h1
      · rw [← Real.coe_toNNReal _ hs0]; exact NNReal.coe_le_coe.2 h2
    · rintro ⟨h1, h2⟩
      have hs0 : (0 : ℝ) ≤ s := a.2.trans h1
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact h1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact h2
  have hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => D s.toNNReal ω) volume a t := by
    filter_upwards [hform] with ω hω t
    by_cases ha : live a ω
    · have hτb : τ ω ≤ b := min_le_right _ _
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hτb)
      have hTl : live T ω := (hlive T ω).1 ⟨(WithTop.coe_le_coe.1 (hT ▸ ((hlive a ω).2 ha).2)), hT.le⟩
      have hint := (hω T hTl).1
      have haT : (a : ℝ) ≤ T := NNReal.coe_le_coe.2 hTl.1
      let f : ℝ → ((Λ × Fin M) → (Λ × Fin M) → ℂ) := fun s =>
        oriE adj (Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω)))
      have hf : IntegrableOn f (Icc (a : ℝ) T) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioc (ha := enorm_ne_top)]
        exact (oriE adj).integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le haT).1 hint)
      have e : (fun s : ℝ => D s.toNNReal ω) = (Icc (a : ℝ) T).indicator f := by
        funext s
        by_cases hs : s ∈ Icc (a : ℝ) T
        · rw [Set.indicator_of_mem hs]
          exact Set.indicator_of_mem (show ω ∈ {ω' | live s.toNNReal ω'} from (hreal ω s T hT).2 hs) _
        · rw [Set.indicator_of_notMem hs]
          exact Set.indicator_of_notMem (show ω ∉ {ω' | live s.toNNReal ω'} from fun h => hs ((hreal ω s T hT).1 h)) _
      rw [e]
      exact ((integrable_indicator_iff measurableSet_Icc).2 hf).intervalIntegrable
    · have e : (fun s : ℝ => D s.toNNReal ω) = fun _ => 0 := by
        funext s
        refine Set.indicator_of_notMem (fun h => ha ⟨le_rfl, h.2.1.trans' ?_, (WithTop.coe_le_coe.2 h.1).trans h.2.2⟩) _
        exact h.1
      rw [e]
      exact intervalIntegrable_const
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, a ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X a ω + (oriL adj (NG t ω) - oriL adj (NG a ω)) + timeIntegral (fun s => D s ω) a t ∧
        (X t ω, p ω) ∈ U := by
    filter_upwards [hform, hmem] with ω hω hm t h1 h2
    have hl : live t ω := (hlive t ω).1 ⟨h1, h2⟩
    obtain ⟨hint, heq⟩ := hω t hl
    refine ⟨?_, hm t hl⟩
    have hti : timeIntegral (fun s => D s ω) a t =
        oriL adj (Matrix.of (timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (G s ω))) a t)) := by
      have hc := (oriE adj).intervalIntegral_comp_comm hint
      change _ = oriE adj (∫ s in (a : ℝ)..t, Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω)))
      rw [← hc]
      unfold timeIntegral
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hs
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (σ ω) b))
      have hTt : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 (hT ▸ h2))
      exact Set.indicator_of_mem (show ω ∈ {ω' | live s.toNNReal ω'} from
        (hreal ω s T hT).2 ⟨hs.1, hs.2.trans hTt⟩) _
    rw [hti]
    simp only [X, heq, map_add, map_sub]
  obtain ⟨Nφ, hNφ, hφform⟩ := ito_param hIto hW hU hφ hτ hX hN0 hD hp hdec
  refine ⟨Nφ, ?_, ?_⟩
  · refine (congrArg (fun B => IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B Nφ) ?_).mp hNφ
    funext ι s ω
    by_cases h : live s ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | live s ω'} from h),
        Set.indicator_of_mem (show ω ∈ {ω' | a ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from (hlive s ω).2 h),
        Set.indicator_of_mem (show ω ∈ {ω' | live s ω'} from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | live s ω'} from h),
        Set.indicator_of_notMem (show ω ∉ {ω' | a ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} from fun h' => h ((hlive s ω).1 h'))]
  · filter_upwards [hφform] with ω hω t ht
    have h := hω t ht.1 ((hlive t ω).2 ht).2
    rw [h]
    congr 1
    unfold timeIntegral
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hs
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (σ ω) b))
    have hTt : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 (WithTop.coe_le_coe.1 (hT ▸ ((hlive t ω).2 ht).2))
    have hl : live s.toNNReal ω := (hreal ω s T hT).2 ⟨hs.1, hs.2.trans hTt⟩
    simp only [D, Set.indicator_of_mem (show ω ∈ {ω' | live s.toNNReal ω'} from hl)]

end QD.Persist
