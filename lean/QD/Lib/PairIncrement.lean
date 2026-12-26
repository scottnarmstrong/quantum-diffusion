module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Localization
public import QD.Lib.Direction
public import QD.Lib.ModDirection
public import QD.Lib.ContinuationMap
public import QD.Lib.ResidualAlgebra
public import QD.Lib.Ito
public import QD.Lib.ItoTools
public import QD.Lib.Lattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Library: the factors of the two-resolvent matrix as Itô processes

Progressive measurability of the shifted resolvent and its coefficients, and the live times; one factor of
`X = 𝒳(G₁, G₂)` (the resolvent at an upper or lower parameter) as an Itô process with entries as its coordinates, read off
from the upper decomposition of Lemma 6.1 (`exists_leg`); `𝒳` on the entries as a bounded bilinear map (`pairCLM`) and the
derivatives of the quadratic map of a bounded bilinear map (`fderiv_bilin_diag`), the ingredients of Itô's formula for `X`
((6.8), `QD.M3.IsPairIncrement`). (Moved from the proof of Lemma 6.2.)
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Matrix ComplexConjugate

namespace QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Measurability of the resolvent and of the coefficients -/

section Meas

variable {α : Type*} [MeasurableSpace α]

/-- Entrywise measurability of a matrix-valued function. -/
@[expose] def MeasM {m n : Type*} (A : α → Matrix m n ℂ) : Prop :=
  ∀ i j, Measurable fun a => A a i j

variable {m n k : Type*}

lemma measM_const (A : Matrix m n ℂ) : MeasM fun _ : α => A :=
  fun _ _ => measurable_const

lemma MeasM.add {A B : α → Matrix m n ℂ} (hA : MeasM A) (hB : MeasM B) : MeasM fun a => A a + B a :=
  fun i j => (hA i j).add (hB i j)

lemma MeasM.sub {A B : α → Matrix m n ℂ} (hA : MeasM A) (hB : MeasM B) : MeasM fun a => A a - B a :=
  fun i j => (hA i j).sub (hB i j)

lemma MeasM.neg {A : α → Matrix m n ℂ} (hA : MeasM A) : MeasM fun a => -A a :=
  fun i j => (hA i j).neg

lemma MeasM.smul {A : α → Matrix m n ℂ} {c : α → ℂ} (hc : Measurable c) (hA : MeasM A) : MeasM fun a => c a • A a :=
  fun i j => hc.mul (hA i j)

lemma MeasM.mul [Fintype n] {A : α → Matrix m n ℂ} {B : α → Matrix n k ℂ} (hA : MeasM A) (hB : MeasM B) :
    MeasM fun a => A a * B a := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ => (hA i l).mul (hB l j)

lemma MeasM.conjTranspose {A : α → Matrix m n ℂ} (hA : MeasM A) : MeasM fun a => (A a)ᴴ :=
  fun i j => continuous_star.measurable.comp (hA j i)

lemma MeasM.inv [Fintype n] [DecidableEq n] {A : α → Matrix n n ℂ} (hA : MeasM A) : MeasM fun a => (A a)⁻¹ := by
  have h := QD.Lib.ItoTools.measurable_matinv (A := A) (Measurable.of_eval fun p => Measurable.of_eval fun q => hA p q)
  exact fun i j => (h.eval (a := i)).eval (a := j)

lemma measurable_mulVec [Fintype n] {A : α → Matrix m n ℂ} {v : α → n → ℂ} (hA : MeasM A) (hv : Measurable v) :
    Measurable fun a => A a *ᵥ v a := by
  refine Measurable.of_eval fun i => ?_
  exact Finset.measurable_sum _ fun j _ => (hA i j).mul (hv.eval)

variable {G H V : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : α → ℝ} (S : Matrix Λ Λ ℝ)

lemma measM_twoRes {A B : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : MeasM A) (hB : MeasM B) :
    MeasM fun a => twoRes (A a) (B a) := by
  intro x y
  change Measurable fun a => (M : ℂ)⁻¹ * ∑ i, ∑ j, A a (x, i) (y, j) * B a (y, j) (x, i)
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hA _ _).mul (hB _ _))

lemma measurable_siteTraces (hG : MeasM G) : Measurable fun a => siteTraces (G a) := by
  refine Measurable.of_eval fun x => ?_
  change Measurable fun a => (M : ℂ)⁻¹ * ∑ i, G a (x, i) (x, i)
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hG _ _)

lemma measM_orbDiag {f : α → Λ → ℂ} (hf : Measurable f) :
    MeasM fun a => (orbDiag (f a) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  intro p q
  by_cases h : p = q
  · subst h
    simp only [orbDiag, Matrix.diagonal_apply_eq]
    exact hf.eval
  · simp only [orbDiag, Matrix.diagonal_apply_ne _ h]
    exact measurable_const

lemma measM_shiftedResolvent {g : α → Λ → ℂ} (hH : MeasM H) (hs : Measurable s) (z : ℂ) (hg : Measurable g) :
    MeasM fun a => shiftedResolvent (H a) S (s a) z (g a) := by
  refine MeasM.inv ?_
  refine (hH.sub (measM_const _)).sub (MeasM.smul ?_ (measM_orbDiag (measurable_mulVec (measM_const _) hg)))
  exact Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs)

lemma measM_traceSolve (hs : Measurable s) (hG : MeasM G) : MeasM fun a => traceSolve S (s a) (G a) := by
  refine MeasM.inv ((measM_const _).sub (MeasM.smul ?_ ((measM_twoRes hG hG).mul (measM_const _))))
  exact Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs)

lemma measM_resolventNoise (hs : Measurable s) (hG : MeasM G) (ι : CubeDirection Λ M) :
    MeasM fun a => resolventNoise S (s a) (G a) ι := by
  have hc : Measurable fun a => traceCoeff S (s a) (G a) (direction S ι) :=
    (measurable_mulVec (measM_traceSolve S hs hG)
      (measurable_siteTraces ((hG.mul (measM_const _)).mul hG))).neg
  have hm : MeasM fun a => modDirection S (s a) (G a) (direction S ι) :=
    (measM_const _).sub (MeasM.smul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub hs))
      (measM_orbDiag (measurable_mulVec (measM_const _) hc)))
  exact ((hG.mul hm).mul hG).neg

end Meas

/-! ### Progressive processes -/

section Progressive

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A measurable function of the time and of two progressive processes is progressive, for an entrywise statement. -/
lemma measurable_of_progressive {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u) (i : ℝ≥0) :
    letI := ℱ i
    Measurable fun p : Set.Iic i × Ω => u p.1 p.2 := by
  let := ℱ i
  exact (hu i).measurable

lemma progressive_of_measurable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] {u : ℝ≥0 → Ω → E}
    (hu : ∀ i : ℝ≥0, letI := ℱ i; Measurable fun p : Set.Iic i × Ω => u p.1 p.2) : IsStronglyProgressive ℱ u := by
  intro i
  let := ℱ i
  exact (hu i).stronglyMeasurable

lemma measurable_time (i : ℝ≥0) :
    letI := ℱ i
    Measurable fun p : Set.Iic i × Ω => ((p.1 : ℝ≥0) : ℝ) := by
  let := ℱ i
  exact (measurable_subtype_coe.comp measurable_fst).coe_nnreal_real

/-- The live times `[s_in, s_fin] ∩ [0, σ]` form a progressive set. -/
lemma measurableSet_live {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ) (sIn sFin i : ℝ≥0) :
    letI := ℱ i
    MeasurableSet {p : Set.Iic i × Ω | sIn ≤ (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ sFin ∧ ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ σ p.2} := by
  have h := QD.Lib.ItoTools.measurableSet_le_stoppingTime hσ i
  let := ℱ i
  have ht : Measurable fun p : Set.Iic i × Ω => (p.1 : ℝ≥0) := measurable_subtype_coe.comp measurable_fst
  exact (measurableSet_le measurable_const ht).inter ((measurableSet_le ht measurable_const).inter h)

lemma progressive_indicator_live {E : Type*} [TopologicalSpace E] [Zero E] {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (sIn sFin : ℝ≥0) {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressive ℱ u) :
    IsStronglyProgressive ℱ (fun t ω =>
      {ω' | sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω'}.indicator (u t) ω) := by
  intro i
  let := ℱ i
  have h := (hu i).indicator (measurableSet_live hσ sIn sFin i)
  refine (congrArg StronglyMeasurable (funext fun p => ?_)).mp h
  rfl

end Progressive

/-! ### One factor of `X` -/

section Leg

open QD.Lib QD.Lib.ContinuationMap

/-- The resolvent at the upper parameter `z`, or, if `l`, at the lower one. -/
@[expose] noncomputable def sideRes (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (l : Bool) (z : ℂ)
    (g : Λ → ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if l then shiftedResolvent H S s (conj z) (fun x => conj (g x)) else shiftedResolvent H S s z g

/-- The adjoint on the entries of an orbital matrix (if `l`), else the identity, as a real linear map. -/
@[expose] noncomputable def sideMap (l : Bool) :
    (Λ × Fin M → Λ × Fin M → ℂ) →ₗ[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) :=
  if l then
    { toFun := fun A => Matrix.of.symm (Matrix.of A)ᴴ
      map_add' := fun A B => by
        funext p q
        exact star_add (A q p) (B q p)
      map_smul' := fun c A => by
        funext p q
        exact star_smul c (A q p) }
  else LinearMap.id

lemma sideMap_apply (l : Bool) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    sideMap l (Matrix.of.symm A) = Matrix.of.symm (if l then Aᴴ else A) := by
  cases l <;> rfl

lemma sideRes_eq {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (S : Matrix Λ Λ ℝ) (s : ℝ) (l : Bool)
    (z : ℂ) (g : Λ → ℂ) :
    sideRes H S s l z g = if l then (shiftedResolvent H S s z g)ᴴ else shiftedResolvent H S s z g := by
  cases l with
  | false => rfl
  | true =>
    have h : shiftedArg H S s (conj z) (fun x => conj (g x)) = (shiftedArg H S s z g)ᴴ := by
      have hg : (fun x => conj (g x)) = star g := rfl
      rw [shiftedArg, shiftedArg, hg, cplx_mulVec_star, orbDiag_star, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hH.eq]
      simp only [Complex.star_def, Complex.conj_ofReal]
    change (shiftedArg H S s (conj z) (fun x => conj (g x)))⁻¹ = ((shiftedArg H S s z g)⁻¹)ᴴ
    rw [h, Matrix.conjTranspose_nonsing_inv]

lemma measM_sideRes {α : Type*} [MeasurableSpace α] {H : α → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (S : Matrix Λ Λ ℝ)
    {s : α → ℝ} {g : α → Λ → ℂ} (hH : MeasM H) (hs : Measurable s) (l : Bool) (z : ℂ) (hg : Measurable g) :
    MeasM fun a => sideRes (H a) S (s a) l z (g a) := by
  cases l with
  | false => exact measM_shiftedResolvent S hH hs z hg
  | true =>
    have hg' : Measurable fun a x => conj (g a x) :=
      Measurable.of_eval fun x => continuous_star.measurable.comp hg.eval
    exact measM_shiftedResolvent S hH hs (conj z) hg'

/-! ### Continuity and integrability -/

lemma continuousOn_resolventNoise (S : Matrix Λ Λ ℝ) (ι : CubeDirection Λ M) {A : Set ℝ} {s : ℝ → ℝ}
    {G : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hs : Continuous s) (hG : ContinuousOn G A)
    (hu : ∀ r ∈ A, IsUnit (1 - ((1 - s r : ℝ) : ℂ) • (twoRes (G r) (G r) * cplx S))) :
    ContinuousOn (fun r => resolventNoise S (s r) (G r) ι) A := by
  rw [continuousOn_iff_continuous_domRestrict] at hG ⊢
  set G' : A → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := A.domRestrict G with hG'
  have hs' : Continuous fun r : A => ((1 - s r : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (hs.comp continuous_subtype_val))
  have htwo : Continuous fun r => twoRes (G' r) (G' r) := by
    refine continuous_matrix fun x y => ?_
    change Continuous fun r => (M : ℂ)⁻¹ * ∑ a, ∑ b, G' r (x, a) (y, b) * G' r (y, b) (x, a)
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hG.matrix_elem _ _).mul (hG.matrix_elem _ _))
  have hinv : Continuous fun r : A => traceSolve S (s r) (G' r) := by
    have hm : Continuous fun r : A => 1 - ((1 - s r : ℝ) : ℂ) • (twoRes (G' r) (G' r) * cplx S) :=
      continuous_const.sub (hs'.smul (htwo.matrix_mul continuous_const))
    refine continuous_iff_continuousAt.2 fun r => ?_
    refine (continuousAt_matrix_inv _ ?_).comp (f := fun r : A => 1 - ((1 - s r : ℝ) : ℂ) •
      (twoRes (G' r) (G' r) * cplx S)) hm.continuousAt
    obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det _).1 (hu r.1 r.2)
    change ContinuousAt Ring.inverse (Matrix.det (1 - ((1 - s r.1 : ℝ) : ℂ) • (twoRes (G r.1) (G r.1) * cplx S)))
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  have hsite : ∀ {Z : A → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}, Continuous Z → Continuous fun r => siteTraces (Z r) := by
    intro Z hZ
    refine continuous_pi fun x => ?_
    change Continuous fun r => (M : ℂ)⁻¹ * ∑ a, Z r (x, a) (x, a)
    exact continuous_const.mul (continuous_finsetSum _ fun a _ => hZ.matrix_elem _ _)
  have hc : Continuous fun r : A => traceCoeff S (s r) (G' r) (direction S ι) :=
    (hinv.matrix_mulVec (hsite ((hG.matrix_mul continuous_const).matrix_mul hG))).neg
  have hdiag : Continuous fun r : A =>
      (orbDiag (cplx S *ᵥ traceCoeff S (s r) (G' r) (direction S ι)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
    unfold orbDiag
    refine Continuous.matrix_diagonal (continuous_pi fun p => ?_)
    exact (continuous_apply p.1).comp (continuous_const.matrix_mulVec hc)
  have hm : Continuous fun r : A => modDirection S (s r) (G' r) (direction S ι) :=
    continuous_const.sub (hs'.smul hdiag)
  exact ((hG.matrix_mul hm).matrix_mul hG).neg

/-- A bilinear map of an integrable and a continuous function is integrable. -/
lemma intervalIntegrable_bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun r => B (f r) (g r)) volume a b := by
  exact QD.Lib.ItoTools.intervalIntegrable_clm_apply (L := fun r => B.flip (g r))
    (B.flip.continuous.comp_continuousOn hg) hf

/-- A function cut off outside `[s_in, T]` is integrable from `s_in` if it is integrable up to `T`. -/
lemma intervalIntegrable_live {E : Type*} [NormedAddCommGroup E] (sIn T : ℝ≥0) (f : ℝ → E)
    (h : sIn ≤ T → IntervalIntegrable f volume sIn T) (t : ℝ≥0) :
    IntervalIntegrable ({r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T}.indicator f) volume sIn t := by
  have hi : IntegrableOn f (Set.Icc (sIn : ℝ) T) := by
    by_cases hT : sIn ≤ T
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_le_coe.2 hT)).1 (h hT)
    · rw [Set.Icc_eq_empty (by simpa using hT)]
      exact integrableOn_empty
  have hi' : Integrable ((Set.Icc (sIn : ℝ) T).indicator f) := (integrable_indicator_iff measurableSet_Icc).2 hi
  refine (hi'.intervalIntegrable (a := (sIn : ℝ)) (b := (t : ℝ))).congr fun r hr => ?_
  have hr0 : 0 ≤ r := (le_min sIn.coe_nonneg t.coe_nonneg).trans hr.1.le
  have hiff : r ∈ Set.Icc (sIn : ℝ) T ↔ r ∈ {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ T} := by
    rw [Set.mem_Icc, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]
  by_cases hm : r ∈ Set.Icc (sIn : ℝ) T
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]

/-! ### One factor -/

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- One factor of `X`: the progressive version, its Itô integral and, at the live times, its decomposition. -/
lemma exists_leg (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ)
    (S : Matrix Λ Λ ℝ) (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime ℱ σ)
    (H Hdr H₀ Hm : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g g₀ : ℝ≥0 → Ω → Λ → ℂ) (l : Bool) (z : ℂ)
    (hH₀ : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω))) (hg₀ : IsStronglyProgressive ℱ g₀)
    (NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hNG : IsItoIntegral P ℱ W (fun ι s ω => {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
      (fun ω' => resolventNoise S s (shiftedResolvent (Hm s ω') S s z (g₀ s ω')) ι) ω) NG)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      H₀ t ω = H t ω ∧ Hm t ω = H t ω ∧ g₀ t ω = g t ω ∧ (H t ω).IsHermitian ∧ (Hdr t ω).IsHermitian ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z (g t ω))
        (shiftedResolvent (H t ω) S t z (g t ω)) * cplx S)))
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      IntervalIntegrable (fun r : ℝ => Matrix.of.symm
        (resolventDrift S r.toNNReal (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)) +
          inputDrift S r.toNNReal (shiftedResolvent (H r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))
            (Hdr r.toNNReal ω))) volume sIn t ∧
      shiftedResolvent (H t ω) S t z (g t ω) = shiftedResolvent (H sIn ω) S sIn z (g sIn ω) +
        (NG t ω - NG sIn ω) + Matrix.of (timeIntegral (fun s => Matrix.of.symm
          (resolventDrift S s (shiftedResolvent (H s ω) S s z (g s ω)) +
            inputDrift S s (shiftedResolvent (H s ω) S s z (g s ω)) (Hdr s ω))) sIn t)) :
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => sideRes (H t ω) S t l z (g t ω)
    let G₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => sideRes (H₀ t ω) S t l z (g₀ t ω)
    let D : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun s ω =>
      resolventDrift S s (G s ω) + inputDrift S s (G s ω) (Hdr s ω)
    IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (G₀ t ω)) ∧
    (∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω =>
      {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => Matrix.of.symm (resolventNoise S s (G₀ s ω') ι)) ω)) ∧
    ∃ N : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ),
      IsItoIntegral P ℱ W (fun ι s ω => {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => Matrix.of.symm (resolventNoise S s (G₀ s ω') ι)) ω) N ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
        G₀ t ω = G t ω ∧
        IntervalIntegrable (fun r : ℝ => Matrix.of.symm (D r.toNNReal ω)) volume sIn t ∧
        Matrix.of.symm (G t ω) = Matrix.of.symm (G sIn ω) + (N t ω - N sIn ω) +
          timeIntegral (fun s => Matrix.of.symm (D s ω)) sIn t ∧
        ContinuousOn (fun r : ℝ => G r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) ∧
        ∀ ι : CubeDirection Λ M, ContinuousOn (fun r : ℝ => resolventNoise S r.toNNReal (G r.toNNReal ω) ι)
          (Set.uIcc (sIn : ℝ) t) := by
  intro G G₀ D
  have hprog : IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (G₀ t ω)) := by
    refine progressive_of_measurable fun i => ?_
    let := ℱ i
    have hH : MeasM fun p : Set.Iic i × Ω => H₀ p.1 p.2 := fun a b =>
      (((measurable_of_progressive hH₀ i).eval (a := a)).eval (a := b))
    have h := measM_sideRes S hH (measurable_time i) l z (measurable_of_progressive hg₀ i)
    exact Measurable.of_eval fun a => Measurable.of_eval fun b => h a b
  have hnoise : ∀ ι : CubeDirection Λ M, IsStronglyProgressive ℱ (fun s ω =>
      {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => Matrix.of.symm (resolventNoise S s (G₀ s ω') ι)) ω) := by
    intro ι
    refine progressive_indicator_live hσ sIn sFin
      (u := fun s ω => Matrix.of.symm (resolventNoise S s (G₀ s ω) ι)) (progressive_of_measurable fun i => ?_)
    let := ℱ i
    have hG : MeasM fun p : Set.Iic i × Ω => G₀ p.1 p.2 := fun a b =>
      (((measurable_of_progressive hprog i).eval (a := a)).eval (a := b))
    have h := measM_resolventNoise S (measurable_time i) hG ι
    exact Measurable.of_eval fun a => Measurable.of_eval fun b => h a b
  refine ⟨hprog, hnoise, ?_⟩
  set L := LinearMap.toContinuousLinearMap (sideMap (Λ := Λ) (M := M) l) with hL
  have hLa : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, L (Matrix.of.symm A) = Matrix.of.symm (if l then Aᴴ else A) :=
    fun A => sideMap_apply l A
  -- the coefficients at the live times are the adjoints, or not, of the upper ones
  set U : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H t ω) S t z (g t ω) with hU
  have hside : ∀ (t : ℝ≥0) ω, (H t ω).IsHermitian → G t ω = if l then (U t ω)ᴴ else U t ω :=
    fun t ω h => sideRes_eq h S t l z (g t ω)
  have hn : ∀ (s : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M),
      resolventNoise S s (if l then Aᴴ else A) ι =
        if l then (resolventNoise S s A ι)ᴴ else resolventNoise S s A ι := by
    intro s A ι
    cases l
    · rfl
    · exact resolventNoise_conjTranspose S s A ι
  have hdr : ∀ (s : ℝ) (A K : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), Kᴴ = K →
      resolventDrift S s (if l then Aᴴ else A) + inputDrift S s (if l then Aᴴ else A) K =
        if l then (resolventDrift S s A + inputDrift S s A K)ᴴ else resolventDrift S s A + inputDrift S s A K := by
    intro s A K hK
    cases l
    · rfl
    · simp only [ite_true]
      rw [resolventDrift_conjTranspose, inputDrift_conjTranspose S s A K hK, Matrix.conjTranspose_add]
  have hunit : ∀ (c : ℝ) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), IsUnit (1 - (c : ℂ) • (twoRes A A * cplx S)) →
      IsUnit (1 - (c : ℂ) • (twoRes (if l then Aᴴ else A) (if l then Aᴴ else A) * cplx S)) := by
    intro c A h
    cases l
    · exact h
    · exact isUnit_one_sub_conjTranspose S A h
  set N₀ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun t ω => Matrix.of.symm (NG t ω) with hN₀
  have hN₀i : IsItoIntegral P ℱ W (fun ι s ω => Matrix.of.symm
      ({ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}.indicator
        (fun ω' => resolventNoise S s (shiftedResolvent (Hm s ω') S s z (g₀ s ω')) ι) ω)) N₀ :=
    QD.Lib.Ito.isItoIntegral_linearMap hNG (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  have hNi := QD.Lib.Ito.isItoIntegral_linearMap hN₀i (sideMap l)
  refine ⟨fun t ω => sideMap l (N₀ t ω), QD.Lib.ItoTools.isItoIntegral_congr hNi (fun ℓ ι t =>
    (LinearMap.continuous_of_finiteDimensional ℓ).comp_stronglyMeasurable (hnoise ι t)) ?_, ?_⟩
  · filter_upwards [hgood] with ω hω ι s
    by_cases hs : sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := hω s hs
      have hG₀ : G₀ s ω = G s ω := by simp only [G₀, G, h1, h3]
      rw [Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs,
        Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs, hG₀,
        hside s ω h4, hn, h2, h3]
      exact sideMap_apply l _
    · rw [Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs,
        Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω'}) hs]
      exact map_zero (sideMap l)
  filter_upwards [hgood, hdec, QD.Lib.Ito.ae_continuous_of_isItoIntegral hN₀i] with ω hω hd hcont t ht
  have hin : sIn ≤ sIn ∧ sIn ≤ sFin ∧ (sIn : WithTop ℝ≥0) ≤ σ ω :=
    ⟨le_rfl, ht.1.trans ht.2.1, (WithTop.coe_le_coe.2 ht.1).trans ht.2.2⟩
  have hlive : ∀ r ∈ Set.uIcc (sIn : ℝ) t, 0 ≤ r ∧ (r.toNNReal : ℝ) = r ∧
      (sIn ≤ r.toNNReal ∧ r.toNNReal ≤ sFin ∧ (r.toNNReal : WithTop ℝ≥0) ≤ σ ω) := by
    intro r hr
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 ht.1)] at hr
    have hr0 : 0 ≤ r := sIn.coe_nonneg.trans hr.1
    have h1 : sIn ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le hr.1
    have h2 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
    exact ⟨hr0, Real.coe_toNNReal r hr0, h1, h2.trans ht.2.1, (WithTop.coe_le_coe.2 h2).trans ht.2.2⟩
  obtain ⟨h1, -, h3, h4, -, -⟩ := hω t ht
  obtain ⟨hUi, hUt⟩ := hd t ht
  set DU : ℝ → (Λ × Fin M → Λ × Fin M → ℂ) := fun r => Matrix.of.symm
    (resolventDrift S r.toNNReal (U r.toNNReal ω) + inputDrift S r.toNNReal (U r.toNNReal ω) (Hdr r.toNNReal ω))
    with hDU
  have hDL : ∀ r ∈ Set.uIcc (sIn : ℝ) t, Matrix.of.symm (D r.toNNReal ω) = L (DU r) := by
    intro r hr
    obtain ⟨-, -, hl⟩ := hlive r hr
    obtain ⟨-, -, -, hH, hK, -⟩ := hω _ hl
    simp only [hDU, hLa, D]
    rw [hside _ ω hH, hdr _ _ _ hK.eq]
  have hDi : IntervalIntegrable (fun r : ℝ => L (DU r)) volume sIn t :=
    ⟨L.integrable_comp hUi.1, L.integrable_comp hUi.2⟩
  have hU' : ∀ s : ℝ≥0, sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω →
      Matrix.of.symm (U s ω) = Matrix.of.symm (U sIn ω) + (N₀ s ω - N₀ sIn ω) + ∫ r in (sIn : ℝ)..s, DU r := by
    intro s hs
    exact congrArg Matrix.of.symm (hd s hs).2
  have hGU : ∀ s : ℝ≥0, sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω →
      Matrix.of.symm (G s ω) = L (Matrix.of.symm (U s ω)) := by
    intro s hs
    rw [hLa, hside s ω (hω s hs).2.2.2.1]
  have hUc : ContinuousOn (fun r : ℝ => Matrix.of.symm (U r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) := by
    have hc : ContinuousOn (fun r : ℝ => Matrix.of.symm (U sIn ω) + (N₀ r.toNNReal ω - N₀ sIn ω) +
        ∫ x in (sIn : ℝ)..r, DU x) (Set.uIcc (sIn : ℝ) t) :=
      (continuousOn_const.add ((hcont.comp continuous_real_toNNReal).continuousOn.sub continuousOn_const)).add
        (intervalIntegral.continuousOn_primitive_interval' hUi Set.left_mem_uIcc)
    refine hc.congr fun r hr => ?_
    obtain ⟨-, hr1, hl⟩ := hlive r hr
    rw [hU' _ hl, hr1]
  have hGc : ContinuousOn (fun r : ℝ => Matrix.of.symm (G r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) :=
    (L.continuous.comp_continuousOn hUc).congr fun r hr => hGU _ (hlive r hr).2.2
  have hGc' : ContinuousOn (fun r : ℝ => G r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := hGc
  refine ⟨by simp only [G₀, G, h1, h3], ?_, ?_, hGc', fun ι => ?_⟩
  · exact hDi.congr fun r hr => (hDL r (Set.uIoc_subset_uIcc hr)).symm
  · have hint : timeIntegral (fun s => Matrix.of.symm (D s ω)) sIn t = L (∫ r in (sIn : ℝ)..t, DU r) := by
      rw [← L.intervalIntegral_comp_comm hUi]
      exact intervalIntegral.integral_congr fun r hr => hDL r hr
    rw [hint, hGU t ht, hGU sIn hin, hU' t ht, map_add, map_add, map_sub]
    rfl
  · refine continuousOn_resolventNoise S ι continuous_real_toNNReal.subtype_val hGc' fun r hr => ?_
    obtain ⟨-, -, hl⟩ := hlive r hr
    obtain ⟨-, -, -, hH, -, hu⟩ := hω _ hl
    rw [hside _ ω hH]
    exact hunit _ _ hu

end Leg

/-! ### `𝒳` as a bounded bilinear map -/

section Bilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of the quadratic map of a bounded bilinear map. -/
lemma fderiv_bilin_diag (B : E →L[ℝ] E →L[ℝ] F) :
    let φ : E × E → F := fun p => B p.1 p.2
    ContDiff ℝ 2 φ ∧ (∀ p h, fderiv ℝ φ p h = B p.1 h.2 + B h.1 p.2) ∧
      ∀ p h, fderiv ℝ (fderiv ℝ φ) p h h = (2 : ℝ) • B h.1 h.2 := by
  intro φ
  set T1 : (E × E) →L[ℝ] (E × E) →L[ℝ] F := B.bilinearComp (ContinuousLinearMap.fst ℝ E E)
    (ContinuousLinearMap.snd ℝ E E) with hT1
  set T : (E × E) →L[ℝ] (E × E) →L[ℝ] F := T1 + T1.flip with hT
  have hTa : ∀ p h, T p h = B p.1 h.2 + B h.1 p.2 := fun p h => by simp [hT, hT1]
  have hd : ∀ p : E × E, HasFDerivAt φ (T p) p := by
    intro p
    have h := (B.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    refine h.congr_fderiv ?_
    ext x <;> simp [hTa]
  have hfd : fderiv ℝ φ = T := funext fun p => (hd p).fderiv
  refine ⟨(B.contDiff.comp contDiff_fst).clm_apply contDiff_snd, fun p h => by rw [hfd, hTa], fun p h => ?_⟩
  rw [hfd, T.fderiv, hTa, two_smul]

end Bilinear

section Pair

/-- `𝒳` on the entries, as a bounded bilinear map. -/
@[expose] noncomputable def pairCLM :
    (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] (Λ × Fin M → Λ × Fin M → ℂ) →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Λ × Fin M → Λ × Fin M → ℂ) →ₗ[ℝ] (Λ → Λ → ℂ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      ((QD.Lib.ContinuationMap.twoResLin (Λ := Λ) (M := M)).compl₁₂ (Matrix.ofLinearEquiv ℝ).toLinearMap
        (Matrix.ofLinearEquiv ℝ).toLinearMap).compr₂ (Matrix.ofLinearEquiv ℝ).symm.toLinearMap)

lemma pairCLM_apply (A B : Λ × Fin M → Λ × Fin M → ℂ) :
    pairCLM A B = Matrix.of.symm (twoRes (Matrix.of A) (Matrix.of B)) := by
  simp only [pairCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Matrix.coe_ofLinearEquiv, Matrix.coe_ofLinearEquiv_symm,
    QD.Lib.ContinuationMap.twoResLin_apply]

end Pair

end QD.Lib.PairIncrement
