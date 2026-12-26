module

public import QD.Proofs.ItoIntegralExists.RealClauses
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The vector-valued Itô integral

For a finite-dimensional `E`, fix a basis `e_j` with coordinates `c_j`. The integral of `B` is `∑_j Yint (c_j ∘ B) e_j`; for a
functional `ℓ`, `ℓ ∘ B = ∑_j ℓ(e_j) (c_j ∘ B)`, so each clause for `ℓ` follows from finite linear combinations of real integrals,
and two processes are equal when all their coordinates are.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ} [Fintype κ]

theorem clm_zero : IsContLocalMartingale P ℱ (fun _ _ ↦ (0 : ℝ)) :=
  ⟨ae_of_all _ fun _ ↦ continuous_const, fun _ _ ↦ 0, ae_of_all _ fun _ _ ↦ rfl,
    Locally.of_prop (martingale_zero ℝ ℱ P)⟩

theorem charR_zero : IsItoIntegralReal P ℱ W (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun _ ↦ isStronglyProgressive_const ℱ 0, ae_of_all _ fun _ _ _ ↦ by simp, stronglyAdapted_const ℱ 0,
    ae_of_all _ fun _ ↦ rfl, clm_zero, ?_, fun _ ↦ ?_⟩
  · simpa [QD.timeIntegral] using (clm_zero : IsContLocalMartingale P ℱ _)
  · simpa [QD.timeIntegral] using (clm_zero : IsContLocalMartingale P ℱ _)

/-- Finite linear combinations of real integrals. -/
theorem charR_sum (hW : IsBrownianFamily P ℱ W) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {b : ι → κ → ℝ≥0 → Ω → ℝ} {I : ι → ℝ≥0 → Ω → ℝ} (h : ∀ j ∈ s, IsItoIntegralReal P ℱ W (b j) (I j)) :
    IsItoIntegralReal P ℱ W (fun i t ω ↦ ∑ j ∈ s, a j * b j i t ω) (fun t ω ↦ ∑ j ∈ s, a j * I j t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact charR_zero
  | insert j s hj ih =>
    have := charR_lin hW (h j (Finset.mem_insert_self j s)) (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)) (a j) 1
    simp only [Finset.sum_insert hj]
    simpa only [one_mul] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [Fintype κ] in
theorem progressive_dual {B : ℝ≥0 → Ω → E} (hB : IsStronglyProgressive ℱ B) (ℓ : Module.Dual ℝ E) :
    IsStronglyProgressive ℱ fun t ω ↦ ℓ (B t ω) := fun t ↦
  (LinearMap.continuous_of_finiteDimensional ℓ).comp_stronglyMeasurable (hB t)

omit [Fintype κ] in
theorem good_dual {B : κ → ℝ≥0 → Ω → E} (hB : ∀ i, IsStronglyProgressive ℱ (B i)) (ℓ : Module.Dual ℝ E) {ω : Ω}
    (hg : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ ‖B i s.toNNReal ω‖ ^ 2) volume 0 t) :
    ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ ℓ (B i s.toNNReal ω) ^ 2) volume 0 t := by
  intro i t
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  refine intervalIntegrable_sq_of_le ((hg i t).const_mul (‖L‖ ^ 2))
    (measurable_section (progressive_dual (hB i) ℓ) ω) fun s ↦ ?_
  have h1 : |ℓ (B i s.toNNReal ω)| ≤ ‖L‖ * ‖B i s.toNNReal ω‖ := by
    have := L.le_opNorm (B i s.toNNReal ω)
    rwa [Real.norm_eq_abs] at this
  calc ℓ (B i s.toNNReal ω) ^ 2 = |ℓ (B i s.toNNReal ω)| ^ 2 := (sq_abs _).symm
    _ ≤ (‖L‖ * ‖B i s.toNNReal ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ‖L‖ ^ 2 * ‖B i s.toNNReal ω‖ ^ 2 := mul_pow _ _ _

omit [FiniteDimensional ℝ E] in
theorem dual_eq_sum {ι : Type*} [Fintype ι] (bs : Module.Basis ι ℝ E) (ℓ : Module.Dual ℝ E) (x : E) :
    ℓ x = ∑ j, ℓ (bs j) * bs.coord j x := by
  conv_lhs => rw [← bs.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- Equality of processes from equality of coordinates. -/
theorem ae_eq_of_coord {ι : Type*} [Countable ι] (bs : Module.Basis ι ℝ E) {I I' : ℝ≥0 → Ω → E}
    (h : ∀ j, ∀ᵐ ω ∂P, ∀ t, bs.coord j (I t ω) = bs.coord j (I' t ω)) : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω := by
  filter_upwards [ae_all_iff.mpr h] with ω hω t
  exact bs.ext_elem fun j ↦ by simpa only [Module.Basis.coord_apply] using hω j t

/-- Existence. -/
theorem exists_ito (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E} (hB : ∀ i, IsStronglyProgressive ℱ (B i))
    (hint : ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ ↦ ‖B i s.toNNReal ω‖ ^ 2) volume 0 t) :
    ∃ I : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W B I := by
  set bs := Module.finBasis ℝ E
  have hb : ∀ j, ∀ i, IsStronglyProgressive ℱ fun t ω ↦ bs.coord j (B i t ω) := fun j i ↦
    progressive_dual (hB i) (bs.coord j)
  have hintj : ∀ j, ∀ᵐ ω ∂P, ∀ i (t : ℝ≥0),
      IntervalIntegrable (fun s : ℝ ↦ bs.coord j (B i s.toNNReal ω) ^ 2) volume 0 t := fun j ↦ by
    filter_upwards [hint] with ω h using good_dual hB (bs.coord j) h
  refine ⟨fun t ω ↦ ∑ j, Yint hW (hb j) t ω • bs j, fun ℓ ↦ ?_⟩
  have hs := charR_sum hW Finset.univ (fun j ↦ ℓ (bs j)) fun j _ ↦ isItoIntegralReal_Yint hW (hb j) (hintj j)
  have ef : (fun i t ω ↦ ℓ (B i t ω)) = fun i t ω ↦ ∑ j, ℓ (bs j) * bs.coord j (B i t ω) := by
    funext i t ω
    exact dual_eq_sum bs ℓ _
  have eg : (fun t ω ↦ ℓ (∑ j, Yint hW (hb j) t ω • bs j)) = fun t ω ↦ ∑ j, ℓ (bs j) * Yint hW (hb j) t ω := by
    funext t ω
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [ef, eg]
  exact hs

/-- Uniqueness. -/
theorem unique_ito (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E} {I I' : ℝ≥0 → Ω → E}
    (hI : IsItoIntegral P ℱ W B I) (hI' : IsItoIntegral P ℱ W B I') : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω :=
  ae_eq_of_coord (Module.finBasis ℝ E) fun _ ↦ charR_unique hW (hI _) (hI' _)

/-- Almost everywhere equal integrands. -/
theorem congr_ito (hW : IsBrownianFamily P ℱ W) {B B' : κ → ℝ≥0 → Ω → E} {I I' : ℝ≥0 → Ω → E}
    (hae : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → B i s.toNNReal ω = B' i s.toNNReal ω)
    (hI : IsItoIntegral P ℱ W B I) (hI' : IsItoIntegral P ℱ W B' I') : ∀ᵐ ω ∂P, ∀ t, I t ω = I' t ω := by
  refine ae_eq_of_coord (Module.finBasis ℝ E) fun j ↦ ?_
  set ℓ := (Module.finBasis ℝ E).coord j
  have haeℓ : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ s : ℝ ∂volume, 0 ≤ s → ℓ (B i s.toNNReal ω) = ℓ (B' i s.toNNReal ω) := by
    filter_upwards [hae] with ω h i
    filter_upwards [h i] with s hs h0
    rw [hs h0]
  exact charR_unique hW (hI ℓ) (charR_congr_b (hI' ℓ) (hI ℓ).1 (hI ℓ).2.1 haeℓ)

omit [FiniteDimensional ℝ E] in
/-- Linearity. -/
theorem lin_ito (hW : IsBrownianFamily P ℱ W) {B B' : κ → ℝ≥0 → Ω → E} {I I' : ℝ≥0 → Ω → E} (a a' : ℝ)
    (hI : IsItoIntegral P ℱ W B I) (hI' : IsItoIntegral P ℱ W B' I') :
    IsItoIntegral P ℱ W (fun i t ω ↦ a • B i t ω + a' • B' i t ω) (fun t ω ↦ a • I t ω + a' • I' t ω) := by
  intro ℓ
  have := charR_lin hW (hI ℓ) (hI' ℓ) a a'
  simpa only [map_add, map_smul, smul_eq_mul] using this

/-- Stopping. -/
theorem stop_ito (hW : IsBrownianFamily P ℱ W) {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hI : IsItoIntegral P ℱ W B I) :
    ∃ J : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W (fun i t ω ↦ {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (B i t) ω) J ∧
      ∀ᵐ ω ∂P, ∀ t, J t ω = stoppedProcess I τ t ω := by
  set bs := Module.finBasis ℝ E
  choose J hJ hJe using fun j ↦ charR_stop hW (hI (bs.coord j)) hτ
  refine ⟨fun t ω ↦ ∑ j, J j t ω • bs j, fun ℓ ↦ ?_, ?_⟩
  · have hs := charR_sum hW Finset.univ (fun j ↦ ℓ (bs j)) fun j _ ↦ hJ j
    have ef : (fun i (t : ℝ≥0) ω ↦ ℓ ({ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (B i t) ω)) = fun i (t : ℝ≥0) ω ↦
        ∑ j, ℓ (bs j) * {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}.indicator (fun ω ↦ bs.coord j (B i t ω)) ω := by
      funext i t ω
      by_cases hc : ω ∈ {ω' | (t : WithTop ℝ≥0) ≤ τ ω'}
      · simp only [Set.indicator_of_mem hc]
        exact dual_eq_sum bs ℓ _
      · simp only [Set.indicator_of_notMem hc, map_zero, mul_zero, Finset.sum_const_zero]
    have eg : (fun t ω ↦ ℓ (∑ j, J j t ω • bs j)) = fun t ω ↦ ∑ j, ℓ (bs j) * J j t ω := by
      funext t ω
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [ef, eg]
    exact hs
  · filter_upwards [ae_all_iff.mpr hJe] with ω hω t
    simp only [hω _ t]
    conv_rhs => rw [← bs.sum_repr (stoppedProcess I τ t ω)]
    rfl

end QD.ItoIntegralExists
