module

public import QD.Lib.Ito
public import QD.Statements.Background.ItoIntegralExists
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Proposition 11.1: the martingale parts of the increments, for every path

§7.1, proof of Proposition 7.1 (the increment of a group over `[s_in, t ∧ σ]`, "Extend the integrands by zero after the
stopping time"), as used by Lemma 7.12 in the proof of Proposition 11.1. The definitions
`QD.M3.IsGroupIncrement` and `QD.M3.IsDampedMoment` ask the decomposition `I = Mart + ∫ D` for **every** path, while Itô's formula
gives it almost surely. For a filtration in which every measurable null set is known at every time (the augmented filtration
`ℱ₂` of `QD.Lib.RegularStop`), an Itô integral may be changed on a null set: the measurable process `F = I - ∫ D` is the Itô
integral itself off a null set `N`, and `F` on `N`, the integral elsewhere, is again an Itô integral (`exists_mart`). The Itô
integral over the window `(s_a, τ]` is the difference of the integral stopped at `τ` and at `s_a` (`exists_window`, from the
stopping, linearity and uniqueness clauses of `ItoIntegralExists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.Propagation

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A continuous local martingale changed on a null set (for every time at once) is one. -/
lemma isContLocalMartingale_of_ae_eq {X X' : ℝ≥0 → Ω → ℝ} (hX : IsContLocalMartingale P ℱ X)
    (h : ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) : IsContLocalMartingale P ℱ X' := by
  obtain ⟨hc, Y, hY, hloc⟩ := hX
  refine ⟨?_, Y, ?_, hloc⟩
  · filter_upwards [hc, h] with ω hω hω'
    exact (funext hω' : (fun t => X' t ω) = fun t => X t ω) ▸ hω
  · filter_upwards [hY, h] with ω hω hω' t
    exact (hω' t).trans (hω t)

variable [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ}

/-- An Itô integral changed on a null set is one, if the changed process is still adapted. -/
lemma isItoIntegral_of_ae_eq [AddCommGroup E] [Module ℝ E] {B : κ → ℝ≥0 → Ω → E} {I I' : ℝ≥0 → Ω → E}
    (h : IsItoIntegral P ℱ W B I) (hI' : ∀ ℓ : Module.Dual ℝ E, StronglyAdapted ℱ fun t ω => ℓ (I' t ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, I' t ω = I t ω) : IsItoIntegral P ℱ W B I' := by
  intro ℓ
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h ℓ
  have hℓ : ∀ᵐ ω ∂P, ∀ t, ℓ (I' t ω) = ℓ (I t ω) := by
    filter_upwards [heq] with ω hω t
    rw [hω t]
  refine ⟨h1, h2, hI' ℓ, ?_, isContLocalMartingale_of_ae_eq h5 hℓ, isContLocalMartingale_of_ae_eq h6 ?_,
    fun i => isContLocalMartingale_of_ae_eq (h7 i) ?_⟩
  · filter_upwards [h4, hℓ] with ω hω hω'
    rw [hω' 0, hω]
  · filter_upwards [hℓ] with ω hω t
    simp only [hω t]
  · filter_upwards [hℓ] with ω hω t
    simp only [hω t]

/-- A measurable function supported on a measurable null set is measurable for every sub-σ-algebra containing the measurable
null sets. -/
lemma measurable_indicator_null {m : MeasurableSpace Ω}
    (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[m] N)
    {N : Set Ω} (hN : MeasurableSet[mΩ] N) (hN0 : P N = 0) {g : Ω → ℝ} (hg : Measurable[mΩ] g) :
    Measurable[m] (N.indicator g) := by
  intro A hA
  have hNm : MeasurableSet[m] N := hnull N hN hN0
  have hsub : MeasurableSet[m] (N ∩ g ⁻¹' A) :=
    hnull _ (hN.inter (hg hA)) (measure_mono_null Set.inter_subset_left hN0)
  have h0 : MeasurableSet[m] ((fun _ : Ω => (0 : ℝ)) ⁻¹' A) := by
    by_cases h : (0 : ℝ) ∈ A
    · simp only [Set.preimage_const_of_mem h, MeasurableSet.univ]
    · simp only [Set.preimage_const_of_notMem h, MeasurableSet.empty]
  rw [Set.indicator_preimage, Set.ite, Set.inter_comm]
  exact hsub.union (h0.diff hNm)

/-- **The martingale part for every path.** If every measurable null set is known at every time, a process `F` with measurable
coordinates which, almost surely, equals an Itô integral `J` at all times `t ≥ s_in`, equals at those times, for every path, an
Itô integral of the same integrand. -/
theorem exists_mart [AddCommGroup E] [Module ℝ E]
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → ∀ t, MeasurableSet[ℱ t] N)
    {B : κ → ℝ≥0 → Ω → E} {J F : ℝ≥0 → Ω → E} (hJ : IsItoIntegral P ℱ W B J)
    (hF : ∀ (ℓ : Module.Dual ℝ E) t, Measurable fun ω => ℓ (F t ω)) (sIn : ℝ≥0)
    (hFJ : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → F t ω = J t ω) :
    ∃ Mart : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W B Mart ∧ ∀ t ω, sIn ≤ t → F t ω = Mart t ω := by
  classical
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hFJ)
  have hoff : ∀ ω, ω ∉ N → ∀ t, sIn ≤ t → F t ω = J t ω := fun ω hω => not_not.1 fun h => hω (hsub h)
  set Mart : ℝ≥0 → Ω → E := fun t ω => if sIn ≤ t ∧ ω ∈ N then F t ω else J t ω with hMart
  refine ⟨Mart, isItoIntegral_of_ae_eq hJ (fun ℓ t => ?_) ?_, fun t ω ht => ?_⟩
  · have hJt : @StronglyMeasurable _ _ _ (ℱ t) fun ω => ℓ (J t ω) := (hJ ℓ).2.2.1 t
    change @StronglyMeasurable _ _ _ (ℱ t) fun ω => ℓ (Mart t ω)
    by_cases ht : sIn ≤ t
    · have e : (fun ω => ℓ (Mart t ω)) = fun ω => ℓ (J t ω) + N.indicator (fun ω => ℓ (F t ω) - ℓ (J t ω)) ω := by
        funext ω
        by_cases hω : ω ∈ N
        · simp only [hMart, ht, hω, and_self, ite_true, Set.indicator_of_mem hω]
          abel
        · simp only [hMart, hω, and_false, ite_false, Set.indicator_of_notMem hω, add_zero]
      rw [e]
      have hJm : Measurable fun ω => ℓ (J t ω) := (hJt.mono (ℱ.le t)).measurable
      refine hJt.add (Measurable.stronglyMeasurable ?_)
      exact measurable_indicator_null (fun N' h1 h2 => hnull N' h1 h2 t) hN hN0 ((hF ℓ t).sub hJm)
    · have e : (fun ω => ℓ (Mart t ω)) = fun ω => ℓ (J t ω) := by
        funext ω
        simp only [hMart, ht, false_and, ite_false]
      rw [e]
      exact hJt
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω t
    simp only [hMart, hω, and_false, ite_false]
  · by_cases hω : ω ∈ N
    · simp only [hMart, ht, hω, and_self, ite_true]
    · simp only [hMart, hω, and_false, ite_false]
      exact hoff ω hω t ht

lemma stoppedProcess_coe {β : Type*} (u : ℝ≥0 → Ω → β) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess u (fun ω => (τ ω : WithTop ℝ≥0)) t ω = u (min t (τ ω)) ω := by
  simp only [stoppedProcess, ← WithTop.coe_min]
  rfl

/-- **The Itô integral over a window** `(s_a, τ]`: the integral stopped at `τ` minus the integral stopped at `s_a`. -/
theorem exists_window (hEx : QD.ItoIntegralExists.Stmt) {Ω κ : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [Fintype κ] {W : κ → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : κ → ℝ≥0 → Ω → E} {I : ℝ≥0 → Ω → E} (hI : IsItoIntegral P ℱ W B I) (sa : ℝ≥0) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hsa : ∀ ω, sa ≤ τ ω) :
    ∃ J : ℝ≥0 → Ω → E, IsItoIntegral P ℱ W (fun i t ω => if sa < t ∧ t ≤ τ ω then B i t ω else 0) J ∧
      ∀ᵐ ω ∂P, ∀ t, J t ω = I (min t (τ ω)) ω - I (min t sa) ω := by
  obtain ⟨-, -, -, hlin, hstop⟩ := hEx Ω mΩ P ℱ κ W hW E
  obtain ⟨J₁, hJ₁, he₁⟩ := hstop B I _ hτ hI
  obtain ⟨J₂, hJ₂, he₂⟩ := hstop B I (fun _ => (sa : WithTop ℝ≥0)) (isStoppingTime_const ℱ sa) hI
  have h := hlin _ _ _ _ 1 (-1) hJ₁ hJ₂
  have e : (fun i (t : ℝ≥0) ω => (1 : ℝ) • {ω' | (t : WithTop ℝ≥0) ≤ (τ ω' : WithTop ℝ≥0)}.indicator (B i t) ω +
      (-1 : ℝ) • {ω' : Ω | (t : WithTop ℝ≥0) ≤ (sa : WithTop ℝ≥0)}.indicator (B i t) ω) =
      fun i t ω => if sa < t ∧ t ≤ τ ω then B i t ω else 0 := by
    funext i t ω
    simp only [one_smul, neg_one_smul, Set.indicator_apply, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    by_cases h1 : t ≤ sa
    · have h2 : t ≤ τ ω := h1.trans (hsa ω)
      simp [h1, h2, not_lt.2 h1]
    · by_cases h2 : t ≤ τ ω
      · simp [h1, h2, not_le.1 h1]
      · simp [h1, h2]
  rw [e] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [he₁, he₂] with ω h1 h2 t
  rw [h1 t, h2 t, stoppedProcess_coe, stoppedProcess_coe I (fun _ => sa), one_smul, neg_one_smul, sub_eq_add_neg]

end QD.Propagation
