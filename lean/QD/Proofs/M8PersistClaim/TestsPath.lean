module

public import QD.Proofs.M8PersistClaim.TestsCorr
public import QD.Lib.M8Path
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.BranchRegularity.PathRight
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import QD.Lib.PersistShared2

/-!
# The input path of Proposition 8.11 (§13.5 "apply Proposition 8.11 at `s_in = s₀+`")

Proposition 8.11 asks for its hypotheses at every sample. On the initialized event `A = {Definition 13.1 holds for Ĥ_{s₀}}`
the input
is the comparison path; off `A` it is the value at `s₀⁺` of a fixed sample `ω'` plus the increment `Ĥ - Ĥ_{s₀}` (no jumps).
`inputPath_sub`: the input minus `Ĥ` is constant between corrections. `measurable_inputPath`: the input is adapted when `Ĥ`
and `Ỹ'` are and `A` is known at `s₀`. `ae_continuous_hermitianBM`: `Ĥ` has continuous paths almost surely.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input of Proposition 8.11: the comparison path on `A`, the fixed sample's `s₀⁺` value plus `Ĥ - Ĥ_{s₀}` off
`A`. -/
noncomputable def inputPath {Ω : Type*} (A : Set Ω) (ℓ ℓin s₀ : ℝ) (Hc Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ω' : Ω) (t : ℝ≥0) (ω : Ω) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := by
  classical
  exact if ω ∈ A then M8.comparisonPath ℓ ℓin (Hc ω) (Y ω) t
    else M8.comparisonPath ℓ ℓin (Hc ω') (Y ω') s₀ + (Hc ω t - Hc ω s₀)

variable {Ω : Type*} {A : Set Ω} {ℓ ℓin s₀ : ℝ} {Hc Y : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ω' : Ω}

lemma inputPath_of_mem {t : ℝ≥0} {ω : Ω} (h : ω ∈ A) :
    inputPath A ℓ ℓin s₀ Hc Y ω' t ω = M8.comparisonPath ℓ ℓin (Hc ω) (Y ω) t := by
  simp [inputPath, h]

lemma inputPath_of_not_mem {t : ℝ≥0} {ω : Ω} (h : ω ∉ A) :
    inputPath A ℓ ℓin s₀ Hc Y ω' t ω = M8.comparisonPath ℓ ℓin (Hc ω') (Y ω') s₀ + (Hc ω t - Hc ω s₀) := by
  simp [inputPath, h]

/-- The input minus `Ĥ` is constant on an interval without corrections. -/
lemma inputPath_sub (hL : 1 ≤ ℓin) {s t : ℝ≥0} (hst : s ≤ t)
    (hno : ∀ u : ℝ, M8.IsCorrectionTime ℓ ℓin u → ¬ ((s : ℝ) < u ∧ u ≤ t)) (ω : Ω) :
    inputPath A ℓ ℓin s₀ Hc Y ω' t ω - Hc ω t = inputPath A ℓ ℓin s₀ Hc Y ω' s ω - Hc ω s := by
  by_cases h : ω ∈ A
  · rw [inputPath_of_mem h, inputPath_of_mem h, QD.Lib.M8Path.comparisonPath_eq hL,
      QD.Lib.M8Path.comparisonPath_eq hL, add_sub_cancel_left, add_sub_cancel_left]
    refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
    have hc := (Set.Finite.mem_toFinset _).1 hu
    exact ⟨fun hut => not_lt.1 fun hsu => hno u hc ⟨hsu, hut⟩, fun hus => hus.trans (NNReal.coe_le_coe.2 hst)⟩
  · rw [inputPath_of_not_mem h, inputPath_of_not_mem h]
    abel

section MatrixMeas

variable {ι : Type*} {m : MeasurableSpace Ω}

lemma measurable_matrix_add {f g : Ω → Matrix ι ι ℂ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun ω => f ω + g ω :=
  Measurable.of_eval_matrix _ fun i j => by
    change Measurable[m] fun ω => f ω i j + g ω i j
    exact Measurable.add (f := fun ω => f ω i j) (g := fun ω => g ω i j) hf.eval_matrix hg.eval_matrix

lemma measurable_matrix_sum {κ : Type*} (s : Finset κ) {f : κ → Ω → Matrix ι ι ℂ}
    (hf : ∀ k ∈ s, Measurable[m] (f k)) : Measurable[m] fun ω => ∑ k ∈ s, f k ω :=
  Measurable.of_eval_matrix _ fun i j => by
    simpa only [Matrix.sum_apply] using Finset.measurable_sum s fun k hk => (hf k hk).eval_matrix (i := i) (j := j)

end MatrixMeas

/-- The input is adapted: `Ĥ` and `Ỹ'` are adapted, the corrections are at times `≥ 0`, and `A` is known at `s_in = s₀`. -/
lemma measurable_inputPath {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} (hL : 1 ≤ ℓin)
    (hcorr : ∀ u, M8.IsCorrectionTime ℓ ℓin u → 0 ≤ u) {sIn : ℝ≥0} (hsIn : (sIn : ℝ) = s₀)
    (hA : MeasurableSet[ℱ sIn] A) (hHc : ∀ t : ℝ≥0, Measurable[ℱ t] fun ω => Hc ω t)
    (hY : ∀ t : ℝ≥0, Measurable[ℱ t] fun ω => Y ω t) {t : ℝ≥0} (ht : sIn ≤ t) :
    Measurable[ℱ t] (inputPath A ℓ ℓin s₀ Hc Y ω' t) := by
  classical
  have e : inputPath A ℓ ℓin s₀ Hc Y ω' t = fun ω => if ω ∈ A then
      Hc ω t + ∑ s' ∈ (QD.Lib.M8Path.finite_correctionTimes (ℓ := ℓ) hL).toFinset.filter (· ≤ (t : ℝ)), Y ω s'
      else M8.comparisonPath ℓ ℓin (Hc ω') (Y ω') s₀ + (Hc ω t - Hc ω s₀) := by
    funext ω
    by_cases h : ω ∈ A
    · rw [inputPath_of_mem h, QD.Lib.M8Path.comparisonPath_eq hL, ite_eq_left h]
    · rw [inputPath_of_not_mem h, ite_eq_right h]
  rw [e]
  have h₀ : Measurable[ℱ t] fun ω => Hc ω s₀ := by
    rw [← hsIn]; exact (hHc sIn).mono (ℱ.mono ht) le_rfl
  refine Measurable.ite (ℱ.mono ht _ hA) (measurable_matrix_add (hHc t) (measurable_matrix_sum _ fun s' hs' => ?_))
    (measurable_matrix_add measurable_const (QD.Lib.PersistShared2.measurable_matrix_sub (hHc t) h₀))
  obtain ⟨hc, hst⟩ := Finset.mem_filter.1 hs'
  have h0 := hcorr s' ((Set.Finite.mem_toFinset (QD.Lib.M8Path.finite_correctionTimes hL)).1 hc)
  have hm := (hY s'.toNNReal).mono (ℱ.mono (Real.toNNReal_le_iff_le_coe.2 hst)) le_rfl
  simpa only [Real.coe_toNNReal _ h0] using hm

/-- `Ĥ` has continuous paths almost surely. -/
lemma ae_continuous_hermitianBM {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) :
    ∀ᵐ ω ∂P, Continuous fun s : ℝ => hermitianBM S W s.toNNReal ω := by
  have h : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  filter_upwards [h] with ω hω
  exact (QD.Lib.BranchRegularity.continuous_hermitianBM hω).comp continuous_real_toNNReal

end QD.M8PersistClaim
