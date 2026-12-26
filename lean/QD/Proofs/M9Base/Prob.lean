module

public import QD.Proofs.M9Base.Det
public import QD.Lib.ConjDirection
public import QD.Lib.ExcessLipschitz

/-!
# The event of Lemma 14.12 for Lemma 14.21

proof of Lemma 14.12: the real event at `J_-` is intersected with its image under entrywise conjugation; the
conjugate input has the same law (the Brownian paths of the imaginary directions change sign).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate ENNReal NNReal
open QD.Lib.ConjDirection

namespace QD.M9Base

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The imaginary directions of the lattice family. -/
def isImagL : LatticeDirection M → Bool
  | .inl _ => false
  | .inr (.inl (_, r)) => r
  | .inr (.inr (_, _, _, r)) => r

lemma isImagL_toLattice (ι : CubeDirection Λ M) : isImagL ι.toLattice = isImag ι := by
  rcases ι with ⟨x, a⟩ | ⟨p, im⟩ | ⟨β, a, a', im⟩ <;> rfl

/-- The family with the paths of the imaginary directions reversed in sign. -/
def conjFamily {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) : LatticeDirection M → ℝ≥0 → Ω → ℝ :=
  fun l t ω => if isImagL l then -W l t ω else W l t ω

lemma isBrownianFamily_conj {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (h : IsBrownianFamily P ℱ W) : IsBrownianFamily P ℱ (conjFamily W) := by
  obtain ⟨hP, hB, hind, hmeas, hinc⟩ := h
  refine ⟨hP, fun i => ?_, ?_, fun i t => ?_, fun t => ?_⟩
  · by_cases hi : isImagL i = true
    · have e : conjFamily W i = -W i := by
        funext t ω
        simp [conjFamily, hi]
      rw [e]
      exact (hB i).neg
    · have e : conjFamily W i = W i := by
        funext t ω
        simp [conjFamily, hi]
      rw [e]
      exact hB i
  · have h := hind.comp (fun (i : LatticeDirection M) (f : ℝ≥0 → ℝ) t => if isImagL i then -f t else f t) fun i => by
      refine Measurable.of_eval fun t => ?_
      split_ifs
      · exact (measurable_pi_apply t).neg
      · exact measurable_pi_apply t
    exact h
  · change Measurable[ℱ t] fun ω => if isImagL i then -W i t ω else W i t ω
    split_ifs
    · exact (hmeas i t).neg
    · exact hmeas i t
  · set F : (LatticeDirection M → ℝ≥0 → ℝ) → (LatticeDirection M → ℝ≥0 → ℝ) :=
      fun v i u => if isImagL i then -v i u else v i u with hF
    have hFm : Measurable F := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun u => ?_
      have hv : Measurable fun v : LatticeDirection M → ℝ≥0 → ℝ => v i u :=
        (measurable_pi_apply u).comp (measurable_pi_apply i)
      simp only [hF]
      split_ifs
      · exact hv.neg
      · exact hv
    have e : (fun ω i u => conjFamily W i (t + u) ω - conjFamily W i t ω) =
        F ∘ fun ω i u => W i (t + u) ω - W i t ω := by
      funext ω i u
      simp only [conjFamily, hF, Function.comp_apply]
      split_ifs <;> ring
    rw [e, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (hinc t) (MeasurableSpace.comap_mono hFm.comap_le)

lemma hermitianBM_conjFamily {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    hermitianBM S (conjFamily W) s ω = entrywiseConj (hermitianBM S W s ω) := by
  ext a b
  simp only [hermitianBM, entrywiseConj, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have h := congrFun (congrFun (map_conj_direction S ι) a) b
  rw [Matrix.map_apply] at h
  rw [h, conjFamily, isImagL_toLattice]
  split_ifs
  · rw [Matrix.neg_apply]
    push_cast
    ring
  · rfl

lemma entrywiseConj_entrywiseConj (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : entrywiseConj (entrywiseConj H) = H := by
  ext a b
  simp [entrywiseConj]

/-- The failure probability of the symmetrized event. -/
lemma measure_symm_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) {Good Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop}
    (hGQ : ∀ H, Good H → Q H) {b : ℝ≥0∞} (h1 : P {ω | ¬ Good (hermitianBM S W s ω)} ≤ b)
    (h2 : P {ω | ¬ Good (hermitianBM S (conjFamily W) s ω)} ≤ b) :
    P {ω | ¬ (Q (hermitianBM S W s ω) ∧ Q (entrywiseConj (hermitianBM S W s ω)))} ≤ b + b := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h3 : Good (hermitianBM S W s ω) := not_not.1 h.1
  have h4 : Good (hermitianBM S (conjFamily W) s ω) := not_not.1 h.2
  rw [hermitianBM_conjFamily] at h4
  exact hω ⟨hGQ _ h3, hGQ _ h4⟩

/-- The initial estimate with a smaller empirical constant gives it with a larger one. -/
lemma initialEstimate_mono {S : Matrix Λ Λ ℝ} {Cpr ν₀ Cemp Cemp' q₀ J μ E : ℝ} {𝒢 : Finpartition Λ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hC : Cemp' ≤ Cemp)
    (h : M6.InitialEstimateReal S Cpr ν₀ Cemp' q₀ J μ 𝒢 E H) : M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H := by
  obtain ⟨h1, h2, g, h3, h4, h5, h6⟩ := h
  have hm : ∀ (Q : Finset (Fin 3 → ℤ)) (f : Λ → ℝ), excessNorm Q Cemp f ≤ excessNorm Q Cemp' f := by
    intro Q f
    rw [QD.Lib.ExcessLipschitz.excessNorm_eq, QD.Lib.ExcessLipschitz.excessNorm_eq]
    have h := QD.Lib.ExcessLipschitz.meanNorm_le (p := (Numbers.excessExp : ℝ)) (δ := 0)
      (by rw [Numbers.excessExp]; norm_num) Q le_rfl (u := fun x => max (f x - Cemp) 0)
      (w := fun x => max (f x - Cemp') 0) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
      (fun x => by rw [add_zero]; exact max_le_max (by linarith) le_rfl)
    rwa [add_zero] at h
  refine ⟨h1, h2, g, h3, h4, fun Q hQ hbox => ?_, h6⟩
  obtain ⟨e1, e2⟩ := h5 Q hQ hbox
  exact ⟨(hm Q _).trans e1, (hm Q _).trans e2⟩

end QD.M9Base
