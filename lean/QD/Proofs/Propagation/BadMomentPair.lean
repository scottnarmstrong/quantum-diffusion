module

public import QD.Proofs.Propagation.BadMoment
public import QD.Proofs.Propagation.Mart
public import QD.Lib.ItoTools
public import QD.Lib.StoppedIncrement

/-!
# Proposition 11.1, Step 2: the pair increment (7.20) from (6.8)

proof of Proposition 11.1 ("The stop gives the hypotheses of Lemma 7.12"), with §7.3 ("By the product
formula in (6.8)"). Lemma 6.2 ((6.8)) gives, almost surely at the live times, `X_t = X_{s_a} + (N^X_t -
N^X_{s_a}) + ∫_{s_a}^t D`, with `N^X` the Itô integral of an integrand which almost surely agrees with the pair noise on the
window `(s_a, τ]`. `QD.M3.IsPairIncrement` asks the decomposition of `X_{t ∧ τ} - X_{s_a}` for **every** path, with the integrand
cut off outside `(s_a, τ]` and the drift cut off after `τ`. The Itô integral over the window is `exists_window`; the change of
integrand on a null set is `QD.Lib.ItoTools.isItoIntegral_congr`; the drift cut off after `τ` integrates to the drift up to `t ∧ τ`
(`QD.Lib.StoppedIncrement.matTimeIntegral_cut`); and, in a filtration which knows the null sets, the martingale part is changed on a null set to hold
for every path (`exists_mart`). The result is `isPairIncrement_of_ae`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}
section Pair

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}

/-- **(7.20) for every path from (6.8) almost surely.** In a filtration which knows the measurable null sets: if
`N^X` is the Itô integral of an integrand `B` which almost surely is the pair noise on `(s_a, τ]`, and almost surely, at the
times of `[s_a, τ]`, `X = X_{s_a} + (N^X - N^X_{s_a}) + ∫ D` with `D = pairDriftOn` integrable, then `X_{· ∧ τ} - X_{s_a}` is the
pair increment of `QD.M3.IsPairIncrement`. -/
theorem isPairIncrement_of_ae (hEx : QD.ItoIntegralExists.Stmt) (hW : IsBrownianFamily P ℱ Wc)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → ∀ t, MeasurableSet[ℱ t] N)
    {S : Matrix Λ Λ ℝ} {sa : ℝ≥0} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0))
    (hsa : ∀ ω, sa ≤ τ ω) {G Gc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {X : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    {B : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ} {NX : ℝ≥0 → Ω → Matrix Λ Λ ℂ} (hNX : IsItoIntegral P ℱ Wc B NX)
    (hprog : ∀ (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) ι, IsStronglyProgressive ℱ fun t ω =>
      ℓ (if ι.root ∈ (Finset.univ : Finset (Root Λ)) ∧ sa < t ∧ t ≤ τ ω then pairNoise S t (G t ω) (Gc t ω) ι else 0))
    (hB : ∀ᵐ ω ∂P, ∀ ι t, sa < t → t ≤ τ ω → B ι t ω = pairNoise S t (G t ω) (Gc t ω) ι)
    (hX : ∀ᵐ ω ∂P, ∀ t, sa ≤ t → t ≤ τ ω →
      (∀ p q, IntervalIntegrable (fun s : ℝ => M3.pairDriftOn S (s.toNNReal : ℝ) (G s.toNNReal ω) (Gc s.toNNReal ω)
        Finset.univ p q) volume sa t) ∧
      X t ω = X sa ω + (NX t ω - NX sa ω) +
        M3.matTimeIntegral (fun u => M3.pairDriftOn S u (G u ω) (Gc u ω) Finset.univ) sa t)
    (hF : ∀ (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) t, sa ≤ t → Measurable fun ω => ℓ (X (min t (τ ω)) ω - X sa ω -
      M3.matTimeIntegral (fun u => if u ≤ τ ω then M3.pairDriftOn S u (G u ω) (Gc u ω) Finset.univ else 0) sa t)) :
    M3.IsPairIncrement P ℱ Wc S Finset.univ sa τ G Gc (fun t ω => X (min t (τ ω)) ω - X sa ω) := by
  obtain ⟨J, hJ, hJe⟩ := exists_window hEx hW hNX sa τ hτ hsa
  have hJ' := QD.Lib.ItoTools.isItoIntegral_congr hJ hprog (by
    filter_upwards [hB] with ω hω ι t
    by_cases ht : sa < t ∧ t ≤ τ ω
    · simp only [ht, and_self, Finset.mem_univ, ite_true]
      exact hω ι t ht.1 ht.2
    · simp only [ht, Finset.mem_univ, true_and, ite_false])
  set D : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun u ω => M3.pairDriftOn S u (G u ω) (Gc u ω) Finset.univ
  set F : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => if sa ≤ t then X (min t (τ ω)) ω - X sa ω -
    M3.matTimeIntegral (fun u => if u ≤ τ ω then D u ω else 0) sa t else 0 with hFdef
  have hF' : ∀ (ℓ : Module.Dual ℝ (Matrix Λ Λ ℂ)) t, Measurable fun ω => ℓ (F t ω) := fun ℓ t => by
    by_cases ht : sa ≤ t
    · simp only [hFdef, ht, ite_true]
      exact hF ℓ t ht
    · simp only [hFdef, ht, ite_false, map_zero]
      exact measurable_const
  obtain ⟨Mart, hMart, hFM⟩ := exists_mart hnull hJ' hF' sa (by
    filter_upwards [hX, hJe] with ω hω hJω t ht
    simp only [hFdef, ht, ite_true]
    have hm1 : sa ≤ min t (τ ω) := le_min ht (hsa ω)
    obtain ⟨-, hXe⟩ := hω (min t (τ ω)) hm1 (min_le_right _ _)
    rw [QD.Lib.StoppedIncrement.matTimeIntegral_cut (hsa ω) ht, hJω t, min_eq_right ht, hXe]
    abel)
  refine ⟨Mart, hMart, fun t ω ht => ?_⟩
  have h := hFM t ω ht
  simp only [hFdef, ht, ite_true] at h
  rw [← h]
  exact (sub_add_cancel _ _).symm

end Pair

end QD.Propagation
