module

public import QD.Proofs.ItoFormula.Path
public import QD.Proofs.ItoFormula.Stopping

/-!
# Pathwise identities for increments of the polarized brackets

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

* `QD.ItoFormula.BrkPath b ω`: along the path `ω`, the products `bᵃbᵃ'` are locally integrable and `brk b a a'` is their time
  integral (almost sure by `QD.ItoFormula.JointIto.ae_brk_eq`).
* `QD.ItoFormula.BrkPath.sum_g`: a quadratic combination `∑ g_{aa'} Δbrk_{aa'}` of bracket increments is the time integral of
  `∑ᵢ ∑ g_{aa'} bᵃᵢ bᵃ'ᵢ`.
* Times stopped at `R` (`clampTime 0 · R`) and sums of integrals over consecutive stopped intervals.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset intervalIntegral
open scoped NNReal

namespace QD.ItoFormula

lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum (μ := volume) s h
  rwa [Finset.sum_fn] at this

section Brk

variable {Ω : Type*} {κ : Type*} [Fintype κ] {A : Type*} [Fintype A] [DecidableEq A]

/-- The pathwise bracket identities along `ω`. -/
def BrkPath (b : A → κ → ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  (∀ a a' i (T : ℝ≥0), IntervalIntegrable (fun s : ℝ => b a i s.toNNReal ω * b a' i s.toNNReal ω) volume 0 T) ∧
    ∀ a a' (u : ℝ≥0), brk b a a' u ω = QD.timeIntegral (fun s => ∑ i, b a i s ω * b a' i s ω) 0 u

variable {b : A → κ → ℝ≥0 → Ω → ℝ} {ω : Ω}

lemma BrkPath.intervalIntegrable (h : BrkPath b ω) (a a' : A) (i : κ) (u v : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => b a i s.toNNReal ω * b a' i s.toNNReal ω) volume u v :=
  (h.1 a a' i u).symm.trans (h.1 a a' i v)

lemma BrkPath.intervalIntegrable_sum (h : BrkPath b ω) (a a' : A) (u v : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => ∑ i, b a i s.toNNReal ω * b a' i s.toNNReal ω) volume u v :=
  intervalIntegrable_fun_sum _ fun i _ => h.intervalIntegrable a a' i u v

lemma BrkPath.brk_sub (h : BrkPath b ω) (a a' : A) (u v : ℝ≥0) :
    brk b a a' v ω - brk b a a' u ω = ∫ s in (u : ℝ)..v, ∑ i, b a i s.toNNReal ω * b a' i s.toNNReal ω := by
  rw [h.2, h.2]
  simp only [QD.timeIntegral]
  exact integral_interval_sub_left (h.intervalIntegrable_sum a a' 0 v) (h.intervalIntegrable_sum a a' 0 u)

lemma BrkPath.sum_g (h : BrkPath b ω) (g : A → A → ℝ) (u v : ℝ≥0) :
    ∑ a, ∑ a', g a a' * (brk b a a' v ω - brk b a a' u ω) =
      ∫ s in (u : ℝ)..v, ∑ i, ∑ a, ∑ a', g a a' * (b a i s.toNNReal ω * b a' i s.toNNReal ω) := by
  have e : (fun s : ℝ => ∑ i, ∑ a, ∑ a', g a a' * (b a i s.toNNReal ω * b a' i s.toNNReal ω)) =
      fun s => ∑ a, ∑ a', g a a' * ∑ i, b a i s.toNNReal ω * b a' i s.toNNReal ω := by
    funext s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [e, integral_finsetSum fun a _ => intervalIntegrable_fun_sum _ fun a' _ =>
    (h.intervalIntegrable_sum a a' u v).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum fun a' _ => (h.intervalIntegrable_sum a a' u v).const_mul _]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [intervalIntegral.integral_const_mul, h.brk_sub]

end Brk

section Clamp0

lemma coe_clampTime_zero (t : ℝ≥0) (R : WithTop ℝ≥0) : (clampTime 0 t R : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) R := by
  rw [coe_clampTime, max_eq_right (by simp)]

lemma clampTime_zero_mono (R : WithTop ℝ≥0) : Monotone fun t => clampTime 0 t R := by
  intro a b hab
  refine WithTop.coe_le_coe.1 ?_
  simp only [coe_clampTime_zero]
  exact min_le_min_right _ (WithTop.coe_le_coe.2 hab)

lemma clampTime_zero_le (t : ℝ≥0) (R : WithTop ℝ≥0) : clampTime 0 t R ≤ t :=
  WithTop.coe_le_coe.1 (by rw [coe_clampTime_zero]; exact min_le_left _ _)

lemma clampTime_zero_of_lt {a b : ℝ≥0} {R : WithTop ℝ≥0} (h : clampTime 0 a R < clampTime 0 b R) :
    clampTime 0 a R = a := by
  have h' := WithTop.coe_lt_coe.2 h
  rw [coe_clampTime_zero, coe_clampTime_zero] at h'
  refine WithTop.coe_injective ?_
  rw [coe_clampTime_zero]
  rcases le_total (a : WithTop ℝ≥0) R with haR | hRa
  · exact min_eq_left haR
  · rw [min_eq_right hRa] at h'
    exact absurd (lt_of_lt_of_le h' (min_le_right _ _)) (lt_irrefl _)

end Clamp0

/-- Integrals over consecutive intervals of functions bounded by `g` on the nondegenerate ones. -/
lemma sum_integral_le {c : ℕ → ℝ} (hc : Monotone c) (N : ℕ) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ k, IntervalIntegrable (f k) volume (c k) (c (k + 1))) (hg : IntervalIntegrable g volume (c 0) (c N))
    (hle : ∀ k < N, c k < c (k + 1) → ∀ s ∈ Icc (c k) (c (k + 1)), f k s ≤ g s) :
    ∑ k ∈ range N, ∫ s in c k..c (k + 1), f k s ≤ ∫ s in c 0..c N, g s := by
  have hgk : ∀ k < N, IntervalIntegrable g volume (c k) (c (k + 1)) := fun k hk => by
    refine hg.mono_set ?_
    rw [uIcc_of_le (hc (Nat.le_succ k)), uIcc_of_le (hc (Nat.zero_le N))]
    exact Icc_subset_Icc (hc (Nat.zero_le k)) (hc hk)
  rw [← sum_integral_adjacent_intervals fun k hk => hgk k hk]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rcases (hc (Nat.le_succ k)).lt_or_eq with hlt | heq
  · exact integral_mono_on hlt.le (hf k) (hgk k hk') (hle k hk' hlt)
  · rw [heq, integral_same, integral_same]

lemma sum_integral_nonneg {c : ℕ → ℝ} (hc : Monotone c) (N : ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ k s, 0 ≤ f k s) :
    0 ≤ ∑ k ∈ range N, ∫ s in c k..c (k + 1), f k s :=
  Finset.sum_nonneg fun k _ => integral_nonneg (hc (Nat.le_succ k)) fun s _ => hf k s

end QD.ItoFormula
