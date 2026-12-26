module

public import QD.Proofs.ItoFormula.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Second moments of martingale transforms on a grid

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

A finite family of bounded processes `M a` with increments orthogonal to the past, together with bounded "brackets" `β a b`
such that `M a M b - β a b` also has increments orthogonal to the past (`QD.ItoFormula.DiscreteHyp`), is sampled on a monotone
grid `t`. With `ΔM a k = M a (t (k+1)) - M a (t k)` and `Z a b k = ΔM a k ΔM b k - Δβ a b k`:

* `QD.ItoFormula.DiscreteHyp.integral_sq_transform`: `E[(∑ₖ ∑ₐ wₖᵃ ΔMₐ)²] = ∑ₖ ∑ₐ,ᵦ E[wₖᵃ wₖᵇ Δβₐᵦ]` for bounded weights
  known at `t k` (the isometry for elementary integrals);
* `QD.ItoFormula.DiscreteHyp.integral_sq_quadTransform_le`: `E[(∑ₖ ∑ₐ,ᵦ gₖᵃᵇ Zₐᵦ)²] ≤ C² |A|⁴ ∑ₖ ∑ₐ,ᵦ E[Zₐᵦ²]`;
* `QD.ItoFormula.DiscreteHyp.integral_sq_sum_sq_le`: `E[(∑ₖ (ΔMₐ)²)²] ≤ 16 K³ + 16 K²` when `β a a` is monotone.

All random variables involved are bounded, so every product is integrable.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal

namespace QD.ItoFormula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ}

/-- `f` is almost surely bounded. -/
def IsBdd (P : Measure Ω) (f : Ω → ℝ) : Prop := ∃ C, ∀ᵐ ω ∂P, |f ω| ≤ C

namespace IsBdd

variable {f g : Ω → ℝ}

lemma const (c : ℝ) : IsBdd P fun _ => c := ⟨|c|, ae_of_all _ fun _ => le_rfl⟩

lemma add (hf : IsBdd P f) (hg : IsBdd P g) : IsBdd P fun ω => f ω + g ω := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, by filter_upwards [hC, hD] with ω h1 h2 using (abs_add_le _ _).trans (add_le_add h1 h2)⟩

lemma neg (hf : IsBdd P f) : IsBdd P fun ω => -f ω := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, by filter_upwards [hC] with ω h using by rwa [abs_neg]⟩

lemma sub (hf : IsBdd P f) (hg : IsBdd P g) : IsBdd P fun ω => f ω - g ω := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : IsBdd P f) (hg : IsBdd P g) : IsBdd P fun ω => f ω * g ω := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, ?_⟩
  filter_upwards [hC, hD] with ω h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma sum {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, IsBdd P (F i)) :
    IsBdd P fun ω => ∑ i ∈ s, F i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (mem_insert_self i s)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

lemma integrable [IsFiniteMeasure P] (hf : IsBdd P f) (hm : AEStronglyMeasurable f P) : Integrable f P := by
  obtain ⟨C, hC⟩ := hf
  exact Integrable.of_bound hm C (hC.mono fun _ h => by rwa [Real.norm_eq_abs])

lemma sq (hf : IsBdd P f) : IsBdd P fun ω => f ω ^ 2 := by
  simpa only [_root_.sq] using hf.mul hf

lemma integrable_sq [IsFiniteMeasure P] (hf : IsBdd P f) (hm : AEStronglyMeasurable f P) :
    Integrable (fun ω => f ω ^ 2) P :=
  (hf.mul hf).integrable (hm.mul hm) |>.congr (ae_of_all _ fun _ => (_root_.sq _).symm)

end IsBdd

lemma aesm_finset_sum {m : MeasurableSpace Ω} {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, (@AEStronglyMeasurable _ _ _ (m)) (F i) P) : (@AEStronglyMeasurable _ _ _ (m)) (fun ω => ∑ i ∈ s, F i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (m := m) (μ := P) (b := (0 : ℝ)))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (mem_insert_self i s)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

/-- Orthogonal increments on a grid: if each `Y k` is known at `t (k+1)`, bounded, and orthogonal to bounded weights known at
`t k`, then the second moment of the sum is the sum of the second moments. -/
lemma integral_sq_sum_eq [IsFiniteMeasure P] {t : ℕ → ℝ≥0} (ht : Monotone t) (Y : ℕ → Ω → ℝ)
    (hYm : ∀ k, (@AEStronglyMeasurable _ _ _ (𝒢 (t (k + 1)))) (Y k) P) (hYb : ∀ k, IsBdd P (Y k))
    (horth : ∀ k (W : Ω → ℝ), (@AEStronglyMeasurable _ _ _ (𝒢 (t k))) W P → IsBdd P W → ∫ ω, W ω * Y k ω ∂P = 0)
    (N : ℕ) : ∫ ω, (∑ k ∈ range N, Y k ω) ^ 2 ∂P = ∑ k ∈ range N, ∫ ω, Y k ω ^ 2 ∂P := by
  have hSm (n : ℕ) : (@AEStronglyMeasurable _ _ _ (𝒢 (t n))) (fun ω => ∑ k ∈ range n, Y k ω) P := by
    refine aesm_finset_sum _ fun k hk => (hYm k).mono (𝒢.mono (ht ?_))
    exact Nat.succ_le_of_lt (mem_range.1 hk)
  have hSb (n : ℕ) : IsBdd P fun ω => ∑ k ∈ range n, Y k ω := IsBdd.sum _ fun k _ => hYb k
  have hYa (k : ℕ) : AEStronglyMeasurable (Y k) P := (hYm k).mono (𝒢.le _)
  have hSa (n : ℕ) : AEStronglyMeasurable (fun ω => ∑ k ∈ range n, Y k ω) P := (hSm n).mono (𝒢.le _)
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have h1 : Integrable (fun ω => (∑ k ∈ range n, Y k ω) ^ 2) P := (hSb n).integrable_sq (hSa n)
    have h2 : Integrable (fun ω => 2 * ((∑ k ∈ range n, Y k ω) * Y n ω)) P :=
      ((IsBdd.const 2).mul ((hSb n).mul (hYb n))).integrable (aestronglyMeasurable_const.mul ((hSa n).mul (hYa n)))
    have h3 : Integrable (fun ω => Y n ω ^ 2) P := (hYb n).integrable_sq (hYa n)
    have h12 : Integrable (fun ω => (∑ k ∈ range n, Y k ω) ^ 2 + 2 * ((∑ k ∈ range n, Y k ω) * Y n ω)) P :=
      h1.add h2
    have hexp : (fun ω => (∑ k ∈ range n, Y k ω + Y n ω) ^ 2) =
        fun ω => (∑ k ∈ range n, Y k ω) ^ 2 + 2 * ((∑ k ∈ range n, Y k ω) * Y n ω) + Y n ω ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add h12 h3, integral_add h1 h2, ih, integral_const_mul,
      horth n _ (hSm n) (hSb n), mul_zero, add_zero]

variable {A : Type*}

/-- The hypotheses on the sampled processes. -/
structure DiscreteHyp (P : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ) (M : A → ℝ≥0 → Ω → ℝ) (β : A → A → ℝ≥0 → Ω → ℝ)
    (K : ℝ) : Prop where
  incr : ∀ a, IncrMart P 𝒢 (M a)
  incr2 : ∀ a b, IncrMart P 𝒢 fun u ω => M a u ω * M b u ω - β a b u ω
  meas : ∀ a u, (@AEStronglyMeasurable _ _ _ (𝒢 u)) (M a u) P
  measβ : ∀ a b u, (@AEStronglyMeasurable _ _ _ (𝒢 u)) (β a b u) P
  bdd : ∀ᵐ ω ∂P, ∀ a u, |M a u ω| ≤ K
  bddβ : ∀ᵐ ω ∂P, ∀ a b u, |β a b u ω| ≤ K

namespace DiscreteHyp

variable {M : A → ℝ≥0 → Ω → ℝ} {β : A → A → ℝ≥0 → Ω → ℝ} {K : ℝ} (h : DiscreteHyp P 𝒢 M β K)
include h

lemma isBdd (a : A) (u : ℝ≥0) : IsBdd P (M a u) := ⟨K, h.bdd.mono fun _ hω => hω a u⟩

lemma isBddβ (a b : A) (u : ℝ≥0) : IsBdd P (β a b u) := ⟨K, h.bddβ.mono fun _ hω => hω a b u⟩

lemma aesm (a : A) (u : ℝ≥0) : AEStronglyMeasurable (M a u) P := (h.meas a u).mono (𝒢.le u)

lemma aesmβ (a b : A) (u : ℝ≥0) : AEStronglyMeasurable (β a b u) P := (h.measβ a b u).mono (𝒢.le u)

/-- `Z` is integrable (it is bounded). -/
lemma isBdd_Z (a b : A) (s u : ℝ≥0) :
    IsBdd P fun ω => (M a u ω - M a s ω) * (M b u ω - M b s ω) - (β a b u ω - β a b s ω) :=
  (((h.isBdd a u).sub (h.isBdd a s)).mul ((h.isBdd b u).sub (h.isBdd b s))).sub
    ((h.isBddβ a b u).sub (h.isBddβ a b s))

lemma aesm_Z (a b : A) (s u : ℝ≥0) (hsu : s ≤ u) :
    (@AEStronglyMeasurable _ _ _ (𝒢 u)) (fun ω => (M a u ω - M a s ω) * (M b u ω - M b s ω) - (β a b u ω - β a b s ω)) P :=
  (((h.meas a u).sub ((h.meas a s).mono (𝒢.mono hsu))).mul ((h.meas b u).sub ((h.meas b s).mono (𝒢.mono hsu)))).sub
    ((h.measβ a b u).sub ((h.measβ a b s).mono (𝒢.mono hsu)))

variable [IsFiniteMeasure P]

/-- `Z = ΔM_a ΔM_b - Δβ_ab` is orthogonal to bounded weights known at the start of the interval. -/
lemma integral_mul_Z {s u : ℝ≥0} (hsu : s ≤ u) (a b : A) {W : Ω → ℝ} (hW : (@AEStronglyMeasurable _ _ _ (𝒢 s)) W P)
    (hWb : IsBdd P W) :
    ∫ ω, W ω * ((M a u ω - M a s ω) * (M b u ω - M b s ω) - (β a b u ω - β a b s ω)) ∂P = 0 := by
  obtain ⟨C, hC⟩ := id hWb
  have hint (X : ℝ≥0 → Ω → ℝ) (hX : IncrMart P 𝒢 X) : Integrable (fun ω => W ω * (X u ω - X s ω)) P :=
    ((hX s u hsu).1.bdd_mul (c := C) (hW.mono (𝒢.le s)) (hC.mono fun _ h => by rwa [Real.norm_eq_abs]))
  have e1 := (h.incr2 a b).integral_mul_eq_zero hsu hW hC
  have e2 := (h.incr b).integral_mul_eq_zero hsu (W := fun ω => W ω * M a s ω) (hW.mul (h.meas a s))
    (hWb := (hWb.mul (h.isBdd a s)).choose_spec)
  have e3 := (h.incr a).integral_mul_eq_zero hsu (W := fun ω => W ω * M b s ω) (hW.mul (h.meas b s))
    (hWb := (hWb.mul (h.isBdd b s)).choose_spec)
  have i1 := hint _ (h.incr2 a b)
  have i2 : Integrable (fun ω => W ω * M a s ω * (M b u ω - M b s ω)) P := by
    have := (hWb.mul (h.isBdd a s)).choose_spec
    exact (h.incr b s u hsu).1.bdd_mul (hW.mono (𝒢.le s) |>.mul (h.aesm a s))
      (this.mono fun _ h => by rwa [Real.norm_eq_abs])
  have i3 : Integrable (fun ω => W ω * M b s ω * (M a u ω - M a s ω)) P := by
    have := (hWb.mul (h.isBdd b s)).choose_spec
    exact (h.incr a s u hsu).1.bdd_mul (hW.mono (𝒢.le s) |>.mul (h.aesm b s))
      (this.mono fun _ h => by rwa [Real.norm_eq_abs])
  have hfun : (fun ω => W ω * ((M a u ω - M a s ω) * (M b u ω - M b s ω) - (β a b u ω - β a b s ω))) =
      fun ω => W ω * ((M a u ω * M b u ω - β a b u ω) - (M a s ω * M b s ω - β a b s ω)) -
        W ω * M a s ω * (M b u ω - M b s ω) - W ω * M b s ω * (M a u ω - M a s ω) := by
    ext ω; ring
  have i12 : Integrable (fun ω => W ω * ((M a u ω * M b u ω - β a b u ω) - (M a s ω * M b s ω - β a b s ω)) -
      W ω * M a s ω * (M b u ω - M b s ω)) P := i1.sub i2
  rw [hfun, integral_sub i12 i3, integral_sub i1 i2, e1, e2, e3, sub_zero, sub_zero]

variable [Fintype A] {t : ℕ → ℝ≥0}

/-- **Isometry for elementary integrals.** -/
lemma integral_sq_transform (ht : Monotone t) (w : ℕ → A → Ω → ℝ)
    (hwm : ∀ k a, (@AEStronglyMeasurable _ _ _ (𝒢 (t k))) (w k a) P) (hwb : ∀ k a, IsBdd P (w k a)) (N : ℕ) :
    ∫ ω, (∑ k ∈ range N, ∑ a, w k a ω * (M a (t (k + 1)) ω - M a (t k) ω)) ^ 2 ∂P =
      ∑ k ∈ range N, ∑ a, ∑ b, ∫ ω, w k a ω * w k b ω * (β a b (t (k + 1)) ω - β a b (t k) ω) ∂P := by
  have htk (k : ℕ) : t k ≤ t (k + 1) := ht (Nat.le_succ k)
  rw [integral_sq_sum_eq ht (fun k ω => ∑ a, w k a ω * (M a (t (k + 1)) ω - M a (t k) ω))
    (fun k => aesm_finset_sum _ fun a _ =>
      ((hwm k a).mono (𝒢.mono (htk k))).mul ((h.meas a _).sub ((h.meas a _).mono (𝒢.mono (htk k)))))
    (fun k => IsBdd.sum _ fun a _ => (hwb k a).mul ((h.isBdd a _).sub (h.isBdd a _))) ?_ N]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hsq (ω : Ω) : (∑ a, w k a ω * (M a (t (k + 1)) ω - M a (t k) ω)) ^ 2 =
        ∑ a, ∑ b, w k a ω * w k b ω * ((M a (t (k + 1)) ω - M a (t k) ω) * (M b (t (k + 1)) ω - M b (t k) ω)) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsq]
    have hab (a b : A) : ∫ ω, w k a ω * w k b ω * ((M a (t (k + 1)) ω - M a (t k) ω) *
        (M b (t (k + 1)) ω - M b (t k) ω)) ∂P =
        ∫ ω, w k a ω * w k b ω * (β a b (t (k + 1)) ω - β a b (t k) ω) ∂P := by
      have hW : (@AEStronglyMeasurable _ _ _ (𝒢 (t k))) (fun ω => w k a ω * w k b ω) P := (hwm k a).mul (hwm k b)
      have hWb : IsBdd P fun ω => w k a ω * w k b ω := (hwb k a).mul (hwb k b)
      have e := h.integral_mul_Z (htk k) a b hW hWb
      have iZ := ((hWb.mul (h.isBdd_Z a b (t k) (t (k + 1)))).integrable
        ((hW.mono (𝒢.le _)).mul ((h.aesm_Z a b (t k) (t (k + 1)) (htk k)).mono (𝒢.le _))))
      have iβ := (hWb.mul ((h.isBddβ a b (t (k + 1))).sub (h.isBddβ a b (t k)))).integrable
        ((hW.mono (𝒢.le _)).mul ((h.aesmβ a b (t (k + 1))).sub (h.aesmβ a b (t k))))
      rw [← zero_add (∫ ω, w k a ω * w k b ω * (β a b (t (k + 1)) ω - β a b (t k) ω) ∂P), ← e,
        ← integral_add iZ iβ]
      congr 1; ext ω; ring
    have hint (a b : A) : Integrable (fun ω => w k a ω * w k b ω * ((M a (t (k + 1)) ω - M a (t k) ω) *
        (M b (t (k + 1)) ω - M b (t k) ω))) P :=
      (((hwb k a).mul (hwb k b)).mul (((h.isBdd a _).sub (h.isBdd a _)).mul ((h.isBdd b _).sub (h.isBdd b _)))).integrable
        ((((hwm k a).mono (𝒢.le _)).mul ((hwm k b).mono (𝒢.le _))).mul
          (((h.aesm a _).sub (h.aesm a _)).mul ((h.aesm b _).sub (h.aesm b _))))
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b]
    exact Finset.sum_congr rfl fun b _ => hab a b
  · intro k W hW hWb
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a _ => ?_
      have := (h.incr a).integral_mul_eq_zero (htk k) (W := fun ω => W ω * w k a ω) (hW.mul (hwm k a))
        (hWb.mul (hwb k a)).choose_spec
      rw [← this]; congr 1; ext ω; ring
    · intro a _
      refine Integrable.congr (f := fun ω => W ω * w k a ω * (M a (t (k + 1)) ω - M a (t k) ω)) ?_
        (ae_of_all _ fun ω => by ring)
      exact ((hWb.mul (hwb k a)).mul ((h.isBdd a _).sub (h.isBdd a _))).integrable
        (((hW.mono (𝒢.le _)).mul ((hwm k a).mono (𝒢.le _))).mul ((h.aesm a _).sub (h.aesm a _)))

/-- **Second moment of quadratic transforms.** -/
lemma integral_sq_quadTransform_le (ht : Monotone t) (g : ℕ → A → A → Ω → ℝ)
    (hgm : ∀ k a b, (@AEStronglyMeasurable _ _ _ (𝒢 (t k))) (g k a b) P) {C : ℝ} (hgb : ∀ᵐ ω ∂P, ∀ k a b, |g k a b ω| ≤ C)
    (N : ℕ) :
    ∫ ω, (∑ k ∈ range N, ∑ a, ∑ b, g k a b ω * ((M a (t (k + 1)) ω - M a (t k) ω) *
        (M b (t (k + 1)) ω - M b (t k) ω) - (β a b (t (k + 1)) ω - β a b (t k) ω))) ^ 2 ∂P ≤
      (Fintype.card A : ℝ) ^ 2 * C ^ 2 * ∑ k ∈ range N, ∑ a, ∑ b, ∫ ω, ((M a (t (k + 1)) ω - M a (t k) ω) *
        (M b (t (k + 1)) ω - M b (t k) ω) - (β a b (t (k + 1)) ω - β a b (t k) ω)) ^ 2 ∂P := by
  have htk (k : ℕ) : t k ≤ t (k + 1) := ht (Nat.le_succ k)
  set Z : ℕ → A → A → Ω → ℝ := fun k a b ω => (M a (t (k + 1)) ω - M a (t k) ω) *
    (M b (t (k + 1)) ω - M b (t k) ω) - (β a b (t (k + 1)) ω - β a b (t k) ω) with hZ
  have hgB (k : ℕ) (a b : A) : IsBdd P (g k a b) := ⟨C, hgb.mono fun _ h => h k a b⟩
  have hZa (k : ℕ) (a b : A) : AEStronglyMeasurable (Z k a b) P := (h.aesm_Z a b _ _ (htk k)).mono (𝒢.le _)
  have hZb (k : ℕ) (a b : A) : IsBdd P (Z k a b) := h.isBdd_Z a b _ _
  rw [integral_sq_sum_eq ht (fun k ω => ∑ a, ∑ b, g k a b ω * Z k a b ω)
    (fun k => aesm_finset_sum _ fun a _ =>
      aesm_finset_sum _ fun b _ => ((hgm k a b).mono (𝒢.mono (htk k))).mul
        (h.aesm_Z a b _ _ (htk k)))
    (fun k => IsBdd.sum _ fun a _ => IsBdd.sum _ fun b _ => (hgB k a b).mul (hZb k a b)) ?_ N]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpt : ∀ᵐ ω ∂P, (∑ a, ∑ b, g k a b ω * Z k a b ω) ^ 2 ≤
        (Fintype.card A : ℝ) ^ 2 * C ^ 2 * ∑ a, ∑ b, Z k a b ω ^ 2 := by
      filter_upwards [hgb] with ω hω
      have h1 : (∑ a, ∑ b, g k a b ω * Z k a b ω) ^ 2 ≤
          (Fintype.card A : ℝ) * ∑ a, (∑ b, g k a b ω * Z k a b ω) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset A)) (f := fun a => ∑ b, g k a b ω * Z k a b ω)
      have h2 (a : A) : (∑ b, g k a b ω * Z k a b ω) ^ 2 ≤ (Fintype.card A : ℝ) * ∑ b, (g k a b ω * Z k a b ω) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset A)) (f := fun b => g k a b ω * Z k a b ω)
      have h3 (a b : A) : (g k a b ω * Z k a b ω) ^ 2 ≤ C ^ 2 * Z k a b ω ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (g k a b ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω k a b) 2
      calc (∑ a, ∑ b, g k a b ω * Z k a b ω) ^ 2
          ≤ (Fintype.card A : ℝ) * ∑ a, (∑ b, g k a b ω * Z k a b ω) ^ 2 := h1
        _ ≤ (Fintype.card A : ℝ) * ∑ a, ((Fintype.card A : ℝ) * ∑ b, C ^ 2 * Z k a b ω ^ 2) := by
          gcongr with a
          exact (h2 a).trans (by gcongr with b; exact h3 a b)
        _ = (Fintype.card A : ℝ) ^ 2 * C ^ 2 * ∑ a, ∑ b, Z k a b ω ^ 2 := by
          simp_rw [← Finset.mul_sum]; ring
    have hiZ (a b : A) : Integrable (fun ω => Z k a b ω ^ 2) P :=
      (hZb k a b).integrable_sq (hZa k a b)
    have hiS : Integrable (fun ω => (∑ a, ∑ b, g k a b ω * Z k a b ω) ^ 2) P :=
      IsBdd.integrable_sq (IsBdd.sum _ fun a _ => IsBdd.sum _ fun b _ => (hgB k a b).mul (hZb k a b))
        (aesm_finset_sum _ fun a _ => aesm_finset_sum _ fun b _ => ((hgm k a b).mono (𝒢.le _)).mul (hZa k a b))
    calc ∫ ω, (∑ a, ∑ b, g k a b ω * Z k a b ω) ^ 2 ∂P
        ≤ ∫ ω, (Fintype.card A : ℝ) ^ 2 * C ^ 2 * ∑ a, ∑ b, Z k a b ω ^ 2 ∂P :=
          integral_mono_ae hiS
            ((integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hiZ a b).const_mul _) hpt
      _ = (Fintype.card A : ℝ) ^ 2 * C ^ 2 * ∑ a, ∑ b, ∫ ω, Z k a b ω ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hiZ a b]
          congr 1
          exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hiZ a b
  · intro k W hW hWb
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun b _ => ?_
        have := h.integral_mul_Z (htk k) a b (W := fun ω => W ω * g k a b ω) (hW.mul (hgm k a b))
          (hWb.mul (hgB k a b))
        rw [← this]; congr 1; ext ω; simp only [hZ]; ring
      · intro b _
        exact ((hWb.mul (hgB k a b)).mul (hZb k a b)).integrable
          (((hW.mono (𝒢.le _)).mul ((hgm k a b).mono (𝒢.le _))).mul (hZa k a b)) |>.congr
            (ae_of_all _ fun ω => by ring)
    · intro a _
      refine integrable_finsetSum _ fun b _ => ?_
      exact ((hWb.mul (hgB k a b)).mul (hZb k a b)).integrable
        (((hW.mono (𝒢.le _)).mul ((hgm k a b).mono (𝒢.le _))).mul (hZa k a b)) |>.congr
          (ae_of_all _ fun ω => by ring)

omit [Fintype A] in
/-- **Fourth moment of the discrete quadratic variation** (for a monotone bracket). -/
lemma integral_sq_sum_sq_le [IsProbabilityMeasure P] (ht : Monotone t) (a : A)
    (hmono : ∀ᵐ ω ∂P, Monotone fun u => β a a u ω) (hK : 0 ≤ K) (N : ℕ) :
    ∫ ω, (∑ k ∈ range N, (M a (t (k + 1)) ω - M a (t k) ω) ^ 2) ^ 2 ∂P ≤ 16 * K ^ 3 + 16 * K ^ 2 := by
  have htk (k : ℕ) : t k ≤ t (k + 1) := ht (Nat.le_succ k)
  set x : ℕ → Ω → ℝ := fun k ω => (M a (t (k + 1)) ω - M a (t k) ω) ^ 2 with hx
  set y : ℕ → Ω → ℝ := fun k ω => β a a (t (k + 1)) ω - β a a (t k) ω with hy
  set Z : ℕ → Ω → ℝ := fun k ω => (M a (t (k + 1)) ω - M a (t k) ω) * (M a (t (k + 1)) ω - M a (t k) ω) -
    (β a a (t (k + 1)) ω - β a a (t k) ω) with hZdef
  have hZm (k : ℕ) : (@AEStronglyMeasurable _ _ _ (𝒢 (t (k + 1)))) (Z k) P := h.aesm_Z a a _ _ (htk k)
  have hZb (k : ℕ) : IsBdd P (Z k) := h.isBdd_Z a a _ _
  have hZa (k : ℕ) : AEStronglyMeasurable (Z k) P := (hZm k).mono (𝒢.le _)
  have hxa (k : ℕ) : AEStronglyMeasurable (x k) P := ((h.aesm a _).sub (h.aesm a _)).pow 2
  have hxb (k : ℕ) : IsBdd P (x k) := ((h.isBdd a _).sub (h.isBdd a _)).sq
  have hya (k : ℕ) : AEStronglyMeasurable (y k) P := (h.aesmβ a a _).sub (h.aesmβ a a _)
  have hyb (k : ℕ) : IsBdd P (y k) := (h.isBddβ a a _).sub (h.isBddβ a a _)
  have hxi (k : ℕ) : Integrable (x k) P := (hxb k).integrable (hxa k)
  have hyi (k : ℕ) : Integrable (y k) P := (hyb k).integrable (hya k)
  have hxy (k : ℕ) : ∫ ω, x k ω ∂P = ∫ ω, y k ω ∂P := by
    have e := h.integral_mul_Z (htk k) a a (W := fun _ => 1) aestronglyMeasurable_const (IsBdd.const 1)
    have e' : ∫ ω, (x k ω - y k ω) ∂P = 0 := by
      rw [← e]; congr 1; ext ω; simp only [hx, hy]; ring
    rw [integral_sub (hxi k) (hyi k)] at e'
    linarith
  have hsumZ := integral_sq_sum_eq ht Z hZm hZb (fun k W hW hWb => h.integral_mul_Z (htk k) a a hW hWb) N
  have hpt : ∀ᵐ ω ∂P, ∀ k, 0 ≤ y k ω ∧ y k ω ≤ 2 * K ∧ x k ω ≤ 4 * K ^ 2 ∧ 0 ≤ x k ω := by
    filter_upwards [h.bdd, h.bddβ, hmono] with ω h1 h2 h3 k
    refine ⟨sub_nonneg.2 (h3 (htk k)), ?_, ?_, _root_.sq_nonneg _⟩
    · have := abs_le.1 (h2 a a (t (k + 1))); have := abs_le.1 (h2 a a (t k))
      simp only [hy]; linarith
    · have hd : |M a (t (k + 1)) ω - M a (t k) ω| ≤ 2 * K :=
        (abs_sub _ _).trans (by linarith [h1 a (t (k + 1)), h1 a (t k)])
      simp only [hx]
      rw [← sq_abs]
      calc |M a (t (k + 1)) ω - M a (t k) ω| ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
        _ = 4 * K ^ 2 := by ring
  have hZsq (k : ℕ) : ∫ ω, Z k ω ^ 2 ∂P ≤ (4 * K ^ 2 + 2 * K) * ∫ ω, y k ω ∂P := by
    calc ∫ ω, Z k ω ^ 2 ∂P ≤ ∫ ω, (4 * K ^ 2 * x k ω + 2 * K * y k ω) ∂P := by
          refine integral_mono_ae ((hZb k).integrable_sq (hZa k)) (((hxi k).const_mul _).add ((hyi k).const_mul _)) ?_
          filter_upwards [hpt] with ω hω
          obtain ⟨hy0, hy1, hx1, hx0⟩ := hω k
          have hZ : Z k ω = x k ω - y k ω := by simp only [hZdef, hx, hy]; ring
          rw [hZ]
          nlinarith
      _ = (4 * K ^ 2 + 2 * K) * ∫ ω, y k ω ∂P := by
          rw [integral_add ((hxi k).const_mul _) ((hyi k).const_mul _), integral_const_mul, integral_const_mul,
            hxy k]
          ring
  have hsy : ∑ k ∈ range N, ∫ ω, y k ω ∂P ≤ 2 * K := by
    rw [← integral_finsetSum _ fun k _ => hyi k]
    calc ∫ ω, ∑ k ∈ range N, y k ω ∂P ≤ ∫ _ω, 2 * K ∂P := by
          refine integral_mono_ae (integrable_finsetSum _ fun k _ => hyi k) (integrable_const _) ?_
          filter_upwards [h.bddβ] with ω h2
          simp only [hy]
          rw [Finset.sum_range_sub (fun k => β a a (t k) ω)]
          have := abs_le.1 (h2 a a (t N)); have := abs_le.1 (h2 a a (t 0))
          linarith
      _ = 2 * K := by simp
  have hsy0 : 0 ≤ ∑ k ∈ range N, ∫ ω, y k ω ∂P :=
    Finset.sum_nonneg fun k _ => integral_nonneg_of_ae (hpt.mono fun ω hω => (hω k).1)
  have hSZ : Integrable (fun ω => (∑ k ∈ range N, Z k ω) ^ 2) P :=
    (IsBdd.sum _ fun k _ => hZb k).integrable_sq (aesm_finset_sum _ fun k _ => hZa k)
  have hS : Integrable (fun ω => (∑ k ∈ range N, x k ω) ^ 2) P :=
    (IsBdd.sum _ fun k _ => hxb k).integrable_sq (aesm_finset_sum _ fun k _ => hxa k)
  calc ∫ ω, (∑ k ∈ range N, x k ω) ^ 2 ∂P ≤ ∫ ω, (2 * (∑ k ∈ range N, Z k ω) ^ 2 + 8 * K ^ 2) ∂P := by
        refine integral_mono_ae hS ((hSZ.const_mul 2).add (integrable_const _)) ?_
        filter_upwards [hpt, h.bddβ] with ω hω h2
        have hsum : ∑ k ∈ range N, x k ω = ∑ k ∈ range N, Z k ω + ∑ k ∈ range N, y k ω := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by simp only [hZdef, hx, hy]; ring
        have hy0 : 0 ≤ ∑ k ∈ range N, y k ω := Finset.sum_nonneg fun k _ => (hω k).1
        have hy1 : ∑ k ∈ range N, y k ω ≤ 2 * K := by
          simp only [hy]
          rw [Finset.sum_range_sub (fun k => β a a (t k) ω)]
          have := abs_le.1 (h2 a a (t N)); have := abs_le.1 (h2 a a (t 0))
          linarith
        rw [hsum]
        nlinarith [_root_.sq_nonneg (∑ k ∈ range N, Z k ω - ∑ k ∈ range N, y k ω)]
    _ = 2 * ∑ k ∈ range N, ∫ ω, Z k ω ^ 2 ∂P + 8 * K ^ 2 := by
        rw [integral_add (hSZ.const_mul 2) (integrable_const _), integral_const_mul, hsumZ]
        simp
    _ ≤ 2 * ((4 * K ^ 2 + 2 * K) * (2 * K)) + 8 * K ^ 2 := by
        gcongr
        calc ∑ k ∈ range N, ∫ ω, Z k ω ^ 2 ∂P ≤ ∑ k ∈ range N, (4 * K ^ 2 + 2 * K) * ∫ ω, y k ω ∂P :=
              Finset.sum_le_sum fun k _ => hZsq k
          _ = (4 * K ^ 2 + 2 * K) * ∑ k ∈ range N, ∫ ω, y k ω ∂P := by rw [Finset.mul_sum]
          _ ≤ (4 * K ^ 2 + 2 * K) * (2 * K) := mul_le_mul_of_nonneg_left hsy (by positivity)
    _ = 16 * K ^ 3 + 16 * K ^ 2 := by ring

end DiscreteHyp

end QD.ItoFormula
