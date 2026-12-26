module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod

/-!
# Proposition 17.1, Step 1: a net of the parameter range with one point in each occupied mesh cube

proof of Proposition 17.1: "take a net of mesh `r^{-10}` in the three real variables `(E_1, E_2, η)` of (17.2), with
one point of the range in each occupied mesh cube. There are at most `Cr^{30}` additional points."

* `exists_cell_net`: for a cell map with values in a finite set, one point of `A` in each occupied cell;
* `exists_mesh_net`: for `A ⊆ ℝ³` inside a box `[lo, hi]³`, a net `N ⊆ A` with at most `(⌊hi/h⌋ + 1 - ⌊lo/h⌋)₊³` points, every
  point of `A` within `h` of a point of `N` in each coordinate.
-/

@[expose] public section

namespace QD.PResponse

/-- **One point in each occupied cell.** -/
lemma exists_cell_net {α κ : Type*} [DecidableEq α] (A : Set α) (cell : α → κ) (K : Finset κ)
    (hK : ∀ x ∈ A, cell x ∈ K) :
    ∃ N : Finset α, (∀ y ∈ N, y ∈ A) ∧ N.card ≤ K.card ∧ ∀ x ∈ A, ∃ y ∈ N, cell y = cell x := by
  classical
  let K' := K.filter fun k => ∃ x ∈ A, cell x = k
  let rep : K' → α := fun k => ((Finset.mem_filter.1 k.2).2).choose
  have hrep : ∀ k : K', rep k ∈ A ∧ cell (rep k) = k := fun k => ((Finset.mem_filter.1 k.2).2).choose_spec
  refine ⟨K'.attach.image rep, fun y hy => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hrep k).1
  · exact Finset.card_image_le.trans ((Finset.card_attach).trans_le (Finset.card_filter_le _ _))
  · have hk : cell x ∈ K' := Finset.mem_filter.2 ⟨hK x hx, x, hx, rfl⟩
    exact ⟨rep ⟨cell x, hk⟩, Finset.mem_image.2 ⟨⟨cell x, hk⟩, Finset.mem_attach _ _, rfl⟩, (hrep _).2⟩

/-- Points of one mesh interval are within the mesh of each other. -/
lemma abs_sub_le_of_floor_eq {h x y : ℝ} (hh : 0 < h) (e : ⌊x / h⌋ = ⌊y / h⌋) : |x - y| ≤ h := by
  have hx := Int.floor_le (x / h)
  have hx' := Int.lt_floor_add_one (x / h)
  have hy := Int.floor_le (y / h)
  have hy' := Int.lt_floor_add_one (y / h)
  rw [e] at hx hx'
  have h1 : x / h - y / h ≤ 1 := by linarith
  have h2 : y / h - x / h ≤ 1 := by linarith
  rw [← sub_div, div_le_one hh] at h1
  rw [← sub_div, div_le_one hh] at h2
  exact abs_sub_le_iff.2 ⟨h1, h2⟩

/-- **A mesh net of a subset of a box in `ℝ³`.** -/
lemma exists_mesh_net (A : Set (ℝ × ℝ × ℝ)) {h lo hi : ℝ} (hh : 0 < h)
    (hA : ∀ x ∈ A, x.1 ∈ Set.Icc lo hi ∧ x.2.1 ∈ Set.Icc lo hi ∧ x.2.2 ∈ Set.Icc lo hi) :
    ∃ N : Finset (ℝ × ℝ × ℝ), (∀ y ∈ N, y ∈ A) ∧
      N.card ≤ (⌊hi / h⌋ + 1 - ⌊lo / h⌋).toNat ^ 3 ∧
      ∀ x ∈ A, ∃ y ∈ N, |x.1 - y.1| ≤ h ∧ |x.2.1 - y.2.1| ≤ h ∧ |x.2.2 - y.2.2| ≤ h := by
  classical
  let I : Finset ℤ := Finset.Icc ⌊lo / h⌋ ⌊hi / h⌋
  let cell : ℝ × ℝ × ℝ → ℤ × ℤ × ℤ := fun x => (⌊x.1 / h⌋, ⌊x.2.1 / h⌋, ⌊x.2.2 / h⌋)
  have hI : ∀ t ∈ Set.Icc lo hi, ⌊t / h⌋ ∈ I := fun t ht =>
    Finset.mem_Icc.2 ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)⟩
  obtain ⟨N, hNA, hcard, hnet⟩ := exists_cell_net A cell (I ×ˢ I ×ˢ I) fun x hx =>
    Finset.mem_product.2 ⟨hI _ (hA x hx).1, Finset.mem_product.2 ⟨hI _ (hA x hx).2.1, hI _ (hA x hx).2.2⟩⟩
  refine ⟨N, hNA, ?_, fun x hx => ?_⟩
  · refine hcard.trans_eq ?_
    rw [Finset.card_product, Finset.card_product, Int.card_Icc]
    ring
  · obtain ⟨y, hy, hc⟩ := hnet x hx
    simp only [cell, Prod.mk.injEq] at hc
    exact ⟨y, hy, abs_sub_le_of_floor_eq hh hc.1.symm, abs_sub_le_of_floor_eq hh hc.2.1.symm,
      abs_sub_le_of_floor_eq hh hc.2.2.symm⟩

end QD.PResponse
