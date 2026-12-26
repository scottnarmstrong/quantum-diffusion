module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Proposition 18.2, Step 1: finite meshes of an interval

Source: ("We use prescribed lists of spectral parameters of polynomial size in `r`": energies of spacing
`r^{-10}`, real parts and heights of spacing `r^{-20}`). `grid lo hi h` is the finite set of points `min (lo + k h) hi`,
`k ≤ ⌈(hi - lo)/h⌉`. It lies in `[lo, hi]`, has at most `⌈(hi - lo)/h⌉ + 1` points, contains both endpoints, and every point of
`[lo, hi]` is within `h` of one of its points.
-/

@[expose] public section

namespace QD.Rowslattice

/-- The number of steps of the mesh. -/
noncomputable def gridSteps (lo hi h : ℝ) : ℕ :=
  ⌈(hi - lo) / h⌉₊

/-- **The mesh** of `[lo, hi]` of spacing `h`. -/
noncomputable def grid (lo hi h : ℝ) : Finset ℝ :=
  (Finset.range (gridSteps lo hi h + 1)).image fun k : ℕ => min (lo + (k : ℝ) * h) hi

lemma card_grid_le (lo hi h : ℝ) : (grid lo hi h).card ≤ gridSteps lo hi h + 1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

lemma mem_Icc_of_mem_grid {lo hi h t : ℝ} (hlh : lo ≤ hi) (hh : 0 ≤ h) (ht : t ∈ grid lo hi h) :
    t ∈ Set.Icc lo hi := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
  exact ⟨le_min (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hh)) hlh, min_le_right _ _⟩

/-- **Every point of `[lo, hi]` is within `h` of the mesh.** -/
lemma exists_mem_grid_near {lo hi h t : ℝ} (hh : 0 < h) (ht : t ∈ Set.Icc lo hi) :
    ∃ p ∈ grid lo hi h, |t - p| ≤ h := by
  set k : ℕ := ⌊(t - lo) / h⌋₊ with hk
  have hq : 0 ≤ (t - lo) / h := div_nonneg (by linarith [ht.1]) hh.le
  have k1 : (k : ℝ) ≤ (t - lo) / h := Nat.floor_le hq
  have k2 : (t - lo) / h < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at k1
  rw [div_lt_iff₀ hh] at k2
  have hkN : k < gridSteps lo hi h + 1 := by
    have : k ≤ gridSteps lo hi h :=
      (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [ht.2]) hh.le)).trans (Nat.floor_le_ceil _)
    omega
  refine ⟨min (lo + k * h) hi, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkN, rfl⟩, ?_⟩
  have hp : min (lo + k * h) hi = lo + k * h := min_eq_left (by linarith [ht.2])
  rw [hp, abs_le]
  constructor <;> nlinarith

end QD.Rowslattice
