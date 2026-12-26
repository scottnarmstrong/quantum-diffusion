module

public import QD.Lib.LevelGrid
public import QD.Lib.M9FullCore.Grid
public import QD.Lib.ResponseWeight

/-!
# Proposition 16.3: the partition of the cube into cells

"Partition `Λ` into boxes of side between `J^{150}` and `3J^{150}`" (the partition of (16.31)). Cut each side of the cube
into blocks of `m` sites, the last taking the remainder (`QD.Lib.LevelGrid.sidePartition`); the products of blocks are boxes whose
sides have between `m` and `2m - 1` sites (`exists_cells`). A box with sides at most `s` has diameter at most `3s` (`norm_sub_le_of_box`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.ResponseWeight

/-- **The cells.** -/
theorem exists_cells (a : Site) {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ Pt : Finpartition (cube a n), ∀ Q ∈ Pt.parts, ∃ lo hi : Site, lo ≤ hi ∧ Q = box lo hi ∧
      ∀ i, (m : ℤ) ≤ boxSide lo hi i ∧ boxSide lo hi i + 1 ≤ 2 * m := by
  obtain ⟨Pt, hparts, -⟩ := QD.Lib.M9FullCore.exists_prod_partition (fun i => a i + 1) (fun i => a i + n)
    (fun i => QD.Lib.LevelGrid.sidePartition (a i) n m hm hmn)
  refine ⟨Pt, fun Q hQ => ?_⟩
  rw [hparts, Finset.mem_image] at hQ
  obtain ⟨I, hI, rfl⟩ := hQ
  have key : ∀ i, ∃ e : ℤ × ℤ, I i = Finset.Icc e.1 e.2 ∧ (m : ℤ) ≤ e.2 + 1 - e.1 ∧ e.2 + 1 - e.1 + 1 ≤ 2 * m := by
    intro i
    have hIi := Fintype.mem_piFinset.1 hI i
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hIi
    have hc := QD.Lib.LevelGrid.card_block (l := a i) (n := n) (t := t) hm
    rw [← ht]
    rw [QD.Lib.LevelGrid.block] at hc ⊢
    generalize (if t + 1 = n / m then a i + n else a i + ((t + 1) * m : ℕ)) = v at hc ⊢
    refine ⟨(_, v), rfl, ?_⟩
    rw [Int.card_Icc] at hc
    simp only
    omega
  choose e he hlen hlen' using key
  refine ⟨fun i => (e i).1, fun i => (e i).2, fun i => ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · have := hlen i
    change (e i).1 ≤ (e i).2
    omega
  · rw [box, Pi.Icc_eq]
    exact congrArg _ (funext he)
  · have := hlen i
    change (m : ℤ) ≤ (e i).2 - (e i).1 + 1
    omega
  · have := hlen' i
    change (e i).2 - (e i).1 + 1 + 1 ≤ 2 * (m : ℤ)
    omega

lemma site_norm_le_sum (z : Site) : Site.norm z ≤ ∑ i, |(z i : ℝ)| := by
  have h : Site.norm z ^ 2 ≤ (∑ i, |(z i : ℝ)|) ^ 2 := by
    rw [Site.norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Site.toE, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    have h0 := abs_nonneg ((z 0 : ℤ) : ℝ)
    have h1 := abs_nonneg ((z 1 : ℤ) : ℝ)
    have h2 := abs_nonneg ((z 2 : ℤ) : ℝ)
    have e0 := sq_abs ((z 0 : ℤ) : ℝ)
    have e1 := sq_abs ((z 1 : ℤ) : ℝ)
    have e2 := sq_abs ((z 2 : ℤ) : ℝ)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) two_ne_zero).1 h

/-- **The diameter of a box.** -/
lemma norm_sub_le_of_box {lo hi : Site} {s : ℝ} (hs : ∀ i, (boxSide lo hi i : ℝ) ≤ s) {x y : Site} (hx : x ∈ box lo hi)
    (hy : y ∈ box lo hi) : Site.norm (x - y) ≤ 3 * s := by
  refine (site_norm_le_sum _).trans ?_
  have hb : ∀ i, |(((x - y) i : ℤ) : ℝ)| ≤ s := fun i => by
    have hx' := Finset.mem_Icc.1 hx
    have hy' := Finset.mem_Icc.1 hy
    have h1 := hx'.1 i
    have h2 := hx'.2 i
    have h3 := hy'.1 i
    have h4 := hy'.2 i
    have h5 := hs i
    simp only [boxSide] at h5
    push_cast at h5
    have h1' : (lo i : ℝ) ≤ x i := by exact_mod_cast h1
    have h2' : (x i : ℝ) ≤ hi i := by exact_mod_cast h2
    have h3' : (lo i : ℝ) ≤ y i := by exact_mod_cast h3
    have h4' : (y i : ℝ) ≤ hi i := by exact_mod_cast h4
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [abs_le]
    constructor <;> linarith
  rw [Fin.sum_univ_three]
  linarith [hb 0, hb 1, hb 2]

end QD.PHomresp
