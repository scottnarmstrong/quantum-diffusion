module

public import QD.Defs.M8.Count
public import QD.Lib.Walk

/-!
# Library: the cells of the cube `Λ'` and the enlarged regions of pairs of cells

§13.1: a cell of `Λ'` lies in `Λ'`, and a site of the enlarged region `Ω⁺` of two sets of sites is
within distance `⌈k^{1.02}⌉ + 1` of one of them. Used by Lemma 13.11 and Lemma 13.13.
-/

public section

namespace QD.Lib.CountCells

lemma countCell_subset_countCube (c ε : Fin 3 → ℤ) (Θ : ℝ) (m : Fin 3 → ℕ)
    (hm : ∀ i, m i < ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) : M8.countCell c ε Θ m ⊆ M8.countCube c ε Θ := by
  intro x hx
  rw [M8.countCell, M8.orientedBox, Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [M8.countCube, M8.orientedBox, Finset.mem_image]
  refine ⟨fun i => M8.cellSide Θ * m i + t i, ?_, ?_⟩
  · rw [Fintype.mem_piFinset] at ht ⊢
    intro i
    rw [Finset.mem_range, M8.countCubeSide]
    have h1 := Finset.mem_range.1 (ht i)
    calc M8.cellSide Θ * m i + t i < M8.cellSide Θ * (m i + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (hm i)
  · funext i
    simp [Pi.smul_apply, smul_eq_mul]

/-- A site of the enlarged region `Ω⁺` of the pair `Q, Q'` is within distance `⌈k^{1.02}⌉ + 1` of `Q ∪ Q'`. -/
lemma exists_near_of_mem_regionPlus {Λ Q Q' : Finset (Fin 3 → ℤ)} {k : ℕ} {z : Λ}
    (hz : z ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k)) :
    ∃ y ∈ Q ∪ Q', supDist z.1 y ≤ ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 := by
  rcases Finset.mem_union.1 hz with h | h
  · obtain ⟨y, hy, h1⟩ := (Finset.mem_filter.1 h).2
    exact ⟨y, hy, h1.trans (Nat.le_succ _)⟩
  · simp only [outerBoundary, Finset.mem_filter] at h
    obtain ⟨-, -, w, hw, hadj⟩ := h
    obtain ⟨y, hy, h1⟩ := (Finset.mem_filter.1 hw).2
    have h2 : supDist z.1 w.1 ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      have h3 : ∀ a b : Fin 3 → ℤ, IsNNBond a b → (a i - b i).natAbs ≤ 1 := fun a b hb =>
        (Finset.single_le_sum (f := fun j => (a j - b j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq hb
      rcases hadj.2 with hb | hb
      · have h4 := h3 _ _ hb
        omega
      · exact h3 _ _ hb
    refine ⟨y, hy, (QD.Lib.Walk.supDist_triangle _ w.1 _).trans ?_⟩
    rw [add_comm ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊]
    exact Nat.add_le_add h2 h1

end QD.Lib.CountCells
