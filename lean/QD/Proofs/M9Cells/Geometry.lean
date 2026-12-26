module

public import QD.Defs.M8.Count
public import QD.Lib.M8TailShared
public import QD.Lib.Walk
public import QD.Lib.SmoothBoxes
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Pi.Interval

/-!
# The geometry of a pair of cells and of the auxiliary cube

§14.3, proof of Lemma 14.5: two adjacent cells of side `k` are cubes sharing a face (the form of Lemma 9.13); "Take a cube
of side `⌈k^{100}⌉` centered about the pair, shifting each interval inwards at the physical faces": a cube `Λa ⊆ Λ` of a given
side containing every site of `Λ` within a given distance of the corner of the first cell.
-/

@[expose] public section

namespace QD.M9Cells

/-- The corner `a` of the cell `countCell c ε Θ m = cube a k`. -/
noncomputable def cellCorner (c ε : Fin 3 → ℤ) (Θ : ℝ) (m : Fin 3 → ℕ) : Fin 3 → ℤ :=
  fun i => if ε i = 1 then c i + (M8.cellSide Θ : ℤ) * m i - 1 else c i - (M8.cellSide Θ : ℤ) * m i - M8.cellSide Θ

lemma countCell_eq_cube {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Θ : ℝ) (m : Fin 3 → ℕ) :
    M8.countCell c ε Θ m = cube (cellCorner c ε Θ m) (M8.cellSide Θ) := by
  set k := M8.cellSide Θ with hk
  ext x
  rw [QD.Lib.Smooth.mem_cube_iff, M8.countCell, M8.orientedBox, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    have hti := Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i)
    simp only [cellCorner, Pi.smul_apply, smul_eq_mul, ← hk]
    rcases hε i with h | h <;> simp only [h, ite_true] <;> push_cast <;> constructor <;> omega
  · intro hx
    refine ⟨fun i => if ε i = 1 then (x i - c i - k * m i).toNat else (c i - k * m i - x i).toNat, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
      have h := hx i
      simp only [cellCorner, ← hk] at h
      rcases hε i with he | he <;> simp only [he] at h ⊢ <;> norm_num at h ⊢ <;> omega
    · funext i
      have h := hx i
      simp only [cellCorner, Pi.smul_apply, smul_eq_mul, ← hk] at h ⊢
      rcases hε i with he | he <;> simp only [he] at h ⊢ <;> norm_num at h ⊢ <;> omega

lemma adjacent_corner {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Θ : ℝ) {m m' : Fin 3 → ℕ}
    (h : M8.CellsAdjacent m m') : ∃ (i : Fin 3) (sg : ℤ), (sg = 1 ∨ sg = -1) ∧
      cellCorner c ε Θ m' = cellCorner c ε Θ m + (sg * (M8.cellSide Θ : ℕ)) • coordVec i := by
  unfold M8.CellsAdjacent at h
  rw [Fin.sum_univ_three] at h
  have key : ∀ i : Fin 3, |(m i : ℤ) - m' i| = 1 → (∀ j, j ≠ i → m j = m' j) →
      ∃ (i : Fin 3) (sg : ℤ), (sg = 1 ∨ sg = -1) ∧
        cellCorner c ε Θ m' = cellCorner c ε Θ m + (sg * (M8.cellSide Θ : ℕ)) • coordVec i := by
    intro i hi hj
    refine ⟨i, ε i * ((m' i : ℤ) - m i), ?_, ?_⟩
    · rcases abs_eq (zero_le_one' ℤ) |>.1 hi with e | e <;> rcases hε i with h' | h' <;> rw [h'] <;> omega
    · funext l
      simp only [cellCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordVec, Pi.single_apply]
      by_cases hl : l = i
      · subst hl
        rcases hε l with h' | h' <;> simp only [h', ite_true, mul_one] <;> norm_num <;> ring
      · simp only [hl, ite_false, mul_zero, add_zero, hj l hl]
  have habs : ∀ a b : ℕ, |(a : ℤ) - b| = 0 → a = b := fun a b h => by
    have := abs_eq_zero.1 h
    omega
  have hnn : ∀ a b : ℕ, 0 ≤ |(a : ℤ) - b| := fun _ _ => abs_nonneg _
  have h0 := hnn (m 0) (m' 0)
  have h1 := hnn (m 1) (m' 1)
  have h2 := hnn (m 2) (m' 2)
  rcases (show (|(m 0 : ℤ) - m' 0| = 1 ∧ |(m 1 : ℤ) - m' 1| = 0 ∧ |(m 2 : ℤ) - m' 2| = 0) ∨
      (|(m 0 : ℤ) - m' 0| = 0 ∧ |(m 1 : ℤ) - m' 1| = 1 ∧ |(m 2 : ℤ) - m' 2| = 0) ∨
      (|(m 0 : ℤ) - m' 0| = 0 ∧ |(m 1 : ℤ) - m' 1| = 0 ∧ |(m 2 : ℤ) - m' 2| = 1) by omega) with
    ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩
  · refine key 0 a fun j hj => ?_
    fin_cases j
    · exact absurd rfl hj
    · exact habs _ _ b
    · exact habs _ _ d
  · refine key 1 b fun j hj => ?_
    fin_cases j
    · exact habs _ _ a
    · exact absurd rfl hj
    · exact habs _ _ d
  · refine key 2 d fun j hj => ?_
    fin_cases j
    · exact habs _ _ a
    · exact habs _ _ b
    · exact absurd rfl hj

lemma supDist_pair_le {a y : Fin 3 → ℤ} {k : ℕ} {i : Fin 3} {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    (hy : y ∈ cube a k ∪ cube (a + (sg * k) • coordVec i) k) : supDist y a ≤ 2 * k := by
  rw [QD.Lib.M8TailShared.supDist_le_iff]
  intro l
  rcases Finset.mem_union.1 hy with h | h
  · have := (QD.Lib.Smooth.mem_cube_iff.1 h) l
    omega
  · have := (QD.Lib.Smooth.mem_cube_iff.1 h) l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordVec, Pi.single_apply] at this
    by_cases hl : l = i
    · subst hl
      rcases hsg with e | e <;> simp only [e, ite_true, mul_one] at this <;> omega
    · simp only [hl, ite_false, mul_zero, add_zero] at this
      omega

/-- The auxiliary cube: a cube of side `n'` inside `Λ` containing every site of `Λ` within distance `R` of `a`. -/
lemma exists_aux_cube {Λ : Finset (Fin 3 → ℤ)} {n n' R : ℕ} (hΛ : IsCubeOfSide Λ n) (hn : n' ≤ n) (hR : 2 * R + 1 ≤ n')
    (a : Fin 3 → ℤ) : ∃ Λa : Finset (Fin 3 → ℤ), IsCubeOfSide Λa n' ∧ Λa ⊆ Λ ∧ ∀ y ∈ Λ, supDist y a ≤ R → y ∈ Λa := by
  obtain ⟨l, rfl⟩ := hΛ
  set lo : Fin 3 → ℤ := fun i => min (max (l i) (a i - R - 1)) (l i + n - n')
  refine ⟨cube lo n', ⟨lo, rfl⟩, fun y hy => ?_, fun y hy hd => ?_⟩
  · rw [QD.Lib.Smooth.mem_cube_iff] at hy ⊢
    intro i
    have := hy i
    simp only [lo] at this
    constructor <;> omega
  · rw [QD.Lib.Smooth.mem_cube_iff] at hy ⊢
    rw [QD.Lib.M8TailShared.supDist_le_iff] at hd
    intro i
    have h1 := hy i
    have h2 := hd i
    simp only [lo]
    constructor <;> omega

lemma card_ball_le {Λa : Finset (Fin 3 → ℤ)} (a : Fin 3 → ℤ) (R : ℕ) (T : Finset Λa)
    (hT : ∀ x ∈ T, supDist x.1 a ≤ R) : (T.card : ℝ) ≤ (2 * R + 1 : ℝ) ^ 3 := by
  have h1 : T.card ≤ (Finset.Icc (a - fun _ => (R : ℤ)) (a + fun _ => (R : ℤ))).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    have h := (QD.Lib.M8TailShared.supDist_le_iff _ _ R).1 (hT x hx)
    rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> simp only [Pi.sub_apply, Pi.add_apply,
      Function.Embedding.coe_subtype] <;> omega
  have h2 : (Finset.Icc (a - fun _ => (R : ℤ)) (a + fun _ => (R : ℤ))).card = (2 * R + 1) ^ 3 := by
    rw [Pi.card_Icc, Fin.prod_univ_three]
    simp only [Pi.sub_apply, Pi.add_apply, Int.card_Icc]
    have e : ∀ i, (a i + R + 1 - (a i - R)).toNat = 2 * R + 1 := fun i => by omega
    rw [e, e, e]
    ring
  rw [h2] at h1
  exact_mod_cast h1

end QD.M9Cells
