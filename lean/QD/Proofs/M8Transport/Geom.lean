module

public import QD.Lib.CountCells

/-!
# Lemma 13.13: the cells of `Λ'`, their enlarged regions and the translations to the corner

proof of Lemma 13.13: enlarged sets which meet belong to cells at index distance at most `C k^{0.02}`; the cells
of a subcube are translated to `Λ'₀` one cell at a time, in coordinate order; the chosen cells are taken greedily.
-/

public section

namespace QD.M8Transport

/-! ### Cells -/

/-- The indices `m` with `mᵢ < n`. -/
def idxBox (n : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ => Finset.range n

lemma mem_idxBox {n : ℕ} {m : Fin 3 → ℕ} : m ∈ idxBox n ↔ ∀ i, m i < n := by
  simp [idxBox]

lemma card_idxBox (n : ℕ) : (idxBox n).card = n ^ 3 := by
  simp [idxBox]

lemma card_orientedBox {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (lo : Fin 3 → ℕ) (len : ℕ) :
    (M8.orientedBox c ε lo len).card = len ^ 3 := by
  rw [M8.orientedBox, Finset.card_image_of_injective, Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin]
  intro s t h
  funext i
  have h1 := congrFun h i
  dsimp only at h1
  rcases hε i with h2 | h2 <;> rw [h2] at h1 <;> push_cast at h1 <;> omega

/-- Every site of `Λ'` lies in a cell. -/
lemma exists_cell {c ε : Fin 3 → ℤ} {Θ : ℝ} (hk : 1 ≤ M8.cellSide Θ) {x : Fin 3 → ℤ} (hx : x ∈ M8.countCube c ε Θ) :
    ∃ m ∈ idxBox ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊, x ∈ M8.countCell c ε Θ m := by
  rw [M8.countCube, M8.orientedBox, Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [Fintype.mem_piFinset] at ht
  refine ⟨fun i => t i / M8.cellSide Θ, mem_idxBox.2 fun i => ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul (Finset.mem_range.1 (ht i))
  · rw [M8.countCell, M8.orientedBox, Finset.mem_image]
    refine ⟨fun i => t i % M8.cellSide Θ, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.mod_lt _ hk), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add, Nat.div_add_mod]

/-! ### Index distance -/

/-- The cell indices `a`, `b` are at sup distance at most `ρ`. -/
@[expose] def Near (ρ : ℕ) (a b : Fin 3 → ℕ) : Prop :=
  ∀ i, a i ≤ b i + ρ ∧ b i ≤ a i + ρ

/-- The indices within distance `ρ` of `a`. -/
def nearBall (ρ : ℕ) (a : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun i => Finset.Icc (a i - ρ) (a i + ρ)

lemma mem_nearBall {ρ : ℕ} {a b : Fin 3 → ℕ} : b ∈ nearBall ρ a ↔ Near ρ a b := by
  simp only [nearBall, Fintype.mem_piFinset, Finset.mem_Icc, Near]
  exact forall_congr' fun i => by omega

lemma card_nearBall_le (ρ : ℕ) (a : Fin 3 → ℕ) : (nearBall ρ a).card ≤ (2 * ρ + 1) ^ 3 := by
  rw [nearBall, Fintype.card_piFinset]
  refine (Finset.prod_le_prod (g := fun _ => 2 * ρ + 1) fun i _ => ?_).trans_eq (by simp)
  rw [Nat.card_Icc]
  omega

lemma adjacent_coord {m m' : Fin 3 → ℕ} (h : M8.CellsAdjacent m m') (i : Fin 3) : m i ≤ m' i + 1 ∧ m' i ≤ m i + 1 := by
  have h1 : |((m i : ℤ) - (m' i : ℤ))| ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun j => |((m j : ℤ) - (m' j : ℤ))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [abs_le] at h1
  omega

/-- A site of `Ω⁺` is within distance `⌈k^{1.02}⌉ + 1` of a point of one of the two cells. -/
lemma exists_point_near {c ε : Fin 3 → ℤ} {Θ : ℝ} {Λ : Finset (Fin 3 → ℤ)} {m m' : Fin 3 → ℕ}
    (hm : M8.CellsAdjacent m m') {x : Λ}
    (hx : x ∈ M8.regionPlus (M8.pairRegion Λ (M8.countCell c ε Θ m) (M8.countCell c ε Θ m') (M8.cellSide Θ))) :
    ∃ (a : Fin 3 → ℕ) (t : Fin 3 → ℕ), (∀ i, m i ≤ a i + 1 ∧ a i ≤ m i + 1) ∧ (∀ i, t i < M8.cellSide Θ) ∧
      supDist x.1 (fun i => c i + ε i * ((M8.cellSide Θ * a i + t i : ℕ) : ℤ)) ≤
        ⌈(M8.cellSide Θ : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 := by
  obtain ⟨y, hy, hxy⟩ := QD.Lib.CountCells.exists_near_of_mem_regionPlus hx
  obtain ⟨a, ha, hya⟩ : ∃ a : Fin 3 → ℕ, (∀ i, m i ≤ a i + 1 ∧ a i ≤ m i + 1) ∧ y ∈ M8.countCell c ε Θ a := by
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨m, fun i => by omega, h⟩
    · exact ⟨m', adjacent_coord hm, h⟩
  rw [M8.countCell, M8.orientedBox, Finset.mem_image] at hya
  obtain ⟨t, ht, rfl⟩ := hya
  exact ⟨a, t, ha, fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i), hxy⟩

/-- Enlarged regions which touch belong to cells at index distance at most `ρ`. -/
lemma near_of_touch {c ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {Θ : ℝ} {Λ : Finset (Fin 3 → ℤ)} {ρ : ℕ}
    (hρ : 2 * ⌈(M8.cellSide Θ : ℝ) ^ (1.02 : ℝ)⌉₊ + 2 + 3 * M8.cellSide Θ < M8.cellSide Θ * ρ)
    {m m' n n' : Fin 3 → ℕ} (hm : M8.CellsAdjacent m m') (hn : M8.CellsAdjacent n n') {x y : Λ}
    (hx : x ∈ M8.regionPlus (M8.pairRegion Λ (M8.countCell c ε Θ m) (M8.countCell c ε Θ m') (M8.cellSide Θ)))
    (hy : y ∈ M8.regionPlus (M8.pairRegion Λ (M8.countCell c ε Θ n) (M8.countCell c ε Θ n') (M8.cellSide Θ)))
    (hxy : supDist x.1 y.1 ≤ 1) : Near ρ m n := by
  obtain ⟨a, t, ha, ht, h1⟩ := exists_point_near hm hx
  obtain ⟨b, s, hb, hs, h2⟩ := exists_point_near hn hy
  set k := M8.cellSide Θ
  set L := ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊
  have hρ' : 2 * L + 2 + 3 * k < k * ρ := hρ
  have hab : ∀ i, k * a i + t i ≤ k * b i + s i + (2 * L + 3) ∧ k * b i + s i ≤ k * a i + t i + (2 * L + 3) := by
    intro i
    have e1 := (Finset.le_sup (f := fun j => (x.1 j - (c j + ε j * ((k * a j + t j : ℕ) : ℤ))).natAbs)
      (Finset.mem_univ i)).trans h1
    have e2 := (Finset.le_sup (f := fun j => (y.1 j - (c j + ε j * ((k * b j + s j : ℕ) : ℤ))).natAbs)
      (Finset.mem_univ i)).trans h2
    have e3 := (Finset.le_sup (f := fun j => (x.1 j - y.1 j).natAbs) (Finset.mem_univ i)).trans hxy
    generalize k * a i + t i = u at e1 ⊢
    generalize k * b i + s i = v at e2 ⊢
    rcases hε i with h | h <;> rw [h] at e1 e2 <;> omega
  have key : ∀ a b t s : ℕ, t < k → s < k → k * a + t ≤ k * b + s + (2 * L + 3) → a + 2 ≤ b + ρ := by
    intro a b t s _ hs h
    have h3 : k * a + k * 2 < k * b + k * ρ := by omega
    rw [← Nat.mul_add, ← Nat.mul_add] at h3
    exact (Nat.lt_of_mul_lt_mul_left h3).le
  intro i
  have h3 := key (a i) (b i) (t i) (s i) (ht i) (hs i) (hab i).1
  have h4 := key (b i) (a i) (s i) (t i) (hs i) (ht i) (hab i).2
  have h5 := ha i
  have h6 := hb i
  omega

/-! ### The greedy choice (proof of Lemma 13.13) -/

lemma exists_separated (S : Finset (Fin 3 → ℕ)) (ρ N : ℕ) (h : N * (2 * ρ + 1) ^ 3 ≤ S.card) :
    ∃ f : Fin N → Fin 3 → ℕ, (∀ j, f j ∈ S) ∧ ∀ j j', j ≠ j' → ¬ Near ρ (f j) (f j') := by
  induction N with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ N ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨f, hf, hsep⟩ := ih (le_trans (Nat.le_add_right _ _) h)
    have hlt : (Finset.univ.biUnion fun j => nearBall ρ (f j)).card < S.card := by
      refine lt_of_le_of_lt (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => card_nearBall_le ρ (f j)) ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (pow_pos (Nat.succ_pos _) 3)) h
    obtain ⟨a, haS, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hfar : ∀ j, ¬ Near ρ (f j) a := fun j hn =>
      ha (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_nearBall.2 hn⟩)
    refine ⟨Fin.cons a f, fun j => ?_, fun j j' hjj => ?_⟩
    · induction j using Fin.cases with
      | zero => exact haS
      | succ j => exact hf j
    · induction j using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact (hjj rfl).elim
        | succ j' => exact fun hn => hfar j' fun i => (hn i).symm
      | succ j =>
        induction j' using Fin.cases with
        | zero => exact hfar j
        | succ j' => exact hsep j j' fun e => hjj (e ▸ rfl)

/-! ### Translation to the corner, one cell at a time (proof of Lemma 13.13) -/

/-- The displacement after `s` steps towards the offset `o`, in coordinate order. -/
def shift (o : Fin 3 → ℕ) (s : ℕ) : Fin 3 → ℕ :=
  ![min s (o 0), min (s - o 0) (o 1), min (s - o 0 - o 1) (o 2)]

lemma shift_le (o : Fin 3 → ℕ) (s : ℕ) (i : Fin 3) : shift o s i ≤ o i := by
  fin_cases i <;> exact Nat.min_le_right _ _

lemma shift_zero (o : Fin 3 → ℕ) : shift o 0 = 0 := by
  funext i
  fin_cases i <;> simp [shift]

lemma shift_last (o : Fin 3 → ℕ) : shift o (o 0 + o 1 + o 2) = o := by
  funext i
  fin_cases i <;> simp [shift] <;> omega

lemma adjacent_shift {o m : Fin 3 → ℕ} (hm : ∀ i, o i ≤ m i) {s : ℕ} (hs : s < o 0 + o 1 + o 2) :
    M8.CellsAdjacent (m - shift o s) (m - shift o (s + 1)) := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  unfold M8.CellsAdjacent
  simp only [Fin.sum_univ_three, Pi.sub_apply, shift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rcases lt_or_ge s (o 0) with h | h
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega
  rcases lt_or_ge s (o 0 + o 1) with h' | h'
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
    omega

/-! ### A subcube containing its share of the good cells (proof of Lemma 13.13) -/

lemma exists_block {n n0 : ℕ} (hn0 : 1 ≤ n0) (hn : n0 ≤ n) (G : Finset (Fin 3 → ℕ)) (hG : G ⊆ idxBox n) :
    ∃ o : Fin 3 → ℕ, (∀ i, o i + n0 ≤ n) ∧
      ((G.card : ℝ) - 3 * n0 * (n : ℝ) ^ 2) * (n0 : ℝ) ^ 3 ≤
        ((G.filter fun m => ∀ i, o i ≤ m i ∧ m i < o i + n0).card : ℝ) * (n : ℝ) ^ 3 := by
  set q := n / n0 with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hn0).2 hn
  have hqn : q * n0 ≤ n := Nat.div_mul_le_self n n0
  have hnq : n < q * n0 + n0 := Nat.lt_div_mul_add hn0
  set G' := G.filter fun m => m ∈ idxBox (q * n0) with hG'
  have h1 : (G.card : ℝ) - 3 * n0 * (n : ℝ) ^ 2 ≤ (G'.card : ℝ) := by
    have h2 : G.card ≤ G'.card + (idxBox n \ idxBox (q * n0)).card := by
      refine (Finset.card_le_card fun m hm => ?_).trans (Finset.card_union_le _ _)
      by_cases h : m ∈ idxBox (q * n0)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hG hm, h⟩)
    have hsub : idxBox (q * n0) ⊆ idxBox n := fun m hm =>
      mem_idxBox.2 fun i => lt_of_lt_of_le (mem_idxBox.1 hm i) hqn
    have h3 := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_idxBox, card_idxBox] at h3
    have h4 : (G.card : ℝ) ≤ (G'.card : ℝ) + ((idxBox n \ idxBox (q * n0)).card : ℝ) := by exact_mod_cast h2
    have h5 : ((idxBox n \ idxBox (q * n0)).card : ℝ) + ((q * n0 : ℕ) : ℝ) ^ 3 = (n : ℝ) ^ 3 := by exact_mod_cast h3
    have h6 : (n : ℝ) - n0 ≤ ((q * n0 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((q * n0 : ℕ) : ℝ) + n0 := by exact_mod_cast hnq.le
      linarith
    have h7 : (0 : ℝ) ≤ (n : ℝ) - n0 := sub_nonneg.2 (by exact_mod_cast hn)
    have h8 := pow_le_pow_left₀ h7 h6 3
    have h9 : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    have h10 : (n : ℝ) ^ 3 - 3 * n0 * (n : ℝ) ^ 2 ≤ ((n : ℝ) - n0) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (n0 : ℝ)) (show (0 : ℝ) ≤ 3 * n - n0 by
        have := Nat.cast_nonneg (α := ℝ) n0
        linarith)]
    linarith
  have hne : (idxBox q).Nonempty := ⟨0, mem_idxBox.2 fun _ => hq1⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (idxBox q)
    (fun t => (G.filter fun m => ∀ i, n0 * t i ≤ m i ∧ m i < n0 * t i + n0).card) hne
  refine ⟨fun i => n0 * t i, fun i => ?_, ?_⟩
  · calc n0 * t i + n0 = n0 * (t i + 1) := by ring
      _ ≤ n0 * q := Nat.mul_le_mul_left _ (mem_idxBox.1 ht i)
      _ ≤ n := Nat.mul_div_le n n0
  set x := (G.filter fun m => ∀ i, n0 * t i ≤ m i ∧ m i < n0 * t i + n0).card with hx
  have h2 : G'.card ≤ q ^ 3 * x := by
    have h3 : G' ⊆ (idxBox q).biUnion fun t => G.filter fun m => ∀ i, n0 * t i ≤ m i ∧ m i < n0 * t i + n0 := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      refine Finset.mem_biUnion.2 ⟨fun i => m i / n0, mem_idxBox.2 fun i => ?_, Finset.mem_filter.2 ⟨hm1, fun i => ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hn0).2 (mem_idxBox.1 hm2 i)
      · exact ⟨Nat.mul_div_le (m i) n0, Nat.lt_mul_div_succ (m i) hn0⟩
    have h4 := (Finset.card_le_card h3).trans (Finset.card_biUnion_le_card_mul _ _ x hmax)
    rwa [card_idxBox] at h4
  have h3 : (G'.card : ℝ) ≤ (q : ℝ) ^ 3 * x := by exact_mod_cast h2
  have h4 : (q : ℝ) * n0 ≤ n := by exact_mod_cast hqn
  have h5 : ((q : ℝ) * n0) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
  calc ((G.card : ℝ) - 3 * n0 * (n : ℝ) ^ 2) * (n0 : ℝ) ^ 3
      ≤ ((q : ℝ) ^ 3 * x) * (n0 : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
    _ = (x : ℝ) * ((q : ℝ) * n0) ^ 3 := by ring
    _ ≤ (x : ℝ) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)

end QD.M8Transport
