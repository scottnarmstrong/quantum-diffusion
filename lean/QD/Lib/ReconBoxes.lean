module

public import QD.Defs.M11.Recon

/-!
# Library: paths of boxes and the merged partition of a cube (§16.3)

Shared by the claim `MeansClaim` and Lemma 16.6: sums of adjacent differences along a list of box indices, and the
intervals of the merged partition (the boxes are boxes, the union of two adjacent ones is a box).
-/

@[expose] public section

namespace QD.Lib.ReconBoxes

/-! ### Sums along paths -/

variable {p : EdgeScalarField Site}

lemma adjacentB_swap (Q Q' : Finset Site) (p : EdgeScalarField Site) : adjacentB Q' Q p = -adjacentB Q Q' p := by
  change boxMean Q (regionPotential (Q' ∪ Q) (edgeValues (Q' ∪ Q) p)) -
      boxMean Q' (regionPotential (Q' ∪ Q) (edgeValues (Q' ∪ Q) p)) =
    -(boxMean Q' (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p)) -
      boxMean Q (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p)))
  rw [Finset.union_comm]
  ring

variable (boxes : Site → Finset Site)

lemma pathB_single (x : Site) : pathB boxes p [x] = 0 := rfl

lemma pathB_cons (x y : Site) (l : List Site) :
    pathB boxes p (x :: y :: l) = adjacentB (boxes x) (boxes y) p + pathB boxes p (y :: l) :=
  List.sum_cons

lemma pathB_append_pair (x y : Site) (l : List Site) :
    pathB boxes p (l ++ [x, y]) = pathB boxes p (l ++ [x]) + adjacentB (boxes x) (boxes y) p := by
  induction l with
  | nil => rw [List.nil_append, List.nil_append, pathB_cons, pathB_single, pathB_single, add_zero, zero_add]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append] at ih ⊢
      rw [pathB_cons, ih, pathB_cons boxes a x, add_assoc]
    | cons b l =>
      simp only [List.cons_append] at ih ⊢
      rw [pathB_cons, ih, pathB_cons boxes a b, add_assoc]

lemma pathB_reverse (l : List Site) : pathB boxes p l.reverse = -pathB boxes p l := by
  induction l with
  | nil => exact neg_zero.symm
  | cons x l ih =>
    cases l with
    | nil => exact neg_zero.symm
    | cons y l =>
      have h : (x :: y :: l).reverse = l.reverse ++ [y, x] := by simp
      rw [h, pathB_append_pair, ← List.reverse_cons, ih, adjacentB_swap, pathB_cons]
      ring

/-- The sum along a list beginning with `f 0, f 1, …, f N`: the `N` adjacent differences and the sum along the rest. -/
lemma pathB_range_sum (f : ℕ → Site) (N : ℕ) (rest : List Site) :
    pathB boxes p (f 0 :: ((List.range N).map (fun s => f (s + 1)) ++ rest)) =
      (∑ s ∈ Finset.range N, adjacentB (boxes (f s)) (boxes (f (s + 1))) p) + pathB boxes p (f N :: rest) := by
  induction N generalizing rest with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.append_assoc, List.map_singleton, List.singleton_append, ih,
      pathB_cons, Finset.sum_range_succ, add_assoc]

/-! ### The merged partition of a side -/

variable (a t : ℤ) (n L : ℕ)

/-- The first site of the interval of index `m`. -/
def low (m : ℤ) : ℤ :=
  if m = sideLo a t n L then a + 1 else t + L * m

/-- The last site of the interval of index `m`. -/
def upp (m : ℤ) : ℤ :=
  if m = sideHi a t n L then a + n else t + L * m + L - 1

lemma sideInterval_eq (m : ℤ) : sideInterval a t n L m =
    if sideLo a t n L ≤ m ∧ m ≤ sideHi a t n L then Finset.Icc (low a t n L m) (upp a t n L m) else ∅ :=
  rfl

lemma ediv_bounds (hL : 0 < L) (y : ℤ) :
    t + L * ((y - t) / L) ≤ y ∧ y < t + L * ((y - t) / L) + L := by
  have hL' : (0 : ℤ) < L := Int.natCast_pos.2 hL
  have h1 := Int.mul_ediv_self_le (x := y - t) hL'.ne'
  have h2 := Int.lt_mul_ediv_self_add (x := y - t) hL'
  omega

lemma side_bounds (hL : 0 < L) :
    a + 1 ≤ t + L * sideLo a t n L + L - 1 ∧ t + L * sideHi a t n L ≤ a + n ∧
      (1 ≤ n → sideLo a t n L ≤ sideHi a t n L) := by
  have hf : t + L * sideFirstIndex a t L ≤ a + 1 ∧ a + 1 < t + L * sideFirstIndex a t L + L :=
    ediv_bounds t L hL (a + 1)
  have hl : t + L * sideLastIndex a t n L ≤ a + n ∧ a + n < t + L * sideLastIndex a t n L + L :=
    ediv_bounds t L hL (a + n)
  have hfl : 1 ≤ n → sideFirstIndex a t L ≤ sideLastIndex a t n L := fun hn =>
    Int.ediv_le_ediv (Int.natCast_pos.2 hL) (by omega)
  have hlo : sideLo a t n L = sideFirstIndex a t L ∨
      sideLo a t n L = sideFirstIndex a t L + 1 ∧ sideFirstIndex a t L < sideLastIndex a t n L := by
    have h : sideLo a t n L =
        if t + L * sideFirstIndex a t L < a + 1 ∧ sideFirstIndex a t L < sideLastIndex a t n L then
          sideFirstIndex a t L + 1
        else sideFirstIndex a t L := rfl
    split_ifs at h with hc
    exacts [Or.inr ⟨h, hc.2⟩, Or.inl h]
  have hhi : sideHi a t n L = sideLastIndex a t n L ∨
      sideHi a t n L = sideLastIndex a t n L - 1 ∧ sideLo a t n L < sideLastIndex a t n L := by
    have h : sideHi a t n L =
        if a + n < t + L * sideLastIndex a t n L + L - 1 ∧ sideLo a t n L < sideLastIndex a t n L then
          sideLastIndex a t n L - 1
        else sideLastIndex a t n L := rfl
    split_ifs at h with hc
    exacts [Or.inr ⟨h, hc.2⟩, Or.inl h]
  refine ⟨?_, ?_, fun hn => ?_⟩
  · rcases hlo with h | ⟨h, -⟩ <;> rw [h]
    · omega
    · rw [mul_add, mul_one]
      omega
  · rcases hhi with h | ⟨h, -⟩ <;> rw [h]
    · exact hl.1
    · rw [mul_sub, mul_one]
      omega
  · have := hfl hn
    omega

lemma le_low (hL : 0 < L) {m : ℤ} (hm : sideLo a t n L ≤ m) : a + 1 ≤ low a t n L m := by
  rw [low]
  split_ifs with h
  · exact le_rfl
  · have h1 := (side_bounds a t n L hL).1
    have h2 : (L : ℤ) * (sideLo a t n L + 1) ≤ L * m :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg L)
    rw [mul_add, mul_one] at h2
    omega

lemma upp_le (hL : 0 < L) {m : ℤ} (hm : m ≤ sideHi a t n L) : upp a t n L m ≤ a + n := by
  rw [upp]
  split_ifs with h
  · exact le_rfl
  · have h1 := (side_bounds a t n L hL).2.1
    have h2 : (L : ℤ) * (m + 1) ≤ L * sideHi a t n L :=
      mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg L)
    rw [mul_add, mul_one] at h2
    omega

lemma low_le_upp (hL : 0 < L) (hn : 1 ≤ n) {m : ℤ} (hm : sideLo a t n L ≤ m) (hm' : m ≤ sideHi a t n L) :
    low a t n L m ≤ upp a t n L m := by
  have h1 := le_low a t n L hL hm
  have h2 := upp_le a t n L hL hm'
  have h3 := side_bounds a t n L hL
  rw [low] at h1 ⊢
  rw [upp] at h2 ⊢
  split_ifs at h1 h2 ⊢ with ha hb hb
  · omega
  · rw [ha]
    exact h3.1
  · rw [hb]
    exact h3.2.1
  · omega

lemma upp_add_one {m : ℤ} (hm : sideLo a t n L ≤ m) (hm' : m < sideHi a t n L) :
    upp a t n L m + 1 = low a t n L (m + 1) := by
  rw [upp, low, ite_eq_right hm'.ne, ite_eq_right (by omega : m + 1 ≠ sideLo a t n L), mul_add]
  omega

/-- The index of the interval which contains the site `x`. -/
def sideIndex (x : ℤ) : ℤ :=
  max (sideLo a t n L) (min (sideHi a t n L) ((x - t) / L))

lemma mem_sideInterval (hL : 0 < L) (m x : ℤ) :
    x ∈ sideInterval a t n L m ↔ x ∈ Finset.Icc (a + 1) (a + n) ∧ m = sideIndex a t n L x := by
  have hq := ediv_bounds t L hL x
  have hmono : ∀ i j : ℤ, i ≤ j → (L : ℤ) * i ≤ L * j := fun i j h =>
    mul_le_mul_of_nonneg_left h (Int.natCast_nonneg L)
  rw [sideInterval_eq, sideIndex, Finset.mem_Icc]
  set q := (x - t) / (L : ℤ)
  constructor
  · intro hx
    split_ifs at hx with hm
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
      refine ⟨⟨(le_low a t n L hL hm.1).trans h1, h2.trans (upp_le a t n L hL hm.2)⟩, ?_⟩
      have hlow : m ≠ sideLo a t n L → m ≤ q := fun h => by
        rw [low, ite_eq_right h] at h1
        have : (L : ℤ) * m < L * (q + 1) := by
          rw [mul_add, mul_one]
          omega
        have := lt_of_mul_lt_mul_left this (Int.natCast_nonneg L)
        omega
      have hupp : m ≠ sideHi a t n L → q ≤ m := fun h => by
        rw [upp, ite_eq_right h] at h2
        have : (L : ℤ) * q < L * (m + 1) := by
          rw [mul_add, mul_one]
          omega
        have := lt_of_mul_lt_mul_left this (Int.natCast_nonneg L)
        omega
      omega
    · exact absurd hx (Finset.notMem_empty x)
  · rintro ⟨⟨h1, h2⟩, hm⟩
    have hlohi := (side_bounds a t n L hL).2.2 (by omega)
    have hrange : sideLo a t n L ≤ m ∧ m ≤ sideHi a t n L := by omega
    rw [ite_eq_left hrange, Finset.mem_Icc, low, upp]
    constructor
    · split_ifs with h
      · exact h1
      · have := hmono m q (by omega)
        omega
    · split_ifs with h
      · exact h2
      · have := hmono q m (by omega)
        omega

/-! ### The merged partition of the cube -/

variable (a t : Site) (n L : ℕ)

/-- The index `m` occurs in the merged partition of the cube. -/
def Good (m : Site) : Prop :=
  ∀ i, sideLo (a i) (t i) n L ≤ m i ∧ m i ≤ sideHi (a i) (t i) n L

lemma mem_cubeBox (hL : 0 < L) (m x : Site) :
    x ∈ cubeBox a n t L m ↔ x ∈ cube a n ∧ m = fun i => sideIndex (a i) (t i) n L (x i) := by
  have hcube : x ∈ cube a n ↔ ∀ i, x i ∈ Finset.Icc (a i + 1) (a i + n) := by
    change x ∈ Finset.Icc (fun i => a i + 1) (fun i => a i + (n : ℤ)) ↔ _
    simp only [Finset.mem_Icc, Pi.le_def, forall_and]
  change x ∈ Fintype.piFinset (fun i => sideInterval (a i) (t i) n L (m i)) ↔ _
  simp only [Fintype.mem_piFinset, mem_sideInterval _ _ n L hL, forall_and, hcube, funext_iff]

lemma cubeBox_subset (hL : 0 < L) (m : Site) : cubeBox a n t L m ⊆ cube a n :=
  fun x hx => ((mem_cubeBox a t n L hL m x).1 hx).1

lemma good_of_mem (hL : 0 < L) {m x : Site} (hx : x ∈ cubeBox a n t L m) : 1 ≤ n ∧ Good a t n L m := by
  have h : ∀ i, x i ∈ sideInterval (a i) (t i) n L (m i) := Fintype.mem_piFinset.1 hx
  have h0 := Finset.mem_Icc.1 ((mem_sideInterval _ _ n L hL _ _).1 (h 0)).1
  refine ⟨by omega, fun i => ?_⟩
  have hi := h i
  rw [sideInterval_eq] at hi
  split_ifs at hi with hm
  · exact hm
  · exact absurd hi (Finset.notMem_empty _)

lemma mem_cubeBox_of_good {m : Site} (hm : Good a t n L m) (x : Site) :
    x ∈ cubeBox a n t L m ↔ ∀ i, low (a i) (t i) n L (m i) ≤ x i ∧ x i ≤ upp (a i) (t i) n L (m i) := by
  change x ∈ Fintype.piFinset (fun i => sideInterval (a i) (t i) n L (m i)) ↔ _
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [sideInterval_eq, ite_eq_left (hm i), Finset.mem_Icc]

lemma cubeBox_eq_box {m : Site} (hm : Good a t n L m) :
    cubeBox a n t L m = box (fun i => low (a i) (t i) n L (m i)) (fun i => upp (a i) (t i) n L (m i)) := by
  ext x
  rw [mem_cubeBox_of_good a t n L hm]
  change _ ↔ x ∈ Finset.Icc _ _
  simp only [Finset.mem_Icc, Pi.le_def, forall_and]

lemma isBox_cubeBox (hL : 0 < L) (hn : 1 ≤ n) {m : Site} (hm : Good a t n L m) :
    IsBox (cubeBox a n t L m) :=
  ⟨_, _, fun i => low_le_upp _ _ n L hL hn (hm i).1 (hm i).2, cubeBox_eq_box a t n L hm⟩

lemma nonempty_cubeBox (hL : 0 < L) (hn : 1 ≤ n) {m : Site} (hm : Good a t n L m) :
    (cubeBox a n t L m).Nonempty :=
  ⟨fun i => low (a i) (t i) n L (m i), (mem_cubeBox_of_good a t n L hm _).2 fun i =>
    ⟨le_rfl, low_le_upp _ _ n L hL hn (hm i).1 (hm i).2⟩⟩

/-- The union of two adjacent boxes of the partition is a box. -/
lemma isBox_union (hL : 0 < L) (hn : 1 ≤ n) {m m' : Site} (hm : Good a t n L m) (hm' : Good a t n L m')
    {i : Fin 3} (hi : m' i = m i + 1) (hj : ∀ j, j ≠ i → m' j = m j) :
    IsBox (cubeBox a n t L m ∪ cubeBox a n t L m') := by
  have hadj : upp (a i) (t i) n L (m i) + 1 = low (a i) (t i) n L (m' i) := by
    rw [hi]
    exact upp_add_one _ _ n L (hm i).1 (by have := (hm' i).2; omega)
  have h1 := low_le_upp _ _ n L hL hn (hm i).1 (hm i).2
  have h2 := low_le_upp _ _ n L hL hn (hm' i).1 (hm' i).2
  refine ⟨fun k => low (a k) (t k) n L (m k), fun k => upp (a k) (t k) n L (m' k), fun k => ?_, ?_⟩
  · have h3 := low_le_upp _ _ n L hL hn (hm k).1 (hm k).2
    rcases eq_or_ne k i with rfl | hk
    · change low (a k) (t k) n L (m k) ≤ upp (a k) (t k) n L (m' k)
      omega
    · change low (a k) (t k) n L (m k) ≤ upp (a k) (t k) n L (m' k)
      rwa [hj k hk]
  ext x
  change _ ↔ x ∈ Finset.Icc _ _
  simp only [Finset.mem_union, mem_cubeBox_of_good a t n L hm, mem_cubeBox_of_good a t n L hm', Finset.mem_Icc,
    Pi.le_def]
  constructor
  · rintro (h | h)
    all_goals
      refine ⟨fun k => ?_, fun k => ?_⟩
      all_goals
        have hk := h k
        rcases eq_or_ne k i with rfl | hk'
        · omega
        · have e1 : low (a k) (t k) n L (m' k) = low (a k) (t k) n L (m k) := by rw [hj k hk']
          have e2 : upp (a k) (t k) n L (m' k) = upp (a k) (t k) n L (m k) := by rw [hj k hk']
          omega
  · rintro ⟨hlo, hhi⟩
    rcases le_or_gt (x i) (upp (a i) (t i) n L (m i)) with h | h
    · refine Or.inl fun k => ⟨hlo k, ?_⟩
      rcases eq_or_ne k i with rfl | hk
      · exact h
      · rw [← hj k hk]
        exact hhi k
    · refine Or.inr fun k => ⟨?_, hhi k⟩
      rcases eq_or_ne k i with rfl | hk
      · omega
      · rw [hj k hk]
        exact hlo k

end QD.Lib.ReconBoxes
