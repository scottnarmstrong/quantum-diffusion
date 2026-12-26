module

public import QD.Lib.MeansSeen
public import QD.Lib.ReconBoxes
public import QD.Lib.M11CorrectorFields.Agree
public import QD.Defs.M11.Forms

/-!
# Lemma 16.7: the boxes which see a field far inside the cube

A field supported far from the complement of the cube sees only boxes near its support. There the merged partition of the cube
is the lattice partition, and the terms of (16.13) read only the internal bonds of the cube.
-/

@[expose] public section

namespace QD.M11Interior

open QD.Lib.MeansSeen QD.Lib.ReconBoxes QD.Lib.M11CorrectorFields

variable {Λ : Finset Site} {J : ℝ} {a t x y : Site} {n L : ℕ}

/-- The sites far from the complement of the cube. -/
def FarIn (Λ : Finset Site) (J : ℝ) (x : Site) : Prop :=
  x ∈ Λ ∧ ∀ y : Site, y ∉ Λ → J ^ (102 : ℝ) ≤ (supDist x y : ℝ)

/-- Two fields agree on the sites and the internal bonds of `Λ`. -/
def AgreeInt (Λ : Finset Site) (p q : EdgeScalarField Site) : Prop :=
  ∀ x ∈ Λ, p x none = q x none ∧ ∀ i : Fin 3, x + coordVec i ∈ Λ → p x (some i) = q x (some i)

/-! ### The terms read only the internal data of their boxes -/

lemma reconU_congr {Q : Finset Site} (hQ : Q ⊆ Λ) {p q : EdgeScalarField Site} (h : AgreeInt Λ p q) :
    reconU J Q p = reconU J Q q := by
  funext x
  have he : edgeValues Q p = edgeValues Q q := by
    funext b
    exact (h _ (hQ b.1.1.2)).2 _ (hQ b.2)
  unfold reconU
  split_ifs with hx
  · rw [he, (h x (hQ hx)).1]
  · rfl

lemma adjacentB_congr {Q Q' : Finset Site} (hQ : Q ⊆ Λ) (hQ' : Q' ⊆ Λ) {p q : EdgeScalarField Site}
    (h : AgreeInt Λ p q) : adjacentB Q Q' p = adjacentB Q Q' q := by
  have he : edgeValues (Q ∪ Q') p = edgeValues (Q ∪ Q') q := by
    funext b
    exact (h _ (Finset.union_subset hQ hQ' b.1.1.2)).2 _ (Finset.union_subset hQ hQ' b.2)
  unfold adjacentB
  rw [he]

lemma pathB_congr {boxes : Site → Finset Site} {p q : EdgeScalarField Site} {l : List Site}
    (hl : ∀ c ∈ l, boxes c ⊆ Λ) (h : AgreeInt Λ p q) : pathB boxes p l = pathB boxes q l := by
  unfold pathB
  congr 1
  refine List.map_congr_left fun e he => ?_
  have h1 := List.of_mem_zip he
  exact adjacentB_congr (hl _ h1.1) (hl _ (List.mem_of_mem_tail h1.2)) h

lemma term_congr_field {boxes : Site → Finset Site} {m m' : Site} (hb : ∀ c, Btw m m' c → boxes c ⊆ Λ)
    (R : Site → Site → ℝ) {p q : EdgeScalarField Site} (h : AgreeInt Λ p q) :
    meansTerm J boxes R p m m' = meansTerm J boxes R q m m' := by
  have h1 := reconU_congr (J := J) (hb m (btw_left _ _)) h
  have h2 := reconU_congr (J := J) (hb m' (btw_right _ _)) h
  have h3 : reconB boxes p m m' = reconB boxes q m m' := by
    unfold reconB
    split_ifs
    · rfl
    · exact pathB_congr (fun c hc => hb c (btw_of_mem_boxPath hc)) h
    · exact pathB_congr (fun c hc => hb c (btw_of_mem_boxPath (List.mem_reverse.1 hc)).symm) h
  simp only [meansTerm, h1, h2, h3]

lemma term_congr_boxes {boxes boxes' : Site → Finset Site} {m m' : Site} (hb : ∀ c, Btw m m' c → boxes c = boxes' c)
    (R : Site → Site → ℝ) (p : EdgeScalarField Site) : meansTerm J boxes R p m m' = meansTerm J boxes' R p m m' := by
  have h1 := hb m (btw_left _ _)
  have h2 := hb m' (btw_right _ _)
  have hp : ∀ l : List Site, (∀ c ∈ l, Btw m m' c) → pathB boxes p l = pathB boxes' p l := by
    intro l hl
    unfold pathB
    congr 1
    refine List.map_congr_left fun e he => ?_
    have h := List.of_mem_zip he
    rw [hb _ (hl _ h.1), hb _ (hl _ (List.mem_of_mem_tail h.2))]
  have h3 : reconB boxes p m m' = reconB boxes' p m m' := by
    unfold reconB
    split_ifs
    · rfl
    · exact hp _ fun c hc => btw_of_mem_boxPath hc
    · exact hp _ fun c hc => (btw_of_mem_boxPath (List.mem_reverse.1 hc)).symm
  simp only [meansTerm, h1, h2, h3]

lemma term_congr_block {boxes : Site → Finset Site} {m m' : Site} {R R' : Site → Site → ℝ}
    (h : ∀ x ∈ boxes m, ∀ y ∈ boxes m', R x y = R' x y) (p : EdgeScalarField Site) :
    meansTerm J boxes R p m m' = meansTerm J boxes R' p m m' := by
  unfold meansTerm
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [h x hx y hy]
    · congr 1
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [h x hx y hy]
  · congr 1
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h x hx y hy

lemma term_sub_block (boxes : Site → Finset Site) (R R' : Site → Site → ℝ) (p : EdgeScalarField Site) (m m' : Site) :
    meansTerm J boxes (fun x y => R x y - R' x y) p m m' =
      meansTerm J boxes R p m m' - meansTerm J boxes R' p m m' := by
  simp only [meansTerm, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma term_empty {boxes : Site → Finset Site} {m m' : Site} (h : boxes m = ∅ ∨ boxes m' = ∅)
    (R : Site → Site → ℝ) (p : EdgeScalarField Site) : meansTerm J boxes R p m m' = 0 := by
  rcases h with h | h <;> simp [meansTerm, h]

/-- A field unseen by a term does not enter its polarization. -/
lemma term_polar_zero {boxes : Site → Finset Site} {m m' : Site} {p : EdgeScalarField Site}
    (h : Unseen boxes m m' p) (R : Site → Site → ℝ) (q : EdgeScalarField Site) :
    meansTerm J boxes R (q + p) m m' - meansTerm J boxes R (q - p) m m' = 0 := by
  have h' : Unseen boxes m m' (-p) := fun c hc x hx => by rw [Pi.neg_apply, h c hc x hx, neg_zero]
  rw [add_comm, term_add_unseen h, sub_eq_neg_add q p, term_add_unseen h', sub_self]

/-! ### The interior of the cube -/

/-- An index of a site with margin `2L` from the ends of a side is not an end index of the merged partition. -/
lemma side_interior (a t : ℤ) (n L : ℕ) (hL : 0 < L) {x : ℤ} (h1 : a + 1 + 2 * L ≤ x) (h2 : x + 2 * L ≤ a + n) :
    sideLo a t n L < (x - t) / L ∧ (x - t) / L < sideHi a t n L := by
  have hL' : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have hq := ediv_bounds t L hL x
  have hf : t + L * sideFirstIndex a t L ≤ a + 1 := (ediv_bounds t L hL (a + 1)).1
  have hl : a + n < t + L * sideLastIndex a t n L + L := (ediv_bounds t L hL (a + n)).2
  have hlo : t + L * sideLo a t n L ≤ a + 1 + L := by
    unfold sideLo
    split_ifs
    · rw [mul_add, mul_one]
      omega
    · omega
  have hhi : a + n < t + L * sideHi a t n L + 2 * L := by
    unfold sideHi
    split_ifs
    · rw [mul_sub, mul_one]
      omega
    · omega
  constructor
  · by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hL'
    omega
  · by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hL'
    omega

/-- Away from the ends the boxes of the merged partition are the lattice boxes. -/
lemma cubeBox_eq_lattice {c : Site} (h : ∀ i, sideLo (a i) (t i) n L < c i ∧ c i < sideHi (a i) (t i) n L) :
    cubeBox a n t L c = latticeBox t L c := by
  rw [cubeBox_eq_box a t n L fun i => ⟨(h i).1.le, (h i).2.le⟩]
  unfold latticeBox
  congr 1
  · funext i
    exact ite_eq_right (h i).1.ne'
  · funext i
    exact ite_eq_right (h i).2.ne

/-- The margin `2L` of a site from the faces of the cube. -/
def Margin (a : Site) (n L : ℕ) (x : Site) : Prop :=
  ∀ i, a i + 1 + 2 * L ≤ x i ∧ x i + 2 * L ≤ a i + n

/-- A lattice box which contains a site with margin is a box of the merged partition. -/
lemma cubeBox_of_margin (hL : 0 < L) {c : Site} (hx : x ∈ latticeBox t L c) (h : Margin a n L x) :
    cubeBox a n t L c = latticeBox t L c ∧ latticeBox t L c ⊆ cube a n := by
  have e : boxIndex t L x = c := boxIndex_of_mem hx
  have hint : ∀ i, sideLo (a i) (t i) n L < c i ∧ c i < sideHi (a i) (t i) n L := fun i => by
    rw [← e]
    exact side_interior (a i) (t i) n L hL (h i).1 (h i).2
  have he := cubeBox_eq_lattice hint
  exact ⟨he, he ▸ cubeBox_subset a t n L hL c⟩

/-- A site with margin in a box of the merged partition lies in the lattice box of the same index. -/
lemma mem_lattice_of_margin (hL : 0 < L) {c : Site} (hx : x ∈ cubeBox a n t L c) (h : Margin a n L x) :
    x ∈ latticeBox t L c := by
  obtain ⟨-, hc⟩ := (mem_cubeBox a t n L hL c x).1 hx
  have hi : ∀ i, c i = (x i - t i) / L := fun i => by
    have h' := side_interior (a i) (t i) n L hL (h i).1 (h i).2
    rw [hc]
    change max (sideLo (a i) (t i) n L) (min (sideHi (a i) (t i) n L) ((x i - t i) / L)) = _
    rw [min_eq_right h'.2.le, max_eq_right h'.1.le]
  unfold latticeBox box
  rw [Finset.mem_Icc]
  have hb := fun i => ediv_bounds (t i) L hL (x i)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change t i + L * c i ≤ x i
    rw [hi]
    exact (hb i).1
  · change x i ≤ t i + L * c i + L - 1
    rw [hi]
    have := (hb i).2
    omega

/-- A far site of the cube is at distance at least `J^3` from its faces. -/
lemma FarIn.coord (hJ : 1000 ≤ J) (h : FarIn (cube a n) J x) (i : Fin 3) :
    (a i : ℝ) + 1 + J ^ 3 ≤ x i ∧ (x i : ℝ) + J ^ 3 ≤ a i + n := by
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set K : ℕ := ⌈J ^ 3⌉₊ with hK
  have hK1 : J ^ 3 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) < J ^ (102 : ℝ) := by
    have e : J ^ (102 : ℝ) = J ^ 102 := by exact_mod_cast Real.rpow_natCast J 102
    rw [e]
    have h1 : (K : ℝ) < J ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ J ^ 3 := one_le_pow₀ hJ1
    have h3 : 2 * J ^ 3 ≤ J ^ 4 := by
      rw [pow_succ' J 3]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : J ^ 4 ≤ J ^ 102 := pow_le_pow_right₀ hJ1 (by norm_num)
    linarith
  have hin : ∀ s : ℤ, s.natAbs = K → Function.update x i (x i + s) ∈ cube a n := by
    intro s hs
    by_contra hc
    have h1 := h.2 _ hc
    have h2 : supDist x (Function.update x i (x i + s)) ≤ K := by
      refine Finset.sup_le fun j _ => ?_
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, ← hs]
        omega
      · rw [Function.update_of_ne hj, sub_self]
        exact Nat.zero_le _
    have h3 : (supDist x (Function.update x i (x i + s)) : ℝ) ≤ K := by exact_mod_cast h2
    linarith
  have hb : ∀ s : ℤ, s.natAbs = K → a i + 1 ≤ x i + s ∧ x i + s ≤ a i + n := by
    intro s hs
    have h' := hin s hs
    unfold cube box at h'
    rw [Finset.mem_Icc] at h'
    have h1 := h'.1 i
    have h2 := h'.2 i
    simp only [Function.update_self] at h1 h2
    exact ⟨h1, h2⟩
  have h1 := (hb (-(K : ℤ)) (by omega)).1
  have h2 := (hb (K : ℤ) (by omega)).2
  have h1' : (a i : ℝ) + 1 ≤ x i + -(K : ℝ) := by exact_mod_cast h1
  have h2' : (x i : ℝ) + K ≤ a i + n := by exact_mod_cast h2
  constructor <;> linarith

/-- The sites of the boxes between a retained pair seen from a far site have margin. -/
lemma margin_of_far (hJ : 1000 ≤ J) {c x0 m m' c' : Site} (hfar : FarIn (cube a n) J x0)
    (hx0 : x0 ∈ latticeBox t ⌈J⌉₊ c) (hc : Btw m m' c) (hc' : Btw m m' c') (hd : (supDist m' m : ℝ) ≤ J ^ (0.1 : ℝ))
    (hx : x ∈ latticeBox t ⌈J⌉₊ c') : Margin a n ⌈J⌉₊ x := by
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  set L := ⌈J⌉₊ with hL
  have hLJ : (L : ℝ) ≤ J + 1 := (Nat.ceil_lt_add_one hJ0.le).le
  have hJ1' : J ^ (0.1 : ℝ) ≤ J := by
    conv_rhs => rw [← Real.rpow_one J]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  intro i
  have h1 := near_centre (J := J) hx hc' hd i
  have h2 := near_centre (J := J) hx0 hc hd i
  obtain ⟨f1, f2⟩ := hfar.coord hJ i
  have hmul : (L : ℝ) * (J ^ (0.1 : ℝ) + 1) ≤ (J + 1) * (J + 1) :=
    mul_le_mul hLJ (by linarith) (add_nonneg (Real.rpow_nonneg hJ0.le _) zero_le_one) (by linarith)
  have hbig : 2 * ((J + 1) * (J + 1)) + 2 * (J + 1) ≤ J ^ 3 := by
    have h3 : J ^ 3 = J * J ^ 2 := by ring
    have h4 : 1000 * J ^ 2 ≤ J * J ^ 2 := mul_le_mul_of_nonneg_right hJ (sq_nonneg _)
    nlinarith
  have hd1 := abs_sub_le (x i : ℝ) ((t i : ℝ) + L * (((m i : ℝ) + m' i) / 2) + ((L : ℝ) - 1) / 2) (x0 i)
  rw [abs_sub_comm ((t i : ℝ) + L * (((m i : ℝ) + m' i) / 2) + ((L : ℝ) - 1) / 2)] at hd1
  have hxx : |(x i : ℝ) - x0 i| ≤ 2 * ((J + 1) * (J + 1)) := by linarith
  obtain ⟨g1, g2⟩ := abs_le.1 hxx
  have r1 : (a i : ℝ) + 1 + 2 * L ≤ x i := by linarith
  have r2 : (x i : ℝ) + 2 * L ≤ a i + n := by linarith
  exact ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩

lemma margin_far (hJ : 1000 ≤ J) (h : FarIn (cube a n) J x) : Margin a n ⌈J⌉₊ x := by
  intro i
  have hJ0 : (0 : ℝ) < J := by linarith
  have hLJ : (⌈J⌉₊ : ℝ) ≤ J + 1 := (Nat.ceil_lt_add_one hJ0.le).le
  obtain ⟨f1, f2⟩ := h.coord hJ i
  have hbig : 2 * (J + 1) ≤ J ^ 3 := by
    have h3 : J ^ 3 = J * J ^ 2 := by ring
    have h4 : J * 1 ≤ J * J ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hJ0.le
    have h5 : 1000 * J ≤ J * J := mul_le_mul_of_nonneg_right hJ hJ0.le
    have h6 : J * J ≤ J * J ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hJ0.le
      rw [sq]
      exact le_mul_of_one_le_left hJ0.le (by linarith)
    linarith
  have r1 : (a i : ℝ) + 1 + 2 * ⌈J⌉₊ ≤ x i := by linarith
  have r2 : (x i : ℝ) + 2 * ⌈J⌉₊ ≤ a i + n := by linarith
  exact ⟨by exact_mod_cast r1, by exact_mod_cast r2⟩

/-- A far site has all its neighbours in the cube. -/
lemma FarIn.add_coordVec (hJ : 1000 ≤ J) (h : FarIn (cube a n) J x) (i : Fin 3) : x + coordVec i ∈ cube a n := by
  have hm := margin_far hJ h
  have hL : 0 < ⌈J⌉₊ := Nat.ceil_pos.2 (by linarith)
  unfold cube box
  rw [Finset.mem_Icc]
  have h01 : ∀ j, 0 ≤ coordVec i j ∧ coordVec i j ≤ 1 := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [coordVec]
    · simp [coordVec, hj]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := (hm j).1
    have := (h01 j).1
    change a j + 1 ≤ x j + coordVec i j
    omega
  · have := (hm j).2
    have := (h01 j).2
    change x j + coordVec i j ≤ a j + n
    omega

end QD.M11Interior
