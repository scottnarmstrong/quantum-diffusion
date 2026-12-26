module

public import QD.Lib.M9FullCore.Grid
public import QD.Lib.M9FullCore.Geometry

/-!
# Lemma 14.20: subcube grids that keep the cells of `𝒢` up to the shared faces

proof of Lemma 14.20 ("Each retained product … sees the same grid … in a box of radius `10J^9` about the centre"):
the grid of the subcube `Λₓ` must have the cells of `𝒢` near `x`, also where a face of `Λₓ` is a face of the cube.
`exists_glueSide`: on one side, a partition of `(b, b + m]` equal to that of the cube between two cut points `lo < hi` (each
the end of a cell of the cube or outside the cube) and cut into blocks beyond them; `exists_subgrid_shared`: a grid on the
subcube whose cells are those of `𝒢` at the sites more than `6ℓ` from every face of the subcube that is not a face of the
cube; `exists_inward_grid`: for the subcube `inwardSubcube a₀ n x m`, at the sites within `(m + 1)/2 - 6ℓ - 1` of `x`.
-/

@[expose] public section

namespace QD.M9Full

open QD.Lib.LevelGrid QD.Lib.M9FullCore

/-- A cover of `(b, b + k]` by disjoint intervals of `ℓ` to `3ℓ` sites; empty for `k = 0`. -/
lemma exists_cover (b : ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) (hk : k = 0 ∨ ℓ ≤ k) :
    ∃ Ps : Finset (Finset ℤ), (∀ I ∈ Ps, I ⊆ Finset.Icc (b + 1) (b + k) ∧
        ((∃ u v : ℤ, I = Finset.Icc u v) ∧ ℓ ≤ I.card ∧ I.card ≤ 3 * ℓ)) ∧
      (∀ x ∈ Finset.Icc (b + 1) (b + k), ∃ I ∈ Ps, x ∈ I) ∧
      (∀ I ∈ Ps, ∀ I' ∈ Ps, ∀ x ∈ I, x ∈ I' → I = I') ∧ ∅ ∉ Ps := by
  rcases hk with rfl | hk
  · refine ⟨∅, fun I hI => absurd hI (Finset.notMem_empty I), fun x hx => ?_,
      fun I hI => absurd hI (Finset.notMem_empty I), Finset.notMem_empty _⟩
    simp only [Finset.mem_Icc, Nat.cast_zero, add_zero] at hx
    omega
  · refine ⟨(sidePartition b k ℓ hℓ hk).parts, fun I hI => ⟨(sidePartition b k ℓ hℓ hk).le hI,
      goodSide_sidePartition b hℓ hk I hI⟩, fun x hx => ⟨_, (sidePartition b k ℓ hℓ hk).part_mem.2 hx,
      (sidePartition b k ℓ hℓ hk).mem_part hx⟩, fun I hI I' hI' x hx hx' =>
      (sidePartition b k ℓ hℓ hk).eq_of_mem_parts hI hI' hx hx', fun h => (sidePartition b k ℓ hℓ hk).ne_bot h rfl⟩

section Side

variable {a b : ℤ} {n m ℓ : ℕ} {P : Finpartition (Finset.Icc (a + 1) (a + n))}

/-- **One side**: a partition of `(b, b + m]` with the cells of `P` strictly between the cut points `lo < hi`. -/
lemma exists_glueSide (hP : GoodSide ℓ P) (hℓ : 0 < ℓ) {lo hi : ℤ} (hblo : b ≤ lo) (hlohi : lo < hi)
    (hhi : hi ≤ b + m + 1) (hL : lo = b ∨ b + ℓ ≤ lo) (hR : hi = b + m + 1 ∨ hi + ℓ ≤ b + m + 1)
    (halo : a ≤ lo) (hhia : hi ≤ a + n + 1)
    (hlo : lo ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part lo, w ≤ lo)
    (hhi' : hi ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part hi, hi ≤ w) :
    ∃ P' : Finpartition (Finset.Icc (b + 1) (b + m)), GoodSide ℓ P' ∧
      ∀ x : ℤ, lo < x → x < hi → P'.part x = P.part x := by
  obtain ⟨Lp, hLs, hLc, hLu, hLe⟩ := exists_cover b hℓ (lo - b).toNat (by omega)
  obtain ⟨Rp, hRs, hRc, hRu, hRe⟩ := exists_cover (hi - 1) hℓ (b + m + 1 - hi).toNat (by omega)
  have hLs' : ∀ I ∈ Lp, I ⊆ Finset.Icc (b + 1) lo := fun I hI =>
    (hLs I hI).1.trans (Finset.Icc_subset_Icc le_rfl (by omega))
  have hRs' : ∀ I ∈ Rp, I ⊆ Finset.Icc hi (b + m) := fun I hI =>
    (hRs I hI).1.trans (Finset.Icc_subset_Icc (by omega) (by omega))
  set inner := P.parts.filter fun I => I ⊆ Finset.Icc (lo + 1) (hi - 1) with hinnerdef
  have hinner : ∀ x ∈ Finset.Icc (lo + 1) (hi - 1), P.part x ∈ inner := by
    intro x hx
    have hxs : x ∈ Finset.Icc (a + 1) (a + n) := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    refine Finset.mem_filter.2 ⟨P.part_mem.2 hxs, part_subset_of_ends hP hx hxs (fun hmem w hw => ?_)
      fun hmem w hw => ?_⟩
    · simp only [add_sub_cancel_right] at hmem hw ⊢
      exact hlo hmem w hw
    · simp only [sub_add_cancel] at hmem hw ⊢
      exact hhi' hmem w hw
  set parts := Lp ∪ inner ∪ Rp with hparts
  have hpos : ∀ Q ∈ parts, ∀ x ∈ Q, (Q ∈ Lp ∧ x ≤ lo) ∨ (Q ∈ inner ∧ lo + 1 ≤ x ∧ x ≤ hi - 1) ∨
      (Q ∈ Rp ∧ hi ≤ x) := by
    intro Q hQ x hx
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · rcases Finset.mem_union.1 hQ with hQ | hQ
      · exact Or.inl ⟨hQ, (Finset.mem_Icc.1 (hLs' Q hQ hx)).2⟩
      · have := Finset.mem_Icc.1 ((Finset.mem_filter.1 hQ).2 hx)
        exact Or.inr (Or.inl ⟨hQ, this.1, this.2⟩)
    · exact Or.inr (Or.inr ⟨hQ, (Finset.mem_Icc.1 (hRs' Q hQ hx)).1⟩)
  have hsub : ∀ Q ∈ parts, Q ⊆ Finset.Icc (b + 1) (b + m) := by
    intro Q hQ x hx
    rcases hpos Q hQ x hx with h | h | h
    · have := Finset.mem_Icc.1 (hLs' Q h.1 hx)
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.1 (hRs' Q h.1 hx)
      exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  have hexu : ∀ x ∈ Finset.Icc (b + 1) (b + m), ∃! Q, Q ∈ parts ∧ x ∈ Q := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    rcases le_or_gt x lo with hxl | hxl
    · obtain ⟨I, hI, hxI⟩ := hLc x (Finset.mem_Icc.2 ⟨hx1, by omega⟩)
      refine ⟨I, ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hI), hxI⟩, fun Q hQ => ?_⟩
      rcases hpos Q hQ.1 x hQ.2 with h | h | h
      · exact hLu Q h.1 I hI x hQ.2 hxI
      · omega
      · omega
    rcases lt_or_ge x hi with hxm | hxm
    · have hxi : x ∈ Finset.Icc (lo + 1) (hi - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hxs : x ∈ Finset.Icc (a + 1) (a + n) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      refine ⟨P.part x, ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (hinner x hxi)), P.mem_part hxs⟩,
        fun Q hQ => ?_⟩
      rcases hpos Q hQ.1 x hQ.2 with h | h | h
      · omega
      · exact P.eq_of_mem_parts (Finset.mem_filter.1 h.1).1 (P.part_mem.2 hxs) hQ.2 (P.mem_part hxs)
      · omega
    · obtain ⟨I, hI, hxI⟩ := hRc x (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      refine ⟨I, ⟨Finset.mem_union_right _ hI, hxI⟩, fun Q hQ => ?_⟩
      rcases hpos Q hQ.1 x hQ.2 with h | h | h
      · omega
      · omega
      · exact hRu Q h.1 I hI x hQ.2 hxI
  have hne : ∅ ∉ parts := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hLe h
      · exact P.ne_bot (Finset.mem_filter.1 h).1 rfl
    · exact hRe h
  set P' := Finpartition.ofExistsUnique parts hsub hexu hne
  refine ⟨P', fun I hI => ?_, fun x hx1 hx2 => ?_⟩
  · change I ∈ parts at hI
    rcases Finset.mem_union.1 hI with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hLs I h).2
      · exact hP I (Finset.mem_filter.1 h).1
    · exact (hRs I h).2
  · have hxi : x ∈ Finset.Icc (lo + 1) (hi - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hxs : x ∈ Finset.Icc (a + 1) (a + n) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hx : x ∈ Finset.Icc (b + 1) (b + m) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact P'.eq_of_mem_parts (P'.part_mem.2 hx)
      (show P.part x ∈ parts from Finset.mem_union_left _ (Finset.mem_union_right _ (hinner x hxi)))
      (P'.mem_part hx) (P.mem_part hxs)

/-- The left cut point: `b` itself when the left end is shared, else the end of the cell of `b + 3ℓ + 1`. -/
lemma exists_lo (hP : GoodSide ℓ P) (hab : a ≤ b) (hbn : b + m ≤ a + n) (hm : 13 * ℓ ≤ m) (hℓ : 0 < ℓ) :
    ∃ lo : ℤ, b ≤ lo ∧ (lo = b ∨ b + ℓ ≤ lo) ∧ a ≤ lo ∧ lo ≤ b + 6 * ℓ ∧ (b = a → lo = b) ∧
      (lo ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part lo, w ≤ lo) := by
  by_cases hba : b = a
  · refine ⟨b, le_rfl, Or.inl rfl, by omega, by omega, fun _ => rfl, fun hmem => ?_⟩
    have := (Finset.mem_Icc.1 hmem).1
    omega
  have hp : b + 3 * ℓ + 1 ∈ Finset.Icc (a + 1) (a + n) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨us, vs, hs, hs1, hs2, hs3⟩ := exists_Icc_of_goodSide hP hp
  refine ⟨vs, by omega, Or.inr (by omega), by omega, by omega, fun h => absurd h hba, fun hmem w hw => ?_⟩
  have : P.part vs = P.part (b + 3 * ℓ + 1) :=
    P.eq_of_mem_parts (P.part_mem.2 hmem) (P.part_mem.2 hp) (P.mem_part hmem)
      (by rw [hs]; exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  rw [this, hs] at hw
  exact (Finset.mem_Icc.1 hw).2

/-- The right cut point: `b + m + 1` when the right end is shared, else the start of the cell of `b + m - 3ℓ`. -/
lemma exists_hi (hP : GoodSide ℓ P) (hab : a ≤ b) (hbn : b + m ≤ a + n) (hm : 13 * ℓ ≤ m) (hℓ : 0 < ℓ) :
    ∃ hi : ℤ, hi ≤ b + m + 1 ∧ (hi = b + m + 1 ∨ hi + ℓ ≤ b + m + 1) ∧ hi ≤ a + n + 1 ∧
      b + m - 6 * ℓ + 1 ≤ hi ∧ (b + m = a + n → hi = b + m + 1) ∧
      (hi ∈ Finset.Icc (a + 1) (a + n) → ∀ w ∈ P.part hi, hi ≤ w) := by
  by_cases hba : b + m = a + n
  · refine ⟨b + m + 1, le_rfl, Or.inl rfl, by omega, by omega, fun _ => rfl, fun hmem => ?_⟩
    have := (Finset.mem_Icc.1 hmem).2
    omega
  have hq : b + m - 3 * ℓ ∈ Finset.Icc (a + 1) (a + n) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨ut, vt, ht, ht1, ht2, ht3⟩ := exists_Icc_of_goodSide hP hq
  refine ⟨ut, by omega, Or.inr (by omega), by omega, by omega, fun h => absurd h hba, fun hmem w hw => ?_⟩
  have : P.part ut = P.part (b + m - 3 * ℓ) :=
    P.eq_of_mem_parts (P.part_mem.2 hmem) (P.part_mem.2 hq) (P.mem_part hmem)
      (by rw [ht]; exact Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
  rw [this, ht] at hw
  exact (Finset.mem_Icc.1 hw).1

/-- **The side partition of a subcube**, equal to that of the cube more than `6ℓ` from the ends not shared with it. -/
lemma exists_subSide_shared (hP : GoodSide ℓ P) (hℓ : 0 < ℓ) (hab : a ≤ b) (hbn : b + m ≤ a + n)
    (hm : 13 * ℓ ≤ m) :
    ∃ P' : Finpartition (Finset.Icc (b + 1) (b + m)), GoodSide ℓ P' ∧
      ∀ x : ℤ, b + 1 ≤ x → x ≤ b + m → (b = a ∨ b + 6 * ℓ + 1 ≤ x) → (b + m = a + n ∨ x ≤ b + m - 6 * ℓ) →
        P'.part x = P.part x := by
  obtain ⟨lo, h1, h2, h3, h4, h5, h6⟩ := exists_lo hP hab hbn hm hℓ
  obtain ⟨hi, k1, k2, k3, k4, k5, k6⟩ := exists_hi hP hab hbn hm hℓ
  obtain ⟨P', hP', hag⟩ := exists_glueSide hP hℓ h1 (by omega) k1 h2 k2 h3 k3 h6 k6
  refine ⟨P', hP', fun x hx1 hx2 hl hr => hag x ?_ ?_⟩
  · rcases hl with hl | hl
    · rw [h5 hl]; omega
    · omega
  · rcases hr with hr | hr
    · rw [k5 hr]; omega
    · omega

end Side

/-- A cube of positive side determines its corner and side. -/
lemma cube_eq_iff {a a' : Fin 3 → ℤ} {n n' : ℕ} (hn : 1 ≤ n) (h : cube a n = cube a' n') :
    a = a' ∧ n = n' := by
  have hlo : (fun i => a i + 1) ∈ cube a n := mem_cube_iff.2 fun i => ⟨le_rfl, by omega⟩
  have hhi : (fun i => a i + n) ∈ cube a n := mem_cube_iff.2 fun i => ⟨by omega, le_rfl⟩
  have hlo' := mem_cube_iff.1 (h ▸ hlo)
  have hhi' := mem_cube_iff.1 (h ▸ hhi)
  have hn' : 1 ≤ n' := by
    have := hlo' 0
    omega
  have hlo2 : (fun i => a' i + 1) ∈ cube a n := h ▸ mem_cube_iff.2 fun i => ⟨le_rfl, by omega⟩
  have hhi2 : (fun i => a' i + n') ∈ cube a n := h ▸ mem_cube_iff.2 fun i => ⟨by omega, le_rfl⟩
  have hlo2' := mem_cube_iff.1 hlo2
  have hhi2' := mem_cube_iff.1 hhi2
  have ha : a = a' := funext fun i => by
    have := (hlo' i).1
    have := (hlo2' i).1
    omega
  refine ⟨ha, ?_⟩
  have := (hhi' 0).2
  have := (hhi2' 0).2
  subst ha
  omega

/-- **A grid on a subcube** with the cells of `𝒢` at the sites more than `6ℓ` from the faces of the subcube that are not
faces of the cube. -/
lemma exists_subgrid_shared {a₀ : Fin 3 → ℤ} {n ℓ : ℕ} (hℓ : 0 < ℓ) {𝒢 : Finpartition (cube a₀ n)}
    (h𝒢 : IsGridOfLevel ℓ (cube a₀ n) 𝒢) (b : Fin 3 → ℤ) {m : ℕ} (hm : 13 * ℓ ≤ m) (hsub : cube b m ⊆ cube a₀ n) :
    ∃ 𝒢' : Finpartition (cube b m), IsGridOfLevel ℓ (cube b m) 𝒢' ∧
      ∀ y ∈ cube b m, (∀ i, (b i = a₀ i ∨ b i + 6 * ℓ + 1 ≤ y i) ∧ (b i + m = a₀ i + n ∨ y i ≤ b i + m - 6 * ℓ)) →
        𝒢'.part y = 𝒢.part y := by
  obtain ⟨a, n', hΛ, P, hP, hparts⟩ := h𝒢
  have hm1 : 1 ≤ m := by omega
  have hlo : (fun i => b i + 1) ∈ cube b m := mem_cube_iff.2 fun i => ⟨le_rfl, by omega⟩
  have hhi : (fun i => b i + m) ∈ cube b m := mem_cube_iff.2 fun i => ⟨by omega, le_rfl⟩
  have hn : 1 ≤ n := by
    have := mem_cube_iff.1 (hsub hlo) 0
    omega
  obtain ⟨rfl, rfl⟩ := cube_eq_iff hn hΛ
  have hlo' := mem_cube_iff.1 (hsub hlo)
  have hhi' := mem_cube_iff.1 (hsub hhi)
  have hab : ∀ i, a₀ i ≤ b i := fun i => by
    have := (hlo' i).1
    omega
  have hbn : ∀ i, b i + m ≤ a₀ i + n := fun i => (hhi' i).2
  choose P' hP' hagree using fun i => exists_subSide_shared (hP i) hℓ (hab i) (hbn i) hm
  obtain ⟨𝒢', h𝒢', hpart'⟩ := exists_grid_of_sides b m ℓ P' hP'
  refine ⟨𝒢', h𝒢', fun y hy hin => ?_⟩
  have hy' := mem_cube_iff.1 hy
  rw [hpart' y hy, part_eq_of_grid rfl hparts (hsub hy)]
  exact congrArg _ (funext fun i => hagree i (y i) (hy' i).1 (hy' i).2 (hin i).1 (hin i).2)

/-- **The grid of the subcube `Λₓ`** with the cells of `𝒢` at the sites of the cube within `(m + 1)/2 - 6ℓ - 1` of `x`. -/
lemma exists_inward_grid {a₀ : Fin 3 → ℤ} {n ℓ : ℕ} (hℓ : 0 < ℓ) {𝒢 : Finpartition (cube a₀ n)}
    (h𝒢 : IsGridOfLevel ℓ (cube a₀ n) 𝒢) (x : Fin 3 → ℤ) {m : ℕ} (hm : 13 * ℓ ≤ m) (hmn : m ≤ n) :
    ∃ 𝒢' : Finpartition (inwardSubcube a₀ n x m), IsGridOfLevel ℓ (inwardSubcube a₀ n x m) 𝒢' ∧
      ∀ y ∈ cube a₀ n, supDist y x + 6 * ℓ + 1 ≤ (m + 1) / 2 → 𝒢'.part y = 𝒢.part y := by
  obtain ⟨𝒢', h𝒢', hag⟩ := exists_subgrid_shared hℓ h𝒢 _ hm (inwardSubcube_subset x hmn)
  refine ⟨𝒢', h𝒢', fun y hy hyx => hag y (mem_inwardSubcube_of_near hy (by omega)) fun i => ?_⟩
  have hi : (y i - x i).natAbs ≤ supDist y x := Finset.le_sup (f := fun i => (y i - x i).natAbs) (Finset.mem_univ i)
  have hh : ((m + 1) / 2 : ℕ) * 2 ≤ m + 1 := Nat.div_mul_le_self _ _
  have hab : |y i - x i| ≤ (supDist y x : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
  have hab' := abs_le.1 hab
  set h : ℕ := (m + 1) / 2 with hhdef
  have hRh : (supDist y x : ℤ) + 6 * ℓ + 1 ≤ h := by exact_mod_cast hyx
  have h2 : (2 * h : ℤ) ≤ m + 1 := by exact_mod_cast (show 2 * h ≤ m + 1 by omega)
  have hmn' : (m : ℤ) ≤ n := by exact_mod_cast hmn
  constructor
  · rcases le_total (x i - h) (a₀ i + n - m) with hmin | hmin
    · rw [min_eq_left hmin]
      rcases le_total (a₀ i) (x i - h) with hmax | hmax
      · rw [max_eq_right hmax]; right; linarith
      · rw [max_eq_left hmax]; left; rfl
    · rw [min_eq_right hmin]
      rcases le_total (a₀ i) (a₀ i + n - m) with hmax | hmax
      · rw [max_eq_right hmax]; right; linarith
      · rw [max_eq_left hmax]; left; rfl
  · rcases le_total (x i - h) (a₀ i + n - m) with hmin | hmin
    · rw [min_eq_left hmin]
      rcases le_total (a₀ i) (x i - h) with hmax | hmax
      · rw [max_eq_right hmax]; right; linarith
      · rw [max_eq_left hmax]; right; linarith
    · rw [min_eq_right hmin, max_eq_right (by linarith)]
      left; ring

end QD.M9Full
