module

public import QD.Proofs.M2Range.Cells
public import QD.Defs.M1.Lattice
import QD.Lib.Box

/-!
# Lemma 6.12: the partition of the cube into boxes

The cube of side `n` is cut into boxes with sides in `[k, 2k)` (the whole cube if `n < 2k`).
The enlargement of a box is the union of the boxes whose indices differ from its own by at most one in every coordinate.
-/

public section

namespace QD.M2Range

open QD.Lib.Box

variable (a : Fin 3 → ℤ) (n k : ℕ)

/-- The number of boxes in one coordinate. -/
@[expose] def meshCount : ℕ := max (n / k) 1

/-- The offset of a site from the lower corner of the cube. -/
@[expose] def offset (x : Fin 3 → ℤ) (i : Fin 3) : ℕ := (x i - a i - 1).toNat

/-- The index of the box containing a site. -/
@[expose] def meshIndex (x : Fin 3 → ℤ) (i : Fin 3) : ℕ := min (offset a x i / k) (meshCount n k - 1)

/-- The upper end, as an offset, of the enlargement of the box with index `j`. -/
@[expose] def meshTop (j : ℕ) : ℕ := if j + 2 < meshCount n k then k * (j + 2) else n

/-- The enlargement of the box with index `q`. -/
@[expose] def bigBox (q : Fin 3 → ℕ) : Finset (Fin 3 → ℤ) :=
  box (fun i => a i + 1 + (k * (q i - 1) : ℕ)) (fun i => a i + (meshTop n k (q i) : ℕ))

lemma mem_cube_offset (x : Fin 3 → ℤ) (hx : x ∈ cube a n) (i : Fin 3) :
    x i = a i + 1 + offset a x i ∧ offset a x i < n := by
  have h := (mem_box_iff _ _ _).1 hx i
  unfold offset
  omega

lemma meshTop_le (j : ℕ) : meshTop n k j ≤ n := by
  unfold meshTop meshCount
  split_ifs with h
  · have h1 : j + 2 ≤ n / k := by omega
    exact (Nat.mul_le_mul_left k h1).trans (Nat.mul_div_le n k)
  · exact le_rfl

lemma meshTop_sub_le (hk : 1 ≤ k) (j : ℕ) : meshTop n k j - k * (j - 1) ≤ 4 * min k n := by
  have htop := meshTop_le n k j
  have h4 : meshTop n k j ≤ k * (j - 1) + 4 * k := by
    have h5 : k * (j + 3) ≤ k * (j - 1) + 4 * k := by
      rw [mul_comm 4 k, ← Nat.mul_add]
      exact Nat.mul_le_mul_left k (by omega)
    refine le_trans ?_ h5
    unfold meshTop
    split_ifs with h
    · exact Nat.mul_le_mul_left k (by omega)
    · have h1 : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
      have h2 : n / k + 1 ≤ j + 3 := by
        unfold meshCount at h
        omega
      exact h1.le.trans (Nat.mul_le_mul_left k h2)
  omega

lemma mem_bigBox (hk : 1 ≤ k) (q : Fin 3 → ℕ) (hq : ∀ i, q i ≤ meshCount n k - 1) (x : Fin 3 → ℤ)
    (hx : x ∈ cube a n) :
    x ∈ bigBox a n k q ↔ ∀ i, meshIndex a n k x i ≤ q i + 1 ∧ q i ≤ meshIndex a n k x i + 1 := by
  rw [bigBox, mem_box_iff]
  refine forall_congr' fun i => ?_
  obtain ⟨hxi, htn⟩ := mem_cube_offset a n x hx i
  rw [meshIndex]
  generalize offset a x i = t at hxi htn ⊢
  have h1 : k * (q i - 1) ≤ t ↔ q i - 1 ≤ t / k := by
    rw [Nat.le_div_iff_mul_le hk, mul_comm]
  have h2 : t < k * (q i + 2) ↔ t / k < q i + 2 := by
    rw [Nat.div_lt_iff_lt_mul hk, mul_comm]
  have h3 : a i + 1 + ((k * (q i - 1) : ℕ) : ℤ) ≤ x i ↔ k * (q i - 1) ≤ t := by omega
  have h4 : x i ≤ a i + (meshTop n k (q i) : ℕ) ↔ t < meshTop n k (q i) := by omega
  have h5 := hq i
  have h6 : 1 ≤ meshCount n k := le_max_right _ _
  rw [h3, h4, h1]
  unfold meshTop
  split_ifs with h
  · rw [h2]
    generalize t / k = d
    omega
  · generalize t / k = d
    omega

lemma bigBox_subset (q : Fin 3 → ℕ) : bigBox a n k q ⊆ cube a n := by
  intro z hz
  refine (mem_box_iff _ _ _).2 fun i => ?_
  have h := (mem_box_iff _ _ _).1 hz i
  have h1 := meshTop_le n k (q i)
  omega

lemma card_bigBox_le (hk : 1 ≤ k) (q : Fin 3 → ℕ) : (bigBox a n k q).card ≤ (4 * min k n) ^ 3 := by
  rw [bigBox, box, Pi.card_Icc]
  refine (Finset.prod_le_pow_card _ _ (4 * min k n) fun i _ => ?_).trans_eq (by simp)
  have h := meshTop_sub_le n k hk (q i)
  rw [Int.card_Icc]
  omega

/-- A box of the partition contains a cube of side `min k n`. -/
lemma offset_add_lt {j e : ℕ} (hj : j ≤ meshCount n k - 1) (he : e < min k n) : k * j + e < n := by
  unfold meshCount at hj
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0]
    omega
  · have h1 : j + 1 ≤ n / k := by omega
    have h2 := (Nat.mul_le_mul_left k h1).trans (Nat.mul_div_le n k)
    rw [Nat.mul_add] at h2
    omega

lemma meshIndex_corner (hk : 1 ≤ k) {q e : Fin 3 → ℕ} (hq : ∀ i, q i ≤ meshCount n k - 1) (he : ∀ i, e i < k) :
    meshIndex a n k (fun i => a i + 1 + (k * q i + e i : ℕ)) = q := by
  funext i
  have h1 : offset a (fun i => a i + 1 + (k * q i + e i : ℕ)) i = k * q i + e i := by
    change (a i + 1 + ((k * q i + e i : ℕ) : ℤ) - a i - 1).toNat = _
    omega
  rw [meshIndex, h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (he i), add_zero]
  exact min_eq_left (hq i)

/-- The partition of the cube into boxes of side comparable to `k`, with its enlargements. -/
lemma exists_mesh (hk : 1 ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (κ : cube a n → ι) (nb : ι → Finset ι)
      (Q : ι → Finset (Fin 3 → ℤ)), CellData κ nb ∧ (∀ x y : cube a n, supDist x.1 y.1 ≤ k → κ y ∈ nb (κ x)) ∧
        (∀ q, IsBoxWithSidesAtMost (4 * k) (Q q) ∧ Q q ⊆ cube a n) ∧ HasOverlapAtMost 27 Q ∧
        ∀ q (x : cube a n), x.1 ∈ Q q ↔ x ∈ plus κ nb q := by
  set I : Finset (Fin 3 → ℕ) := Finset.univ.image fun x : cube a n => meshIndex a n k x.1 with hI
  set κ : cube a n → I := fun x => ⟨meshIndex a n k x.1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ with hκ
  set nb : I → Finset I := fun q => {q' | ∀ i, q'.1 i ≤ q.1 i + 1 ∧ q.1 i ≤ q'.1 i + 1} with hnb
  have hmem : ∀ q q' : I, q' ∈ nb q ↔ ∀ i, q'.1 i ≤ q.1 i + 1 ∧ q.1 i ≤ q'.1 i + 1 := by simp [hnb]
  have hex : ∀ q : I, ∃ x, κ x = q := fun q => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 q.2
    exact ⟨x, Subtype.ext hx⟩
  have hle : ∀ (q : I) i, q.1 i ≤ meshCount n k - 1 := fun q i => by
    obtain ⟨x, hx⟩ := hex q
    rw [← hx]
    exact min_le_right _ _
  have hbig : ∀ q (x : cube a n), x.1 ∈ bigBox a n k q.1 ↔ x ∈ plus κ nb q := fun q x => by
    rw [mem_plus, hmem, mem_bigBox a n k hk q.1 (hle q) x.1 x.2]
  have hsymm : ∀ q q', q' ∈ nb q → q ∈ nb q' := fun q q' h => by
    rw [hmem] at h ⊢
    exact fun i => (h i).symm
  have hself : ∀ q, q ∈ nb q := fun q => (hmem q q).2 fun i => ⟨Nat.le_succ _, Nat.le_succ _⟩
  have h27 : ∀ q, (nb q).card ≤ 27 := by
    intro q
    have h1 : (nb q).card ≤ (Fintype.piFinset fun i => Finset.Icc (q.1 i - 1) (q.1 i + 1)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun q' hq' => ?_) Subtype.val_injective.injOn
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
      have h := (hmem q q').1 hq' i
      omega
    refine h1.trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ 3 fun i _ => ?_).trans_eq (by simp)
    rw [Nat.card_Icc]
    omega
  have hcell : ∀ q, (min k n) ^ 3 ≤ (cell κ q).card := by
    intro q
    have h1 : (Fintype.piFinset fun _ : Fin 3 => Finset.range (min k n)).card ≤
        ((cell κ q).image Subtype.val).card := by
      refine Finset.card_le_card_of_injOn (fun e i => a i + 1 + (k * q.1 i + e i : ℕ)) (fun e he => ?_) ?_
      · have he' : ∀ i, e i < min k n := fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 he i)
        have hin : (fun i => a i + 1 + (k * q.1 i + e i : ℕ)) ∈ cube a n := by
          refine (mem_box_iff _ _ _).2 fun i => ?_
          have := offset_add_lt n k (hle q i) (he' i)
          omega
        refine Finset.mem_image.2 ⟨⟨_, hin⟩, (mem_cell κ).2 (Subtype.ext ?_), rfl⟩
        exact meshIndex_corner a n k hk (hle q) fun i => (he' i).trans_le (min_le_left _ _)
      · intro e _ e' _ h
        funext i
        have := congrFun h i
        simp only at this
        omega
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Fintype.card_piFinset] at h1
    simpa using h1
  have hvol : ∀ q q', (plus κ nb q).card ≤ 64 * (cell κ q').card := by
    intro q q'
    have h1 : (plus κ nb q).card ≤ (bigBox a n k q.1).card :=
      Finset.card_le_card_of_injOn Subtype.val (fun x hx => (hbig q x).2 hx) Subtype.val_injective.injOn
    refine (h1.trans (card_bigBox_le a n k hk q.1)).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hcell q')
  have hne : ∀ q, (cell κ q).Nonempty := fun q => by
    obtain ⟨x, hx⟩ := hex q
    exact ⟨x, (mem_cell κ).2 hx⟩
  refine ⟨I, inferInstance, inferInstance, κ, nb, fun q => bigBox a n k q.1,
    ⟨hsymm, hself, h27, hne, fun q q' _ => hvol q q'⟩, ?_, fun q => ⟨?_, bigBox_subset a n k q.1⟩, ?_, hbig⟩
  · intro x y hxy
    refine (hmem _ _).2 fun i => ?_
    have h1 : (x.1 i - y.1 i).natAbs ≤ k :=
      (Finset.le_sup (f := fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)).trans hxy
    have hx := (mem_cube_offset a n x.1 x.2 i).1
    have hy := (mem_cube_offset a n y.1 y.2 i).1
    have hstep : ∀ s t : ℕ, s ≤ t + k → s / k ≤ t / k + 1 := fun s t h =>
      (Nat.div_le_div_right h).trans_eq (Nat.add_div_right t hk)
    have h2 := hstep (offset a x.1 i) (offset a y.1 i) (by omega)
    have h3 := hstep (offset a y.1 i) (offset a x.1 i) (by omega)
    change meshIndex a n k y.1 i ≤ meshIndex a n k x.1 i + 1 ∧
      meshIndex a n k x.1 i ≤ meshIndex a n k y.1 i + 1
    unfold meshIndex
    omega
  · obtain ⟨x, hx⟩ := hex q
    have hxq : x.1 ∈ bigBox a n k q.1 := (hbig q x).2 (by
      rw [mem_plus, hx]
      exact hself q)
    have h := (mem_box_iff _ _ _).1 hxq
    refine ⟨_, _, fun i => (h i).1.trans (h i).2, rfl, fun i => ?_⟩
    have h1 := meshTop_sub_le n k hk (q.1 i)
    have h2 := (h i).1.trans (h i).2
    have h3 : boxSide (fun i => a i + 1 + (k * (q.1 i - 1) : ℕ)) (fun i => a i + (meshTop n k (q.1 i) : ℕ)) i ≤
        ((4 * k : ℕ) : ℤ) := by
      change a i + (meshTop n k (q.1 i) : ℤ) - (a i + 1 + ((k * (q.1 i - 1) : ℕ) : ℤ)) + 1 ≤ ((4 * k : ℕ) : ℤ)
      omega
    exact_mod_cast h3
  · intro z
    by_cases hz : z ∈ cube a n
    · refine (Finset.card_le_card fun q hq => ?_).trans (h27 (κ ⟨z, hz⟩))
      have h := (hbig q ⟨z, hz⟩).1 (Finset.mem_filter.1 hq).2
      exact hsymm _ _ ((mem_plus κ nb).1 h)
    · rw [Finset.filter_eq_empty_iff.2 fun q _ h => hz (bigBox_subset a n k q.1 h)]
      exact Nat.zero_le _

end QD.M2Range
