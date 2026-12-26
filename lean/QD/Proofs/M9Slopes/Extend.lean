module

public import QD.Lib.NeumannBands
public import QD.Lib.Folding

/-!
# The even extension and its second differences (§14.10)

The even extension of a function on the cube is periodic of period `2n`, so it is a function on the torus `(ℤ/2n)³`. There the sum
of the squared second differences is the sum of the squared Laplacian, and the Laplacian restricts to the Neumann Laplacian. Sums
over sets of sites of a window of side at most `3n` are bounded by sums over the torus.
-/

@[expose] public section

open scoped Matrix

namespace QD.M9Slopes

open QD.Lib.AltSlopes

open Finset

/-! ### Fibres and the torus -/

lemma sum_comp_le {α β : Type*} [Fintype β] [DecidableEq β] (U : Finset α) (f : α → β) (F : β → ℝ)
    (hF : ∀ b, 0 ≤ F b) (m : ℕ) (hm : ∀ b, (U.filter fun a => f a = b).card ≤ m) :
    ∑ a ∈ U, F (f a) ≤ m * ∑ b, F b := by
  rw [← sum_fiberwise_of_maps_to' (fun a _ => mem_univ (f a)) F, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm b) (hF b)

/-- Summation by parts on a finite group: the mixed second differences in two directions. -/
lemma sum_second_diff {G : Type*} [AddCommGroup G] [Fintype G] (V : G → ℝ) (a b : G) :
    ∑ z, (V (z + a + b) - V (z + a) - (V (z + b) - V z)) ^ 2 =
      ∑ z, (V (z + a) + V (z - a) - 2 * V z) * (V (z + b) + V (z - b) - 2 * V z) := by
  have sh : ∀ (F : G → ℝ) (c : G), ∑ z, F (z + c) = ∑ z, F z := fun F c => Equiv.sum_comp (Equiv.addRight c) F
  set D : G → ℝ := fun z => V (z + b) - V z with hD
  set E : G → ℝ := fun z => V (z + a) + V (z - a) - 2 * V z with hE
  have h1 : ∑ z, (D (z + a) - D z) ^ 2 = -∑ z, (D (z + a) + D (z - a) - 2 * D z) * D z := by
    have e1 : ∑ z, D (z + a) ^ 2 = ∑ z, D z ^ 2 := sh (fun z => D z ^ 2) a
    have e2 : ∑ z, D (z - a) * D z = ∑ z, D (z + a) * D z := by
      rw [← sh (fun z => D (z - a) * D z) a]
      refine sum_congr rfl fun z _ => ?_
      rw [add_sub_cancel_right, mul_comm]
    have l : ∀ z, (D (z + a) - D z) ^ 2 = D (z + a) ^ 2 - 2 * (D (z + a) * D z) + D z ^ 2 := fun z => by ring
    have r : ∀ z, (D (z + a) + D (z - a) - 2 * D z) * D z =
        D (z + a) * D z + D (z - a) * D z - 2 * D z ^ 2 := fun z => by ring
    simp only [l, r, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2]
    ring
  have h2 : ∀ z, D (z + a) + D (z - a) - 2 * D z = E (z + b) - E z := fun z => by
    simp only [hD, hE, add_right_comm z a b, sub_add_eq_add_sub z a b]
    ring
  have h3 : ∑ z, (E (z + b) - E z) * D z = -∑ z, E z * (V (z + b) + V (z - b) - 2 * V z) := by
    have e1 : ∑ z, E (z + b) * D z = ∑ z, E z * (V z - V (z - b)) := by
      rw [← sh (fun z => E z * (V z - V (z - b))) b]
      refine sum_congr rfl fun z _ => ?_
      rw [add_sub_cancel_right]
    have l : ∀ z, (E (z + b) - E z) * D z = E (z + b) * D z - E z * D z := fun z => by ring
    simp only [l, sum_sub_distrib, e1]
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [hD]
    ring
  have h0 : ∀ z, V (z + a + b) - V (z + a) - (V (z + b) - V z) = D (z + a) - D z := fun z => rfl
  simp only [h0]
  rw [h1]
  simp only [h2]
  rw [h3, neg_neg]

/-! ### The folding -/

variable (a₀ : Fin 3 → ℤ) (n : ℕ)

/-- The torus of side `2n`. -/
abbrev Torus : Type := Fin 3 → ZMod (2 * n)

/-- The projection of `ℤ³` onto the torus, based at the corner of the cube. -/
def proj (y : Fin 3 → ℤ) : Torus n :=
  fun i => ((y i - (a₀ i + 1) : ℤ) : ZMod (2 * n))

/-- The representative of a point of the torus. -/
def rep (z : Torus n) : Fin 3 → ℤ :=
  fun i => a₀ i + 1 + ((z i).val : ℤ)

/-- The coordinate vector of the torus. -/
def tvec (j : Fin 3) : Torus n :=
  Pi.single j 1

lemma fold_rep_proj [NeZero n] (y : Fin 3 → ℤ) : fold a₀ n (rep a₀ n (proj a₀ n y)) = fold a₀ n y := by
  funext i
  have h : (rep a₀ n (proj a₀ n y) i - (a₀ i + 1)) % (2 * (n : ℤ)) = (y i - (a₀ i + 1)) % (2 * (n : ℤ)) := by
    unfold rep proj
    rw [add_sub_cancel_left, ZMod.val_intCast, Nat.cast_mul, Nat.cast_ofNat, Int.emod_emod_of_dvd _ dvd_rfl]
  unfold fold foldCoord
  rw [h]

lemma proj_add (y : Fin 3 → ℤ) (j : Fin 3) : proj a₀ n (y + coordVec j) = proj a₀ n y + tvec n j := by
  funext i
  unfold proj tvec coordVec
  by_cases h : i = j
  · subst h
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast
    ring
  · simp [h]

lemma fold_mem [NeZero n] (y : Fin 3 → ℤ) : fold a₀ n y ∈ cube a₀ n := by
  have hn : 0 < n := NeZero.pos n
  rw [cube, Lib.Box.mem_box_iff]
  intro i
  have h := Lib.Folding.fc_mem (lo := a₀ i + 1) (hi := a₀ i + n) (by omega) (y i)
  unfold Lib.Folding.fc at h
  have e1 : a₀ i + 1 - 1 = a₀ i := by ring
  have e2 : (a₀ i + n - (a₀ i + 1) + 1).toNat = n := by omega
  rwa [e1, e2] at h

lemma fold_id (x : Fin 3 → ℤ) (hx : x ∈ cube a₀ n) : fold a₀ n x = x := by
  rw [cube, Lib.Box.mem_box_iff] at hx
  funext i
  have h := Lib.Folding.fc_id (lo := a₀ i + 1) (hi := a₀ i + n) (t := x i) (hx i).1 (hx i).2
  unfold Lib.Folding.fc at h
  have e1 : a₀ i + 1 - 1 = a₀ i := by ring
  have e2 : (a₀ i + n - (a₀ i + 1) + 1).toNat = n := by
    have := hx i
    omega
  rwa [e1, e2] at h

/-- The two neighbours of `y` in a direction fold to the two neighbours of `fold y`, or to `fold y` at a face. -/
lemma fold_nbr [NeZero n] (y : Fin 3 → ℤ) (j : Fin 3) (F : (Fin 3 → ℤ) → ℝ) :
    F (fold a₀ n (y + coordVec j)) + F (fold a₀ n (y - coordVec j)) =
      F (if fold a₀ n y + coordVec j ∈ cube a₀ n then fold a₀ n y + coordVec j else fold a₀ n y) +
        F (if fold a₀ n y - coordVec j ∈ cube a₀ n then fold a₀ n y - coordVec j else fold a₀ n y) := by
  have hn : 0 < n := NeZero.pos n
  set x := fold a₀ n y with hx
  have hmem : x ∈ cube a₀ n := fold_mem a₀ n y
  have hb := (Lib.Box.mem_box_iff _ _ x).1 hmem
  have e1 : a₀ j + 1 - 1 = a₀ j := by ring
  have e2 : (a₀ j + n - (a₀ j + 1) + 1).toNat = n := by omega
  have hfc : ∀ t, Lib.Folding.fc (a₀ j + 1) (a₀ j + n) t = foldCoord (a₀ j) n t := fun t => by
    rw [Lib.Folding.fc, e1, e2]
  have hxj : x j = foldCoord (a₀ j) n (y j) := rfl
  have hup : ∀ s : ℤ, fold a₀ n (Function.update y j s) = Function.update x j (foldCoord (a₀ j) n s) := by
    intro s
    funext i
    by_cases h : i = j
    · subst h
      simp [fold]
    · simp [fold, h, hx]
  have hbox : ∀ s : ℤ, Function.update x j s ∈ cube a₀ n ↔ a₀ j + 1 ≤ s ∧ s ≤ a₀ j + n := by
    intro s
    rw [cube, Lib.Box.mem_box_iff]
    constructor
    · intro h
      simpa using h j
    · intro h i
      by_cases hi : i = j
      · subst hi
        simpa using h
      · simpa [hi] using hb i
  have up : (if x + coordVec j ∈ cube a₀ n then x + coordVec j else x) =
      Function.update x j (min (a₀ j + n) (x j + 1)) := by
    rw [Lib.Folding.add_coordVec]
    have := hb j
    by_cases h : x j + 1 ≤ a₀ j + n
    · rw [ite_eq_left ((hbox _).2 ⟨by omega, h⟩), min_eq_right h]
    · rw [ite_eq_right (fun c => h ((hbox _).1 c).2), min_eq_left (by omega),
        show a₀ j + (n : ℤ) = x j by omega, Function.update_eq_self]
  have dn : (if x - coordVec j ∈ cube a₀ n then x - coordVec j else x) =
      Function.update x j (max (a₀ j + 1) (x j - 1)) := by
    rw [Lib.Folding.sub_coordVec]
    have := hb j
    by_cases h : a₀ j + 1 ≤ x j - 1
    · rw [ite_eq_left ((hbox _).2 ⟨h, by omega⟩), max_eq_right h]
    · rw [ite_eq_right (fun c => h ((hbox _).1 c).1), max_eq_left (by omega),
        show a₀ j + 1 = x j by omega, Function.update_eq_self]
  rw [up, dn, Lib.Folding.add_coordVec, Lib.Folding.sub_coordVec, hup, hup]
  have h := Lib.Folding.fc_nbr (lo := a₀ j + 1) (hi := a₀ j + n) (by omega) (y j)
  simp only [hfc, ← hxj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]

/-- Every site of the cube has at most eight preimages on the torus. -/
lemma card_fold_fibre [NeZero n] (x : Fin 3 → ℤ) :
    (univ.filter fun z : Torus n => fold a₀ n (rep a₀ n z) = x).card ≤ 8 := by
  set s : (i : Fin 3) → Finset (ZMod (2 * n)) := fun i =>
    {((x i - (a₀ i + 1) : ℤ) : ZMod (2 * n)), ((a₀ i + 2 * n - x i : ℤ) : ZMod (2 * n))} with hs
  have hsub : (univ.filter fun z : Torus n => fold a₀ n (rep a₀ n z) = x) ⊆ Fintype.piFinset s := by
    intro z hz
    rw [mem_filter] at hz
    rw [Fintype.mem_piFinset]
    intro i
    have h := congrFun hz.2 i
    have hv : (((z i).val : ℕ) : ℤ) < 2 * (n : ℤ) := by exact_mod_cast ZMod.val_lt (z i)
    have h0 : (0 : ℤ) ≤ ((z i).val : ℤ) := Int.natCast_nonneg _
    have hz' : ((((z i).val : ℤ)) : ZMod (2 * n)) = z i := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    unfold fold foldCoord rep at h
    rw [add_sub_cancel_left, Int.emod_eq_of_lt h0 hv] at h
    rw [hs]
    simp only [mem_insert, mem_singleton]
    rw [← hz']
    dsimp only at h
    split_ifs at h
    · left
      congr 1
      omega
    · right
      congr 1
      omega
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun i _ => (show (s i).card ≤ 2 from card_le_two)).trans ?_
  simp

/-- A window of side `3n` meets every point of the torus at most eight times. -/
lemma card_proj_fibre (U : Finset (Fin 3 → ℤ))
    (hU : U ⊆ box (fun i => a₀ i - n + 1) (fun i => a₀ i + 2 * n)) (z : Torus n) :
    (U.filter fun y => proj a₀ n y = z).card ≤ 8 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : U = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have := (Lib.Box.mem_box_iff _ _ y).1 (hU hy) 0
      omega
    simp [this]
  have : NeZero n := ⟨hn.ne'⟩
  set s : Fin 3 → Finset ℤ := fun i =>
    {a₀ i + 1 + ((z i).val : ℤ) - (if (n : ℤ) ≤ (z i).val then 2 * n else 0),
      a₀ i + 1 + ((z i).val : ℤ) + (if (z i).val < (n : ℤ) then 2 * n else 0)} with hs
  have hsub : (U.filter fun y => proj a₀ n y = z) ⊆ Fintype.piFinset s := by
    intro y hy
    rw [mem_filter] at hy
    rw [Fintype.mem_piFinset]
    intro i
    have hb := (Lib.Box.mem_box_iff _ _ y).1 (hU hy.1) i
    have h := congrArg (fun w : Torus n => (((w i).val : ℕ) : ℤ)) hy.2
    simp only [proj] at h
    rw [ZMod.val_intCast, Nat.cast_mul, Nat.cast_ofNat] at h
    have hv : (((z i).val : ℕ) : ℤ) < 2 * (n : ℤ) := by exact_mod_cast ZMod.val_lt (z i)
    have hd := Int.emod_add_mul_ediv (y i - (a₀ i + 1)) (2 * (n : ℤ))
    rw [h] at hd
    set k := (y i - (a₀ i + 1)) / (2 * (n : ℤ)) with hk
    have h1 : -1 ≤ k := by
      rw [hk, Int.le_ediv_iff_mul_le (by omega)]
      omega
    have h2 : k < 1 := by
      rw [hk, Int.ediv_lt_iff_lt_mul (by omega)]
      omega
    rw [hs]
    simp only [mem_insert, mem_singleton]
    rcases (show k = -1 ∨ k = 0 by omega) with hk0 | hk0
    · rw [hk0] at hd
      left
      split_ifs <;> omega
    · rw [hk0] at hd
      split_ifs <;> omega
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun i _ => (show (s i).card ≤ 2 from card_le_two)).trans ?_
  simp

end QD.M9Slopes
