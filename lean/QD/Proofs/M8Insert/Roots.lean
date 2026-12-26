module

public import QD.Defs.M8.Insertion

/-!
# Lemma 13.6: the roots

"Assign each diagonal block and each unordered bond of `Y'` to the box of one endpoint by a fixed
rule, keeping the two orientations together." For `Y'` of range one the parts of the boxes are Hermitian, sum to `Y'`, have
disjoint entries, are supported in the enlarged boxes and have blocks only between nearest neighbours.
-/

public section

open scoped Matrix

namespace QD.M8Insert

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The root `r` carries the block `(x, y)`. -/
def Covers (r : Root Λ) (x y : Λ) : Prop :=
  match r with
  | .inl z => x = z ∧ y = z
  | .inr b => (x = b.1.1 ∧ y = b.upper) ∨ (x = b.upper ∧ y = b.1.1)

instance decidableCovers (r : Root Λ) (x y : Λ) : Decidable (Covers r x y) :=
  match r with
  | .inl z => inferInstanceAs (Decidable (x = z ∧ y = z))
  | .inr b => inferInstanceAs (Decidable ((x = b.1.1 ∧ y = b.upper) ∨ (x = b.upper ∧ y = b.1.1)))

lemma Covers.symm {r : Root Λ} {x y : Λ} (h : Covers r x y) : Covers r y x := by
  cases r with
  | inl z => exact ⟨h.2, h.1⟩
  | inr b => exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

lemma upper_val (b : BondIndex Λ) (c : Fin 3) : b.upper.1 c = b.1.1.1 c + (if c = b.1.2 then 1 else 0) := by
  change b.1.1.1 c + coordVec b.1.2 c = _
  rw [coordVec, Pi.single_apply]

lemma upper_ne (b : BondIndex Λ) : b.upper ≠ b.1.1 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) b.1.2
  rw [upper_val, ite_eq_left rfl] at h1
  omega

/-- A block is carried by at most one root. -/
lemma Covers.unique {r r' : Root Λ} {x y : Λ} (h : Covers r x y) (h' : Covers r' x y) : r = r' := by
  have hbond : ∀ b b' : BondIndex Λ, b'.1.1 = b.1.1 → b'.upper = b.upper → b = b' := by
    intro b b' h1 h2
    have h3 := congrFun (congrArg Subtype.val h2) b'.1.2
    rw [upper_val, upper_val, ite_eq_left rfl, h1] at h3
    have h4 : b'.1.2 = b.1.2 := by
      by_contra h4
      rw [ite_eq_right h4] at h3
      omega
    exact Subtype.ext (Prod.ext h1.symm h4.symm)
  have hflip : ∀ b b' : BondIndex Λ, b'.1.1 = b.upper → b'.upper = b.1.1 → False := by
    intro b b' h1 h2
    have h3 := congrFun (congrArg Subtype.val h2) b.1.2
    rw [upper_val, h1, upper_val, ite_eq_left rfl] at h3
    split_ifs at h3 <;> omega
  cases r with
  | inl z =>
    cases r' with
    | inl z' => rw [show z = z' from h.1.symm.trans h'.1]
    | inr b =>
      refine absurd ?_ (upper_ne b)
      rcases h' with h' | h'
      · exact h'.2.symm.trans (h.2.trans (h.1.symm.trans h'.1))
      · exact h'.1.symm.trans (h.1.trans (h.2.symm.trans h'.2))
  | inr b =>
    cases r' with
    | inl z =>
      refine absurd ?_ (upper_ne b)
      rcases h with h | h
      · exact h.2.symm.trans (h'.2.trans (h'.1.symm.trans h.1))
      · exact h.1.symm.trans (h'.1.trans (h'.2.symm.trans h.2))
    | inr b' =>
      congr 1
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hbond b b' (h3.symm.trans h1) (h4.symm.trans h2)
      · exact (hflip b b' (h4.symm.trans h2) (h3.symm.trans h1)).elim
      · exact (hflip b b' (h3.symm.trans h1) (h4.symm.trans h2)).elim
      · exact hbond b b' (h4.symm.trans h2) (h3.symm.trans h1)

/-- The sites of a diagonal block or of a nearest-neighbour block carry it. -/
lemma exists_covers {x y : Λ} (h : x = y ∨ IsNNBond x.1 y.1) : ∃ r : Root Λ, Covers r x y := by
  rcases h with rfl | h
  · exact ⟨.inl x, rfl, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, (x.1 i - y.1 i).natAbs ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [IsNNBond, Finset.sum_eq_zero fun i _ => hc i] at h
    exact zero_ne_one h
  have h1 := Finset.sum_erase_add Finset.univ (fun i => (x.1 i - y.1 i).natAbs) (Finset.mem_univ i)
  rw [IsNNBond] at h
  rw [h] at h1
  have h2 : (x.1 i - y.1 i).natAbs = 1 := by omega
  have h3 : ∀ j, j ≠ i → x.1 j = y.1 j := by
    intro j hj
    have h4 := Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    omega
  have hstep : ∀ u v : Λ, v.1 i = u.1 i + 1 → (∀ j, j ≠ i → v.1 j = u.1 j) → u.1 + coordVec i = v.1 := by
    intro u v hi' hj
    funext j
    rw [Pi.add_apply, coordVec, Pi.single_apply]
    split_ifs with hji
    · rw [hji, hi']
    · rw [hj j hji, add_zero]
  have h5 : y.1 i = x.1 i + 1 ∨ x.1 i = y.1 i + 1 := by omega
  rcases h5 with h5 | h5
  · have e := hstep x y h5 fun j hj => (h3 j hj).symm
    exact ⟨.inr ⟨(x, i), e ▸ y.2⟩, Or.inl ⟨rfl, Subtype.ext e.symm⟩⟩
  · have e := hstep y x h5 h3
    exact ⟨.inr ⟨(y, i), e ▸ x.2⟩, Or.inr ⟨Subtype.ext e.symm, rfl⟩⟩

lemma rootPart_apply (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (r : Root Λ) (p q : Λ × Fin M) :
    M8.rootPart Y r p q = if Covers r p.1 q.1 then Y p q else 0 := by
  have h : ∀ u v : Λ, (siteProj M u * Y * siteProj M v) p q = if p.1 = u ∧ q.1 = v then Y p q else 0 := by
    intro u v
    rw [siteProj, siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul, ite_and]
    split_ifs <;> simp
  cases r with
  | inl z => exact (h z z).trans (if_congr Iff.rfl rfl rfl)
  | inr b =>
    change (siteProj M b.1.1 * Y * siteProj M b.upper + siteProj M b.upper * Y * siteProj M b.1.1) p q = _
    rw [Matrix.add_apply, h, h]
    refine Eq.trans ?_ (if_congr (Iff.rfl : ((p.1 = b.1.1 ∧ q.1 = b.upper) ∨ (p.1 = b.upper ∧ q.1 = b.1.1)) ↔
      Covers (.inr b) p.1 q.1) rfl rfl)
    by_cases h1 : p.1 = b.1.1 ∧ q.1 = b.upper
    · have h2 : ¬ (p.1 = b.upper ∧ q.1 = b.1.1) := fun h2 => upper_ne b (h2.1.symm.trans h1.1)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1), add_zero]
    · rw [ite_eq_right h1, zero_add]
      exact if_congr ⟨Or.inr, fun h => h.resolve_left h1⟩ rfl rfl

/-- The part of `Y` assigned to the box `i`. -/
def assignedPart {N : ℕ} (assign : Root Λ → Fin N) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (i : Fin N) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y r

variable {N : ℕ} (assign : Root Λ → Fin N) {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma assignedPart_eq (i : Fin N) :
    assignedPart assign Y i = ∑ r ∈ Finset.univ.filter (fun r => assign r = i), M8.rootPart Y r := by
  rw [assignedPart]

/-- On a block carried by the root `r` the part of the box `i` is `Y` if `r` is assigned to `i`, and zero otherwise. -/
lemma assignedPart_of_covers (i : Fin N) {p q : Λ × Fin M} {r : Root Λ} (h : Covers r p.1 q.1) :
    assignedPart assign Y i p q = if assign r = i then Y p q else 0 := by
  rw [assignedPart, Matrix.sum_apply]
  have h0 : ∀ r', r' ≠ r → M8.rootPart Y r' p q = 0 := by
    intro r' hne
    rw [rootPart_apply]
    exact ite_eq_right fun h' => hne (h'.unique h)
  split_ifs with h1
  · rw [Finset.sum_eq_single r (fun r' _ hne => h0 r' hne)
      (fun hr => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, h1⟩) hr), rootPart_apply, ite_eq_left h]
  · exact Finset.sum_eq_zero fun r' hr' => h0 r' fun e => h1 (e ▸ (Finset.mem_filter.1 hr').2)

lemma exists_of_assignedPart_ne_zero {i : Fin N} {p q : Λ × Fin M} (h : assignedPart assign Y i p q ≠ 0) :
    ∃ r, assign r = i ∧ Covers r p.1 q.1 ∧ Y p q ≠ 0 := by
  rw [assignedPart, Matrix.sum_apply] at h
  obtain ⟨r, hr, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [rootPart_apply] at h1
  split_ifs at h1 with h2
  · exact ⟨r, (Finset.mem_filter.1 hr).2, h2, h1⟩
  · exact absurd rfl h1

lemma isHermitian_assignedPart (hY : Y.IsHermitian) (i : Fin N) : (assignedPart assign Y i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  simp only [assignedPart, Matrix.sum_apply, rootPart_apply, star_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [apply_ite star, star_zero, hY.apply]
  exact if_congr ⟨Covers.symm, Covers.symm⟩ rfl rfl

/-- An entry of a matrix of range one which does not vanish joins a site to itself or to a nearest neighbour. -/
lemma eq_or_isNNBond_of_ne_zero (hY : IsRangeOne Y) {p q : Λ × Fin M} (h : Y p q ≠ 0) :
    p.1 = q.1 ∨ IsNNBond p.1.1 q.1.1 := by
  rcases eq_or_ne p.1 q.1 with h1 | h1
  · exact Or.inl h1
  refine Or.inr ?_
  by_contra h2
  exact h (congrFun (congrFun (hY p.1 q.1 h1 h2) p.2) q.2)

lemma sum_assignedPart (hY : IsRangeOne Y) : ∑ i, assignedPart assign Y i = Y := by
  ext p q
  rw [Matrix.sum_apply]
  rcases eq_or_ne (Y p q) 0 with h | h
  · rw [h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hc
    obtain ⟨-, -, -, h1⟩ := exists_of_assignedPart_ne_zero assign hc
    exact h1 h
  · obtain ⟨r, hr⟩ := exists_covers (eq_or_isNNBond_of_ne_zero hY h)
    simp only [assignedPart_of_covers assign _ hr, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The entries of the parts of the boxes are disjoint. -/
lemma sum_norm_sq_assignedPart_le (p q : Λ × Fin M) :
    ∑ i, ‖assignedPart assign Y i p q‖ ^ 2 ≤ ‖Y p q‖ ^ 2 := by
  by_cases h : ∃ r : Root Λ, Covers r p.1 q.1
  · obtain ⟨r, hr⟩ := h
    have e : ∀ i, ‖assignedPart assign Y i p q‖ ^ 2 = if assign r = i then ‖Y p q‖ ^ 2 else 0 := by
      intro i
      rw [assignedPart_of_covers assign i hr]
      split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact sq_nonneg _
    have h0 : assignedPart assign Y i p q = 0 := by
      by_contra hc
      obtain ⟨r, -, hr, -⟩ := exists_of_assignedPart_ne_zero assign hc
      exact h ⟨r, hr⟩
    rw [h0, norm_zero, zero_pow two_ne_zero]

lemma supDist_le_one_of {x y : Λ} (h : x = y ∨ IsNNBond x.1 y.1) : supDist x.1 y.1 ≤ 1 := by
  refine Finset.sup_le fun i _ => ?_
  rcases h with rfl | h
  · simp
  · rw [← h]
    exact Finset.single_le_sum (f := fun i => (x.1 i - y.1 i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma Covers.eq_or_isNNBond {r : Root Λ} {x y : Λ} (h : Covers r x y) : x = y ∨ IsNNBond x.1 y.1 := by
  have hb : ∀ b : BondIndex Λ, IsNNBond b.1.1.1 b.upper.1 ∧ IsNNBond b.upper.1 b.1.1.1 := by
    intro b
    have e : ∀ c, (b.1.1.1 c - b.upper.1 c).natAbs = if c = b.1.2 then 1 else 0 := by
      intro c
      rw [upper_val]
      split_ifs <;> omega
    have e' : ∀ c, (b.upper.1 c - b.1.1.1 c).natAbs = if c = b.1.2 then 1 else 0 := by
      intro c
      rw [upper_val]
      split_ifs <;> omega
    constructor
    · simp only [IsNNBond, e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [IsNNBond, e', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases r with
  | inl z => exact Or.inl (h.1.trans h.2.symm)
  | inr b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (hb b).1
    · exact Or.inr (hb b).2

/-- The part of a box is supported on the orbitals of the box enlarged by one layer. -/
lemma mem_layerEnlarge_of_assignedPart_ne_zero {B : Finset (Fin 3 → ℤ)} {i : Fin N}
    (hassign : ∀ r : Root Λ, assign r = i → (Root.site r).1 ∈ B ∨ ∃ b : BondIndex Λ, r = .inr b ∧ b.upper.1 ∈ B)
    {p q : Λ × Fin M} (h : assignedPart assign Y i p q ≠ 0) :
    p.1.1 ∈ M8.layerEnlarge Λ B ∧ q.1.1 ∈ M8.layerEnlarge Λ B := by
  obtain ⟨r, hr, hc, -⟩ := exists_of_assignedPart_ne_zero assign h
  have hz : ∃ z : Λ, z.1 ∈ B ∧ (z = p.1 ∨ z = q.1) := by
    rcases hassign r hr with h1 | ⟨b, rfl, h1⟩
    · cases r with
      | inl z => exact ⟨z, h1, Or.inl hc.1.symm⟩
      | inr b =>
        rcases hc with hc | hc
        · exact ⟨_, h1, Or.inl hc.1.symm⟩
        · exact ⟨_, h1, Or.inr hc.2.symm⟩
    · rcases hc with hc | hc
      · exact ⟨_, h1, Or.inr hc.2.symm⟩
      · exact ⟨_, h1, Or.inl hc.1.symm⟩
  obtain ⟨z, hzB, hz⟩ := hz
  have hpq := hc.eq_or_isNNBond
  have key : ∀ x : Λ, (x = z ∨ IsNNBond x.1 z.1) → x.1 ∈ M8.layerEnlarge Λ B := fun x hx =>
    Finset.mem_filter.2 ⟨x.2, z.1, hzB, supDist_le_one_of hx⟩
  have hqp : q.1 = p.1 ∨ IsNNBond q.1.1 p.1.1 := hc.symm.eq_or_isNNBond
  rcases hz with rfl | rfl
  · exact ⟨key _ (Or.inl rfl), key _ hqp⟩
  · exact ⟨key _ hpq, key _ (Or.inl rfl)⟩

/-- The seven sites of a box within one step of `x`. -/
def shiftNbr (Q : Finset (Fin 3 → ℤ)) (x : M8.BoxSites Λ Q) : Finset (M8.BoxSites Λ Q) :=
  Finset.univ.filter fun w => w.1.1 - x.1.1 ∈
    insert 0 (Finset.univ.image (fun i : Fin 3 => coordVec i) ∪ Finset.univ.image fun i : Fin 3 => -coordVec i)

lemma card_shiftNbr_le (Q : Finset (Fin 3 → ℤ)) (x : M8.BoxSites Λ Q) : (shiftNbr Q x).card ≤ 7 := by
  set T : Finset (Fin 3 → ℤ) :=
    insert 0 (Finset.univ.image (fun i : Fin 3 => coordVec i) ∪ Finset.univ.image fun i : Fin 3 => -coordVec i) with hT
  have h1 : (shiftNbr Q x).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun w => w.1.1 - x.1.1) (fun w hw => (Finset.mem_filter.1 hw).2) ?_
    intro a _ b _ h
    exact Subtype.ext (Subtype.ext (sub_left_injective h))
  refine h1.trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1 |>.trans_eq (by norm_num : 6 + 1 = 7)))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (b := 3) (d := 3) ?_ ?_) <;>
    exact Finset.card_image_le.trans (by simp)

lemma mem_shiftNbr {Q : Finset (Fin 3 → ℤ)} {x w : M8.BoxSites Λ Q} (h : x.1 = w.1 ∨ IsNNBond x.1.1 w.1.1) :
    w ∈ shiftNbr Q x := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases h with h | h
  · exact Or.inl (by rw [h, sub_self])
  obtain ⟨r, hr⟩ := exists_covers (Or.inr h)
  cases r with
  | inl z => exact Or.inl (by rw [hr.1, hr.2, sub_self])
  | inr b =>
    have e : b.upper.1 = b.1.1.1 + coordVec b.1.2 := rfl
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr (Or.inl ⟨b.1.2, Finset.mem_univ _, ?_⟩)
      rw [h1, h2, e, add_sub_cancel_left]
    · refine Or.inr (Or.inr ⟨b.1.2, Finset.mem_univ _, ?_⟩)
      rw [h1, h2, e]
      abel

end QD.M8Insert
