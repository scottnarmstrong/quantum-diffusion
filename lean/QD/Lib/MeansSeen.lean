module

public import QD.Lib.ReconLinear
public import QD.Defs.M11.Forms

/-!
# Library: the terms of (16.13) which a finitely supported field sees (§16.3)

A term is read from the field on the boxes whose indices lie between its two indices; for the stationary operator only finitely
many terms see a field supported on a finite set.
-/

@[expose] public section

namespace QD.Lib.MeansSeen

open QD.Lib.ReconLinear

variable {M : ℕ} {J E : ℝ} {sol : UpperSolMap M} {ω : Input M} {boxes : Site → Finset Site} {R : Site → Site → ℝ}
  {p q : EdgeScalarField Site} {m m' : Site}

/-- The index `c` lies between `m` and `m'` in every coordinate. -/
def Btw (m m' c : Site) : Prop :=
  ∀ i, min (m i) (m' i) ≤ c i ∧ c i ≤ max (m i) (m' i)

lemma Btw.symm {m m' c : Site} (h : Btw m m' c) : Btw m' m c := fun i => by
  rw [min_comm, max_comm]
  exact h i

lemma btw_left (m m' : Site) : Btw m m' m := fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

lemma btw_right (m m' : Site) : Btw m m' m' := fun _ => ⟨min_le_right _ _, le_max_right _ _⟩

lemma mem_stepValues {a b v : ℤ} (h : v ∈ stepValues a b) : min a b ≤ v ∧ v ≤ max a b := by
  unfold stepValues at h
  split_ifs at h with hab
  all_goals
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨s, hs, rfl⟩ := h
    omega

lemma btw_of_mem_boxPath {m m' c : Site} (h : c ∈ boxPath m m') : Btw m m' c := by
  have h01 : ∀ a b : ℤ, min a b ≤ a ∧ a ≤ max a b := fun a b => ⟨min_le_left _ _, le_max_left _ _⟩
  have h02 : ∀ a b : ℤ, min a b ≤ b ∧ b ≤ max a b := fun a b => ⟨min_le_right _ _, le_max_right _ _⟩
  unfold boxPath at h
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with rfl | ((⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩)
  · exact btw_left _ _
  all_goals
    intro i
    fin_cases i
  · exact mem_stepValues hv
  · exact h01 _ _
  · exact h01 _ _
  · exact h02 _ _
  · exact mem_stepValues hv
  · exact h01 _ _
  · exact h02 _ _
  · exact h02 _ _
  · exact mem_stepValues hv

lemma pathB_zero (boxes : Site → Finset Site) (p : EdgeScalarField Site) (l : List Site)
    (h : ∀ c ∈ l, ∀ x ∈ boxes c, p x = 0) : pathB boxes p l = 0 := by
  unfold pathB
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  have h1 := List.of_mem_zip he
  refine adjacentB_eq_zero _ _ _ fun x hx => ?_
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h _ h1.1 x hx
  · exact h _ (List.mem_of_mem_tail h1.2) x hx

/-- The field vanishes on all boxes between the two indices. -/
def Unseen (boxes : Site → Finset Site) (m m' : Site) (p : EdgeScalarField Site) : Prop :=
  ∀ c, Btw m m' c → ∀ x ∈ boxes c, p x = 0

lemma reconB_unseen (h : Unseen boxes m m' p) : reconB boxes p m m' = 0 := by
  unfold reconB
  split_ifs
  · rfl
  · exact pathB_zero _ _ _ fun c hc => h c (btw_of_mem_boxPath hc)
  · exact pathB_zero _ _ _ fun c hc => h c (btw_of_mem_boxPath (List.mem_reverse.1 hc)).symm

/-- A field unseen by a term may be added to the field of the term. -/
lemma term_add_unseen (h : Unseen boxes m m' p) :
    meansTerm J boxes R (p + q) m m' = meansTerm J boxes R q m m' := by
  have h1 : ∀ x, reconU J (boxes m) (p + q) x = reconU J (boxes m) q x := fun x => by
    rw [reconU_add, reconU_eq_zero J _ p (h m (btw_left _ _)), zero_add]
  have h2 : ∀ x, reconU J (boxes m') (p + q) x = reconU J (boxes m') q x := fun x => by
    rw [reconU_add, reconU_eq_zero J _ p (h m' (btw_right _ _)), zero_add]
  have h3 : reconB boxes (p + q) m m' = reconB boxes q m m' := by
    rw [reconB_add, reconB_unseen h, zero_add]
  simp only [meansTerm, h1, h2, h3]

lemma term_zero : meansTerm J boxes R 0 m m' = 0 := by
  have h1 : ∀ Q x, reconU J Q 0 x = 0 := fun Q x => reconU_eq_zero J Q 0 (fun _ _ => rfl) x
  have h2 : reconB boxes 0 m m' = 0 := reconB_unseen fun _ _ _ _ => rfl
  simp [meansTerm, h1, h2]

/-- A term is even in the field. -/
lemma term_neg : meansTerm J boxes R (-p) m m' = meansTerm J boxes R p m m' := by
  have h1 : ∀ Q x, reconU J Q (-p) x = -reconU J Q p x := fun Q x => by
    rw [← zero_sub, reconU_sub, reconU_eq_zero J Q 0 (fun _ _ => rfl), zero_sub]
  have h2 : reconB boxes (-p) m m' = -reconB boxes p m m' := by
    rw [← zero_sub, reconB_sub, reconB_unseen (p := 0) fun _ _ _ _ => rfl, zero_sub]
  simp only [meansTerm, h1, h2, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, neg_sq]

lemma term_sub_comm : meansTerm J boxes R (p - q) m m' = meansTerm J boxes R (q - p) m m' := by
  rw [← neg_sub q p, term_neg]

/-- A term is homogeneous of degree two. -/
lemma term_double : meansTerm J boxes R (p + p) m m' = 4 * meansTerm J boxes R p m m' := by
  have h1 : ∀ Q x, reconU J Q (p + p) x = 2 * reconU J Q p x := fun Q x => by rw [reconU_add, two_mul]
  have h2 : reconB boxes (p + p) m m' = 2 * reconB boxes p m m' := by rw [reconB_add, two_mul]
  have e1 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', 2 * reconU J (boxes m) p x * R x y * (2 * reconU J (boxes m') p y) =
      4 * ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y * reconU J (boxes m') p y := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x ∈ boxes m, ∑ y ∈ boxes m', 2 * reconU J (boxes m) p x * R x y =
      2 * ∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * R x y := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [meansTerm, h1, h2, e1, e2]
  ring

lemma term_unseen (h : Unseen boxes m m' p) : meansTerm J boxes R p m m' = 0 := by
  have := term_add_unseen (J := J) (R := R) (q := 0) h
  rwa [add_zero, term_zero] at this

/-- A term with a vanishing block vanishes. -/
lemma term_zero_block : meansTerm J boxes (fun _ _ => 0) p m m' = 0 := by
  simp [meansTerm]

/-- The index of the box of side `L` of the partition translated by `t` which contains `x`. -/
def boxIndex (t : Site) (L : ℕ) (x : Site) : Site :=
  fun i => (x i - t i) / L

lemma coord_of_mem_latticeBox {t m x : Site} {L : ℕ} (hx : x ∈ latticeBox t L m) (i : Fin 3) :
    t i + L * m i ≤ x i ∧ x i ≤ t i + L * m i + L - 1 := by
  unfold latticeBox box at hx
  rw [Finset.mem_Icc] at hx
  exact ⟨hx.1 i, hx.2 i⟩

lemma boxIndex_of_mem {t m x : Site} {L : ℕ} (hx : x ∈ latticeBox t L m) : boxIndex t L x = m := by
  funext i
  obtain ⟨h1, h2⟩ := coord_of_mem_latticeBox hx i
  have hL : (L : ℤ) ≠ 0 := by omega
  have e : x i - t i = (x i - t i - L * m i) + L * m i := by ring
  unfold boxIndex
  rw [e, Int.add_mul_ediv_left _ _ hL, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma block_far {t m m' : Site} (h : J ^ (0.1 : ℝ) < (supDist m' m : ℝ)) :
    statBlock sol E J ω t m m' = fun _ _ => 0 :=
  ite_eq_left h

lemma far_of_notMem {m m' : Site} {N : ℤ} (hN : J ^ (0.1 : ℝ) ≤ N)
    (h : m' - m ∉ Finset.Icc (fun _ => -N : Site) fun _ => N) : J ^ (0.1 : ℝ) < (supDist m' m : ℝ) := by
  by_contra hc
  refine h (Finset.mem_Icc.2 ?_)
  have key : ∀ i, |m' i - m i| ≤ N := by
    intro i
    have h1 : (m' i - m i).natAbs ≤ supDist m' m := Finset.le_sup (f := fun i => (m' i - m i).natAbs) (Finset.mem_univ i)
    have h2 : ((supDist m' m : ℕ) : ℝ) ≤ N := (not_lt.1 hc).trans hN
    have h3 : ((supDist m' m : ℕ) : ℤ) ≤ N := by exact_mod_cast h2
    rw [Int.abs_eq_natAbs]
    exact (Int.ofNat_le.2 h1).trans h3
  exact ⟨fun i => (abs_le.1 (key i)).1, fun i => (abs_le.1 (key i)).2⟩

/-- The terms which see a field supported on `S` form a finite set, which does not depend on the inputs. -/
lemma exists_seen (J : ℝ) (t : Site) (L : ℕ) (S : Finset Site) :
    ∃ F K : Finset Site, ∀ (sol : UpperSolMap M) (E : ℝ) (ω : Input M) (q : EdgeScalarField Site),
      (∀ x ∉ S, ∀ a, q x a = 0) → ∀ m m', m ∉ F ∨ m' - m ∉ K →
        meansTerm J (latticeBox t L) (statBlock sol E J ω t m m') q m m' = 0 := by
  set N := ⌈J ^ (0.1 : ℝ)⌉ with hN
  set K := Finset.Icc (fun _ => -N : Site) fun _ => N with hK
  refine ⟨(S ×ˢ K).image fun a => boxIndex t L a.1 - a.2, K, fun sol E ω q hq m m' h => ?_⟩
  by_cases hk : m' - m ∈ K
  swap
  · rw [block_far (far_of_notMem (Int.le_ceil _) (hN ▸ hk))]
    exact term_zero_block
  have hm := h.resolve_right (not_not.2 hk)
  refine term_unseen fun c hc x hx => funext fun a => ?_
  by_contra hne
  have hxS : x ∈ S := by
    by_contra hxS
    exact hne (hq x hxS a)
  refine hm (Finset.mem_image.2 ⟨(x, c - m), Finset.mem_product.2 ⟨hxS, ?_⟩, ?_⟩)
  · rw [hK, Finset.mem_Icc] at hk ⊢
    constructor
    all_goals
      intro i
      have h1 := hk.1 i
      have h2 := hk.2 i
      have h3 := (hc i).1
      have h4 := (hc i).2
      simp only [Pi.sub_apply] at h1 h2 ⊢
      omega
  · rw [boxIndex_of_mem hx, sub_sub_cancel]

end QD.Lib.MeansSeen
