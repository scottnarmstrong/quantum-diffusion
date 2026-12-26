module

public import QD.Lib.ReconLinear
public import QD.Lib.MeansSeen

/-!
# `EllipticClaim`: one term of (16.13) as a quadratic form of the field (§16.3)

A term is homogeneous of degree two and even; it is read from the field on the boxes whose indices lie between its two indices.
-/

public section

namespace QD.EllipticClaim

open QD.Lib.MeansSeen

open QD.Lib.ReconLinear

/-- The index `c` lies between `m` and `m'` in every coordinate. -/
@[expose] def Btw (m m' c : Site) : Prop :=
  ∀ i, min (m i) (m' i) ≤ c i ∧ c i ≤ max (m i) (m' i)

lemma Btw.symm {m m' c : Site} (h : Btw m m' c) : Btw m' m c := fun i => by
  rw [min_comm, max_comm]
  exact h i

lemma btw_left (m m' : Site) : Btw m m' m := fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

lemma btw_right (m m' : Site) : Btw m m' m' := fun _ => ⟨min_le_right _ _, le_max_right _ _⟩

private lemma mem_stepValues {a b v : ℤ} (h : v ∈ stepValues a b) : min a b ≤ v ∧ v ≤ max a b := by
  unfold stepValues at h
  split_ifs at h with hab
  all_goals
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨s, hs, rfl⟩ := h
    omega

private lemma btw_of_mem_boxPath {m m' c : Site} (h : c ∈ boxPath m m') : Btw m m' c := by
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

private lemma pathB_zero (boxes : Site → Finset Site) (p : EdgeScalarField Site) (l : List Site)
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
@[expose] def Unseen (boxes : Site → Finset Site) (m m' : Site) (p : EdgeScalarField Site) : Prop :=
  ∀ c, Btw m m' c → ∀ x ∈ boxes c, p x = 0

variable {J : ℝ} {boxes : Site → Finset Site} {R : Site → Site → ℝ} {p q : EdgeScalarField Site} {m m' : Site}

private lemma reconB_unseen (h : Unseen boxes m m' p) : reconB boxes p m m' = 0 := by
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

lemma term_unseen (h : Unseen boxes m m' p) : meansTerm J boxes R p m m' = 0 := by
  have := term_add_unseen (J := J) (R := R) (q := 0) h
  rwa [add_zero, term_zero] at this

/-- The two sides of the polarization agree on a term which does not see one of the two fields. -/
lemma term_polar_unseen (h : Unseen boxes m m' p ∨ Unseen boxes m m' q) :
    meansTerm J boxes R (p + q) m m' = meansTerm J boxes R (p - q) m m' := by
  rcases h with h | h
  · rw [term_add_unseen h, sub_eq_add_neg, term_add_unseen h, term_neg]
  · rw [add_comm, term_add_unseen h, term_sub_comm, show q - p = q + -p from sub_eq_add_neg _ _,
      term_add_unseen h, term_neg]

/-- A term with an empty box vanishes. -/
lemma term_empty (h : boxes m = ∅ ∨ boxes m' = ∅) : meansTerm J boxes R p m m' = 0 := by
  rcases h with h | h <;> simp [meansTerm, h]

end QD.EllipticClaim
