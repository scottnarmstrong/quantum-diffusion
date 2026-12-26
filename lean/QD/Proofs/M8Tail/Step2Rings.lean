module

public import QD.Proofs.M8Tail.Step2Cover
public import QD.Lib.Box
public import QD.Lib.Shells
public import QD.Lib.M8TailShared

/-!
# Step 2 of Lemma 13.9: the boxes covering the far set

"Cover each dyadic shell at radius `r'' ≥ r'` by six boxes at distance at least `r''/2` from the inner ball."

We cover by rings of width `ρ` instead of dyadic shells (the sum over the rings is the same geometric bound, `Step2Sum`):
`ringBox y ρ t i sg` is the box of the sites `x` with `x_i - y_i ∈ (ρt, ρ(t+1)]` (`sg = true`) or `∈ [-ρ(t+1), -ρt)`
(`sg = false`) and `|x_j - y_j| ≤ ρ(t+1)` for `j ≠ i`.
* `ring_cover`: every site with `ρ < |x - y|_∞ ≤ N` lies in a ring box with `1 ≤ t ≤ N` (`t = ⌊(|x - y|_∞ - 1)/ρ⌋`, `i` a
  coordinate realizing the distance);
* `ringBox_dist`: the ring box is at distance at least `ρt - a` from the ball of radius `a ≤ ρt` about `y`;
* `ringBox_card`: it has at most `(2ρ(t+1) + 1)³` sites;
* `isBox_box_inter`: a nonempty intersection of two boxes is a box (the boxes `ringBox ∩ Λ`, `ball ∩ Λ` of (8.13)).
-/

@[expose] public section

namespace QD.M8Tail

/-- The ring box of index `(t, i, sg)` about `y` at width `ρ`. -/
def ringBox (y : Fin 3 → ℤ) (ρ t : ℕ) (i : Fin 3) (sg : Bool) : Finset (Fin 3 → ℤ) :=
  box (fun j => if j = i then (if sg then y i + ((ρ * t : ℕ) : ℤ) + 1 else y i - ((ρ * (t + 1) : ℕ) : ℤ))
      else y j - ((ρ * (t + 1) : ℕ) : ℤ))
    (fun j => if j = i then (if sg then y i + ((ρ * (t + 1) : ℕ) : ℤ) else y i - ((ρ * t : ℕ) : ℤ) - 1)
      else y j + ((ρ * (t + 1) : ℕ) : ℤ))

/-- The ball `{x : |x - y|_∞ ≤ a}` as a box. -/
def ballBox (y : Fin 3 → ℤ) (a : ℕ) : Finset (Fin 3 → ℤ) :=
  box (y - fun _ => (a : ℤ)) (y + fun _ => (a : ℤ))

lemma natAbs_le_supDist (x y : Fin 3 → ℤ) (i : Fin 3) : (x i - y i).natAbs ≤ supDist x y :=
  Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)

lemma mem_ringBox {y x : Fin 3 → ℤ} {ρ t : ℕ} {i : Fin 3} {sg : Bool} :
    x ∈ ringBox y ρ t i sg ↔ (∀ j, j ≠ i → (x j - y j).natAbs ≤ ρ * (t + 1)) ∧
      (if sg then ((ρ * t : ℕ) : ℤ) < x i - y i ∧ x i - y i ≤ ((ρ * (t + 1) : ℕ) : ℤ) else
        -((ρ * (t + 1) : ℕ) : ℤ) ≤ x i - y i ∧ x i - y i < -((ρ * t : ℕ) : ℤ)) := by
  unfold ringBox
  rw [Lib.Box.mem_box_iff]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · have := h j
      simp only [hj, ↓reduceIte] at this
      omega
    · have := h i
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true] at this ⊢ <;> omega
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true] at h2 ⊢ <;> omega
    · have := h1 j hj
      simp only [hj, ↓reduceIte]
      omega

lemma supDist_le_of_mem_ringBox {y x : Fin 3 → ℤ} {ρ t : ℕ} {i : Fin 3} {sg : Bool} (hx : x ∈ ringBox y ρ t i sg) :
    supDist x y ≤ ρ * (t + 1) := by
  rw [mem_ringBox] at hx
  rw [QD.Lib.M8TailShared.supDist_le_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    cases sg <;> simp only [↓reduceIte, Bool.false_eq_true] at hx <;> omega
  · exact hx.1 j hj

lemma lt_natAbs_of_mem_ringBox {y x : Fin 3 → ℤ} {ρ t : ℕ} {i : Fin 3} {sg : Bool} (hx : x ∈ ringBox y ρ t i sg) :
    ρ * t < (x i - y i).natAbs := by
  rw [mem_ringBox] at hx
  cases sg <;> simp only [↓reduceIte, Bool.false_eq_true] at hx <;> omega

/-- **The cover**: a site with `ρ < |x - y|_∞ ≤ N` (`ρ ≥ 1`) lies in a ring box with `1 ≤ t ≤ N`. -/
lemma ring_cover {x y : Fin 3 → ℤ} {ρ N : ℕ} (hρ : 1 ≤ ρ) (h1 : ρ < supDist x y) (h2 : supDist x y ≤ N) :
    ∃ t ∈ Finset.Icc 1 N, ∃ i : Fin 3, ∃ sg : Bool, x ∈ ringBox y ρ t i sg := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    fun i => (x i - y i).natAbs
  have hi' : supDist x y = (x i - y i).natAbs := hi
  set D := supDist x y with hD
  set t := (D - 1) / ρ with ht
  have hρt : ρ * t ≤ D - 1 := Nat.mul_div_le (D - 1) ρ
  have hρt' : D - 1 < ρ * (t + 1) := by
    rw [ht, mul_comm]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hρ
  have ht1 : 1 ≤ t := by
    rw [ht]
    exact (Nat.one_le_div_iff hρ).2 (by omega)
  refine ⟨t, Finset.mem_Icc.2 ⟨ht1, ?_⟩, i, decide (0 < x i - y i), ?_⟩
  · have : t ≤ ρ * t := Nat.le_mul_of_pos_left t hρ
    omega
  · rw [mem_ringBox]
    refine ⟨fun j _ => (natAbs_le_supDist x y j).trans (by omega), ?_⟩
    by_cases hpos : 0 < x i - y i
    · simp only [hpos, decide_true, ↓reduceIte]
      omega
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

lemma mem_ballBox {z y : Fin 3 → ℤ} {a : ℕ} : z ∈ ballBox y a ↔ supDist z y ≤ a :=
  Lib.Shells.mem_box_radius z y a

/-- The ring box is at distance at least `ρt - a` from the ball of radius `a ≤ ρt`. -/
lemma ringBox_dist {y : Fin 3 → ℤ} {ρ t a : ℕ} {i : Fin 3} {sg : Bool} (ha : a ≤ ρ * t) {z x : Fin 3 → ℤ}
    (hz : z ∈ ballBox y a) (hx : x ∈ ringBox y ρ t i sg) : ((ρ * t - a : ℕ) : ℝ) ≤ supDist z x := by
  rw [mem_ballBox] at hz
  have h1 := lt_natAbs_of_mem_ringBox hx
  have h2 := natAbs_le_supDist z y i
  have h3 := natAbs_le_supDist z x i
  have h4 : ρ * t - a ≤ supDist z x := by omega
  exact_mod_cast h4

lemma ringBox_card (y : Fin 3 → ℤ) (ρ t : ℕ) (i : Fin 3) (sg : Bool) :
    (ringBox y ρ t i sg).card ≤ (2 * (ρ * (t + 1)) + 1) ^ 3 := by
  rw [← Lib.Shells.card_box_radius y (ρ * (t + 1))]
  refine Finset.card_le_card fun x hx => ?_
  rw [Lib.Shells.mem_box_radius]
  exact supDist_le_of_mem_ringBox hx

/-- A nonempty intersection of two boxes is a box. -/
lemma isBox_box_inter {a b c d : Fin 3 → ℤ} (h : (box a b ∩ box c d).Nonempty) : IsBox (box a b ∩ box c d) := by
  have e : box a b ∩ box c d = box (a ⊔ c) (b ⊓ d) := by
    ext x
    simp only [box, Finset.mem_inter, Finset.mem_Icc, sup_le_iff, le_inf_iff]
    tauto
  rw [e] at h ⊢
  exact ⟨_, _, Finset.nonempty_Icc.1 h, rfl⟩

end QD.M8Tail
