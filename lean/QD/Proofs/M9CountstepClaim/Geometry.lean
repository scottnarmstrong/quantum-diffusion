module

public import QD.Defs.M8.Count
public import QD.Lib.OrientedBox
public import QD.Lib.OrientedBoxCard
public import QD.Lib.SmoothBoxes
public import Mathlib.Tactic.FinCases

/-!
# `M9CountstepClaim`: placing the boxes in the cube

The observation cube of Lemma 14.8 and the cube `Λ'` of Proposition 13.3 are oriented boxes of side much smaller than the side
of `Λ`; each of their directions is chosen inward. In the first case the `k_* + 1` prescribed sites `x₀ + t σ e₂` lie on one
line parallel to the second axis; the corner of `Λ'` is put at one end of this segment so that they lie in its corner cube
(proof of Proposition 14.1 "The `k_*+1` prescribed sites lie in the corner cube of side `w₀` …, on distinct lines parallel to
the first axis").
-/

@[expose] public section

namespace QD.M9CountstepClaim

lemma mem_orientedBox_iff {c ε x : Fin 3 → ℤ} {lo : Fin 3 → ℕ} {len : ℕ} :
    x ∈ M8.orientedBox c ε lo len ↔ ∃ t : Fin 3 → ℕ, (∀ i, t i < len) ∧ x = fun i => c i + ε i * ((lo i + t i : ℕ) : ℤ) := by
  rw [M8.orientedBox, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (ht i), rfl⟩

/-- Directions `±1` are nonzero (for `QD.Lib.OrientedBoxCard.card_orientedBox`). -/
lemma dir_ne_zero {ε : Fin 3 → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) : ∀ i, ε i ≠ 0 :=
  fun i => by rcases hε i with h | h <;> rw [h] <;> decide

/-- One coordinate: from a point of `[lo, hi]`, one of the two directions has room for `m` sites. -/
lemma exists_dir {lo hi p : ℤ} (m : ℕ) (hp : lo ≤ p ∧ p ≤ hi) (hn : 2 * (m : ℤ) ≤ hi - lo + 1) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ u : ℕ, u < m → lo ≤ p + e * u ∧ p + e * u ≤ hi := by
  by_cases h : p + m - 1 ≤ hi
  · exact ⟨1, Or.inl rfl, fun u hu => by constructor <;> omega⟩
  · exact ⟨-1, Or.inr rfl, fun u hu => by constructor <;> omega⟩

/-- One coordinate of the corner of `Λ'`: the segment `p + tσ`, `t ≤ k`, starts at the corner in one of the two directions. -/
lemma exists_corner_line {lo hi p σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (k m : ℕ) (hp : lo ≤ p ∧ p ≤ hi)
    (hq : lo ≤ p + k * σ ∧ p + k * σ ≤ hi) (hn : 2 * (m : ℤ) + k ≤ hi - lo + 1) :
    ∃ c e : ℤ, (e = 1 ∨ e = -1) ∧ (∀ u : ℕ, u < m → lo ≤ c + e * u ∧ c + e * u ≤ hi) ∧
      ∀ t : ℕ, t ≤ k → ∃ u : ℕ, u ≤ k ∧ p + t * σ = c + e * u := by
  by_cases h : ∀ u : ℕ, u < m → lo ≤ p + σ * u ∧ p + σ * u ≤ hi
  · exact ⟨p, σ, hσ, h, fun t ht => ⟨t, ht, by ring⟩⟩
  · push Not at h
    obtain ⟨u₀, hu₀, h₀⟩ := h
    refine ⟨p + k * σ, -σ, by rcases hσ with rfl | rfl <;> simp, fun u hu => ?_, fun t ht => ⟨k - t, by omega, ?_⟩⟩
    · rcases hσ with rfl | rfl
      · have h1 := h₀ (by linarith)
        constructor <;> linarith
      · have h1 : p + -1 * (u₀ : ℤ) < lo := by
          by_contra hc
          push Not at hc
          have := h₀ hc
          linarith
        constructor <;> linarith
    · push_cast [Nat.cast_sub ht]
      ring

/-- A box of side `len` with corner at a site of the cube fits in the cube in suitable directions. -/
lemma exists_box_in_cube {a p : Fin 3 → ℤ} {n len : ℕ} (hp : p ∈ cube a n) (hn : 2 * len ≤ n) :
    ∃ σ : Fin 3 → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ M8.orientedBox p σ 0 len ⊆ cube a n := by
  rw [QD.Lib.Smooth.mem_cube_iff] at hp
  have h : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ u : ℕ, u < len → a i + 1 ≤ p i + e * u ∧ p i + e * u ≤ a i + n :=
    fun i => exists_dir len (hp i) (by omega)
  choose σ hσ hbox using h
  refine ⟨σ, hσ, fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_orientedBox_iff.1 hx
  rw [QD.Lib.Smooth.mem_cube_iff]
  intro i
  simpa using hbox i (t i) (ht i)

/-- The prescribed sites `x₀ + tσ e₂` (`t ≤ k`) and the corner of `Λ'`: `Λ'` (side `m`) fits in the cube, and every site
`x₀ + tσe₂ + t'ε₁e₁` (`t, t' ≤ k`) lies in the corner cube of side `k + 1`. -/
lemma exists_count_corner {a x₀ : Fin 3 → ℤ} {n : ℕ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {k m : ℕ}
    (hsites : ∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ cube a n) (hn : 2 * m + k ≤ n) :
    ∃ c ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ M8.orientedBox c ε 0 m ⊆ cube a n ∧
      ∀ t : ℕ, t ≤ k → ∀ t' : ℕ, t' ≤ k →
        x₀ + ((t : ℤ) * σ) • Pi.single 1 1 + (t' : ℤ) • ε 0 • Pi.single 0 1 ∈ M8.orientedBox c ε 0 (k + 1) := by
  have h0 := (QD.Lib.Smooth.mem_cube_iff.1 (hsites 0 (Nat.zero_le _)))
  have hk := (QD.Lib.Smooth.mem_cube_iff.1 (hsites k le_rfl))
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero] at h0
  have hk1 : a 1 + 1 ≤ x₀ 1 + k * σ ∧ x₀ 1 + k * σ ≤ a 1 + n := by
    simpa [Pi.single_apply] using hk 1
  obtain ⟨e₀, he₀, hb₀⟩ := exists_dir (lo := a 0 + 1) (hi := a 0 + n) m (h0 0) (by omega)
  obtain ⟨e₂, he₂, hb₂⟩ := exists_dir (lo := a 2 + 1) (hi := a 2 + n) m (h0 2) (by omega)
  obtain ⟨c₁, e₁, he₁, hb₁, hline⟩ := exists_corner_line hσ k m (h0 1) hk1 (by omega)
  refine ⟨![x₀ 0, c₁, x₀ 2], ![e₀, e₁, e₂], fun i => by fin_cases i <;> simp [he₀, he₁, he₂], ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_orientedBox_iff.1 hx
    rw [QD.Lib.Smooth.mem_cube_iff]
    intro i
    fin_cases i
    · simpa using hb₀ (u 0) (hu 0)
    · simpa using hb₁ (u 1) (hu 1)
    · simpa using hb₂ (u 2) (hu 2)
  · intro t ht t' ht'
    obtain ⟨u₁, hu₁, heq⟩ := hline t ht
    refine mem_orientedBox_iff.2 ⟨![t', u₁, 0], fun i => by fin_cases i <;> simp <;> omega, ?_⟩
    funext i
    fin_cases i
    · simp
      ring
    · simp
      linarith
    · simp

lemma supDist_le_of {x y : Fin 3 → ℤ} {m : ℕ} (h : ∀ i, (x i - y i).natAbs ≤ m) : supDist x y ≤ m :=
  Finset.sup_le fun i _ => h i

/-- The observation cube at `x₀` lies within distance `n_obs` of `x₀`. -/
lemma supDist_le_of_mem_orientedBox {x₀ σ x : Fin 3 → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {len : ℕ}
    (hx : x ∈ M8.orientedBox x₀ σ 0 len) : supDist x₀ x ≤ len := by
  obtain ⟨t, ht, rfl⟩ := mem_orientedBox_iff.1 hx
  refine supDist_le_of fun i => ?_
  have := ht i
  simp only [Pi.zero_apply, zero_add]
  rcases hσ i with h | h <;> rw [h] <;> omega

/-- The prescribed site `x₀ + tσ e₂` is at distance at most `t` from `x₀`. -/
lemma supDist_line_le (x₀ : Fin 3 → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (t : ℕ) :
    supDist x₀ (x₀ + ((t : ℤ) * σ) • Pi.single 1 1) ≤ t := by
  refine supDist_le_of fun i => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> rcases hσ with rfl | rfl <;> omega

/-- From a site of the cube, the segment `x₀ + tσ e₂`, `t ≤ k`, stays in the cube for one of the two signs. -/
lemma exists_line_in_cube {a x₀ : Fin 3 → ℤ} {n k : ℕ} (hx : x₀ ∈ cube a n) (hn : 2 * (k + 1) ≤ n) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ t : ℕ, t ≤ k → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ cube a n := by
  have hx' := QD.Lib.Smooth.mem_cube_iff.1 hx
  obtain ⟨σ, hσ, hb⟩ := exists_dir (lo := a 1 + 1) (hi := a 1 + n) (k + 1) (hx' 1) (by omega)
  refine ⟨σ, hσ, fun t ht => QD.Lib.Smooth.mem_cube_iff.2 fun i => ?_⟩
  have := hb t (by omega)
  fin_cases i
  · simpa using hx' 0
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    constructor <;> linarith
  · simpa using hx' 2

/-- The set of the prescribed sites has at most `k + 1` elements. -/
lemma card_line_le {Λ : Finset (Fin 3 → ℤ)} (f : ℕ → Fin 3 → ℤ) (k : ℕ) :
    (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = f t).card ≤ k + 1 := by
  calc (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ k ∧ x.1 = f t).card
      ≤ ((Finset.range (k + 1)).image f).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
        obtain ⟨t, ht, he⟩ := (Finset.mem_filter.1 hx).2
        exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), he.symm⟩
    _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range _

lemma line_injective (x₀ : Fin 3 → ℤ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective fun t : ℕ => x₀ + ((t : ℤ) * σ) • (Pi.single 1 1 : Fin 3 → ℤ) := by
  intro t t' h
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  rcases hσ with rfl | rfl <;> omega

/-- The `k + 1` sites `x₀ + tσ e₂` are prescribed sites of Proposition 13.3 (on lines parallel to the first
axis). -/
lemma isPrescribed_line {x₀ c ε : Fin 3 → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {k w₀ : ℕ} (hw : k + 1 ≤ w₀)
    (hbox : ∀ t : ℕ, t ≤ k → ∀ t' : ℕ, t' ≤ k →
      x₀ + ((t : ℤ) * σ) • Pi.single 1 1 + (t' : ℤ) • ε 0 • Pi.single 0 1 ∈ M8.orientedBox c ε 0 (k + 1)) :
    M8.IsPrescribedSites c ε w₀ k
      ((Finset.range (k + 1)).image fun t : ℕ => x₀ + ((t : ℤ) * σ) • (Pi.single 1 1 : Fin 3 → ℤ)) := by
  refine ⟨?_, 0, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (line_injective x₀ hσ), Finset.card_range]
  · intro a ha t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact QD.Lib.OrientedBox.orientedBox_subset_orientedBox c ε (fun _ => le_rfl) (fun _ => by omega)
      (hbox u (by have := Finset.mem_range.1 hu; omega) t ht)
  · intro a ha b hb hab
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨1, by decide, fun h => hab ?_⟩
    have huu : u = u' := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
      rcases hσ with rfl | rfl <;> omega
    rw [huu]

lemma corner_mem_orientedBox (c ε : Fin 3 → ℤ) {len : ℕ} (h : 1 ≤ len) : c ∈ M8.orientedBox c ε 0 len :=
  mem_orientedBox_iff.2 ⟨0, fun _ => by simp only [Pi.zero_apply]; omega, by funext i; simp⟩

end QD.M9CountstepClaim
