module

public import QD.Statements.M14.OutwardRaysClaim

/-!
# Proof of claim `OutwardRaysClaim` (outward rays from a shell), proof of Lemma 19.6

A step of length `m` in the direction of a coordinate, away from the centre `x₀` (positive at equality), raises the `ℓ¹`
distance to `x₀` by exactly `m`. Disjointness: equal endpoints force equal step lengths and equal other coordinates, and then the
two first coordinates on one shell lie on opposite sides of the centre. For `|𝒜⁺| ≥ |𝒜| + 1` the first steps of the rays are
injective, and the step increasing a maximal `|x₂ - (x₀)₂|` is not among their endpoints.
-/

public section

open Finset

namespace QD.OutwardRaysClaim

/-- The unit of the outward direction of coordinate `j` at `x`, seen from `x₀`. -/
def sgn (x₀ x : Site) (j : Fin 3) : ℤ :=
  if x₀ j ≤ x j then 1 else -1

lemma mem_shellSet_iff (x₀ x : Site) (k : ℕ) : x ∈ shellSet x₀ k ↔ Site.norm1 (x - x₀) = k := by
  unfold shellSet
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  have key : ∀ i : Fin 3, |x i - x₀ i| ≤ (k : ℤ) := fun i =>
    h ▸ single_le_sum (f := fun i => |(x - x₀) i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [mem_Icc, Pi.le_def, Pi.le_def]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (abs_le.1 (key i)).1
    simp only [Pi.sub_apply]
    omega
  · have := (abs_le.1 (key i)).2
    simp only [Pi.add_apply]
    omega

/-- An outward step of length `m` along coordinate `j` raises the `ℓ¹` distance to the centre by `m`. -/
lemma norm1_step (x₀ x : Site) (j : Fin 3) (m : ℕ) :
    Site.norm1 (x + ((m : ℤ) * sgn x₀ x j) • coordVec j - x₀) = Site.norm1 (x - x₀) + m := by
  have h1 : ∀ i : Fin 3, |(x + ((m : ℤ) * sgn x₀ x j) • coordVec j - x₀) i| =
      |(x - x₀) i| + if i = j then (m : ℤ) else 0 := by
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, coordVec, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true,
        sgn]
      split_ifs with h
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
        omega
    · simp [coordVec, hi]
  unfold Site.norm1
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq' univ j, ite_eq_left (mem_univ j)]

lemma step_mem_shellSet {x₀ x : Site} {k : ℕ} (hx : x ∈ shellSet x₀ k) (j : Fin 3) (m : ℕ) :
    x + ((m : ℤ) * sgn x₀ x j) • coordVec j ∈ shellSet x₀ (k + m) := by
  rw [mem_shellSet_iff] at hx ⊢
  rw [norm1_step, hx, Nat.cast_add]

/-- The rays along the first coordinate from distinct sites of one shell do not meet. -/
lemma ray_ne {x₀ x y : Site} {k : ℕ} (hx : x ∈ shellSet x₀ k) (hy : y ∈ shellSet x₀ k) (hxy : x ≠ y) (m m' : ℕ) :
    x + ((m : ℤ) * sgn x₀ x 0) • coordVec 0 ≠ y + ((m' : ℤ) * sgn x₀ y 0) • coordVec 0 := by
  intro h
  have hm : m = m' := by
    have h1 := (mem_shellSet_iff _ _ _).1 (step_mem_shellSet hx 0 m)
    have h2 := (mem_shellSet_iff _ _ _).1 (step_mem_shellSet hy 0 m')
    rw [h, h2] at h1
    omega
  subst hm
  have h12 : ∀ i : Fin 3, i ≠ 0 → x i = y i := fun i hi => by
    have := congrFun h i
    simpa [coordVec, hi] using this
  refine hxy (funext fun i => ?_)
  by_cases hi : i = 0
  swap
  · exact h12 i hi
  subst hi
  have h0 : x 0 + (m : ℤ) * sgn x₀ x 0 = y 0 + (m : ℤ) * sgn x₀ y 0 := by
    simpa [coordVec] using congrFun h 0
  have habs : |x 0 - x₀ 0| = |y 0 - x₀ 0| := by
    have h1 := (mem_shellSet_iff _ _ _).1 hx
    have h2 := (mem_shellSet_iff _ _ _).1 hy
    simp only [Site.norm1, Fin.sum_univ_three, Pi.sub_apply] at h1 h2
    rw [h12 1 (by decide), h12 2 (by decide)] at h1
    omega
  unfold sgn at h0
  rcases abs_cases (x 0 - x₀ 0) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases (y 0 - x₀ 0) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    split_ifs at h0 <;> omega

/-- **`|𝒜⁺| ≥ |𝒜| + 1`** (proof of Lemma 19.7). -/
lemma card_succ_le {x₀ : Site} {k : ℕ} {𝒜 : Finset Site} (h𝒜 : 𝒜 ⊆ shellSet x₀ k) (hne : 𝒜.Nonempty) :
    𝒜.card + 1 ≤ ((shellSet x₀ (k + 1)).filter fun y => ∃ x ∈ 𝒜, Site.norm1 (y - x) = 1).card := by
  set ray : Site → Site := fun x => x + (((1 : ℕ) : ℤ) * sgn x₀ x 0) • coordVec 0
  obtain ⟨z, hz, hmax⟩ := exists_max_image 𝒜 (fun x => |x 1 - x₀ 1|) hne
  set w : Site := z + (((1 : ℕ) : ℤ) * sgn x₀ z 1) • coordVec 1 with hw
  have hadj : ∀ (x : Site) (j : Fin 3),
      Site.norm1 (x + (((1 : ℕ) : ℤ) * sgn x₀ x j) • coordVec j - x) = 1 := by
    intro x j
    rw [add_sub_cancel_left]
    have : |sgn x₀ x j| = 1 := by
      unfold sgn
      split_ifs <;> simp
    simp [Site.norm1, coordVec, Pi.single_apply, apply_ite abs, this]
  have hinj : Set.InjOn ray 𝒜 := fun x hx y hy h => by
    by_contra hxy
    exact ray_ne (h𝒜 hx) (h𝒜 hy) hxy 1 1 h
  have hw_notMem : w ∉ 𝒜.image ray := by
    rw [mem_image]
    rintro ⟨x, hx, h⟩
    have h1 : x 1 = w 1 := by
      simpa [ray, coordVec] using congrFun h 1
    have h2 : |w 1 - x₀ 1| = |z 1 - x₀ 1| + 1 := by
      have hw1 : w 1 = z 1 + sgn x₀ z 1 := by simp [hw, coordVec]
      rw [hw1]
      unfold sgn
      split_ifs with h
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
        omega
    have h3 := hmax x hx
    rw [h1, h2] at h3
    omega
  rw [← card_image_of_injOn hinj, ← card_insert_of_notMem hw_notMem]
  refine card_le_card fun y hy => ?_
  rw [mem_filter]
  rcases mem_insert.1 hy with rfl | hy
  · exact ⟨step_mem_shellSet (h𝒜 hz) 1 1, z, hz, hadj z 1⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨step_mem_shellSet (h𝒜 hx) 0 1, x, hx, hadj x 0⟩

theorem proof : QD.OutwardRaysClaim.Stmt := fun _ =>
  ⟨fun _ _ hx m => step_mem_shellSet hx 0 m, fun _ _ hx _ hy hxy m m' => ray_ne hx hy hxy m m',
    fun _ _ h𝒜 hne => card_succ_le h𝒜 hne⟩

end QD.OutwardRaysClaim
