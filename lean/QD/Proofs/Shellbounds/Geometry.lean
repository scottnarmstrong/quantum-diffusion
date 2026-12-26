module

public import QD.Defs.M14.Shells
public import QD.Defs.M10.Coupling
public import QD.Lib.LatticeSelfAdjoint

/-!
# Proposition 19.4: geometry of the coupled cube and the energy mesh

§19.1. The ball `𝖢⁺` and its neighbours lie deep inside the coupled cube `Λ` of side `n`
centred within one site of `x₀`: at sup-distance at least `n/4` from the complement. The energy mesh of spacing `δ` in
`I' = [a', b']` has at most `(b' - a')/δ + 2` points.
-/

@[expose] public section

namespace QD.Shellbounds

/-- The coordinates of a point of the ball `𝖢` of radius `k` are within `k` of those of `x₀`. -/
lemma abs_sub_le_of_mem_shellBall {x₀ x : Site} {k : ℕ} (hx : x ∈ shellBall x₀ k) (i : Fin 3) :
    |x i - x₀ i| ≤ k := by
  have h := (Finset.mem_filter.1 hx).1
  rw [Finset.mem_Icc] at h
  have h1 := h.1 i
  have h2 := h.2 i
  simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- A neighbour of a point of `𝖢⁺` is within `l + 2` of `x₀` in each coordinate. -/
lemma abs_sub_le_of_mem_near {x₀ x y : Site} {l : ℕ} (hx : x ∈ shellBall x₀ (l + 1))
    (hy : y ∈ QD.Lib.LatticeSelfAdjoint.near x) (i : Fin 3) : |y i - x₀ i| ≤ ((l + 2 : ℕ) : ℤ) := by
  have h1 := abs_sub_le_of_mem_shellBall hx i
  have h2 := (QD.Lib.LatticeSelfAdjoint.mem_near.1 hy) i
  rw [abs_le] at h1 ⊢
  push_cast at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **A point near the centre lies deep inside the cube.** -/
lemma mem_cube_of_near {x₀ x a : Site} {n m : ℕ} (ha : ∀ i, |((a i : ℝ) + ((n : ℝ) + 1) / 2) - x₀ i| ≤ 1)
    (hx : ∀ i, |x i - x₀ i| ≤ (m : ℤ)) (hn : 4 * m + 8 ≤ n) :
    x ∈ cube a n ∧ ∀ y : Site, y ∉ cube a n → (n : ℝ) / 4 ≤ (supDist x y : ℝ) := by
  have hn' : (4 * m + 8 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ i, (a i : ℝ) + 1 + ((n : ℝ) / 4) ≤ x i ∧ (x i : ℝ) + (n : ℝ) / 4 ≤ a i + n := by
    intro i
    have h1 := abs_le.1 (ha i)
    have h2 : |(x i : ℝ) - x₀ i| ≤ m := by exact_mod_cast hx i
    have h3 := abs_le.1 h2
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have hmem : x ∈ cube a n := by
    simp only [cube, box, Finset.mem_Icc, Pi.le_def]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (key i).1
      have h0 : (0 : ℝ) ≤ n / 4 := by positivity
      exact_mod_cast (show ((a i + 1 : ℤ) : ℝ) ≤ x i by push_cast; linarith)
    · have := (key i).2
      have h0 : (0 : ℝ) ≤ n / 4 := by positivity
      exact_mod_cast (show ((x i : ℤ) : ℝ) ≤ ((a i + (n : ℤ) : ℤ) : ℝ) by push_cast; linarith)
  refine ⟨hmem, fun y hy => ?_⟩
  simp only [cube, box, Finset.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le] at hy
  have hsup : ∀ i, ((x i - y i).natAbs : ℝ) ≤ supDist x y := fun i => by
    exact_mod_cast Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)
  have habs : ∀ i, ((x i - y i).natAbs : ℝ) = |(x i : ℝ) - y i| := fun i => by
    rw [Nat.cast_natAbs]
    push_cast
    rfl
  rcases hy with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hi' : (y i : ℝ) + 1 ≤ a i + 1 := by
      have : y i + 1 ≤ a i + 1 := by omega
      exact_mod_cast this
    have := (key i).1
    refine le_trans ?_ (hsup i)
    rw [habs, abs_of_nonneg (by linarith)]
    linarith
  · have hi' : (a i : ℝ) + n + 1 ≤ y i := by
      have : a i + (n : ℤ) + 1 ≤ y i := by omega
      exact_mod_cast this
    have := (key i).2
    refine le_trans ?_ (hsup i)
    rw [habs, abs_of_nonpos (by linarith)]
    linarith

/-- **The energy mesh**: spacing `δ` in `[a, b]`, at most `(b - a)/δ + 2` points. -/
lemma exists_mesh {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ mesh : Finset ℝ, (mesh.card : ℝ) ≤ (b - a) / δ + 2 ∧ (∀ E ∈ mesh, E ∈ Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, ∃ E ∈ mesh, |x - E| ≤ δ := by
  set N := ⌈(b - a) / δ⌉₊
  refine ⟨(Finset.range (N + 1)).image fun k : ℕ => min (a + k * δ) b, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hab) hδ.le)
    linarith
  · intro E hE
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hE
    exact ⟨le_min (le_add_of_nonneg_right (by positivity)) hab, min_le_right _ _⟩
  · intro x hx
    have hq : 0 ≤ (x - a) / δ := div_nonneg (sub_nonneg.2 hx.1) hδ.le
    set k := ⌊(x - a) / δ⌋₊
    have hk1 : (k : ℝ) ≤ (x - a) / δ := Nat.floor_le hq
    have hk2 : (x - a) / δ < k + 1 := Nat.lt_floor_add_one _
    have hk1' : a + k * δ ≤ x := by rw [le_div_iff₀ hδ] at hk1; linarith
    have hk2' : x < a + (k + 1) * δ := by rw [div_lt_iff₀ hδ] at hk2; linarith
    have hkN : k ≤ N := (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 a) hδ.le)).trans
      (Nat.floor_le_ceil _)
    refine ⟨min (a + k * δ) b, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkN), rfl⟩, ?_⟩
    rw [min_eq_left (hk1'.trans hx.2), abs_of_nonneg (by linarith)]
    linarith

end QD.Shellbounds
