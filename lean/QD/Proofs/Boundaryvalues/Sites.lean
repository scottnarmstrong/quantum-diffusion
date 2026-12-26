module

public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import QD.Lib.CoordDist
public import QD.Lib.LagPowers
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Proposition 3.4 (iii): positivity on `k` sites from positivity on a grid

"For each level take `⌊J^{10}⌋` sites on a grid of spacing `⌈J^{100}⌉` in `𝒜_J(0)`, which has room
for this many even on a coordinate axis. By Proposition 15.3, for all large `j` the matrix of the blocks
`[Im G^∞]_{xy}(E+i0)` between any `k ≤ ⌊J^{10}⌋` of them is positive definite for every `E ∈ I`." The grid is
`{(i⌈J^{100}⌉, 0, 0) : i < ⌊J^{10}⌋}`; a subfamily gives a principal submatrix (boundary blocks are unique limits).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace QD.Boundaryvalues

variable {M : ℕ}

/-- The site `(n, 0, 0)` of the first coordinate axis. -/
def axisSite (n : ℤ) : Site :=
  Pi.single 0 n

lemma axisSite_zero (n : ℤ) : axisSite n 0 = n := by
  simp [axisSite]

lemma supDist_axisSite_le (n : ℕ) : supDist (axisSite n) 0 ≤ n := by
  refine Finset.sup_le fun c _ => ?_
  by_cases hc : c = 0
  · subst hc
    simp [axisSite]
  · simp [axisSite, hc]

/-- **The grid**: `⌊J^{10}⌋` sites of the box of radius `J^{120}` with mutual distances at least `J^{100}`, for `J ≥ 2`. -/
lemma exists_grid {J : ℝ} (hJ : 2 ≤ J) :
    ∃ S : Finset Site, S.card = ⌊J ^ (10 : ℝ)⌋₊ ∧ (∀ x ∈ S, (supDist x 0 : ℝ) ≤ J ^ (120 : ℝ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → J ^ (100 : ℝ) ≤ (supDist x y : ℝ) := by
  set N : ℕ := ⌊J ^ (10 : ℝ)⌋₊ with hN
  set s : ℕ := ⌈J ^ (100 : ℝ)⌉₊ with hs
  have hJ0 : 0 < J := by linarith
  have e10 : J ^ (10 : ℝ) = J ^ (10 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have e100 : J ^ (100 : ℝ) = J ^ (100 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have e120 : J ^ (120 : ℝ) = J ^ (10 : ℕ) * (J ^ (10 : ℕ) * J ^ (100 : ℕ)) := by
    rw [(by norm_num : (120 : ℝ) = ((120 : ℕ) : ℝ)), Real.rpow_natCast]; ring
  have hX : 2 ≤ J ^ (10 : ℕ) := le_trans hJ (le_self_pow₀ (by linarith) (by norm_num))
  have hY : 1 ≤ J ^ (100 : ℕ) := one_le_pow₀ (by linarith)
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by rw [e100]; linarith)).ne'
  set f : ℕ → Site := fun i => axisSite ((i : ℤ) * s) with hf
  have hinj : Function.Injective f := by
    intro i j hij
    have h0 := congrFun hij 0
    simp only [hf, axisSite_zero] at h0
    have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hs1)
    exact_mod_cast mul_right_cancel₀ hs0 h0
  refine ⟨(Finset.range N).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (supDist (f i) 0 : ℝ) ≤ (i * s : ℕ) := by
      have := supDist_axisSite_le (i * s)
      simp only [hf]
      exact_mod_cast this
    have hiN : (i : ℝ) ≤ J ^ (10 : ℕ) := by
      rw [← e10]
      exact le_trans (Nat.cast_le.2 (Finset.mem_range.1 hi).le) (Nat.floor_le (by positivity))
    have hsY : (s : ℝ) ≤ J ^ (100 : ℕ) + 1 := by
      rw [← e100]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    rw [e120]
    push_cast at h1
    refine h1.trans ?_
    calc (i : ℝ) * s ≤ J ^ (10 : ℕ) * (J ^ (100 : ℕ) + 1) :=
          mul_le_mul hiN hsY (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hij : i ≠ j := fun k => hxy (congrArg f k)
    have h1 := QD.Lib.CoordDist.abs_coord_sub_le_supDist (f i) (f j) 0
    simp only [hf, axisSite_zero] at h1
    push_cast at h1
    have h2 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with k | k
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast k
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast k
        rw [abs_of_nonneg (by linarith)]
        linarith
    have e : (i : ℝ) * s - j * s = (i - j) * s := by ring
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at h1
    calc J ^ (100 : ℝ) ≤ s := Nat.le_ceil _
      _ = 1 * s := (one_mul _).symm
      _ ≤ |(i : ℝ) - j| * s := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ _ := h1

/-- Boundary blocks are unique. -/
lemma isBoundaryBlock_unique {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {E : ℝ} {x y : Site}
    {B B' : Matrix (Fin M) (Fin M) ℂ} (h : IsBoundaryBlock Φ E x y B) (h' : IsBoundaryBlock Φ E x y B') : B = B' :=
  tendsto_nhds_unique h h'

/-- **Compression**: `[Im G](E+i0)` is positive definite on a subfamily `S' ⊆ S` when it is on `S`. -/
lemma posDef_of_subset {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {E : ℝ} {S S' : Finset Site} (hsub : S' ⊆ S)
    {A : Matrix (S × Fin M) (S × Fin M) ℂ} (hA : IsImBoundaryMatrix Φ E S A) (hpos : A.PosDef)
    {A' : Matrix (S' × Fin M) (S' × Fin M) ℂ} (hA' : IsImBoundaryMatrix Φ E S' A') : A'.PosDef := by
  obtain ⟨B, hB, rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hA'
  set e : S' × Fin M → S × Fin M := fun p => (⟨p.1.1, hsub p.1.2⟩, p.2) with he
  have hinj : Function.Injective e := by
    rintro ⟨⟨x, hx⟩, o⟩ ⟨⟨y, hy⟩, o'⟩ k
    simp only [he, Prod.mk.injEq, Subtype.mk.injEq] at k
    obtain ⟨rfl, rfl⟩ := k
    rfl
  have eq : imBoundaryMatrix B' = (imBoundaryMatrix B).submatrix e e := by
    ext p q
    simp only [imBoundaryMatrix, Matrix.submatrix_apply, he]
    rw [isBoundaryBlock_unique (hB' p.1 q.1) (hB ⟨p.1.1, hsub p.1.2⟩ ⟨q.1.1, hsub q.1.2⟩),
      isBoundaryBlock_unique (hB' q.1 p.1) (hB ⟨q.1.1, hsub q.1.2⟩ ⟨p.1.1, hsub p.1.2⟩)]
  rw [eq]
  exact hpos.submatrix hinj

/-- **Positivity on `k` sites**, from positivity on the grids of all large levels. -/
lemma exists_sites_posDef {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {B : ℝ} (hB : 1 < B) (hM : 1 ≤ M) {I : Set ℝ}
    (hev : ∀ᶠ j in atTop, ∀ E ∈ I, ∀ S : Finset Site, S.card = ⌊lengthJ M B j ^ (10 : ℝ)⌋₊ →
      (∀ x ∈ S, (supDist x 0 : ℝ) ≤ lengthJ M B j ^ (120 : ℝ)) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → lengthJ M B j ^ (100 : ℝ) ≤ (supDist x y : ℝ)) →
      (∃ A, IsImBoundaryMatrix Φ E S A) ∧ ∀ A, IsImBoundaryMatrix Φ E S A → A.PosDef)
    (k : ℕ) : ∃ S : Finset Site, S.card = k ∧ ∀ E ∈ I, ∀ A, IsImBoundaryMatrix Φ E S A → A.PosDef := by
  have hT : Tendsto (lengthJ M B) atTop atTop := by
    simpa using QD.Lib.LagPowers.tendsto_lengthJ hM hB 0
  obtain ⟨j, hj, hJ2, hJk⟩ := (hev.and ((hT.eventually_ge_atTop 2).and
    (hT.eventually_ge_atTop ((k : ℝ) + 1)))).exists
  set J := lengthJ M B j with hJ
  obtain ⟨S, hcard, hbox, hsep⟩ := exists_grid hJ2
  have hkN : k ≤ S.card := by
    rw [hcard]
    refine Nat.le_floor ?_
    calc (k : ℝ) ≤ J := by linarith
      _ ≤ J ^ (10 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  obtain ⟨S', hsub, hcard'⟩ := Finset.exists_subset_card_eq hkN
  refine ⟨S', hcard', fun E hE A' hA' => ?_⟩
  obtain ⟨⟨A, hA⟩, hpos⟩ := hj E hE S hcard hbox hsep
  exact posDef_of_subset hsub hA (hpos A hA) hA'

end QD.Boundaryvalues
