module

public import QD.Defs.M14.Exterior
public import QD.Defs.M5.Graphs
public import QD.Lib.L1Shells
public import QD.Lib.ShellSets

/-!
# Lemma 19.7: the shells inside the cube

§19.3 ("The two cubes agree on these blocks"): sizes of the shells, their inclusion in a large
cube centred near `x₀`, and the edges of the nearest-neighbour graph between successive shells.
-/

@[expose] public section

open scoped Matrix

namespace QD.M14Hopping

lemma abs_le_of_mem_shellSet {x₀ x : Site} {k : ℕ} (h : x ∈ shellSet x₀ k) (i : Fin 3) : |x i - x₀ i| ≤ (k : ℤ) :=
  QD.Lib.L1Shells.mem_shellSet.1 h ▸ Finset.single_le_sum (f := fun i => |(x - x₀) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma card_Icc_radius (x₀ : Site) (k : ℕ) :
    (Finset.Icc (x₀ - fun _ => (k : ℤ)) (x₀ + fun _ => (k : ℤ))).card = (2 * k + 1) ^ 3 := by
  rw [Pi.card_Icc]
  have h : ∀ i : Fin 3, (Finset.Icc ((x₀ - fun _ : Fin 3 => (k : ℤ)) i)
      ((x₀ + fun _ : Fin 3 => (k : ℤ)) i)).card = 2 * k + 1 := by
    intro i
    rw [Int.card_Icc, Pi.add_apply, Pi.sub_apply]
    omega
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma card_shellSet_le (x₀ : Site) {k l : ℕ} (h : k ≤ l + 1) : (shellSet x₀ k).card ≤ (2 * l + 3) ^ 3 :=
  (Finset.card_filter_le _ _).trans ((card_Icc_radius x₀ k).le.trans (Nat.pow_le_pow_left (by omega) 3))

lemma card_shellBall_le (x₀ : Site) (l : ℕ) : (shellBall x₀ l).card ≤ (2 * l + 3) ^ 3 :=
  (Finset.card_filter_le _ _).trans ((card_Icc_radius x₀ l).le.trans (Nat.pow_le_pow_left (by omega) 3))

lemma notMem_shellBall_of_mem_shellSet {x₀ x : Site} {l : ℕ} (h : x ∈ shellSet x₀ (l + 1)) : x ∉ shellBall x₀ l := by
  intro c
  have h1 := QD.Lib.L1Shells.mem_shellSet.1 h
  have h2 := (Finset.mem_filter.1 c).2
  omega

lemma ne_of_mem_shellSet {x₀ x y : Site} {k : ℕ} (hy : y ∈ shellSet x₀ (k + 1)) (hx : x ∈ shellSet x₀ k) : y ≠ x := by
  rintro rfl
  have h1 := QD.Lib.L1Shells.mem_shellSet.1 hy
  have h2 := QD.Lib.L1Shells.mem_shellSet.1 hx
  omega

/-- A cube of side at least `2l + 5` centred near `x₀` contains the points within `l + 1` of `x₀`. -/
lemma mem_of_cube {x₀ x : Site} {n l : ℕ} {Λ : Finset Site} (hΛ : IsCubeCenteredNear x₀ n Λ) (hn : 2 * l + 5 ≤ n)
    (hx : ∀ i, |x i - x₀ i| ≤ (l : ℤ) + 1) : x ∈ Λ := by
  obtain ⟨a, rfl, ha⟩ := hΛ
  have h : ∀ i, a i + 1 ≤ x i ∧ x i ≤ a i + (n : ℤ) := by
    intro i
    have h1 := abs_le.1 (ha i)
    have h2 := abs_le.1 (hx i)
    have h3 : ((-((l : ℤ) + 1) : ℤ) : ℝ) ≤ ((x i - x₀ i : ℤ) : ℝ) := by exact_mod_cast h2.1
    have h4 : ((x i - x₀ i : ℤ) : ℝ) ≤ (((l : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast h2.2
    have h5 : (2 * (l : ℝ) + 5) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h3 h4
    constructor
    · have : ((a i + 1 : ℤ) : ℝ) ≤ (x i : ℝ) := by
        push_cast
        linarith [h1.1, h1.2]
      exact_mod_cast this
    · have : (x i : ℝ) ≤ ((a i + (n : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith [h1.1, h1.2]
      exact_mod_cast this
  rw [cube]
  exact Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (h i)

lemma shellSet_subset_cube {x₀ : Site} {n l k : ℕ} {Λ : Finset Site} (hΛ : IsCubeCenteredNear x₀ n Λ)
    (hn : 2 * l + 5 ≤ n) (hk : k ≤ l + 1) : shellSet x₀ k ⊆ Λ := fun x hx =>
  mem_of_cube hΛ hn fun i => (abs_le_of_mem_shellSet hx i).trans (by omega)

lemma shellBall_subset_cube {x₀ : Site} {n l : ℕ} {Λ : Finset Site} (hΛ : IsCubeCenteredNear x₀ n Λ)
    (hn : 2 * l + 5 ≤ n) : shellBall x₀ l ⊆ Λ := fun x hx => by
  refine mem_of_cube (l := l) hΛ hn fun i => ?_
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 : |x i - x₀ i| ≤ Site.norm1 (x - x₀) :=
    Finset.single_le_sum (f := fun i => |(x - x₀) i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  omega

lemma adj_of_norm1 {Λ : Finset Site} {x y : Λ} (h : Site.norm1 (y.1 - x.1) = 1) : (nnGraph Λ).Adj y x := by
  have hb : IsNNBond y.1 x.1 := by
    have h1 : ((∑ i, (y.1 i - x.1 i).natAbs : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_sum, ← h]
      exact Finset.sum_congr rfl fun i _ => Int.natCast_natAbs _
    exact_mod_cast h1
  rw [nnGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun c => ?_, Or.inl hb⟩
  rw [c, sub_self] at h
  simp [Site.norm1] at h

end QD.M14Hopping
