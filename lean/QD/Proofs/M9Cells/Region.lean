module

public import QD.Defs.M8.Count
public import QD.Lib.M8TailShared
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import QD.Lib.CountCells
public import QD.Proofs.M9Cells.Transfer

/-!
# The pair region inside the auxiliary cube

proof of Lemma 14.5: the auxiliary cube `Λ_aux ⊆ Λ` of side `n'` contains `Ω⁺` and the nearest neighbours of its
sites. Here `Λ_aux` contains every site of `Λ` within `2k + ⌈k^{1.02}⌉ + 2` of the corner `a₀` of `Q`, and every site of `Q ∪ Q'`
is within `2k` of `a₀`.
-/

@[expose] public section

namespace QD.M9Cells

open QD.Lib.SupDist

lemma supDist_le_one_of_nn {x y : Fin 3 → ℤ} (h : IsNNBond x y ∨ IsNNBond y x) : supDist x y ≤ 1 := by
  have key : ∀ u v : Fin 3 → ℤ, IsNNBond u v → supDist u v ≤ 1 := by
    intro u v huv
    rw [QD.Lib.M8TailShared.supDist_le_iff]
    intro i
    have := Finset.single_le_sum (f := fun i => (u i - v i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold IsNNBond at huv
    omega
  rcases h with h | h
  · exact key x y h
  · rw [supDist_comm]
    exact key y x h

lemma supDist_coordVec_le (x : Fin 3 → ℤ) (j : Fin 3) : supDist (x + coordVec j) x ≤ 1 := by
  rw [QD.Lib.M8TailShared.supDist_le_iff]
  intro i
  simp only [Pi.add_apply, add_sub_cancel_left, coordVec]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

variable {Λ Λa : Finset (Fin 3 → ℤ)} (hsub : Λa ⊆ Λ) {a₀ : Fin 3 → ℤ} {k : ℕ} {Q Q' : Finset (Fin 3 → ℤ)}
  (hQ : ∀ y ∈ Q ∪ Q', supDist y a₀ ≤ 2 * k)
  (hball : ∀ y ∈ Λ, supDist y a₀ ≤ 2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 2 → y ∈ Λa)

include hQ in
lemma near_plus {z : Λ} (hz : z ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k)) :
    supDist z.1 a₀ ≤ 2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 := by
  obtain ⟨y, hy, h⟩ := QD.Lib.CountCells.exists_near_of_mem_regionPlus hz
  have := QD.Lib.Walk.supDist_triangle z.1 y a₀
  have := hQ y hy
  omega

include hQ hball in
lemma pair_sub {x : Λ} (hx : x ∈ M8.pairRegion Λ Q Q' k) : x.1 ∈ Λa := by
  refine hball _ x.2 ?_
  have := near_plus hQ (Finset.mem_union_left _ hx)
  omega

include hQ hball in
lemma pair_nb {x : Λ} (hx : x ∈ M8.pairRegion Λ Q Q' k) (y : Λ) (hxy : IsNNBond x.1 y.1 ∨ IsNNBond y.1 x.1) :
    y.1 ∈ Λa := by
  refine hball _ y.2 ?_
  have h1 := near_plus hQ (Finset.mem_union_left _ hx)
  have h2 := QD.Lib.Walk.supDist_triangle y.1 x.1 a₀
  have h3 := supDist_le_one_of_nn hxy
  rw [supDist_comm] at h3
  omega

include hQ hball in
lemma plus_nb {z : Λa} (hz : siteIncl hsub z ∈ M8.regionPlus (M8.pairRegion Λ Q Q' k)) :
    ∀ y' ∈ Λ, (∃ j, y' = z.1 + coordVec j ∨ z.1 = y' + coordVec j) → y' ∈ Λa := by
  intro y' hy' ⟨j, hj⟩
  refine hball _ hy' ?_
  have h1 := near_plus hQ hz
  have h2 := QD.Lib.Walk.supDist_triangle y' z.1 a₀
  have h3 : supDist y' z.1 ≤ 1 := by
    rcases hj with hj | hj
    · rw [hj]
      exact supDist_coordVec_le _ _
    · rw [hj, supDist_comm]
      exact supDist_coordVec_le _ _
  change supDist (siteIncl hsub z).1 a₀ ≤ _ at h1
  change supDist z.1 a₀ ≤ _ at h1
  omega

end QD.M9Cells
