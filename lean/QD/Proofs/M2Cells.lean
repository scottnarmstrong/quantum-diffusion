module

public import QD.Statements.M2.M2Cells

/-!
# Lemma 6.13 (Expansion about cell means)

The sums over blocks are sums over all pairs of sites, with `f₀` read at the cell of the site
(`sum_blocks`). The identity about such pair sums (`form_expand`) is the paper's proof: expand about `f₀`, use the zero row sums in
the cross term, and the zero row and column sums in the last term.
-/

public section

open scoped Matrix

namespace QD.M2Cells

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Summing over the cells and then over the sites of each cell is summing over all sites. -/
private lemma sum_cells (𝒢 : Finpartition Λ) (h : Finset (Fin 3 → ℤ) → Λ → ℂ) :
    ∑ Q ∈ 𝒢.parts, ∑ x : Λ with x.1 ∈ Q, h Q x = ∑ x : Λ, h (𝒢.part x.1) x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := 𝒢.parts) (g := fun x : Λ => 𝒢.part x.1)
    (fun x _ => 𝒢.part_mem.2 x.2)]
  refine Finset.sum_congr rfl fun Q hQ => Finset.sum_congr ?_ fun x hx => ?_
  · exact Finset.filter_congr fun x _ => (𝒢.part_eq_iff_mem hQ).symm
  · rw [(Finset.mem_filter.1 hx).2]

/-- A sum over all blocks of the partition is a sum over all pairs of sites. -/
private lemma sum_blocks (𝒢 : Finpartition Λ) (g : Finset (Fin 3 → ℤ) → Finset (Fin 3 → ℤ) → Λ → Λ → ℂ) :
    ∑ Q ∈ 𝒢.parts, ∑ Q' ∈ 𝒢.parts, ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q', g Q Q' x y =
      ∑ x : Λ, ∑ y : Λ, g (𝒢.part x.1) (𝒢.part y.1) x y := by
  have h : ∀ Q : Finset (Fin 3 → ℤ), ∀ x : Λ,
      ∑ Q' ∈ 𝒢.parts, ∑ y : Λ with y.1 ∈ Q', g Q Q' x y = ∑ y : Λ, g Q (𝒢.part y.1) x y :=
    fun Q x => sum_cells 𝒢 fun Q' y => g Q Q' x y
  simp only [Finset.sum_comm (s := 𝒢.parts) (t := Finset.filter _ _), h]
  exact sum_cells 𝒢 fun Q x => ∑ y : Λ, g Q (𝒢.part y.1) x y

/-- The expansion of the quadratic form of a symmetric matrix with zero row sums about an arbitrary vector `F`. -/
private lemma form_expand (Z : Matrix Λ Λ ℂ) (hsym : ∀ x y, Z y x = Z x y) (hrow : ∀ x, ∑ y, Z x y = 0)
    (f F : Λ → ℂ) :
    ∑ x, ∑ y, f x * Z x y * f y =
      (∑ x, ∑ y, (f x - F x) * Z x y * (f y - F y)) + 2 * (∑ x, ∑ y, (f x - F x) * Z x y * (F y - F x)) -
        (1 / 2 : ℂ) * ∑ x, ∑ y, Z x y * (F y - F x) ^ 2 := by
  have hr : ∀ a : Λ → ℂ, ∑ x, ∑ y, Z x y * a x = 0 := fun a =>
    Finset.sum_eq_zero fun x _ => by rw [← Finset.sum_mul, hrow, zero_mul]
  have hc : ∀ b : Λ → ℂ, ∑ x, ∑ y, Z x y * b y = 0 := fun b => by
    rw [Finset.sum_comm, ← hr b]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hsym]
  have hswap : ∑ x, ∑ y, Z x y * (f x * F y) = ∑ x, ∑ y, Z x y * (F x * f y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hsym, mul_comm (f x)]
  have key : ∀ x y, (f x - F x) * Z x y * (f y - F y) + 2 * ((f x - F x) * Z x y * (F y - F x)) -
      (1 / 2 : ℂ) * (Z x y * (F y - F x) ^ 2) =
      f x * Z x y * f y + Z x y * (f x * F y) - Z x y * (F x * f y) -
        Z x y * (2 * f x * F x - 3 / 2 * F x ^ 2) - Z x y * (1 / 2 * F y ^ 2) := fun x y => by ring
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap, hr fun x => 2 * f x * F x - 3 / 2 * F x ^ 2, hc fun y => 1 / 2 * F y ^ 2]
  ring

/-- **Lemma 6.13**, (6.31). -/
theorem proof : QD.M2Cells.Stmt := by
  intro n Λ _ Z hZ h1 𝒢 f₀ f
  have hsym : ∀ x y, Z y x = Z x y := fun x y => congrFun (congrFun hZ x) y
  have hrow : ∀ x, ∑ y, Z x y = 0 := fun x => by
    simpa [Matrix.mulVec, dotProduct] using congrFun h1 x
  have hlhs : f ⬝ᵥ (Z *ᵥ f) = ∑ x, ∑ y, f x * Z x y * f y := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  simp only [sum_blocks]
  rw [hlhs]
  exact form_expand Z hsym hrow f fun x => f₀ (𝒢.part x.1)

end QD.M2Cells
