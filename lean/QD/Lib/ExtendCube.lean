module

public import QD.Defs.M10.Coupling

/-!
# Library: the entries of the extension by zero, and the `ℓ¹` triangle inequality on sites

`QD.extendCubeVec` (Proposition 15.1, "extending the cube output by zero"; §19.1, "We extend vectors by
zero") is a sum of basis vectors; these are its entries and its pairing with a row of a lattice matrix. `Site.norm1` is the norm
`|x|₁` in which the range of the hopping is measured.
-/

public section

namespace QD.Lib.ExtendCube

variable {M : ℕ} {Λ : Finset Site}

/-- The entry of the extension by zero: the value of `w` on `Λ`, and `0` off `Λ`. -/
lemma extendCubeVec_apply (w : Λ × Fin M → ℂ) (a : Site × Fin M) :
    extendCubeVec w a = if h : a.1 ∈ Λ then w (⟨a.1, h⟩, a.2) else 0 := by
  rw [extendCubeVec, lp.coeFn_sum, Finset.sum_apply]
  simp only [basisVec, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a.1, h⟩, a.2)]
    · exact ite_eq_left rfl
    · intro p _ hp
      refine ite_eq_right fun e => hp ?_
      obtain ⟨⟨x, hx⟩, o⟩ := p
      subst e
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun p _ => ite_eq_right fun e => h ?_
    rw [e]
    exact p.1.2

/-- A row of a lattice matrix applied to the extension by zero is a finite sum over the orbitals of `Λ`. -/
lemma tsum_mul_extendCubeVec (f : Site × Fin M → ℂ) (w : Λ × Fin M → ℂ) :
    ∑' b : Site × Fin M, f b * extendCubeVec w b = ∑ q : Λ × Fin M, f (q.1.1, q.2) * w q := by
  rw [tsum_eq_sum (s := Λ ×ˢ (Finset.univ : Finset (Fin M))) fun b hb => ?_]
  · rw [Finset.sum_product, Fintype.sum_prod_type, ← Finset.sum_coe_sort Λ]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun o _ => ?_
    rw [extendCubeVec_apply, dite_eq_left x.2]
  · have h : b.1 ∉ Λ := fun c => hb (Finset.mem_product.2 ⟨c, Finset.mem_univ _⟩)
    rw [extendCubeVec_apply, dite_eq_right h, mul_zero]

/-- The triangle inequality `|x - z|₁ ≤ |x - y|₁ + |y - z|₁`. -/
lemma norm1_sub_le_add (x y z : Site) : Site.norm1 (x - z) ≤ Site.norm1 (x - y) + Site.norm1 (y - z) := by
  unfold Site.norm1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)

/-- A matrix whose hopping has `ℓ¹` range `1` has no entry between sites whose distances to `x₀` differ by at least `2`, the first
site being the farther one. -/
lemma entry_eq_zero_of_farther {H : Mat M} (hH : ∀ a b : Site × Fin M, 1 < Site.norm1 (a.1 - b.1) → H a b = 0) (x₀ : Site)
    {a b : Site × Fin M} (h : Site.norm1 (b.1 - x₀) + 1 < Site.norm1 (a.1 - x₀)) : H a b = 0 := by
  refine hH a b ?_
  have := norm1_sub_le_add a.1 b.1 x₀
  omega

end QD.Lib.ExtendCube
