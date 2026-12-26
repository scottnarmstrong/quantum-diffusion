module

public import QD.Lib.RandomTwo.Spectrum

/-!
# Quadratic forms of finitely supported vectors

proof of Theorem 1 ("We sum the estimate of Proposition 3.7 over the sites `x, y` in the support of
`u`"): a finitely supported vector is a finite combination of basis vectors, so `⟪u, T v⟫` is the finite sum of
`conj (u i) v j ⟪e_i, T e_j⟫`.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- A vector vanishing off a finite set `S` is `∑_{a ∈ S} u_a e_a`. -/
theorem eq_sum_basis {u : Hil M} {S : Finset (Site × Fin M)} (hu : ∀ a, a ∉ S → u a = 0) :
    u = ∑ a ∈ S, u a • siteBasis M a := by
  refine lp.ext (funext fun b => ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, siteBasis, basisVec_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    rw [ite_eq_right_iff]
    intro h
    exact absurd h.symm hc
  · intro hb
    simp [hu b hb]

/-- `⟪u, T v⟫ = ∑_{i ∈ S, j ∈ S'} conj (u i) v j ⟪e_i, T e_j⟫` for `u, v` vanishing off `S, S'`. -/
theorem inner_eq_sum_basis (T : Hil M →L[ℂ] Hil M) {u v : Hil M} {S S' : Finset (Site × Fin M)}
    (hu : ∀ a, a ∉ S → u a = 0) (hv : ∀ a, a ∉ S' → v a = 0) :
    ⟪u, T v⟫_ℂ = ∑ i ∈ S, ∑ j ∈ S', conj (u i) * v j * ⟪siteBasis M i, T (siteBasis M j)⟫_ℂ := by
  conv_lhs => rw [eq_sum_basis hu, eq_sum_basis hv]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  ring

end QD.Lib.RandomTwo
