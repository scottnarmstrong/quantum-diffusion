module

public import QD.Defs.M11.Recon

/-!
# Library: linearity and locality of the reconstructed data `u_Q°`, `b_{QQ'}` (§16.3)

The potential of the projection is linear in the edge values, hence so are `u_Q°`, the difference of means on an adjacent pair
and `b_{QQ'}`; a field vanishing on the boxes has vanishing data there.
-/

@[expose] public section

namespace QD.Lib.ReconLinear

lemma regionPotential_add (Q : Finset Site) (r s : BondIndex Q → ℝ) :
    regionPotential Q (r + s) = regionPotential Q r + regionPotential Q s := by
  simp only [regionPotential, WithLp.toLp_add, map_add, Submodule.coe_add, WithLp.ofLp_add]

lemma regionPotential_sub (Q : Finset Site) (r s : BondIndex Q → ℝ) :
    regionPotential Q (r - s) = regionPotential Q r - regionPotential Q s := by
  simp only [regionPotential, WithLp.toLp_sub, map_sub, AddSubgroupClass.coe_sub, WithLp.ofLp_sub]

lemma reconU_add (J : ℝ) (Q : Finset Site) (p q : EdgeScalarField Site) (x : Site) :
    reconU J Q (p + q) x = reconU J Q p x + reconU J Q q x := by
  have h : edgeValues Q (p + q) = edgeValues Q p + edgeValues Q q := rfl
  unfold reconU
  split_ifs with hx
  · rw [h, regionPotential_add, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    ring
  · rw [add_zero]

lemma reconU_sub (J : ℝ) (Q : Finset Site) (p q : EdgeScalarField Site) (x : Site) :
    reconU J Q (p - q) x = reconU J Q p x - reconU J Q q x := by
  have h : edgeValues Q (p - q) = edgeValues Q p - edgeValues Q q := rfl
  unfold reconU
  split_ifs with hx
  · rw [h, regionPotential_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    ring
  · rw [sub_zero]

lemma adjacentB_add (Q Q' : Finset Site) (p q : EdgeScalarField Site) :
    adjacentB Q Q' (p + q) = adjacentB Q Q' p + adjacentB Q Q' q := by
  have h : edgeValues (Q ∪ Q') (p + q) = edgeValues (Q ∪ Q') p + edgeValues (Q ∪ Q') q := rfl
  simp only [adjacentB, boxMean, h, regionPotential_add, Pi.add_apply, Finset.sum_add_distrib, add_div]
  ring

lemma adjacentB_sub (Q Q' : Finset Site) (p q : EdgeScalarField Site) :
    adjacentB Q Q' (p - q) = adjacentB Q Q' p - adjacentB Q Q' q := by
  have h : edgeValues (Q ∪ Q') (p - q) = edgeValues (Q ∪ Q') p - edgeValues (Q ∪ Q') q := rfl
  simp only [adjacentB, boxMean, h, regionPotential_sub, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
  ring

/-- A field vanishing on `Q ∪ Q'` has no difference of means there. -/
lemma adjacentB_eq_zero (Q Q' : Finset Site) (p : EdgeScalarField Site) (hp : ∀ x ∈ Q ∪ Q', p x = 0) :
    adjacentB Q Q' p = 0 := by
  have h : edgeValues (Q ∪ Q') p = edgeValues (Q ∪ Q') 0 := funext fun b => by
    change p b.1.1.1 (some b.1.2) = 0
    rw [hp _ b.1.1.2]
    rfl
  have h0 : adjacentB Q Q' 0 = 0 := by
    have := adjacentB_sub Q Q' 0 0
    rwa [sub_self, sub_self] at this
  rw [← h0]
  simp only [adjacentB, h]

/-- A field vanishing on `Q` has `u_Q° = 0`. -/
lemma reconU_eq_zero (J : ℝ) (Q : Finset Site) (p : EdgeScalarField Site) (hp : ∀ x ∈ Q, p x = 0) (x : Site) :
    reconU J Q p x = 0 := by
  by_cases hx : x ∈ Q
  · have h : edgeValues Q p = 0 := funext fun b => by
      change p b.1.1.1 (some b.1.2) = 0
      rw [hp _ b.1.1.2]
      rfl
    have h0 : regionPotential Q 0 = 0 := by
      have := regionPotential_sub Q 0 0
      rwa [sub_self, sub_self] at this
    simp only [reconU, dite_eq_left hx, h, h0, hp x hx, Pi.zero_apply, mul_zero, add_zero]
  · exact dite_eq_right hx

lemma reconB_add (boxes : Site → Finset Site) (p q : EdgeScalarField Site) (m m' : Site) :
    reconB boxes (p + q) m m' = reconB boxes p m m' + reconB boxes q m m' := by
  have h : ∀ l, pathB boxes (p + q) l = pathB boxes p l + pathB boxes q l := fun l => by
    simp only [pathB, adjacentB_add, List.sum_map_add]
  unfold reconB
  split_ifs
  · rw [add_zero]
  · exact h _
  · exact h _

lemma reconB_sub (boxes : Site → Finset Site) (p q : EdgeScalarField Site) (m m' : Site) :
    reconB boxes (p - q) m m' = reconB boxes p m m' - reconB boxes q m m' := by
  have h := reconB_add boxes (p - q) q m m'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

end QD.Lib.ReconLinear
