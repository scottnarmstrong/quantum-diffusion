module

public import QD.Proofs.PHomresp.CubeBilin
public import QD.Lib.StatLattice
public import QD.Lib.InputShift

/-!
# Proposition 16.3: the stationary operator on lattice fields (§16.3, proof of Proposition 16.1)

"Commuting `Ψ̃_{r,i}` past `B_J` … Apply (16.26)": the rows of `B_J` at the sample `ω` applied to the lattice field
`x ↦ F(τ_x ω)` of a stationary field `F` are `B_J F` evaluated at `τ_x ω` (`statApplyLattice_lift`, by translation covariance of
the kernel). On finitely supported fields the form of `B_J` is the kernel form (`QD.Lib.StatLattice.quad_eq_kform`), so with a
symmetric kernel `statFormB P Q = ∑ P · statApplyLattice Q` (`statFormB_eq_sum`).
-/

@[expose] public section

namespace QD.PHomresp

open QD.Lib.StatLattice QD.Lib.InputShift

variable {M : ℕ} {sol : UpperSolMap M} {E J : ℝ} {ω : Input M}

/-- The lattice field `x ↦ F(τ_x ω)` of a stationary field. -/
def liftField (F : Input M → Option (Fin 3) → ℝ) (ω : Input M) : EdgeScalarField Site :=
  fun x c => F (inputShift x ω) c

/-- **The rows of `B_J` on a lifted stationary field.** -/
lemma statApplyLattice_lift
    (hcov : ∀ z x a y b, statKernel sol E J (inputShift z ω) x a y b = statKernel sol E J ω (x + z) a (y + z) b)
    (F : Input M → Option (Fin 3) → ℝ) (x : Site) (a : Option (Fin 3)) :
    statApplyLattice sol E J ω (liftField F ω) x a = statApply sol E J F (inputShift x ω) a := by
  unfold statApplyLattice statApply liftField
  have e : (fun y => ∑ b, statKernel sol E J (inputShift x ω) 0 a y b * F (inputShift y (inputShift x ω)) b) =
      fun y => (fun y' => ∑ b, statKernel sol E J ω x a y' b * F (inputShift y' ω) b) (Equiv.addRight x y) := by
    funext y
    simp only [hcov, zero_add, Equiv.coe_addRight, inputShift_inputShift]
  rw [e]
  exact (finsum_comp_equiv (Equiv.addRight x)).symm

/-- **The form of `B_J` on finitely supported fields is the kernel form.** -/
lemma statFormB_eq_kform (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) {S : Finset Site}
    {P Q : EdgeScalarField Site} (hP : Supp S P) (hQ : Supp S Q) :
    statFormB sol E J ω P Q = kform sol E J ω S P Q := by
  unfold statFormB polarize
  rw [quad_eq_kform sol E J ω (hP.add hQ), quad_eq_kform sol E J ω (hP.sub hQ), kform_add_left, kform_add_right,
    kform_add_right, kform_sub_left, kform_sub_right, kform_sub_right, kform_comm hs Q P]
  ring

/-- The kernel form is the pairing with the rows of `B_J`. -/
lemma kform_eq_sum {S : Finset Site} (P : EdgeScalarField Site) {Q : EdgeScalarField Site} (hQ : Supp S Q) :
    kform sol E J ω S P Q = ∑ x ∈ S, ∑ a, P x a * statApplyLattice sol E J ω Q x a := by
  unfold kform idx statApplyLattice
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    by_contra hyS
    exact hy (Finset.sum_eq_zero fun b _ => by rw [hQ y hyS b, mul_zero]), Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The form of `B_J` is the pairing with its rows**, on fields vanishing off a finite set. -/
lemma statFormB_eq_sum (hs : ∀ x a y b, statKernel sol E J ω x a y b = statKernel sol E J ω y b x a) {S : Finset Site}
    {P Q : EdgeScalarField Site} (hP : Supp S P) (hQ : Supp S Q) :
    statFormB sol E J ω P Q = ∑ x ∈ S, ∑ a, P x a * statApplyLattice sol E J ω Q x a := by
  rw [statFormB_eq_kform hs hP hQ, kform_eq_sum P hQ]

end QD.PHomresp
