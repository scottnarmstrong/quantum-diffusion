module

public import QD.Lib.OrbSiteFacts
public import QD.Proofs.M9Locality.Calc

/-!
# Lemma 14.10: the walk, the diagonal of a trace field and the resolvent identity

The stochastic nearest-neighbour properties of the walk used in the proof of Lemma 14.10 ("supported on the replaced group
and one layer of neighbors") and the difference identities behind (14.12), in finite-difference form.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {Q : Finset (Fin 3 → ℤ)} {ρ ε F : ℝ}

/-- The properties of the walk matrix that the proof uses. -/
structure IsWalk (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  near : ∀ x y : Λ, S x y ≠ 0 → supDist x.1 y.1 ≤ 1

lemma IsWalk.norm_le_one (h : IsWalk S) : ‖cplx S‖ ≤ 1 :=
  QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S h.symm h.nonneg h.row

lemma IsWalk.norm_entry (h : IsWalk S) (x y : Λ) : ‖cplx S x y‖ = S x y := by
  simp [cplx, abs_of_nonneg (h.nonneg x y)]

lemma IsWalk.norm_mulVec (h : IsWalk S) {f : Λ → ℂ} (hf : ∀ y, ‖f y‖ ≤ F) (x : Λ) : ‖(cplx S *ᵥ f) x‖ ≤ F := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun y => S x y * F) fun y _ => ?_).trans_eq ?_
  · rw [norm_mul, h.norm_entry]
    exact mul_le_mul_of_nonneg_left (hf y) (h.nonneg x y)
  · rw [← Finset.sum_mul, h.row, one_mul]

lemma IsWalk.vnear_mulVec (h : IsWalk S) {f : Λ → ℂ} (hf : VNear Q ρ ε f) :
    VNear Q (ρ + 1) ε (cplx S *ᵥ f) := by
  intro x hx
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun y => S x y * ε) fun y _ => ?_).trans_eq ?_
  · rw [norm_mul, h.norm_entry]
    by_cases h0 : S x y = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left (hf y ?_) (h.nonneg x y)
    exact far_of_far_add (pos := Subtype.val) hx
      (by rw [QD.Lib.SupDist.supDist_comm]; exact_mod_cast h.near x y h0)
  · rw [← Finset.sum_mul, h.row, one_mul]

lemma IsWalk.band (h : IsWalk S) : Band Subtype.val 1 0 (cplx S) := by
  intro x y hxy
  have h0 : S x y = 0 := by
    by_contra h0
    exact not_le.2 hxy (by exact_mod_cast h.near x y h0)
  simp [cplx, h0]

lemma IsWalk.bd (h : IsWalk S) : Bd 1 (cplx S) := Bd.of_norm h.norm_le_one

lemma IsWalk.band_one_sub (h : IsWalk S) : Band Subtype.val 1 0 (1 - cplx S) := by
  intro x y hxy
  have hne : x ≠ y := by
    rintro rfl
    rw [QD.Lib.Walk.supDist_self] at hxy
    norm_num at hxy
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, norm_neg]
  exact h.band x y hxy

lemma IsWalk.bd_one_sub (h : IsWalk S) : Bd 2 (1 - cplx S) := by
  intro x y
  rw [Matrix.sub_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Matrix Λ Λ ℂ) x y‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  linarith [h.bd x y]

/-! ### The diagonal of a site function -/

lemma norm_orbDiag_le {f : Λ → ℂ} (hf : ∀ y, ‖f y‖ ≤ F) (hF : 0 ≤ F) :
    ‖(orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ F := by
  rw [orbDiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hF).2 fun p => hf p.1

lemma near_orbDiag {f : Λ → ℂ} (hf : VNear Q ρ ε f) (hε : 0 ≤ ε) :
    Near (fun p : Λ × Fin M => p.1.1) Q ρ ε (orbDiag f) := by
  intro p q hpq
  rcases eq_or_ne p q with rfl | hne
  · rw [orbDiag, Matrix.diagonal_apply_eq]
    exact hf p.1 (hpq.elim id id)
  · rw [orbDiag, Matrix.diagonal_apply_ne _ hne, norm_zero]
    exact hε

/-! ### The resolvent identity -/

/-- The difference of two shifted arguments. -/
lemma shiftedArg_sub (H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g h : Λ → ℂ) :
    shiftedArg H' S s z h - shiftedArg H S s z g =
      (H' - H) - ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ (h - g)) := by
  have : (orbDiag (cplx S *ᵥ (h - g)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      orbDiag (cplx S *ᵥ h) - orbDiag (cplx S *ᵥ g) := by
    rw [orbDiag, orbDiag, orbDiag, Matrix.diagonal_sub]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  rw [this, shiftedArg, shiftedArg]
  module

lemma inv_sub_inv_eq {n : Type*} [Fintype n] [DecidableEq n] {A A' : Matrix n n ℂ} (h : IsUnit A) (h' : IsUnit A') :
    A'⁻¹ - A⁻¹ = -(A⁻¹ * (A' - A) * A'⁻¹) := by
  have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have h2 : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h')
  rw [mul_sub, sub_mul, Matrix.mul_assoc, h2, h1, mul_one, one_mul, neg_sub]

/-- The trace of `G diag(v) G'`. -/
lemma siteTrace_mul_orbDiag_mul (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ → ℂ) :
    (fun x => siteTrace (G * (orbDiag v : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * G') x) = twoRes G G' *ᵥ v := by
  funext x
  have h : ∀ a : Fin M, (G * (orbDiag v : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) * G') (x, a) (x, a) = ∑ y, (∑ b, G (x, a) (y, b) * G' (y, b) (x, a)) * v y := by
    intro a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [orbDiag, Matrix.mul_diagonal]
    ring
  simp only [siteTrace, Matrix.mulVec, dotProduct, twoRes, h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, Finset.sum_mul]

/-- The difference of the traces of two shifted resolvents. -/
lemma siteTrace_resolvent_sub {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s : ℝ} {z : ℂ} {g h : Λ → ℂ}
    (hu : IsUnit (shiftedArg H S s z g)) (hu' : IsUnit (shiftedArg H' S s z h)) :
    (fun x => siteTrace (shiftedResolvent H' S s z h) x) - (fun x => siteTrace (shiftedResolvent H S s z g) x) =
      ((1 - s : ℝ) : ℂ) • (twoRes (shiftedResolvent H S s z g) (shiftedResolvent H' S s z h) *ᵥ (cplx S *ᵥ (h - g))) -
        fun x => siteTrace (shiftedResolvent H S s z g * (H' - H) * shiftedResolvent H' S s z h) x := by
  funext x
  have e := inv_sub_inv_eq hu hu'
  rw [shiftedArg_sub] at e
  change shiftedResolvent H' S s z h - shiftedResolvent H S s z g =
    -(shiftedResolvent H S s z g * _ * shiftedResolvent H' S s z h) at e
  rw [Pi.sub_apply, Pi.sub_apply, ← QD.Lib.OrbSiteFacts.siteTrace_sub, e, mul_sub, sub_mul, neg_sub, QD.Lib.OrbSiteFacts.siteTrace_sub, Matrix.mul_smul,
    Matrix.smul_mul]
  have : siteTrace (((1 - s : ℝ) : ℂ) •
      (shiftedResolvent H S s z g * orbDiag (cplx S *ᵥ (h - g)) * shiftedResolvent H' S s z h)) x =
      ((1 - s : ℝ) : ℂ) * siteTrace (shiftedResolvent H S s z g * orbDiag (cplx S *ᵥ (h - g)) *
        shiftedResolvent H' S s z h) x := by
    simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [this, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact congrArg _ (congrFun (siteTrace_mul_orbDiag_mul _ _ _) x)

end QD.M9Locality
