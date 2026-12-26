module

public import QD.Defs.M1.Walk
public import QD.Defs.M2.Localization
public import QD.Lib.Walk
public import QD.Lib.SupDist
public import Mathlib.Analysis.Complex.Exponential

/-!
# Library: band approximation of inverses by a truncated series

Ranges of products and of the truncated series `polyInverse β k Zb = β ∑_{j<k} (1 - β Zb^*Zb)^j Zb^*`, the remainder
`Zb⁻¹ - polyInverse β k Zb = (1 - β Zb^*Zb)^k Zb⁻¹`, the contraction `‖1 - P⁻² Zb^*Zb‖ ≤ 1 - (PQ)⁻²`, and the band approximation
of an inverse ((6.33)). (Moved from the proof of Lemma 6.14.)
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.Lib.PolyInverse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma range_mul {r s : ℝ} {A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : OrbHasRange r A) (hB : OrbHasRange s B) :
    OrbHasRange (r + s) (A * B) := by
  intro x y h
  ext a b
  change (A * B) (x, a) (y, b) = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : r < supDist x.1 p.1.1
  · have : A (x, a) p = 0 := congrFun (congrFun (hA x p.1 h1) a) p.2
    rw [this, zero_mul]
  · have h2 : s < supDist p.1.1 y.1 := by
      have h3 : (supDist x.1 y.1 : ℝ) ≤ supDist x.1 p.1.1 + supDist p.1.1 y.1 := by
        exact_mod_cast QD.Lib.Walk.supDist_triangle x.1 p.1.1 y.1
      linarith [not_lt.mp h1]
    have : B p (y, b) = 0 := congrFun (congrFun (hB p.1 y h2) p.2) b
    rw [this, mul_zero]

lemma range_mono {r s : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hA : OrbHasRange r A) (h : r ≤ s) :
    OrbHasRange s A :=
  fun x y hxy => hA x y (h.trans_lt hxy)

lemma range_one {r : ℝ} (hr : 0 ≤ r) : OrbHasRange r (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) := by
  intro x y h
  ext a b
  have hxy : x ≠ y := by
    rintro rfl
    rw [QD.Lib.Walk.supDist_self, Nat.cast_zero] at h
    exact absurd h (not_lt.mpr hr)
  change (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x, a) (y, b) = 0
  exact Matrix.one_apply_ne fun he => hxy (Prod.ext_iff.mp he).1

lemma range_polyInverse {b : ℝ} (hb : 0 ≤ b) (β : ℂ) (k : ℕ) {Zb : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : OrbHasRange b Zb) : OrbHasRange ((2 * k + 1) * b) (polyInverse β k Zb) := by
  have hstar : OrbHasRange b Zbᴴ := by
    intro x y hxy
    ext a c
    have : Zb (y, c) (x, a) = 0 := congrFun (congrFun (h y x (by rwa [QD.Lib.SupDist.supDist_comm])) c) a
    change star (Zb (y, c) (x, a)) = 0
    rw [this, star_zero]
  have hT : OrbHasRange (2 * b) (1 - β • (Zbᴴ * Zb)) := by
    intro x y hxy
    have h1 := range_one (M := M) (Λ := Λ) (by linarith : (0 : ℝ) ≤ 2 * b) x y hxy
    have h2 := range_mul hstar h x y (by rwa [← two_mul])
    ext a c
    have h1' : (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x, a) (y, c) = 0 := congrFun (congrFun h1 a) c
    have h2' : (Zbᴴ * Zb) (x, a) (y, c) = 0 := congrFun (congrFun h2 a) c
    change (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x, a) (y, c) - β * (Zbᴴ * Zb) (x, a) (y, c) = 0
    rw [h1', h2', mul_zero, sub_zero]
  have hpow : ∀ j : ℕ, OrbHasRange (2 * j * b) ((1 - β • (Zbᴴ * Zb)) ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact range_one (by simp)
    | succ j ih =>
      rw [pow_succ]
      exact range_mono (range_mul ih hT) (le_of_eq (by push_cast; ring))
  intro x y hxy
  ext a c
  have hterm : ∀ j ∈ Finset.range k, ((1 - β • (Zbᴴ * Zb)) ^ j * Zbᴴ) (x, a) (y, c) = 0 := by
    intro j hj
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
    have := range_mono (range_mul (hpow j) hstar) (s := (2 * k + 1) * b)
      (by nlinarith [mul_le_mul_of_nonneg_right hjk hb]) x y hxy
    exact congrFun (congrFun this a) c
  change β * (∑ j ∈ Finset.range k, (1 - β • (Zbᴴ * Zb)) ^ j * Zbᴴ) (x, a) (y, c) = 0
  rw [Matrix.sum_apply, Finset.sum_eq_zero hterm, mul_zero]

/-- `Zb⁻¹` minus the truncated series is `T ^ k * Zb⁻¹`. -/
lemma inv_sub_polyInverse {n : Type*} [Fintype n] [DecidableEq n] (Zb : Matrix n n ℂ) (h : IsUnit Zb.det) (β : ℂ)
    (k : ℕ) : Zb⁻¹ - polyInverse β k Zb = (1 - β • (Zbᴴ * Zb)) ^ k * Zb⁻¹ := by
  set T := 1 - β • (Zbᴴ * Zb) with hT
  have h1 : polyInverse β k Zb * Zb = 1 - T ^ k := by
    have h2 : β • (Zbᴴ * Zb) = 1 - T := by rw [hT, sub_sub_cancel]
    rw [← geom_sum_mul_neg T k, ← h2, polyInverse, ← hT, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_mul,
      Finset.sum_mul]
    simp only [Matrix.mul_assoc]
  have h3 : polyInverse β k Zb = (1 - T ^ k) * Zb⁻¹ := by
    rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv Zb h, Matrix.mul_one]
  rw [h3, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]

/-- A spectral gap for `Zb^* Zb` gives a contraction. -/
lemma norm_one_sub_le {n : Type*} [Fintype n] [DecidableEq n] (Zb : Matrix n n ℂ) (h : IsUnit Zb.det)
    (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hZ : ‖Zb‖ ≤ P) (hi : ‖Zb⁻¹‖ ≤ Q) (hPQ : 1 ≤ P ^ 2 * Q ^ 2) :
    ‖1 - (((P ^ 2)⁻¹ : ℝ) : ℂ) • (Zbᴴ * Zb)‖ ≤ 1 - (P ^ 2 * Q ^ 2)⁻¹ := by
  set H := Zbᴴ * Zb with hH
  have hup : H ≤ algebraMap ℝ (Matrix n n ℂ) (P ^ 2) := by
    refine (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := Zb)).trans ?_
    exact algebraMap_mono _ (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
  have hlow : (1 : Matrix n n ℂ) ≤ (Q ^ 2) • H := by
    have h1 : star Zb⁻¹ * Zb⁻¹ ≤ algebraMap ℝ (Matrix n n ℂ) (Q ^ 2) :=
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := Zb⁻¹)).trans
        (algebraMap_mono _ (pow_le_pow_left₀ (norm_nonneg _) hi 2))
    have h2 := star_left_conjugate_le_conjugate h1 Zb
    have h3 : star Zb * (star Zb⁻¹ * Zb⁻¹) * Zb = 1 := by
      have h4 : Zb⁻¹ * Zb = 1 := Matrix.nonsing_inv_mul Zb h
      calc star Zb * (star Zb⁻¹ * Zb⁻¹) * Zb = star (Zb⁻¹ * Zb) * (Zb⁻¹ * Zb) := by
            simp only [star_mul, Matrix.mul_assoc]
        _ = 1 := by rw [h4, star_one, one_mul]
    rw [h3, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one] at h2
    exact h2
  have hsmul : (((P ^ 2)⁻¹ : ℝ) : ℂ) • H = (P ^ 2)⁻¹ • H := Complex.coe_smul _ _
  rw [hsmul]
  have h0 : 0 ≤ 1 - (P ^ 2)⁻¹ • H := by
    have h1 := smul_le_smul_of_nonneg_left hup (inv_nonneg.mpr (sq_nonneg P))
    rw [Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ (pow_ne_zero 2 hP.ne')] at h1
    exact sub_nonneg.mpr h1
  have hq : 0 ≤ 1 - (P ^ 2 * Q ^ 2)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hPQ)
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ hq h0, Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
  refine sub_le_sub_left ?_ 1
  have h1 := smul_le_smul_of_nonneg_left hlow (inv_nonneg.mpr (mul_nonneg (sq_nonneg P) (sq_nonneg Q)))
  rwa [smul_smul, show (P ^ 2 * Q ^ 2)⁻¹ * Q ^ 2 = (P ^ 2)⁻¹ by
    field_simp] at h1

/-- The band approximation of an inverse by the truncated series `β₀ ∑_{j<k} (1 - β₀ Zb^*Zb)^j Zb^*` of a band approximation
`Zb` (the second clause of Lemma 6.14). -/
theorem exists_polyInverse_approx : ∀ C₁ : ℝ, 0 < C₁ → ∃ β₀ c C ε₀ : ℝ, 0 < β₀ ∧ 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ k : ℕ, 1 ≤ k → ∀ b : ℝ, 0 ≤ b →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z Zb : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      IsUnit Z → matOpNorm Z + matOpNorm Z⁻¹ ≤ C₁ → OrbHasRange b Zb → matOpNorm (Z - Zb) ≤ ε →
      matOpNorm (Z⁻¹ - polyInverse (β₀ : ℂ) k Zb) ≤ C * (ε + Real.exp (-(c * k))) ∧
        OrbHasRange ((2 * k + 1) * b) (polyInverse (β₀ : ℂ) k Zb) := by
  intro C₁ hC₁
  set D : ℝ := C₁ + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  set P : ℝ := D + 1 with hP
  set Q : ℝ := 2 * D with hQ
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hPQ : 1 ≤ P ^ 2 * Q ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  set t : ℝ := (P ^ 2 * Q ^ 2)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hPQ
  refine ⟨(P ^ 2)⁻¹, t, 2 * D ^ 2, 1 / (2 * D), by positivity, ht0, by positivity, by positivity, ?_⟩
  intro ε hε hε₀ k hk b hb Λ M Z Zb hZ hC hr hZb
  refine ⟨?_, range_polyInverse hb _ _ hr⟩
  change ‖Z‖ + ‖Z⁻¹‖ ≤ C₁ at hC
  change ‖Z - Zb‖ ≤ ε at hZb
  change ‖Z⁻¹ - polyInverse _ k Zb‖ ≤ _
  have hZn : ‖Z‖ ≤ D := by linarith [norm_nonneg Z⁻¹]
  have hZi : ‖Z⁻¹‖ ≤ D := by linarith [norm_nonneg Z]
  have hε1 : ε ≤ 1 := hε₀.trans ((div_le_one (by positivity)).mpr (by linarith))
  have hDε : D * ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε₀
    linarith
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hsmall : ‖Z⁻¹ * (Z - Zb)‖ ≤ 1 / 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hZi hZb (norm_nonneg _) hD0.le).trans hDε)
  have hZbu : IsUnit Zb := by
    have h1 : Zb = Z * (1 - Z⁻¹ * (Z - Zb)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Z hdet, Matrix.one_mul,
        sub_sub_cancel]
    rw [h1]
    exact hZ.mul (isUnit_one_sub_of_norm_lt_one (hsmall.trans_lt (by norm_num)))
  have hbdet : IsUnit Zb.det := (Matrix.isUnit_iff_isUnit_det Zb).mp hZbu
  have hres : Zb⁻¹ - Z⁻¹ = Z⁻¹ * (Z - Zb) * Zb⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul Z hdet, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Zb hbdet, Matrix.mul_one]
  have hZbi : ‖Zb⁻¹‖ ≤ Q := by
    have h1 : ‖Zb⁻¹‖ ≤ ‖Z⁻¹‖ + ‖Zb⁻¹ - Z⁻¹‖ := norm_le_insert' _ _
    have h2 : ‖Zb⁻¹ - Z⁻¹‖ ≤ 1 / 2 * ‖Zb⁻¹‖ := by
      rw [hres]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    linarith
  have hZbn : ‖Zb‖ ≤ P := by
    have h1 : ‖Zb‖ ≤ ‖Z‖ + ‖Z - Zb‖ := norm_le_insert _ _
    linarith
  have hdiff : ‖Z⁻¹ - Zb⁻¹‖ ≤ 2 * D ^ 2 * ε := by
    rw [norm_sub_rev, hres]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hZi hZb (norm_nonneg _) hD0.le)) hZbi
      (norm_nonneg _) (mul_nonneg hD0.le hε)).trans (le_of_eq ?_)
    rw [hQ]
    ring
  have hT := norm_one_sub_le Zb hbdet P Q hP0 hQ0 hZbn hZbi hPQ
  rw [← ht] at hT
  have htail : ‖Zb⁻¹ - polyInverse (((P ^ 2)⁻¹ : ℝ) : ℂ) k Zb‖ ≤ 2 * D ^ 2 * Real.exp (-(t * k)) := by
    rw [inv_sub_polyInverse Zb hbdet]
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h2 : (1 - t) ^ k ≤ Real.exp (-(t * k)) := by
      refine (pow_le_pow_left₀ (sub_nonneg.mpr ht1) h1 k).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 := (norm_pow_le' (1 - (((P ^ 2)⁻¹ : ℝ) : ℂ) • (Zbᴴ * Zb)) hk).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hT k).trans h2)
    refine (norm_mul_le _ _).trans ((mul_le_mul h3 hZbi (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [mul_comm, hQ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  refine (norm_sub_le_norm_sub_add_norm_sub Z⁻¹ Zb⁻¹ _).trans ?_
  rw [mul_add]
  exact add_le_add hdiff htail

end QD.Lib.PolyInverse
