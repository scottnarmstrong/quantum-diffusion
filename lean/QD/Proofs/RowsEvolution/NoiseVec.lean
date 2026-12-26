module

public import QD.Proofs.RowsEvolution.DriftBound

/-!
# The vector `u₃` of Step 3 of Lemma 18.5

For `u₃ = A diag(u) B ψ` with `‖u‖₂ = 1` and `ψ` a Euclidean unit vector at one site:
* `siteNorm_le`: every site norm of `u₃` is at most `B₀` when the squared site norms of the columns of `A^*` and `B` through unit
  vectors have Euclidean norm at most `B₀` ("Cauchy–Schwarz in `u` and the fourth-power test at the site of `e`");
* `vnorm_le`: `‖u₃‖ ≤ ‖A‖ √θ + a ‖p‖₂ / √θ` for `θ > 0`, with `p_z = ‖P_z B ψ‖²` and `‖A P_z‖ ≤ a` ("use the operator bound only
  on the part with `p_{1,x} ≤ h^{-1/2}`").
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.RowsEvolution

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The squared site norm `‖P_z v‖²`. -/
noncomputable def siteSq (v : Λ × Fin M → ℂ) (z : Λ) : ℝ :=
  ∑ b : Fin M, ‖v (z, b)‖ ^ 2

lemma siteSq_nonneg (v : Λ × Fin M → ℂ) (z : Λ) : 0 ≤ siteSq v z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_siteSq (v : Λ × Fin M → ℂ) : ∑ z, siteSq v z = nsq v := by
  simp only [siteSq, nsq, Fintype.sum_prod_type]

/-- The Euclidean norm. -/
noncomputable def vnorm (v : Λ × Fin M → ℂ) : ℝ :=
  √(nsq v)

lemma vnorm_eq (v : Λ × Fin M → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Λ × Fin M))‖ := by
  rw [vnorm, EuclideanSpace.norm_eq]
  rfl

lemma vnorm_add_le (v w : Λ × Fin M → ℂ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  simp only [vnorm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vnorm_sum_le {ι : Type*} (s : Finset ι) (v : ι → Λ × Fin M → ℂ) : vnorm (∑ i ∈ s, v i) ≤ ∑ i ∈ s, vnorm (v i) := by
  simp only [vnorm_eq, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma vnorm_mulVec_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (v : Λ × Fin M → ℂ) : vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v := by
  rw [vnorm, vnorm, ← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (nsq_mulVec_le A v)

lemma vnorm_smul (c : ℂ) (v : Λ × Fin M → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  simp only [vnorm_eq, WithLp.toLp_smul, norm_smul]

/-- The square of the site norm of a column through a vector at one site is a column weight. -/
lemma siteSq_mulVec_eq (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {x₀ : Λ} {v : Λ × Fin M → ℂ}
    (hv : ∀ a : Λ × Fin M, a.1 ≠ x₀ → v a = 0) (z : Λ) :
    siteSq (A *ᵥ v) z = M3.columnWeight A x₀ (fun a => v (x₀, a)) z := by
  simp only [siteSq, M3.columnWeight, M3.euclidNormSq]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  simp only [Matrix.mulVec, dotProduct, block, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₀]
  · intro x _ hx
    exact Finset.sum_eq_zero fun a _ => by rw [hv (x, a) hx, mul_zero]
  · simp

lemma columnWeight_smul (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (c : ℂ) (ψ : Fin M → ℂ) (z : Λ) :
    M3.columnWeight A x₀ (c • ψ) z = ‖c‖ ^ 2 * M3.columnWeight A x₀ ψ z := by
  simp only [M3.columnWeight, M3.euclidNormSq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]

/-- **The fourth-power bound for an arbitrary vector at one site**: `∑_z ‖P_z A v‖⁴ ≤ B² ‖v‖⁴`. -/
lemma sum_siteSq_sq_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B : ℝ}
    (hB : ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight A x₀ ψ x ^ 2) ≤ B) {x₀ : Λ}
    {v : Λ × Fin M → ℂ} (hv : ∀ a : Λ × Fin M, a.1 ≠ x₀ → v a = 0) :
    ∑ z, siteSq (A *ᵥ v) z ^ 2 ≤ B ^ 2 * nsq v ^ 2 := by
  simp only [siteSq_mulVec_eq A hv]
  set ψ : Fin M → ℂ := fun a => v (x₀, a)
  have hn : nsq v = M3.euclidNormSq ψ := by
    rw [← sum_siteSq, Finset.sum_eq_single x₀]
    · rfl
    · intro z _ hz
      exact Finset.sum_eq_zero fun b _ => by rw [hv (z, b) hz, norm_zero, sq, zero_mul]
    · simp
  rw [hn]
  set r := M3.euclidNormSq ψ
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hr0.eq_or_lt with hr | hr
  · have hψ : ψ = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖ψ a‖).1 hr.symm a (Finset.mem_univ _)
      simpa using this
    simp [hψ, M3.columnWeight, M3.euclidNormSq, ← hr]
  · set c : ℝ := √r
    have hc : 0 < c := Real.sqrt_pos.2 hr
    have hc2 : c ^ 2 = r := Real.sq_sqrt hr.le
    have hunit : M3.IsUnitVec (((c⁻¹ : ℝ) : ℂ) • ψ) := by
      simp only [M3.IsUnitVec, M3.euclidNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      change (c⁻¹) ^ 2 * r = 1
      rw [← hc2]
      field_simp
    have h1 := hB x₀ _ hunit
    have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h1
    rw [Real.sqrt_le_left hB0] at h1
    simp only [columnWeight_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum] at h1
    have h3 := h1
    have hc4 : ((c⁻¹) ^ 2) ^ 2 * r ^ 2 = 1 := by rw [← hc2]; field_simp
    have hpos : 0 < ((c⁻¹) ^ 2) ^ 2 := by positivity
    nlinarith

/-- The squared norm of a diagonal times a vector, by sites. -/
lemma nsq_orbDiag_mulVec (c : Λ → ℂ) (g : Λ × Fin M → ℂ) : nsq (orbDiag c *ᵥ g) = ∑ z, ‖c z‖ ^ 2 * siteSq g z := by
  rw [← sum_siteSq]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [siteSq, orbDiag, Matrix.mulVec_diagonal, norm_mul, mul_pow, Finset.mul_sum]

/-- The projection of `g` to one site. -/
lemma siteSq_siteProj (g : Λ × Fin M → ℂ) (z : Λ) : nsq (siteProj M z *ᵥ g) = siteSq g z := by
  rw [← sum_siteSq, Finset.sum_eq_single z]
  · simp [siteSq, siteProj, Matrix.mulVec_diagonal]
  · intro z' _ hz
    simp [siteSq, siteProj, Matrix.mulVec_diagonal, hz]
  · simp

/-- **The pairing through a diagonal**: `|⟨f, diag(u) g⟩| ≤ ‖u‖ (‖p_f‖₂ ‖p_g‖₂)^{1/2}`. -/
lemma norm_dot_orbDiag_le (f g : Λ × Fin M → ℂ) (u : Λ → ℂ) :
    ‖star f ⬝ᵥ (orbDiag u *ᵥ g)‖ ≤
      √(∑ z, ‖u z‖ ^ 2) * √(√(∑ z, siteSq f z ^ 2) * √(∑ z, siteSq g z ^ 2)) := by
  have h1 : ‖star f ⬝ᵥ (orbDiag u *ᵥ g)‖ ≤ ∑ z, ‖u z‖ * (√(siteSq f z) * √(siteSq g z)) := by
    simp only [dotProduct, orbDiag, Matrix.mulVec_diagonal, Pi.star_apply, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b : Fin M => ‖f (z, b)‖) (fun b => ‖g (z, b)‖)
    calc ∑ b, ‖f (z, b)‖ * (‖u z‖ * ‖g (z, b)‖) = ‖u z‖ * ∑ b, ‖f (z, b)‖ * ‖g (z, b)‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (norm_nonneg _)
  refine h1.trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine Real.sqrt_le_sqrt ?_
  have e : ∀ z, (√(siteSq f z) * √(siteSq g z)) ^ 2 = siteSq f z * siteSq g z := fun z => by
    rw [mul_pow, Real.sq_sqrt (siteSq_nonneg f z), Real.sq_sqrt (siteSq_nonneg g z)]
  simp only [e]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **The site norms of `u₃ = A diag(u) B ψ`** are at most `B₀`. -/
lemma siteSq_le (A Bm : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {B₀ : ℝ}
    (hA : ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight Aᴴ x₀ ψ x ^ 2) ≤ B₀)
    (hBm : ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight Bm x₀ ψ x ^ 2) ≤ B₀)
    {y : Λ} {ψ : Λ × Fin M → ℂ} (hψ : ∀ a : Λ × Fin M, a.1 ≠ y → ψ a = 0) (h1 : nsq ψ = 1)
    {u : Λ → ℂ} (hu : ∑ x, ‖u x‖ ^ 2 = 1) (x : Λ) :
    √(siteSq (A *ᵥ (orbDiag u *ᵥ (Bm *ᵥ ψ))) x) ≤ B₀ := by
  set v := A *ᵥ (orbDiag u *ᵥ (Bm *ᵥ ψ))
  set e := siteProj M x *ᵥ v
  have he : ∀ a : Λ × Fin M, a.1 ≠ x → e a = 0 := by
    intro a ha
    simp [e, siteProj, Matrix.mulVec_diagonal, ha]
  have hB0 : 0 ≤ B₀ := by
    rcases isEmpty_or_nonempty (Fin M) with hM | ⟨⟨a⟩⟩
    · have := hψ
      have : nsq ψ = 0 := by simp [nsq, Finset.univ_eq_empty]
      linarith
    · exact (Real.sqrt_nonneg _).trans (hBm y _ (QD.Lib.isUnitVec_single a))
  -- `‖P_x v‖² = ⟨e, v⟩ = ⟨A^* e, diag(u) B ψ⟩`
  have hev : siteSq v x = (star (Aᴴ *ᵥ e) ⬝ᵥ (orbDiag u *ᵥ (Bm *ᵥ ψ))).re := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, ← siteSq_siteProj,
      nsq_eq_re_dot]
    change (star e ⬝ᵥ e).re = (star e ⬝ᵥ v).re
    congr 1
    simp only [e, dotProduct, siteProj, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = x <;> simp [hp]
  set r := siteSq v x
  have hr0 : 0 ≤ r := siteSq_nonneg v x
  have hfA := sum_siteSq_sq_le Aᴴ hA he
  have hfB := sum_siteSq_sq_le Bm hBm hψ
  rw [h1, one_pow, mul_one] at hfB
  rw [siteSq_siteProj] at hfA
  have hpair := norm_dot_orbDiag_le (Aᴴ *ᵥ e) (Bm *ᵥ ψ) u
  rw [hu, Real.sqrt_one, one_mul] at hpair
  have hle : r ≤ √(B₀ * r * B₀) := by
    refine (le_trans (le_of_eq hev) (Complex.re_le_norm _)).trans (hpair.trans (Real.sqrt_le_sqrt ?_))
    refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
    · rw [show B₀ * r = √((B₀ * r) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hfA)
    · rw [show B₀ = √(B₀ ^ 2) from (Real.sqrt_sq hB0).symm]
      exact Real.sqrt_le_sqrt hfB
  have hsq : r ^ 2 ≤ B₀ ^ 2 * r := by
    have := pow_le_pow_left₀ hr0 hle 2
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  rw [Real.sqrt_le_left hB0]
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- **The Euclidean norm of `u₃ = A diag(u) g`**: `‖u₃‖ ≤ ‖A‖ √θ + a ‖p‖₂ / √θ`, `p_z = ‖P_z g‖²`. -/
lemma vnorm_le (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a θ : ℝ} (hθ : 0 < θ) (ha : ∀ z, ‖A * siteProj M z‖ ≤ a)
    (g : Λ × Fin M → ℂ) {u : Λ → ℂ} (hu : ∑ x, ‖u x‖ ^ 2 = 1) :
    vnorm (A *ᵥ (orbDiag u *ᵥ g)) ≤ ‖A‖ * √θ + a * √(∑ z, siteSq g z ^ 2) / √θ := by
  classical
  set L : Λ → Prop := fun z => siteSq g z ≤ θ
  set cL : Λ → ℂ := fun z => if L z then u z else 0
  set cH : Λ → ℂ := fun z => if L z then 0 else u z
  have hsplit : orbDiag u *ᵥ g = orbDiag cL *ᵥ g + orbDiag cH *ᵥ g := by
    rw [← Matrix.add_mulVec]
    congr 1
    ext p q
    simp only [orbDiag, Matrix.add_apply, Matrix.diagonal_apply, cL, cH]
    split_ifs <;> simp
  have ha0 : 0 ≤ a := by
    rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨z⟩⟩
    · simp at hu
    · exact (norm_nonneg _).trans (ha z)
  -- the low part
  have hL : vnorm (orbDiag cL *ᵥ g) ≤ √θ := by
    rw [vnorm, nsq_orbDiag_mulVec]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ z, ‖cL z‖ ^ 2 * siteSq g z ≤ ∑ z, ‖u z‖ ^ 2 * θ := Finset.sum_le_sum fun z _ => by
          by_cases hz : L z
          · simp only [cL, hz, ite_true]
            exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
          · simp only [cL, hz, ite_false, norm_zero]
            nlinarith [mul_nonneg (sq_nonneg ‖u z‖) hθ.le, siteSq_nonneg g z]
      _ = θ := by rw [← Finset.sum_mul, hu, one_mul]
  -- the high part, site by site
  have hH : vnorm (A *ᵥ (orbDiag cH *ᵥ g)) ≤ a * √(∑ z, siteSq g z ^ 2) / √θ := by
    have hdec : A *ᵥ (orbDiag cH *ᵥ g) = ∑ z, cH z • ((A * siteProj M z) *ᵥ (siteProj M z *ᵥ g)) := by
      rw [orbDiag_eq_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        show (siteProj M z * siteProj M z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = siteProj M z from by
          simp only [siteProj, Matrix.diagonal_mul_diagonal]
          congr 1
          funext p
          split_ifs <;> simp]
    have h1 : ∀ z, vnorm (cH z • ((A * siteProj M z) *ᵥ (siteProj M z *ᵥ g))) ≤ ‖cH z‖ * (a * √(siteSq g z)) := by
      intro z
      rw [vnorm_smul]
      refine mul_le_mul_of_nonneg_left ((vnorm_mulVec_le _ _).trans ?_) (norm_nonneg _)
      rw [vnorm, siteSq_siteProj]
      exact mul_le_mul_of_nonneg_right (ha z) (Real.sqrt_nonneg _)
    rw [hdec]
    refine (vnorm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => h1 z).trans ?_)
    have h2 : ∑ z, ‖cH z‖ * (a * √(siteSq g z)) = a * ∑ z, ‖cH z‖ * √(siteSq g z) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha0
    have hcH : ∑ z, ‖cH z‖ ^ 2 ≤ 1 := by
      rw [← hu]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : L z
      · simp only [cH, hz, ite_true, norm_zero]; nlinarith [sq_nonneg ‖u z‖]
      · simp only [cH, hz, ite_false, le_refl]
    have hp : ∑ z, (if L z then 0 else siteSq g z) ≤ (∑ z, siteSq g z ^ 2) / θ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : L z
      · simp only [hz, ite_true]; positivity
      · simp only [hz, ite_false]
        rw [le_div_iff₀ hθ, sq]
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hz)) (siteSq_nonneg g z)
    have hite : ∀ z, 0 ≤ (if L z then 0 else siteSq g z) := fun z => by
      split_ifs
      · exact le_rfl
      · exact siteSq_nonneg g z
    have e1 : ∑ z, ‖cH z‖ * √(siteSq g z) = ∑ z, ‖cH z‖ * √(if L z then 0 else siteSq g z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : L z <;> simp [cH, hz]
    have e2 : ∑ z, √(if L z then 0 else siteSq g z) ^ 2 = ∑ z, (if L z then 0 else siteSq g z) :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hite z)
    rw [e1]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [e2]
    calc √(∑ z, ‖cH z‖ ^ 2) * √(∑ z, (if L z then 0 else siteSq g z)) ≤ 1 * √((∑ z, siteSq g z ^ 2) / θ) := by
          refine mul_le_mul ?_ (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _) zero_le_one
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hcH
      _ = √(∑ z, siteSq g z ^ 2) / √θ := by rw [one_mul, Real.sqrt_div' _ hθ.le]
  rw [hsplit, Matrix.mulVec_add]
  refine (vnorm_add_le _ _).trans (add_le_add ((vnorm_mulVec_le _ _).trans ?_) hH)
  exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)

end QD.RowsEvolution
