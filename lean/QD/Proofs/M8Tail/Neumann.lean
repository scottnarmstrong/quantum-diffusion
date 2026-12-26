module

public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Positive Neumann series and the split of the continuation (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "the Neumann series is positive since `(1 - s₁)X_{s₁}S Im g_{s₁} ≤ Im g_{s₁}`". Step 2: the identity
(13.25), `X̄_{s'} = ∑_{i<m} 𝒫^i X_{s₁} + 𝒫^m X̄_{s'}` with `𝒫 = (s' - s₁)X_{s₁}S`. Step 3: the row sums of the
continuation inverse are at most `(1 - s₁)/(1 - s')` times the weight, "by summing the positive series with ratio
`(s' - s₁)/(1 - s₁)` in the norm weighted by `Im g_{s₁}`".

Entries are complex numbers compared in `ComplexOrder` (`0 ≤ z` iff `z` is a nonnegative real), as the entries of
`X⁺ = 𝒳(G, G^*)` are.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(1 - P)⁻¹ = ∑_{i<m} P^i + P^m (1 - P)⁻¹`. -/
lemma inv_one_sub_split {P : Matrix ι ι ℂ} (hP : IsUnit (1 - P)) (m : ℕ) :
    (1 - P)⁻¹ = ∑ i ∈ Finset.range m, P ^ i + P ^ m * (1 - P)⁻¹ := by
  have h1 : (1 - P) * (1 - P)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)
  have h2 : (1 - P)⁻¹ = 1 + P * (1 - P)⁻¹ := by
    calc (1 - P)⁻¹ = (1 - P) * (1 - P)⁻¹ + P * (1 - P)⁻¹ := by rw [sub_mul, sub_add_cancel, one_mul]
      _ = 1 + P * (1 - P)⁻¹ := by rw [h1]
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    conv_lhs => rw [h2]
    rw [mul_add, mul_one, pow_succ, Matrix.mul_assoc]

/-- (13.25): the continuation `X̄ = (1 - 𝒫)⁻¹X` with `𝒫 = δXS` is `∑_{i<m} 𝒫^iX + 𝒫^mX̄`. -/
lemma continuation_split (S : Matrix ι ι ℝ) (δ : ℝ) (X : Matrix ι ι ℂ)
    (hP : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (m : ℕ) :
    continuation S δ X = ∑ i ∈ Finset.range m, ((δ : ℂ) • (X * cplx S)) ^ i * X +
      ((δ : ℂ) • (X * cplx S)) ^ m * continuation S δ X := by
  unfold continuation
  conv_lhs => rw [inv_one_sub_split hP m]
  rw [add_mul, Finset.sum_mul, Matrix.mul_assoc]

/-- The Ward identity moves along the continuation: if `X(c + τ₁ S v) = v`, then the continuation over `δ` satisfies
`X̄(c + (τ₁ - δ) S v) = v` (proof of Lemma 13.9, "by multiplication of the continuation formula"). -/
lemma continuation_ward (S : Matrix ι ι ℝ) (δ τ₁ : ℝ) (X : Matrix ι ι ℂ) (c v : ι → ℂ)
    (hP : IsUnit (1 - (δ : ℂ) • (X * cplx S))) (hX : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) :
    continuation S δ X *ᵥ (c + ((τ₁ - δ : ℝ) : ℂ) • (cplx S *ᵥ v)) = v := by
  have e : X *ᵥ (c + ((τ₁ - δ : ℝ) : ℂ) • (cplx S *ᵥ v)) = (1 - (δ : ℂ) • (X * cplx S)) *ᵥ v := by
    have hsplit : c + ((τ₁ - δ : ℝ) : ℂ) • (cplx S *ᵥ v) =
        (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) - (δ : ℂ) • (cplx S *ᵥ v) := by
      push_cast
      rw [sub_smul]
      abel
    rw [hsplit, Matrix.mulVec_sub, hX, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  unfold continuation
  rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP), Matrix.one_mulVec]

/-! ### Nonnegative matrices -/

/-- A matrix with nonnegative real entries. -/
def IsNonneg (A : Matrix ι ι ℂ) : Prop :=
  ∀ x y, 0 ≤ A x y

omit [DecidableEq ι] in
lemma isNonneg_mul {A B : Matrix ι ι ℂ} (hA : IsNonneg A) (hB : IsNonneg B) : IsNonneg (A * B) :=
  fun x y => Finset.sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

lemma isNonneg_pow {A : Matrix ι ι ℂ} (hA : IsNonneg A) (k : ℕ) : IsNonneg (A ^ k) := by
  induction k with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    rw [pow_succ]
    exact isNonneg_mul ih hA

omit [DecidableEq ι] in
lemma mulVec_mono {A : Matrix ι ι ℂ} (hA : IsNonneg A) {u w : ι → ℂ} (huw : u ≤ w) : A *ᵥ u ≤ A *ᵥ w :=
  fun x => Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (huw y) (hA x y)

omit [DecidableEq ι] in
lemma mulVec_nonneg {A : Matrix ι ι ℂ} (hA : IsNonneg A) {u : ι → ℂ} (hu : 0 ≤ u) : 0 ≤ A *ᵥ u := by
  have h := mulVec_mono hA hu
  rwa [Matrix.mulVec_zero] at h

/-- `A v ≤ θ v` gives `A^k v ≤ θ^k v`. -/
lemma pow_mulVec_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hv : A *ᵥ v ≤ (θ : ℂ) • v) (k : ℕ) : A ^ k *ᵥ v ≤ ((θ ^ k : ℝ) : ℂ) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    refine (mulVec_mono hA ih).trans ?_
    rw [Matrix.mulVec_smul, pow_succ θ k, Complex.ofReal_mul, mul_smul]
    intro x
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv x) (Complex.zero_le_real.2 (pow_nonneg hθ k))

lemma re_eq_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  obtain ⟨-, him⟩ := Complex.nonneg_iff.1 hz
  exact Complex.ext (by simp) (by simp [← him])

lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  conv_lhs => rw [← re_eq_of_nonneg hz]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Complex.nonneg_iff.1 hz).1]

omit [DecidableEq ι] in
/-- An entry of a nonnegative matrix is bounded by the weighted row: `A_{xy} v_y ≤ (Av)_x`. -/
lemma entry_mul_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} (hv : 0 ≤ v) (x y : ι) :
    A x y * v y ≤ (A *ᵥ v) x :=
  Finset.single_le_sum (f := fun z => A x z * v z) (fun z _ => mul_nonneg (hA x z) (hv z)) (Finset.mem_univ y)

/-- The powers of a nonnegative matrix with `Av ≤ θv`, `v > 0`, `θ < 1`, tend to zero. -/
lemma tendsto_pow_zero {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} (hv : ∀ x, 0 < v x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hAv : A *ᵥ v ≤ (θ : ℂ) • v) : Tendsto (fun k => A ^ k) atTop (𝓝 0) := by
  have hv0 : 0 ≤ v := fun x => (hv x).le
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  have hvy : 0 < (v y).re := (Complex.lt_def.1 (hv y)).1
  have hb : ∀ k, ‖(A ^ k) x y‖ ≤ θ ^ k * ((v x).re / (v y).re) := by
    intro k
    have h1 := (entry_mul_le (isNonneg_pow hA k) hv0 x y).trans (pow_mulVec_le hA hθ hAv k x)
    have h2 := (Complex.le_def.1 h1).1
    rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re, ← re_eq_of_nonneg (hv0 y)] at h2
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h2
    rw [norm_eq_re_of_nonneg (isNonneg_pow hA k x y), ← mul_div_assoc, le_div_iff₀ hvy]
    exact h2
  refine squeeze_zero_norm hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ1).mul_const ((v x).re / (v y).re)

/-- The inverse `(1 - A)⁻¹` of a nonnegative `A` with `Av ≤ θv` (`v > 0`, `θ < 1`) is nonnegative. -/
lemma inv_one_sub_nonneg {A : Matrix ι ι ℂ} (hA : IsNonneg A) (hU : IsUnit (1 - A)) {v : ι → ℂ}
    (hv : ∀ x, 0 < v x) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hAv : A *ᵥ v ≤ (θ : ℂ) • v) :
    IsNonneg (1 - A)⁻¹ := by
  intro x y
  have ht : Tendsto (fun m => (1 - A)⁻¹ - A ^ m * (1 - A)⁻¹) atTop (𝓝 ((1 - A)⁻¹ - 0 * (1 - A)⁻¹)) :=
    tendsto_const_nhds.sub ((tendsto_pow_zero hA hv hθ hθ1 hAv).mul_const _)
  rw [zero_mul, sub_zero] at ht
  have hte := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht x) y
  refine ge_of_tendsto hte (Eventually.of_forall fun m => ?_)
  have e : (1 - A)⁻¹ - A ^ m * (1 - A)⁻¹ = ∑ i ∈ Finset.range m, A ^ i :=
    sub_eq_iff_eq_add.2 (inv_one_sub_split hU m)
  change 0 ≤ ((1 - A)⁻¹ - A ^ m * (1 - A)⁻¹) x y
  rw [e, Matrix.sum_apply]
  exact Finset.sum_nonneg fun i _ => isNonneg_pow hA i x y

/-- `(1 - A)⁻¹ v ≤ (1 - θ)⁻¹ v` for a nonnegative `A` with `Av ≤ θv` (`v > 0`, `θ < 1`). -/
lemma inv_one_sub_mulVec_le {A : Matrix ι ι ℂ} (hA : IsNonneg A) (hU : IsUnit (1 - A)) {v : ι → ℂ}
    (hv : ∀ x, 0 < v x) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hAv : A *ᵥ v ≤ (θ : ℂ) • v) :
    (1 - A)⁻¹ *ᵥ v ≤ (((1 - θ)⁻¹ : ℝ) : ℂ) • v := by
  intro x
  have ht : Tendsto (fun m => (1 - A)⁻¹ - A ^ m * (1 - A)⁻¹) atTop (𝓝 ((1 - A)⁻¹ - 0 * (1 - A)⁻¹)) :=
    tendsto_const_nhds.sub ((tendsto_pow_zero hA hv hθ hθ1 hAv).mul_const _)
  rw [zero_mul, sub_zero] at ht
  have hc : Continuous fun B : Matrix ι ι ℂ => B *ᵥ v := continuous_id.matrix_mulVec continuous_const
  have hte := tendsto_pi_nhds.1 ((hc.tendsto _).comp ht) x
  refine le_of_tendsto hte (Eventually.of_forall fun m => ?_)
  have e : (1 - A)⁻¹ - A ^ m * (1 - A)⁻¹ = ∑ i ∈ Finset.range m, A ^ i :=
    sub_eq_iff_eq_add.2 (inv_one_sub_split hU m)
  change (((1 - A)⁻¹ - A ^ m * (1 - A)⁻¹) *ᵥ v) x ≤ _
  rw [e, Matrix.sum_mulVec, Finset.sum_apply]
  have hv0 : ∀ z, 0 ≤ v z := fun z => (hv z).le
  have hsum : ∑ i ∈ Finset.range m, (A ^ i *ᵥ v) x ≤ ∑ i ∈ Finset.range m, ((θ ^ i : ℝ) : ℂ) * v x :=
    Finset.sum_le_sum fun i _ => pow_mulVec_le hA hθ hAv i x
  refine hsum.trans ?_
  rw [← Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hv0 x)
  rw [← Complex.ofReal_sum, Complex.real_le_real]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hθ hθ1
  rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h

end QD.M8Tail
