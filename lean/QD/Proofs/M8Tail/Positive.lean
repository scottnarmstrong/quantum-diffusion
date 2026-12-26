module

public import QD.Proofs.M8Tail.Neumann

/-!
# The positive continuation from a Ward pair (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "Its entries are nonnegative and its row and column sums are bounded by `R⁴h(s)²`. Indeed, the Neumann
series is positive since `(1 - s₁)X_{s₁}S Im g_{s₁} ≤ Im g_{s₁}`, and the two Ward identities hold with `Im g_{s₁}` at the new
remaining time by multiplication of the continuation formula."

For a nonnegative `X` with the Ward identity `X(c + τ₁Sv) = v` (`c ≥ 0`, `v > 0`, `S ≥ 0`) and `0 ≤ δ < τ₁`, the matrix
`𝒫 = δXS` satisfies `𝒫v ≤ (δ/τ₁)v`; so `1 - 𝒫` is invertible, `(1 - 𝒫)⁻¹ ≥ 0` with `(1 - 𝒫)⁻¹v ≤ τ₁/(τ₁ - δ) v`, the
continuation `X̄ = (1 - 𝒫)⁻¹X` is nonnegative, and `X̄(c + (τ₁ - δ)Sv) = v` bounds its row sums.
-/

@[expose] public section

open Filter Topology
open scoped Matrix ComplexOrder

namespace QD.M8Tail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `1 - A` is invertible for a nonnegative `A` with `Av ≤ θv`, `v > 0`, `θ < 1`: a vector with `u = Au` is `A^m u → 0`. -/
lemma isUnit_one_sub {A : Matrix ι ι ℂ} (hA : IsNonneg A) {v : ι → ℂ} (hv : ∀ x, 0 < v x) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hAv : A *ᵥ v ≤ (θ : ℂ) • v) : IsUnit (1 - A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  have h0 : (1 - A) *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hfix : ∀ m, A ^ m *ᵥ (u - w) = u - w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : A *ᵥ (u - w) = u - w := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
        exact h0.symm
      rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]
  have hc : Continuous fun B : Matrix ι ι ℂ => B *ᵥ (u - w) := continuous_id.matrix_mulVec continuous_const
  have ht := (hc.tendsto _).comp (tendsto_pow_zero hA hv hθ hθ1 hAv)
  simp only [Function.comp_def, hfix, Matrix.zero_mulVec] at ht
  exact sub_eq_zero.1 (tendsto_const_nhds_iff.1 ht)

omit [Fintype ι] [DecidableEq ι] in
lemma cplx_nonneg {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y) : IsNonneg (cplx S) := by
  intro x y
  simp only [cplx, Matrix.map_apply]
  exact Complex.zero_le_real.2 (hS x y)

omit [DecidableEq ι] in
/-- From the Ward identity `X(c + τ₁Sv) = v` with `X, c ≥ 0`: `XSv ≤ τ₁⁻¹v`. -/
lemma mulVec_S_le {X : Matrix ι ι ℂ} (hX : IsNonneg X) (S : Matrix ι ι ℝ) {c v : ι → ℂ} (hc : 0 ≤ c) {τ₁ : ℝ}
    (hτ : 0 < τ₁) (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) :
    (X * cplx S) *ᵥ v ≤ ((τ₁⁻¹ : ℝ) : ℂ) • v := by
  have hXc : 0 ≤ X *ᵥ c := mulVec_nonneg hX hc
  have e : v = X *ᵥ c + (τ₁ : ℂ) • ((X * cplx S) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hW]
  intro x
  have hτc : ((τ₁⁻¹ : ℝ) : ℂ) * (τ₁ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hτ.ne', Complex.ofReal_one]
  conv_rhs => rw [e]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, ← mul_assoc, hτc, one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hτ.le)) (hXc x))

omit [DecidableEq ι] in
/-- The data of a Ward pair with `𝒫 = δXS`, `0 ≤ δ < τ₁`: `𝒫 ≥ 0` and `𝒫v ≤ (δ/τ₁)v`. -/
lemma step_bounds {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y) {c v : ι → ℂ}
    (hc : 0 ≤ c) {τ₁ δ : ℝ} (hτ : 0 < τ₁) (hδ : 0 ≤ δ) (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) :
    IsNonneg ((δ : ℂ) • (X * cplx S)) ∧ ((δ : ℂ) • (X * cplx S)) *ᵥ v ≤ ((δ / τ₁ : ℝ) : ℂ) • v := by
  have hδc : (0 : ℂ) ≤ (δ : ℂ) := Complex.zero_le_real.2 hδ
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hδc (isNonneg_mul hX (cplx_nonneg hS) x y)
  · have h := mulVec_S_le hX S hc hτ hW x
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
      Complex.ofReal_mul, mul_assoc]
    rw [Pi.smul_apply, smul_eq_mul] at h
    exact mul_le_mul_of_nonneg_left h hδc

/-- The continuation of a nonnegative Ward pair over `0 ≤ δ < τ₁`: the inverse exists and is nonnegative with
`(1 - 𝒫)⁻¹v ≤ τ₁/(τ₁ - δ) v`, the continuation is nonnegative, and it satisfies the Ward identity at `τ₁ - δ`. -/
lemma continuation_pos {X : Matrix ι ι ℂ} (hX : IsNonneg X) {S : Matrix ι ι ℝ} (hS : ∀ x y, 0 ≤ S x y)
    {c v : ι → ℂ} (hc : 0 ≤ c) (hv : ∀ x, 0 < v x) {τ₁ δ : ℝ} (hδ : 0 ≤ δ) (hδτ : δ < τ₁)
    (hW : X *ᵥ (c + (τ₁ : ℂ) • (cplx S *ᵥ v)) = v) :
    let P := (δ : ℂ) • (X * cplx S)
    IsUnit (1 - P) ∧ IsNonneg (1 - P)⁻¹ ∧ (1 - P)⁻¹ *ᵥ v ≤ ((τ₁ / (τ₁ - δ) : ℝ) : ℂ) • v ∧
      IsNonneg (continuation S δ X) ∧
      continuation S δ X *ᵥ (c + ((τ₁ - δ : ℝ) : ℂ) • (cplx S *ᵥ v)) = v := by
  intro P
  have hτ : 0 < τ₁ := hδ.trans_lt hδτ
  obtain ⟨hP, hPv⟩ := step_bounds hX hS hc hτ hδ hW
  have hθ : 0 ≤ δ / τ₁ := div_nonneg hδ hτ.le
  have hθ1 : δ / τ₁ < 1 := (div_lt_one hτ).2 hδτ
  have hU := isUnit_one_sub hP hv hθ hθ1 hPv
  have hN := inv_one_sub_nonneg hP hU hv hθ hθ1 hPv
  have e : (1 - δ / τ₁)⁻¹ = τ₁ / (τ₁ - δ) := by
    rw [one_sub_div hτ.ne', inv_div]
  refine ⟨hU, hN, ?_, ?_, continuation_ward S δ τ₁ X c v hU hW⟩
  · rw [← e]
    exact inv_one_sub_mulVec_le hP hU hv hθ hθ1 hPv
  · unfold continuation
    exact isNonneg_mul hN hX

omit [DecidableEq ι] in
/-- Row sums of a nonnegative `Y` with `Yw = v` and `w ≥ d > 0`: `∑_y Y_{xy} ≤ v_x / d`. -/
lemma rowSum_le {Y : Matrix ι ι ℂ} (hY : IsNonneg Y) {w v : ι → ℂ} (hWv : Y *ᵥ w = v) {d : ℝ} (hd : 0 < d)
    (hw : ∀ y, (d : ℂ) ≤ w y) (x : ι) : (∑ y, Y x y).re ≤ (v x).re / d := by
  have h : (∑ y, Y x y) * (d : ℂ) ≤ v x := by
    rw [← hWv, Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hw y) (hY x y)
  have h2 := (Complex.le_def.1 h).1
  rw [Complex.re_mul_ofReal] at h2
  rwa [le_div_iff₀ hd]

end QD.M8Tail
