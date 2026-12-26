module

public import QD.Lib.Walk
public import QD.Defs.M1.Shifted
public import QD.Defs.Model.Semicircle
public import QD.Lib.Semicircle

/-!
# Proposition 11.1: the bulk bound for equal signs and `‖τX⁺⁺S‖ ≤ 1/2`

§11.2 ((11.9)): "Since the bulk bound for equal signs gives `‖K⁺⁺_s‖ ≤ C`, ...
`‖τX⁺⁺_sS‖ ≤ CJ^{-2} + ε₂ < 1/2`. For the bulk bound, the arguments of the two upper semicircle transforms stay in a compact
subinterval of `(0, π)` and the spectrum of `S` lies in `[0, 1]`." For a root `m` of the semicircle equation with `|m| ≤ 1` and
`(Im m)² ≥ c`, the value `λ = m⁻²` keeps the distance `1/2 + c` from `1/2`; with `S = (1 + B)/2`, `‖B‖ ≤ 1`, this gives
`‖(λ - sS)⁻¹‖ ≤ c⁻¹` for `s ∈ [0, 1]`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Propagation

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The margin of `λ = m⁻²` from the disc of the walk**: `|m⁻² - 1/2| ≥ 1/2 + c` when `|m| ≤ 1`, `(Im m)² ≥ c` and
`0 < c ≤ 1/16`. -/
lemma half_add_le_norm_lam {m : ℂ} {c : ℝ} (hm : ‖m‖ ≤ 1) (hc0 : 0 < c) (hc : c ≤ 1 / 16) (him : c ≤ m.im ^ 2) :
    1 / 2 + c ≤ ‖(m * m)⁻¹ - 1 / 2‖ := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at him
    linarith
  have hw0 : m * m ≠ 0 := mul_ne_zero hm0 hm0
  have e : (m * m)⁻¹ - 1 / 2 = (2 - m * m) / (2 * (m * m)) := by field_simp
  have hp : m.re ^ 2 + m.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm m
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg m]
  have hpos : 0 < ‖(2 : ℂ) * (m * m)‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hw0)
  rw [e, norm_div, le_div_iff₀ hpos]
  -- compare squares
  have hsq : ((1 / 2 + c) * ‖(2 : ℂ) * (m * m)‖) ^ 2 ≤ ‖(2 : ℂ) - m * m‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
    set x := m.re
    set y := m.im
    set p := x ^ 2 + y ^ 2
    have hp0 : 0 ≤ p := by positivity
    have key : (2 - (x * x - y * y)) * (2 - (x * x - y * y)) + (0 - (x * y + y * x)) * (0 - (x * y + y * x)) =
        4 - 4 * x ^ 2 + 4 * y ^ 2 + p ^ 2 := by simp only [p]; ring
    have key2 : (2 * (x * x - y * y) - 0 * (x * y + y * x)) * (2 * (x * x - y * y) - 0 * (x * y + y * x)) +
        (2 * (x * y + y * x) + 0 * (x * x - y * y)) * (2 * (x * y + y * x) + 0 * (x * x - y * y)) = 4 * p ^ 2 := by
      simp only [p]; ring
    rw [key, key2]
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- **The bulk bound**: `‖(λ - sS)⁻¹‖ ≤ δ⁻¹` (and invertibility) for `S = (1 + B)/2`, `‖B‖ ≤ 1`, `s ∈ [0, 1]` and
`|λ - 1/2| ≥ 1/2 + δ`. -/
lemma isUnit_and_norm_resolvent_le {S B : Matrix σ σ ℂ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1) {lam : ℂ}
    {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖lam - 1 / 2‖) :
    IsUnit (lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S) ∧ ‖(lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S)⁻¹‖ ≤ δ⁻¹ := by
  set a : ℂ := lam - (s / 2 : ℝ)
  have hsplit : lam • (1 : Matrix σ σ ℂ) - (s : ℂ) • S = a • (1 : Matrix σ σ ℂ) - ((s / 2 : ℝ) : ℂ) • B := by
    rw [hSB]
    simp only [a]
    push_cast
    module
  have hA : ‖((s / 2 : ℝ) : ℂ) • B‖ ≤ s / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hB
  have ha : s / 2 + δ ≤ ‖a‖ := by
    have e : a = (lam - 1 / 2) + (((1 - s) / 2 : ℝ) : ℂ) := by simp only [a]; push_cast; ring
    have h := norm_sub_norm_le (lam - 1 / 2) (-(((1 - s) / 2 : ℝ) : ℂ))
    rw [sub_neg_eq_add, ← e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    linarith
  obtain ⟨hu, hn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := a) hA (by linarith)
  rw [hsplit]
  exact ⟨hu, hn.trans (inv_anti₀ hδ (by linarith))⟩

/-- **(11.9), second part**: `‖τX⁺⁺S‖ ≤ 1/2` from `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²`, `‖K⁺⁺‖ ≤ κ`, `τh² ≤ 1`,
`‖S‖ ≤ 1` and `τκ + ε₂ ≤ 1/2`. -/
lemma matOpNorm_smul_mul_le_half {S : Matrix σ σ ℂ} (hS : ‖S‖ ≤ 1) {τ h ε₂ κ : ℝ} (hτ : 0 ≤ τ) (hτh : τ * h ^ 2 ≤ 1)
    (hε : 0 ≤ ε₂) {X K : Matrix σ σ ℂ} (hK : ‖K‖ ≤ κ) (hX : matOpNorm (X - K) ≤ ε₂ * h ^ 2)
    (hsmall : τ * κ + ε₂ ≤ 1 / 2) : matOpNorm (((τ : ℝ) : ℂ) • (X * S)) ≤ 1 / 2 := by
  change ‖((τ : ℝ) : ℂ) • (X * S)‖ ≤ 1 / 2
  change ‖X - K‖ ≤ ε₂ * h ^ 2 at hX
  have hXn : ‖X‖ ≤ κ + ε₂ * h ^ 2 := by
    calc ‖X‖ = ‖K + (X - K)‖ := by rw [add_sub_cancel]
      _ ≤ ‖K‖ + ‖X - K‖ := norm_add_le _ _
      _ ≤ κ + ε₂ * h ^ 2 := add_le_add hK hX
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
  calc τ * ‖X * S‖ ≤ τ * (‖X‖ * ‖S‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) hτ
    _ ≤ τ * ((κ + ε₂ * h ^ 2) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hXn hS (norm_nonneg _) ?_) hτ
        exact (norm_nonneg _).trans hXn
    _ = τ * κ + ε₂ * (τ * h ^ 2) := by ring
    _ ≤ τ * κ + ε₂ * 1 := by gcongr
    _ ≤ 1 / 2 := by linarith

/-- **The bulk margin of the semicircle value**: for `z = E + iη` with `|E| ≤ A < 2` and `0 ≤ η ≤ 1`, the value
`m = msc(z)` (the boundary value at `η = 0`) has `|m| ≤ 1` and `(Im m)² ≥ (4 - A²)/64`. -/
lemma msc_bulk {z : ℂ} {A : ℝ} (hA : A < 2) (hE : |z.re| ≤ A) (hη : 0 ≤ z.im) (hη1 : z.im ≤ 1) :
    ‖(if 0 < z.im then scStieltjes z else mscBoundary z.re)‖ ≤ 1 ∧
      (4 - A ^ 2) / 64 ≤ (if 0 < z.im then scStieltjes z else mscBoundary z.re).im ^ 2 := by
  obtain ⟨hroot, hsign, hm0, -⟩ := QD.Lib.Semicircle.param_root (E := z.re) (η := z.im) (hE.trans_lt hA) hη true z
    (if 0 < z.im then scStieltjes z else mscBoundary z.re) (by simp) (by simp)
  obtain ⟨h1, -, h3⟩ := QD.Lib.Semicircle.root_bounds hroot hE hA (by rw [abs_of_nonneg hη]; exact hη1) hsign hm0
  exact ⟨h1, h3⟩

end QD.Propagation
