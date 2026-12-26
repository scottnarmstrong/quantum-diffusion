module

public import QD.Proofs.Inputchange.Conj
public import QD.Proofs.Inputchange.Fixed
public import QD.Defs.Setting.Lengths
public import QD.Lib.BlockDecay

/-!
# Proposition 12.3: the base bounds at an old solution (Step 0)

"Impose temporarily `‖H'‖ ≤ J`, `‖G‖ ≤ J³`, `‖τX⁺⁺S‖ ≤ 1/2` … Initially all bounds are strict. Indeed the matrix Ward identity
gives `‖G‖ ≤ RJ²`, and the bulk bound for `K⁺⁺` and the initial distance give `‖τX⁺⁺S‖ ≤ CJ^{-2} + μ₀`."

`R = J^{ν₀} ≤ J`, so an old solution satisfies (`Old`): `H` Hermitian of range one with `‖H‖ ≤ J`, `Im g ≥ J⁻¹` and
`‖τX⁺⁺S‖ ≤ 1/4`. Then (`Old.base`) with `τ = J^{-2}`:
* `‖G‖ ≤ J³` (`QD.Lib.BlockDecay.norm_shifted_le`, the weight `Im z + τ S Im g ≥ J^{-3}`);
* `‖𝓘‖ ≤ 2` for `𝓘 = (1 - τX⁺⁺S)⁻¹`;
* with the slope `κ = J^{-9}` and the radius `r = ⌈J^{11}⌉`, `|𝓘_{xy}| ≤ 4e^{-κ|x-y|_∞}` and the absolute row sums of `𝓘` are at
  most `4((2r+1)³ + 1)` (`Conj.lean`), since `|Λ| e^{-κ r} ≤ e^{3J - J²} ≤ 1`.
This is the `Base` of the perturbation (`Fixed.exists_perturbed`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The facts about the walk used throughout. -/
structure WalkFacts (S : Matrix Λ Λ ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  row : ∀ x, ∑ y, S x y = 1
  col : ∀ y, ∑ x, S x y = 1
  symm : ∀ x y, S x y = S y x
  range : ∀ x y, S x y ≠ 0 → supDist x.1 y.1 ≤ 1
  norm : ‖cplx S‖ ≤ 1

lemma walkFacts_walkMatrix {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    WalkFacts (walkMatrix c Λ) := by
  have hsymm := QD.Lib.Walk.walkMatrix_symm (cf := c) (Λ := Λ)
  have hrow := QD.Lib.Walk.walkMatrix_row_sum (cf := c) (Λ := Λ)
  have hnn := QD.Lib.Walk.walkMatrix_nonneg hc hdeg (Λ := Λ)
  refine ⟨hnn, hrow, fun y => ?_, hsymm, fun x y h => QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y h,
    QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ hsymm hnn hrow⟩
  rw [← hrow y]
  exact Finset.sum_congr rfl fun x _ => hsymm x y

lemma one_sub_timeOf (J : ℝ) : 1 - timeOf J = tauOf J := by
  rw [timeOf, tauOf]
  ring

lemma tauOf_eq {J : ℝ} (hJ : 0 < J) : tauOf J = (J ^ 2)⁻¹ := by
  rw [tauOf, Real.rpow_neg hJ.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

lemma tauOf_pos {J : ℝ} (hJ : 0 < J) : 0 < tauOf J := by
  rw [tauOf_eq hJ]
  positivity

lemma tauOf_le_one {J : ℝ} (hJ : 1 ≤ J) : tauOf J ≤ 1 := by
  rw [tauOf_eq (by linarith)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hJ)

lemma timeOf_le_one (J : ℝ) (hJ : 0 < J) : timeOf J ≤ 1 := by
  have := tauOf_pos hJ
  rw [← one_sub_timeOf] at this
  linarith

/-- The facts at an old solution used by the perturbation, with `R` replaced by `J`. -/
structure Old (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (J : ℝ) (z : ℂ) (g : Λ → ℂ) : Prop where
  herm : H.IsHermitian
  range : IsRangeOne H
  normH : ‖H‖ ≤ J
  sol : SolvesShifted H S (timeOf J) z g
  im_z : 0 ≤ z.im
  im_g : ∀ x, (2 * J)⁻¹ ≤ (g x).im
  jacS : ‖((1 - timeOf J : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g) * cplx S)‖ ≤ 1 / 2

/-- The resolvent at an old solution: `‖G‖ ≤ 2J³`. -/
lemma Old.norm_res_le {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 1 ≤ J) : ‖shiftedResolvent H S (timeOf J) z g‖ ≤ 2 * J ^ 3 := by
  have hJ0 : 0 < J := by linarith
  have hδ : 0 < (2 * J ^ 3)⁻¹ := by positivity
  have := QD.Lib.BlockDecay.norm_shifted_le h.herm S (timeOf J) z g h.sol.1 hδ fun x => ?_
  · rwa [inv_inv] at this
  have hSg : (2 * J)⁻¹ ≤ (S *ᵥ fun y => (g y).im) x := by
    calc (2 * J)⁻¹ = ∑ y, S x y * (2 * J)⁻¹ := by rw [← Finset.sum_mul, hS.row x, one_mul]
      _ ≤ ∑ y, S x y * (g y).im := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h.im_g y) (hS.nonneg x y)
      _ = (S *ᵥ fun y => (g y).im) x := rfl
  rw [one_sub_timeOf, tauOf_eq hJ0]
  have e : (2 * J ^ 3)⁻¹ = (J ^ 2)⁻¹ * (2 * J)⁻¹ := by field_simp
  rw [e]
  have := h.im_z
  nlinarith [mul_le_mul_of_nonneg_left hSg (by positivity : (0 : ℝ) ≤ (J ^ 2)⁻¹)]

/-- The inverse Jacobian at an old solution: invertible with norm at most `2`. -/
lemma Old.jac {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) :
    IsUnit (1 - ((1 - timeOf J : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g) * cplx S)) ∧
    ‖(1 - ((1 - timeOf J : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S (timeOf J) z g) (shiftedResolvent H S (timeOf J) z g) * cplx S))⁻¹‖ ≤ 2 := by
  have h1 := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) h.jacS (by rw [norm_one]; norm_num)
  rw [one_smul, norm_one] at h1
  exact ⟨h1.1, h1.2.trans_eq (by norm_num)⟩

/-- `|Λ| e^{-κ r} ≤ 1` once `κ r ≥ 3J` and `|Λ| ≤ e^{3J}`. -/
lemma card_mul_exp_le {κ J : ℝ} {r : ℕ} (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) (hr : 3 * J ≤ κ * r) :
    (Fintype.card Λ : ℝ) * Real.exp (-(κ * r)) ≤ 1 := by
  calc (Fintype.card Λ : ℝ) * Real.exp (-(κ * r)) ≤ Real.exp (3 * J) * Real.exp (-(κ * r)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (3 * J - κ * r) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

/-- The radius of the row sums: `r = ⌈J^{11}⌉`. -/
noncomputable def radius (J : ℝ) : ℕ := ⌈J ^ 11⌉₊

/-- The bound of the absolute row sums of the inverse Jacobian. -/
noncomputable def rowBound (J : ℝ) : ℝ := 4 * ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + 1)

lemma rowBound_nonneg (J : ℝ) : 0 ≤ rowBound J := by
  rw [rowBound]
  positivity

lemma le_radius (J : ℝ) : J ^ 11 ≤ radius J := Nat.le_ceil _

lemma rowBound_eq (J : ℝ) : rowBound J = 4 * ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + 1) := by
  rw [rowBound]

/-- The numerical conditions on `J` for the conjugation at the slope `κ = J^{-9}`. -/
lemma conj_numbers {J : ℝ} (hJ : 4000 ≤ J) :
    (J ^ 9)⁻¹ ≤ 1 ∧ 4 * (J ^ 9)⁻¹ * (2 * J) ≤ 1 / (2 * (2 * J ^ 3)) ∧
      (J ^ 2)⁻¹ * ((J ^ 9)⁻¹ * (40 * (2 * J) * (2 * J ^ 3) ^ 3 + 4 * (2 * J ^ 3) ^ 2)) ≤ 1 / (2 * 2) ∧
      3 * J ≤ (J ^ 9)⁻¹ * radius J := by
  have hJ0 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4000) hJ 5
  refine ⟨inv_le_one_of_one_le₀ (one_le_pow₀ hJ1), ?_, ?_, ?_⟩
  · rw [show 4 * (J ^ 9)⁻¹ * (2 * J) = 8 * (J ^ 8)⁻¹ by field_simp; ring, le_div_iff₀ (by positivity),
      show 8 * (J ^ 8)⁻¹ * (2 * (2 * J ^ 3)) = 32 * (J ^ 5)⁻¹ by field_simp; ring, mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have e : (J ^ 2)⁻¹ * ((J ^ 9)⁻¹ * (40 * (2 * J) * (2 * J ^ 3) ^ 3 + 4 * (2 * J ^ 3) ^ 2)) =
        640 / J + 16 * (J ^ 5)⁻¹ := by
      field_simp
      ring
    rw [e]
    have h1 : 640 / J ≤ 1 / 5 := by rw [div_le_iff₀ hJ0]; linarith
    have h2 : 16 * (J ^ 5)⁻¹ ≤ 1 / 20 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hr : J ^ 11 ≤ radius J := Nat.le_ceil _
    calc 3 * J ≤ J ^ 2 := by nlinarith
      _ = (J ^ 9)⁻¹ * J ^ 11 := by field_simp
      _ ≤ (J ^ 9)⁻¹ * radius J := mul_le_mul_of_nonneg_left hr (by positivity)

/-- **The base bounds at an old solution.** -/
theorem Old.base (hM : 0 < M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {J : ℝ} {z : ℂ} {g : Λ → ℂ}
    (h : Old H S J z g) (hS : WalkFacts S) (hJ : 4000 ≤ J) (hcard : (Fintype.card Λ : ℝ) ≤ Real.exp (3 * J)) :
    Base H S (timeOf J) z g (2 * J ^ 3) (rowBound J) ∧
      ∀ x y, ‖(1 - ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) z g)
        (shiftedResolvent H S (timeOf J) z g) * cplx S))⁻¹ x y‖ ≤ 4 * Real.exp (-((J ^ 9)⁻¹ * supDist x.1 y.1)) := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨n1, n2, n3, n4⟩ := conj_numbers hJ
  have hres := h.norm_res_le hS (by linarith)
  have hcd : ConjData (shiftedArg H S (timeOf J) z g) ((J ^ 9)⁻¹) (2 * J) (2 * J ^ 3) :=
    ⟨isRangeOne_shiftedArg h.range S _ z g, h.sol.1, by positivity, n1, by positivity,
      by rw [offPart_shiftedArg]; exact (norm_offPart_le H).trans (by linarith [h.normH]), hres, n2⟩
  obtain ⟨hJu, hJn⟩ := h.jac
  have hτ : 0 ≤ 1 - timeOf J := by rw [one_sub_timeOf]; exact (tauOf_pos hJ0).le
  have hdef : (1 - timeOf J) * ((J ^ 9)⁻¹ * (40 * (2 * J) * (2 * J ^ 3) ^ 3 + 4 * (2 * J ^ 3) ^ 2)) ≤
      1 / (2 * 2) := by
    rw [one_sub_timeOf, tauOf_eq hJ0]
    exact n3
  obtain ⟨hent, hrow⟩ := hcd.jac_rows_le hM hS.range hS.norm hτ (by norm_num) hJu hJn hdef (radius J)
  refine ⟨⟨h.sol.1, h.sol.2, hres, hJu, fun x => (hrow x).trans ?_⟩, fun x y => (hent x y).trans_eq (by ring)⟩
  rw [rowBound]
  have := card_mul_exp_le hcard n4
  nlinarith

/-- The row bound is a fixed power of `J`. -/
lemma rowBound_le {J : ℝ} (hJ : 4000 ≤ J) : rowBound J ≤ J ^ 35 := by
  have hJ1 : 1 ≤ J := by linarith
  have hr : (radius J : ℝ) ≤ J ^ 11 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h11 : 1 ≤ J ^ 11 := one_le_pow₀ hJ1
  have h2 : ((2 * radius J + 1 : ℕ) : ℝ) ≤ 5 * J ^ 11 := by push_cast; linarith
  have h3 : (((2 * radius J + 1) ^ 3 : ℕ) : ℝ) ≤ 125 * J ^ 33 := by
    push_cast
    have := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2 : ((2 * (radius J : ℝ) + 1)) ≤ 5 * J ^ 11) 3
    calc (2 * (radius J : ℝ) + 1) ^ 3 ≤ (5 * J ^ 11) ^ 3 := this
      _ = 125 * J ^ 33 := by ring
  have h33 : 1 ≤ J ^ 33 := one_le_pow₀ hJ1
  have hJ2 : 504 ≤ J ^ 2 := by nlinarith
  calc rowBound J = 4 * ((((2 * radius J + 1) ^ 3 : ℕ) : ℝ) + 1) := rfl
    _ ≤ 4 * (125 * J ^ 33 + J ^ 33) := by linarith
    _ = 504 * J ^ 33 := by ring
    _ ≤ J ^ 2 * J ^ 33 := mul_le_mul_of_nonneg_right hJ2 (by positivity)
    _ = J ^ 35 := by ring

end QD.Inputchange
