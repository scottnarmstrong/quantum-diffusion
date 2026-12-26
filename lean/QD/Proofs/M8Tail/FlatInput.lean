module

public import QD.Lib.BranchRegularity.Branch
public import QD.Defs.M2.Ito
public import QD.Lib.M8TailShared

/-!
# A flat input with an explicit upper solution (the stop at a failed start of a stretch)

On a stretch `[c, T]` the stopped Itô decomposition (`pair_ito`) needs the branch at the start `c` for every sample. On the
`ℱ_c`-event where the start is not live, the input is replaced by the flat input `H = Re z`, stopped at once. Its upper solution
is constant: `g ≡ ia` with `τa² + ηa = 1` (`a = 2/(η + √(η² + 4τ))`), `G = ia`, `X⁺⁺ = -a²`, and `1 - τX⁺⁺S = 1 + τa²S` is
invertible since `S = (1 + B)/2`, `‖B‖ ≤ 1` (`flat_upper`). This replacement changes nothing on the event that matters.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `a = 2/(η + √(η² + 4τ))`, the root of `τa² + ηa = 1`. -/
noncomputable def flatLen (η τ : ℝ) : ℝ :=
  2 / (η + √(η ^ 2 + 4 * τ))

lemma flatLen_spec {η τ : ℝ} (hη : 0 < η) (hτ : 0 ≤ τ) :
    0 < flatLen η τ ∧ τ * flatLen η τ ^ 2 + η * flatLen η τ = 1 := by
  have hs : 0 ≤ √(η ^ 2 + 4 * τ) := Real.sqrt_nonneg _
  have hs2 : √(η ^ 2 + 4 * τ) ^ 2 = η ^ 2 + 4 * τ := Real.sq_sqrt (by positivity)
  have hp : 0 < η + √(η ^ 2 + 4 * τ) := by linarith
  refine ⟨div_pos two_pos hp, ?_⟩
  unfold flatLen
  generalize √(η ^ 2 + 4 * τ) = r at hs hs2 hp
  field_simp
  nlinarith [hs2]

lemma orbDiag_const (c : ℂ) : (orbDiag (fun _ : Λ => c) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = c • 1 := by
  ext p q
  by_cases h : p = q <;> simp [orbDiag, h]

variable {cf : Cond}

/-- **The flat input** `Re z` has the upper solution `g ≡ ia` at every time `t ≤ 1`, with `1 - τX⁺⁺S` invertible. -/
theorem flat_upper (hM : 0 < M) (hcf : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) {z : ℂ} (him : 0 < z.im)
    {t : ℝ} (ht : t ≤ 1) :
    let S := walkMatrix cf Λ
    let g : Λ → ℂ := fun _ => Complex.I * flatLen z.im (1 - t)
    let H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := (z.re : ℂ) • 1
    H.IsHermitian ∧ IsUpperSolution H S t z g ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H S t z g) (shiftedResolvent H S t z g) * cplx S)) := by
  intro S g H
  set a := flatLen z.im (1 - t) with ha
  obtain ⟨ha0, haeq⟩ := flatLen_spec him (sub_nonneg.2 ht)
  have hrow : cplx S *ᵥ g = fun _ => Complex.I * a := by
    funext x
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, g, S]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, QD.Lib.Walk.walkMatrix_row_sum, Complex.ofReal_one, one_mul]
  set w : ℂ := (z.re : ℂ) - z - ((1 - t : ℝ) : ℂ) * (Complex.I * a) with hw
  have harg : shiftedArg H S t z g = w • 1 := by
    rw [shiftedArg, hrow, orbDiag_const, hw, sub_smul, sub_smul, smul_smul]
  have hwa : w * (Complex.I * a) = 1 := by
    have e : (z.re : ℂ) - z = -(Complex.I * z.im) := by
      apply Complex.ext <;> simp
    rw [hw, e]
    have e2 : (-(Complex.I * z.im) - ((1 - t : ℝ) : ℂ) * (Complex.I * a)) * (Complex.I * a) =
        -(Complex.I ^ 2) * (((1 - t) * a ^ 2 + z.im * a : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e2, haeq, Complex.I_sq]
    simp
  have hmul : shiftedArg H S t z g * ((Complex.I * a) • 1) = 1 := by
    rw [harg, smul_mul_smul, mul_one, hwa, one_smul]
  have hG : shiftedResolvent H S t z g = (Complex.I * a) • 1 := Matrix.inv_eq_right_inv hmul
  have hunit : IsUnit (shiftedArg H S t z g) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hmul)
  refine ⟨?_, ⟨him, ⟨hunit, fun x => ?_⟩, fun x => ?_⟩, ?_⟩
  · simp [H, Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · rw [hG]
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    simp only [siteTrace, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g]
    field_simp
    rfl
  · simp [g, ha0.le]
  · rw [hG, QD.Lib.M8TailShared.twoRes_smul_one hM, mul_pow, Complex.I_sq, smul_mul_assoc, one_mul, smul_smul]
    obtain ⟨B, hSB, hB, -, -⟩ := QD.Lib.BranchRegularity.walk_facts (Λ := Λ) hcf hdeg
    have hc0 : 0 ≤ (1 - t) * a ^ 2 := mul_nonneg (sub_nonneg.2 ht) (sq_nonneg a)
    have e1 : ((1 - t : ℝ) : ℂ) * (-1 * (a : ℂ) ^ 2) = -(((1 - t) * a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1]
    set c : ℝ := (1 - t) * a ^ 2 with hc
    rcases hc0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
    have e : (1 : Matrix Λ Λ ℂ) - (-(c : ℂ)) • cplx S =
        (-(c : ℂ)) • ((-(c : ℂ)⁻¹) • 1 - ((1 : ℝ) : ℂ) • cplx S) := by
      rw [smul_sub, smul_smul, smul_smul, neg_mul_neg, mul_inv_cancel₀ hc', one_smul, Complex.ofReal_one, mul_one]
    rw [e]
    have hl : 1 / 2 < ‖-(c : ℂ)⁻¹ - 1 / 2‖ := by
      have e2 : -(c : ℂ)⁻¹ - 1 / 2 = ((-(c⁻¹ + 1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith [inv_pos.2 hpos]
    have hu := QD.Lib.BranchRegularity.isUnit_lam_sub hSB hB zero_le_one le_rfl hl
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (neg_ne_zero.2 hc'))).mul ((Matrix.isUnit_iff_isUnit_det _).1 hu)

end QD.M8Tail
