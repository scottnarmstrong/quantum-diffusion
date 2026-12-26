module

public import QD.Statements.M2.M2Interp
public import QD.Lib.Displacement
public import QD.Lib.Walk
public import QD.Lib.Schur
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Library: displacements of products and the forcing of the moment of order two hundred
-/

/-!
## The forcing `h^{-202}(YSX⁺ + K⁺SY)^{[200eᵢ]}` ((7.50))

The product rule for displacements (Leibniz in the coordinate `i`), the bound `‖S^{[leᵢ]}‖ ≤ 1` (range one and Schur's test),
interpolation (6.14) for the lower moments of `Y`, and the resulting bound of the forcing: the two terms with the whole
displacement on `Y` have norm at most `(‖X⁺‖ + ‖K⁺‖)‖Y^{[200eᵢ]}‖`, and all the others at most `C ε₂^{1/200} h^{204}`
(proof of Lemma 7.12).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The displacement of order `k` in the coordinate `i`. -/
abbrev dsp (i : Fin 3) (k : ℕ) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ := siteDisplace (Pi.single i k) Z

lemma dsp_zero (i : Fin 3) (Z : Matrix Λ Λ ℂ) : dsp i 0 Z = Z := by
  ext x y
  simp [dsp, siteDisplace, displacementMonomial]

lemma dsp_add (i : Fin 3) (k : ℕ) (Z Z' : Matrix Λ Λ ℂ) : dsp i k (Z + Z') = dsp i k Z + dsp i k Z' := by
  ext x y
  simp [dsp, siteDisplace, mul_add]

/-- **Leibniz' rule** for the displacement of a product. -/
lemma dsp_mul (i : Fin 3) (N : ℕ) (A B : Matrix Λ Λ ℂ) :
    dsp i N (A * B) = ∑ k ∈ Finset.range (N + 1), ((N.choose k : ℕ) : ℂ) • (dsp i k A * dsp i (N - k) B) := by
  ext x y
  simp only [dsp, siteDisplace, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    QD.Lib.displacementMonomial_single, Finset.mul_sum, Int.cast_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd : (((x.1 - y.1) i : ℤ) : ℂ) = (((x.1 - w.1) i : ℤ) : ℂ) + (((w.1 - y.1) i : ℤ) : ℂ) := by
    simp only [Pi.sub_apply]
    push_cast
    ring
  rw [hd, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The norm of a Leibniz sum. -/
lemma norm_dsp_mul_le (i : Fin 3) (N : ℕ) (A B : Matrix Λ Λ ℂ) :
    ‖dsp i N (A * B)‖ ≤ ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (‖dsp i k A‖ * ‖dsp i (N - k) B‖) := by
  rw [dsp_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)

/-- **Range one and Schur's test**: `‖S^{[leᵢ]}‖ ≤ 1` for the walk matrix. -/
lemma norm_dsp_walk_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (i : Fin 3) (l : ℕ) :
    ‖dsp i l (cplx (walkMatrix c Λ))‖ ≤ 1 := by
  have hentry : ∀ x y : Λ, ‖dsp i l (cplx (walkMatrix c Λ)) x y‖ ≤ walkMatrix c Λ x y := by
    intro x y
    simp only [dsp, siteDisplace, QD.Lib.displacementMonomial_single, cplx, Matrix.map_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)]
    by_cases h0 : walkMatrix c Λ x y = 0
    · rw [h0, mul_zero]
    · have hs := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero x y h0
      have hi : ((x.1 - y.1) i).natAbs ≤ 1 :=
        (Finset.le_sup (f := fun j => (x.1 j - y.1 j).natAbs) (Finset.mem_univ i)).trans hs
      have h1 : ‖(((x.1 - y.1) i ^ l : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Int.cast_pow, norm_pow]
        refine pow_le_one₀ (norm_nonneg _) ?_
        rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
      have := mul_le_mul_of_nonneg_right h1 (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y)
      simpa using this
  refine QD.Lib.Schur.norm_le_of_row_col_sum _ zero_le_one (fun x => ?_) (fun y => ?_)
  · exact (Finset.sum_le_sum fun y _ => hentry x y).trans_eq (QD.Lib.Walk.walkMatrix_row_sum x)
  · refine (Finset.sum_le_sum fun x _ => hentry x y).trans_eq ?_
    simp_rw [QD.Lib.Walk.walkMatrix_symm _ y]
    exact QD.Lib.Walk.walkMatrix_row_sum y

/-- A product with a range-one factor on the left: `‖(SX)^{[jeᵢ]}‖ ≤ 2ʲ C h^{j+2}`. -/
lemma norm_dsp_mul_left_le {i : Fin 3} {Sc X : Matrix Λ Λ ℂ} {h Cx : ℝ} (hh : 1 ≤ h)
    (hS : ∀ l, ‖dsp i l Sc‖ ≤ 1) (hX : ∀ k ≤ 200, ‖dsp i k X‖ ≤ Cx * h ^ (k + 2)) {j : ℕ} (hj : j ≤ 200) :
    ‖dsp i j (Sc * X)‖ ≤ 2 ^ j * Cx * h ^ (j + 2) := by
  have hCx : 0 ≤ Cx := by
    have := (norm_nonneg _).trans (hX 0 (by norm_num))
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine (norm_dsp_mul_le i j Sc X).trans ?_
  have : ∀ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (‖dsp i k Sc‖ * ‖dsp i (j - k) X‖) ≤
      (j.choose k : ℝ) * (Cx * h ^ (j + 2)) := by
    intro k hk
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖dsp i k Sc‖ * ‖dsp i (j - k) X‖ ≤ 1 * (Cx * h ^ (j - k + 2)) :=
          mul_le_mul (hS k) (hX _ (by omega)) (norm_nonneg _) zero_le_one
      _ ≤ Cx * h ^ (j + 2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) hCx
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

/-- A product with a range-one factor on the right: `‖(KS)^{[jeᵢ]}‖ ≤ 2ʲ C h^{j+2}`. -/
lemma norm_dsp_mul_right_le {i : Fin 3} {Sc K : Matrix Λ Λ ℂ} {h Ck : ℝ} (hh : 1 ≤ h)
    (hS : ∀ l, ‖dsp i l Sc‖ ≤ 1) (hK : ∀ k ≤ 200, ‖dsp i k K‖ ≤ Ck * h ^ (k + 2)) {j : ℕ} (hj : j ≤ 200) :
    ‖dsp i j (K * Sc)‖ ≤ 2 ^ j * Ck * h ^ (j + 2) := by
  have hCk : 0 ≤ Ck := by
    have := (norm_nonneg _).trans (hK 0 (by norm_num))
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine (norm_dsp_mul_le i j K Sc).trans ?_
  have : ∀ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (‖dsp i k K‖ * ‖dsp i (j - k) Sc‖) ≤
      (j.choose k : ℝ) * (Ck * h ^ (j + 2)) := by
    intro k hk
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖dsp i k K‖ * ‖dsp i (j - k) Sc‖ ≤ (Ck * h ^ (k + 2)) * 1 :=
          mul_le_mul (hK _ (by omega)) (hS _) (norm_nonneg _) (by positivity)
      _ ≤ Ck * h ^ (j + 2) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) hCk
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

/-- **The forcing bound.** With `X = Y + K`, `‖Y^{[keᵢ]}‖ ≤ C_Y ε h^{k+2}` for `k < 200`, `‖Y^{[200eᵢ]}‖ ≤ h^{202}`,
`‖K^{[keᵢ]}‖ ≤ C_K h^{k+2}` and `‖S^{[leᵢ]}‖ ≤ 1`:
`‖(YSX + KSY)^{[200eᵢ]}‖ ≤ (‖X‖ + ‖K‖)‖Y^{[200eᵢ]}‖ + 4²⁰⁰ C_Y (2 C_K + C_Y + 1) ε h^{204}`. -/
lemma norm_forcing_le {i : Fin 3} {Y K Sc : Matrix Λ Λ ℂ} {h ε Cy Ck : ℝ} (hh : 1 ≤ h) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hCy : 0 ≤ Cy) (hS : ∀ l, ‖dsp i l Sc‖ ≤ 1) (hY : ∀ k < 200, ‖dsp i k Y‖ ≤ Cy * ε * h ^ (k + 2))
    (hY200 : ‖dsp i 200 Y‖ ≤ h ^ 202) (hK : ∀ k ≤ 200, ‖dsp i k K‖ ≤ Ck * h ^ (k + 2)) :
    ‖dsp i 200 (Y * Sc * (Y + K) + K * Sc * Y)‖ ≤
      (‖Y + K‖ + ‖K‖) * ‖dsp i 200 Y‖ + 4 ^ 200 * Cy * (2 * Ck + Cy + 1) * ε * h ^ 204 := by
  have hh0 : 0 < h := by linarith
  have hCk : 0 ≤ Ck := by
    have := (norm_nonneg _).trans (hK 0 (by norm_num))
    exact nonneg_of_mul_nonneg_left this (by positivity)
  set Cx := Cy + 1 + Ck with hCx
  have hX : ∀ k ≤ 200, ‖dsp i k (Y + K)‖ ≤ Cx * h ^ (k + 2) := by
    intro k hk
    rw [dsp_add]
    refine (norm_add_le _ _).trans ?_
    have hYk : ‖dsp i k Y‖ ≤ (Cy + 1) * h ^ (k + 2) := by
      rcases lt_or_eq_of_le hk with hk | rfl
      · refine (hY k hk).trans ?_
        have : Cy * ε ≤ Cy + 1 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      · simp only [Nat.reduceAdd]
        refine hY200.trans ?_
        have : (0 : ℝ) ≤ Cy * h ^ 202 := by positivity
        linarith
    have := hK k hk
    rw [hCx]
    linarith
  have hS0 : ‖Sc‖ ≤ 1 := by simpa [dsp_zero] using hS 0
  rw [dsp_add]
  refine (norm_add_le _ _).trans ?_
  -- the first product, `Y (S X)`
  have h1 : ‖dsp i 200 (Y * Sc * (Y + K))‖ ≤ ‖Y + K‖ * ‖dsp i 200 Y‖ + 4 ^ 200 * Cy * Cx * ε * h ^ 204 := by
    rw [mul_assoc]
    refine (norm_dsp_mul_le i 200 Y (Sc * (Y + K))).trans ?_
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, dsp_zero]
    have htop : ‖dsp i 200 Y‖ * ‖Sc * (Y + K)‖ ≤ ‖Y + K‖ * ‖dsp i 200 Y‖ := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hS0 (norm_nonneg _)).trans_eq (one_mul _)
    have hlow : ∑ k ∈ Finset.range 200, ((Nat.choose 200 k : ℕ) : ℝ) * (‖dsp i k Y‖ * ‖dsp i (200 - k) (Sc * (Y + K))‖) ≤
        ∑ k ∈ Finset.range 200, ((Nat.choose 200 k : ℕ) : ℝ) * (2 ^ 200 * Cy * Cx * ε * h ^ 204) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hk' := Finset.mem_range.1 hk
      calc ‖dsp i k Y‖ * ‖dsp i (200 - k) (Sc * (Y + K))‖ ≤
            (Cy * ε * h ^ (k + 2)) * (2 ^ (200 - k) * Cx * h ^ (200 - k + 2)) :=
            mul_le_mul (hY k hk') (norm_dsp_mul_left_le hh hS hX (by omega)) (norm_nonneg _) (by positivity)
        _ = 2 ^ (200 - k) * Cy * Cx * ε * h ^ 204 := by
            rw [show (204 : ℕ) = (k + 2) + (200 - k + 2) by omega, pow_add]
            ring
        _ ≤ 2 ^ 200 * Cy * Cx * ε * h ^ 204 := by
            have : (2 : ℝ) ^ (200 - k) ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by omega)
            have h0 : 0 ≤ Cy * Cx * ε * h ^ 204 := by positivity
            nlinarith
    have hsum : ∑ k ∈ Finset.range 200, ((Nat.choose 200 k : ℕ) : ℝ) ≤ 2 ^ 200 := by
      have := Nat.sum_range_choose 200
      rw [Finset.sum_range_succ, Nat.choose_self] at this
      have h' : ∑ k ∈ Finset.range 200, Nat.choose 200 k ≤ 2 ^ 200 := by
        rw [← this]
        exact Nat.le_add_right _ _
      have h'' := (Nat.cast_le (α := ℝ)).2 h'
      rwa [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at h''
    rw [← Finset.sum_mul] at hlow
    have hpos : 0 ≤ 2 ^ 200 * Cy * Cx * ε * h ^ 204 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hCy) (by linarith)) hε)
        (pow_nonneg hh0.le _)
    have := mul_le_mul_of_nonneg_right hsum hpos
    have e : (4 : ℝ) ^ 200 = 2 ^ 200 * 2 ^ 200 := by rw [← mul_pow]; norm_num
    rw [e]
    set B : ℝ := 2 ^ 200
    linarith
  -- the second product, `(K S) Y`
  have h2 : ‖dsp i 200 (K * Sc * Y)‖ ≤ ‖K‖ * ‖dsp i 200 Y‖ + 4 ^ 200 * Cy * Ck * ε * h ^ 204 := by
    refine (norm_dsp_mul_le i 200 (K * Sc) Y).trans ?_
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, dsp_zero]
    have htop : ‖K * Sc‖ * ‖dsp i 200 Y‖ ≤ ‖K‖ * ‖dsp i 200 Y‖ := by
      refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hS0 (norm_nonneg _)).trans_eq (mul_one _)
    have hlow : ∑ k ∈ Finset.range 200, ((Nat.choose 200 (k + 1) : ℕ) : ℝ) *
          (‖dsp i (k + 1) (K * Sc)‖ * ‖dsp i (200 - (k + 1)) Y‖) ≤
        ∑ k ∈ Finset.range 200, ((Nat.choose 200 (k + 1) : ℕ) : ℝ) * (2 ^ 200 * Cy * Ck * ε * h ^ 204) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hk' := Finset.mem_range.1 hk
      calc ‖dsp i (k + 1) (K * Sc)‖ * ‖dsp i (200 - (k + 1)) Y‖ ≤
            (2 ^ (k + 1) * Ck * h ^ (k + 1 + 2)) * (Cy * ε * h ^ (200 - (k + 1) + 2)) :=
            mul_le_mul (norm_dsp_mul_right_le hh hS hK (by omega)) (hY _ (by omega)) (norm_nonneg _) (by positivity)
        _ = 2 ^ (k + 1) * Cy * Ck * ε * h ^ 204 := by
            rw [show (204 : ℕ) = (k + 1 + 2) + (200 - (k + 1) + 2) by omega, pow_add]
            ring
        _ ≤ 2 ^ 200 * Cy * Ck * ε * h ^ 204 := by
            have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by omega)
            have h0 : 0 ≤ Cy * Ck * ε * h ^ 204 := by positivity
            nlinarith
    have hsum : ∑ k ∈ Finset.range 200, ((Nat.choose 200 (k + 1) : ℕ) : ℝ) ≤ 2 ^ 200 := by
      have := Nat.sum_range_choose 200
      rw [Finset.sum_range_succ', Nat.choose_zero_right] at this
      have h' : ∑ k ∈ Finset.range 200, Nat.choose 200 (k + 1) ≤ 2 ^ 200 := by
        rw [← this]
        exact Nat.le_add_right _ _
      have h'' := (Nat.cast_le (α := ℝ)).2 h'
      rwa [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at h''
    rw [← Finset.sum_mul] at hlow
    have hpos : 0 ≤ 2 ^ 200 * Cy * Ck * ε * h ^ 204 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hCy) (by linarith)) hε)
        (pow_nonneg hh0.le _)
    have := mul_le_mul_of_nonneg_right hsum hpos
    have e : (4 : ℝ) ^ 200 = 2 ^ 200 * 2 ^ 200 := by rw [← mul_pow]; norm_num
    rw [e]
    set B : ℝ := 2 ^ 200
    linarith
  have e : 4 ^ 200 * Cy * Cx * ε * h ^ 204 + 4 ^ 200 * Cy * Ck * ε * h ^ 204 =
      4 ^ 200 * Cy * (2 * Ck + Cy + 1) * ε * h ^ 204 := by rw [hCx]; ring
  linarith

lemma multiIndexAbs_single (i : Fin 3) (k : ℕ) : multiIndexAbs (Pi.single i k) = k := by
  simp [multiIndexAbs]

/-- **Interpolation** ((6.14), `QD.M2Interp.Stmt` with `q = 200`): `‖Y‖ ≤ ε₂ h²` and `‖Y^{[200eⱼ]}‖ ≤ h^{202}` for all `j`
give `‖Y^{[keᵢ]}‖ ≤ C ε₂^{1/200} h^{k+2}` for `k < 200` (proof of Lemma 7.12). -/
lemma interp_moments (hInt : QD.M2Interp.Stmt) :
    ∃ CI : ℝ, 0 < CI ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (Y : Matrix Λ Λ ℂ) (h ε₂ : ℝ), 1 ≤ h → 0 < ε₂ → ε₂ ≤ 1 →
      ‖Y‖ ≤ ε₂ * h ^ 2 → (∀ j, ‖dsp j 200 Y‖ ≤ h ^ 202) →
        ∀ (i : Fin 3) (k : ℕ), k < 200 → ‖dsp i k Y‖ ≤ CI * ε₂ ^ (1 / 200 : ℝ) * h ^ (k + 2) := by
  obtain ⟨C, hC, hI⟩ := hInt 200 (by norm_num)
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  intro Λ Y h ε₂ hh hε hε1 hY hY200 i k hk
  have hh0 : 0 < h := by linarith
  have hε' : 0 < ε₂ ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hε _
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [dsp_zero]
    refine hY.trans ?_
    have h1 : ε₂ ≤ ε₂ ^ (1 / 200 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hε hε1 (show (1 / 200 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h2 : ε₂ ^ (1 / 200 : ℝ) ≤ max C 1 * ε₂ ^ (1 / 200 : ℝ) := le_mul_of_one_le_left hε'.le (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have hint := (hI Λ Λ Subtype.val Subtype.val Y).1 (Pi.single i k) (by rw [multiIndexAbs_single]; exact hk0)
    (by rw [multiIndexAbs_single]; exact hk)
  rw [multiIndexAbs_single] at hint
  change ‖dsp i k Y‖ ≤ C * ‖Y‖ ^ (1 - (k : ℝ) / 200) *
    (max (max ‖dsp 0 200 Y‖ ‖dsp 1 200 Y‖) ‖dsp 2 200 Y‖) ^ ((k : ℝ) / 200) at hint
  set θ : ℝ := (k : ℝ) / 200 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 199 / 200 := by
    rw [hθ, div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Nat.le_of_lt_succ hk
  have hmax : max (max ‖dsp 0 200 Y‖ ‖dsp 1 200 Y‖) ‖dsp 2 200 Y‖ ≤ h ^ 202 :=
    max_le (max_le (hY200 0) (hY200 1)) (hY200 2)
  have h1 : ‖Y‖ ^ (1 - θ) ≤ (ε₂ * h ^ 2) ^ (1 - θ) := Real.rpow_le_rpow (norm_nonneg _) hY (by linarith)
  have h2 : (max (max ‖dsp 0 200 Y‖ ‖dsp 1 200 Y‖) ‖dsp 2 200 Y‖) ^ θ ≤ (h ^ 202) ^ θ :=
    Real.rpow_le_rpow (by positivity) hmax hθ0
  have e : (ε₂ * h ^ 2) ^ (1 - θ) * (h ^ 202) ^ θ = ε₂ ^ (1 - θ) * h ^ (k + 2) := by
    rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_natCast h 2, ← Real.rpow_natCast h 202,
      ← Real.rpow_mul hh0.le, ← Real.rpow_mul hh0.le, mul_assoc, ← Real.rpow_add hh0, ← Real.rpow_natCast h (k + 2)]
    congr 2
    rw [hθ]
    push_cast
    ring
  have h3 : ε₂ ^ (1 - θ) ≤ ε₂ ^ (1 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  calc ‖dsp i k Y‖ ≤ C * ‖Y‖ ^ (1 - θ) * (max (max ‖dsp 0 200 Y‖ ‖dsp 1 200 Y‖) ‖dsp 2 200 Y‖) ^ θ := hint
    _ ≤ C * ((ε₂ * h ^ 2) ^ (1 - θ) * (h ^ 202) ^ θ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hC.le
    _ = C * ε₂ ^ (1 - θ) * h ^ (k + 2) := by rw [e]; ring
    _ ≤ max C 1 * ε₂ ^ (1 / 200 : ℝ) * h ^ (k + 2) := by
        gcongr
        exact le_max_left _ _

end QD.Lib.Moment

end

/-!
## The damped forcing at one time

`‖h^{-202} (X⁺SX⁺ - K⁺SK⁺)^{[200eᵢ]}‖ ≤ (10 𝗆_* + ε₃) h²` from the forcing bound `QD.Lib.Moment.norm_forcing_le`, with
`X⁺ = Y + K⁺`, `‖Y‖ ≤ ε₂h²`, `‖K⁺‖ ≤ h²`, interpolation and the walk moments (proof of Lemma 7.12).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The damped forcing at one time.** -/
lemma forcing_bound (i : Fin 3) {Y K Sc : Matrix Λ Λ ℂ} {h ε₂ CI C₂ mstar C200 x : ℝ} (hh : 1 ≤ h) (hε : 0 < ε₂)
    (hε1 : ε₂ ≤ 1) (hCI : 0 < CI) (hC₂ : 0 ≤ C₂) (hS : ∀ l, ‖dsp i l Sc‖ ≤ 1) (hYn : ‖Y‖ ≤ ε₂ * h ^ 2)
    (hYm : ‖dsp i 200 Y‖ ≤ h ^ 202)
    (hint : ∀ k < 200, ‖dsp i k Y‖ ≤ CI * ε₂ ^ (1 / 200 : ℝ) * h ^ (k + 2))
    (hK : ∀ k ≤ 200, ‖dsp i k K‖ ≤ C₂ * h ^ (k + 2)) (hKn : ‖K‖ ≤ h ^ 2)
    (hm : (h ^ 202)⁻¹ * ‖dsp i 200 Y‖ ≤ mstar) (hC200 : 4 ^ 200 * CI * (2 * C₂ + CI + 1) ≤ C200) (hx : 0 ≤ x) :
    ‖(h ^ 202)⁻¹ • dsp i 200 ((Y + K) * Sc * (Y + K) - K * Sc * K)‖ ≤
      (10 * mstar + C200 * (ε₂ ^ (1 / 200 : ℝ) + x)) * h ^ 2 := by
  have hh0 : 0 < h := by linarith
  set ε := ε₂ ^ (1 / 200 : ℝ) with hεdef
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hε.le _
  have hεle : ε ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have he : (Y + K) * Sc * (Y + K) - K * Sc * K = Y * Sc * (Y + K) + K * Sc * Y := by noncomm_ring
  have hF := norm_forcing_le (i := i) hh hε0 hεle hCI.le hS hint hYm hK
  rw [← he] at hF
  set Cf := 4 ^ 200 * CI * (2 * C₂ + CI + 1) with hCf
  have hp : 0 < h ^ 202 := by positivity
  have hinv : 0 < (h ^ 202)⁻¹ := inv_pos.2 hp
  have hm0 : 0 ≤ (h ^ 202)⁻¹ * ‖dsp i 200 Y‖ := by positivity
  have hYK : ‖Y + K‖ + ‖K‖ ≤ 10 * h ^ 2 := by
    have := norm_add_le Y K
    have : ε₂ * h ^ 2 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h]
  have hCf0 : 0 ≤ Cf := by
    have h4 : (0 : ℝ) ≤ 4 ^ 200 := pow_nonneg (by norm_num) _
    exact mul_nonneg (mul_nonneg h4 hCI.le) (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
  have h1 : (h ^ 202)⁻¹ * ((‖Y + K‖ + ‖K‖) * ‖dsp i 200 Y‖) ≤ 10 * h ^ 2 * mstar := by
    rw [mul_left_comm]
    exact mul_le_mul hYK hm hm0 (by positivity)
  have h2 : (h ^ 202)⁻¹ * (Cf * ε * h ^ 204) = Cf * ε * h ^ 2 := by
    rw [show h ^ 204 = h ^ 202 * h ^ 2 by ring]
    field_simp
  have h3 : Cf * ε ≤ C200 * (ε + x) := by
    have : Cf * ε ≤ C200 * ε := mul_le_mul_of_nonneg_right hC200 hε0
    have hC0 : 0 ≤ C200 := hCf0.trans hC200
    nlinarith
  calc (h ^ 202)⁻¹ * ‖dsp i 200 ((Y + K) * Sc * (Y + K) - K * Sc * K)‖
      ≤ (h ^ 202)⁻¹ * ((‖Y + K‖ + ‖K‖) * ‖dsp i 200 Y‖ + Cf * ε * h ^ 204) :=
        mul_le_mul_of_nonneg_left hF hinv.le
    _ = (h ^ 202)⁻¹ * ((‖Y + K‖ + ‖K‖) * ‖dsp i 200 Y‖) + Cf * ε * h ^ 2 := by rw [mul_add, h2]
    _ ≤ 10 * h ^ 2 * mstar + C200 * (ε + x) * h ^ 2 := by
        gcongr
    _ = (10 * mstar + C200 * (ε + x)) * h ^ 2 := by ring

end QD.Lib.Moment

end
