module

public import QD.Lib.Eigenbasis
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Lemma 5.10 in a basis where the energy form is diagonal

With the factorizations `Y = √e Z √e` of `QD.Lib.Eigenbasis`: the inverse bound of Step 1, the products of Step 2 ((5.41)) and the
resolvent identity which replaces the differentiation of Step 3.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder
open QD.Lib

namespace QD.M1Segment

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The data of the reference and one pair near it, in a basis where the energy form is `diag e`. -/
structure NearData (e : n → ℝ) (ι A b : ℝ) (φ : n → ℂ) (Z G : Matrix n n ℂ) : Prop where
  e0 : ∀ k, 0 ≤ e k
  e1 : ∀ k, e k ≤ 1
  ι0 : 0 ≤ ι
  ι1 : ι ≤ 1
  pos : ∀ k, 0 < ι + (1 - ι) * e k
  A1 : 1 ≤ A
  b0 : 0 < b
  b1 : b ≤ 1
  phi_le : ∀ k, ‖φ k‖ ≤ A * e k
  le_w : ∀ k, b * (ι + (1 - ι) * e k) ≤ ‖(ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k‖
  Zle : ‖Z‖ ≤ b / 4
  Gle : ‖G‖ ≤ b / 4

variable {e : n → ℝ} {ι A b : ℝ} {φ : n → ℂ} {Z G : Matrix n n ℂ}

/-- `Φ = Φ_* + √e Z √e`. -/
noncomputable def phiOf (e : n → ℝ) (φ : n → ℂ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.diagonal φ + dg (fun k => √(e k)) * Z * dg (fun k => √(e k))

/-- `Υ`, diagonal. -/
def ups (e : n → ℝ) (ι : ℝ) (k : n) : ℝ := ι + (1 - ι) * e k

lemma star_data (h : NearData e ι A b φ Z G) : NearData e ι A b (fun k => conj (φ k)) (star Z) (star G) where
  e0 := h.e0
  e1 := h.e1
  ι0 := h.ι0
  ι1 := h.ι1
  pos := h.pos
  A1 := h.A1
  b0 := h.b0
  b1 := h.b1
  phi_le k := by simpa using h.phi_le k
  le_w k := by
    have h1 : (ι : ℂ) + ((1 - ι : ℝ) : ℂ) * conj (φ k) = conj ((ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k) := by
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [h1, RCLike.norm_conj]
    exact h.le_w k
  Zle := by simpa using h.Zle
  Gle := by simpa using h.Gle

lemma star_phiOf : star (phiOf e φ Z) = phiOf e (fun k => conj (φ k)) (star Z) := by
  rw [phiOf, phiOf, star_add, star_mul, star_mul, dg_star, mul_assoc]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  rfl

lemma star_interpW (Φ Ψ : Matrix n n ℂ) : star (interpW ι Φ Ψ) = interpW ι (star Φ) (star Ψ) := by
  simp [interpW, star_add, star_smul]

/-- Step 1: `W = diag(√υ)`-conjugate of an invertible matrix with bounded inverse. -/
lemma inverse_bound (h : NearData e ι A b φ Z G) :
    ∃ M : Matrix n n ℂ, ‖M‖ ≤ 2 / b ∧
      interpW ι (phiOf e φ Z) (1 + G) *
        (dg (fun k => (√(ups e ι k))⁻¹) * M * dg (fun k => (√(ups e ι k))⁻¹)) = 1 := by
  have hb := h.b0
  have hu : ∀ k, 0 < ups e ι k := h.pos
  set v : n → ℝ := fun k => (√(ups e ι k))⁻¹ with hv
  set vi : n → ℝ := fun k => √(ups e ι k) with hvi
  set r : n → ℝ := fun k => √(e k) with hr
  set w : n → ℂ := fun k => (ι : ℂ) + ((1 - ι : ℝ) : ℂ) * φ k with hw
  have hsq : ∀ k, vi k ^ 2 = ups e ι k := fun k => Real.sq_sqrt (hu k).le
  have hvi0 : ∀ k, 0 < vi k := fun k => Real.sqrt_pos.2 (hu k)
  have h1ι : 0 ≤ 1 - ι := sub_nonneg.2 h.ι1
  have hvvi : dg vi * dg v = 1 := by
    rw [dg_mul, ← dg_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hvi0 k).ne'
  have hsι : ‖dg (fun k => √ι * v k)‖ ≤ 1 := by
    refine norm_dg_le zero_le_one fun k => ?_
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.2 (hvi0 k).le))]
    change √ι * (vi k)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (hvi0 k)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg h1ι (h.e0 k)))
  have hsr : ‖dg (fun k => √(1 - ι) * (v k * r k))‖ ≤ 1 := by
    refine norm_dg_le zero_le_one fun k => ?_
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (inv_nonneg.2 (hvi0 k).le) (Real.sqrt_nonneg _)))]
    have : √(1 - ι) * (v k * r k) = √((1 - ι) * e k) / vi k := by
      change √(1 - ι) * ((vi k)⁻¹ * √(e k)) = _
      rw [Real.sqrt_mul h1ι, div_eq_mul_inv]
      ring
    rw [this, div_le_one (hvi0 k)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left h.ι0)
  set N : Matrix n n ℂ := dg (fun k => √ι * v k) * G * dg (fun k => √ι * v k) +
    dg (fun k => √(1 - ι) * (v k * r k)) * Z * dg (fun k => √(1 - ι) * (v k * r k)) with hN
  have hNle : ‖N‖ ≤ b / 2 := by
    have h1 := norm_mul_le_of (norm_mul_le_of hsι h.Gle) hsι
    have h2 := norm_mul_le_of (norm_mul_le_of hsr h.Zle) hsr
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  have hw0 : ∀ k, w k ≠ 0 := fun k => norm_pos_iff.1 ((mul_pos hb (hu k)).trans_le (h.le_w k))
  have huc : ∀ k, (ups e ι k : ℂ) ≠ 0 := fun k => Complex.ofReal_ne_zero.2 (hu k).ne'
  set D0 : Matrix n n ℂ := Matrix.diagonal fun k => w k / (ups e ι k : ℂ) with hD0
  set D1 : Matrix n n ℂ := Matrix.diagonal fun k => (ups e ι k : ℂ) / w k with hD1
  have hD : D0 * D1 = 1 := by
    rw [hD0, hD1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    have h1 := hw0 k
    have h2 := huc k
    field_simp
  have hD1le : ‖D1‖ ≤ 1 / b := by
    refine norm_diagonal_le (by positivity) fun k => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu k),
      div_le_iff₀ (norm_pos_iff.2 (hw0 k)), div_mul_eq_mul_div, one_mul, le_div_iff₀ hb, mul_comm]
    exact h.le_w k
  have hXle : ‖-(D1 * N)‖ ≤ 1 / 2 := by
    rw [norm_neg]
    refine (norm_mul_le_of hD1le hNle).trans (le_of_eq ?_)
    field_simp
  have hinv := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hXle (by rw [norm_one]; norm_num)
  rw [one_smul, sub_neg_eq_add, norm_one] at hinv
  obtain ⟨hunit, hnorm⟩ := hinv
  set X : Matrix n n ℂ := 1 + D1 * N with hX
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hT : dg v * interpW ι (phiOf e φ Z) (1 + G) * dg v = D0 * X := by
    have hDX : D0 * X = D0 + N := by
      rw [hX, mul_add, mul_one, ← mul_assoc, hD, one_mul]
    have hW : interpW ι (phiOf e φ Z) (1 + G) =
        Matrix.diagonal w + (ι : ℂ) • G + ((1 - ι : ℝ) : ℂ) • (dg r * Z * dg r) := by
      have hdw : Matrix.diagonal w = (ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • Matrix.diagonal φ := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        congr 1
        funext k
        simp [hw]
      rw [interpW, phiOf, hdw, smul_add, smul_add, ← hr]
      abel
    have hd : dg v * Matrix.diagonal w * dg v = D0 := by
      rw [dg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, hD0]
      congr 1
      funext k
      have h2 : ((vi k : ℂ)) ^ 2 = (ups e ι k : ℂ) := by exact_mod_cast hsq k
      have h3 : (vi k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hvi0 k).ne'
      change ((vi k)⁻¹ : ℝ) * w k * ((vi k)⁻¹ : ℝ) = _
      rw [← h2, Complex.ofReal_inv]
      field_simp
    have hG : dg v * ((ι : ℂ) • G) * dg v = dg (fun k => √ι * v k) * G * dg (fun k => √ι * v k) := by
      have h2 : dg (fun k => √ι * v k) = (√ι : ℂ) • dg v := by
        rw [dg, dg, ← Matrix.diagonal_smul]
        congr 1
        funext k
        simp
      have h3 : (√ι : ℂ) * (√ι : ℂ) = (ι : ℂ) := by exact_mod_cast Real.mul_self_sqrt h.ι0
      rw [h2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3]
    have hZ : dg v * (((1 - ι : ℝ) : ℂ) • (dg r * Z * dg r)) * dg v =
        dg (fun k => √(1 - ι) * (v k * r k)) * Z * dg (fun k => √(1 - ι) * (v k * r k)) := by
      have h2 : dg (fun k => √(1 - ι) * (v k * r k)) = (√(1 - ι) : ℂ) • (dg v * dg r) := by
        rw [dg_mul, dg, dg, ← Matrix.diagonal_smul]
        congr 1
        funext k
        simp
      have h2' : dg (fun k => √(1 - ι) * (v k * r k)) = (√(1 - ι) : ℂ) • (dg r * dg v) := by
        rw [h2, dg_mul, dg_mul]
        simp only [mul_comm]
      have h3 : (√(1 - ι) : ℂ) * (√(1 - ι) : ℂ) = ((1 - ι : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt h1ι
      conv_rhs => arg 1; arg 1; rw [h2]
      conv_rhs => arg 2; rw [h2']
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3, mul_assoc]
    rw [hDX, hW, mul_add, mul_add, add_mul, add_mul, hd, hG, hZ, hN, add_assoc]
  refine ⟨X⁻¹ * D1, ?_, ?_⟩
  · refine (norm_mul_le_of hnorm hD1le).trans (le_of_eq ?_)
    field_simp
    ring
  · have h1 : interpW ι (phiOf e φ Z) (1 + G) = dg vi * (D0 * X) * dg vi := by
      have hvvi' : dg v * dg vi = 1 := by
        rw [dg_mul, ← hvvi, dg_mul]
        simp only [mul_comm]
      rw [← hT]
      simp only [← mul_assoc]
      rw [hvvi, one_mul, mul_assoc, hvvi', mul_one]
    calc _ = dg vi * (D0 * (X * (dg vi * dg v) * X⁻¹) * D1) * dg v := by
          rw [h1]
          simp only [mul_assoc]
      _ = 1 := by
          rw [hvvi, mul_one, hXX, mul_one, hD, mul_one, hvvi]

lemma interpW_inv (h : NearData e ι A b φ Z G) :
    IsUnit (interpW ι (phiOf e φ Z) (1 + G)) ∧
    ∃ M : Matrix n n ℂ, ‖M‖ ≤ 2 / b ∧ (interpW ι (phiOf e φ Z) (1 + G))⁻¹ =
      dg (fun k => (√(ups e ι k))⁻¹) * M * dg (fun k => (√(ups e ι k))⁻¹) := by
  obtain ⟨M, hM, h1⟩ := inverse_bound h
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h1), M, hM, Matrix.inv_eq_right_inv h1⟩

/-- Step 2 ((5.41)), for `ι > 0`. -/
lemma products (h : NearData e ι A b φ Z G) (hι : 0 < ι) :
    ∃ P R : Matrix n n ℂ, ‖P‖ ≤ 100 * (A + 1) / b / √ι ∧ ‖R‖ ≤ 100 * (A + 1) / b ∧
      dg (fun k => √(e k / ups e ι k)) * P =
        (1 + G) * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ * dg (fun k => √(e k)) ∧
      dg (fun k => √(e k / ups e ι k)) * R = phiOf e φ Z * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ := by
  have hb := h.b0
  have hA := h.A1
  have hb1 := h.b1
  have hu : ∀ k, 0 < ups e ι k := h.pos
  have h1ι : 0 ≤ 1 - ι := sub_nonneg.2 h.ι1
  obtain ⟨hWu, M, hM, hinv⟩ := interpW_inv h
  set W := interpW ι (phiOf e φ Z) (1 + G) with hWdef
  set Φ := phiOf e φ Z with hΦ
  set Ψ : Matrix n n ℂ := 1 + G with hΨ
  set v : n → ℝ := fun k => (√(ups e ι k))⁻¹ with hv
  set r : n → ℝ := fun k => √(e k) with hr
  set p : n → ℝ := fun k => √(e k / ups e ι k) with hp
  set pi : n → ℝ := fun k => (p k)⁻¹ with hpi
  set χ : n → ℝ := fun k => if e k ≤ ι then 1 else 0 with hχ
  have hsι : 0 < √ι := Real.sqrt_pos.2 hι
  have huι : ∀ k, ι ≤ ups e ι k := fun k => le_add_of_nonneg_right (mul_nonneg h1ι (h.e0 k))
  have hue : ∀ k, e k ≤ ups e ι k := fun k => by
    unfold ups
    nlinarith [mul_nonneg h.ι0 (sub_nonneg.2 (h.e1 k))]
  have hr0 : ∀ k, 0 ≤ r k := fun k => Real.sqrt_nonneg _
  have hv0 : ∀ k, 0 ≤ v k := fun k => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hpv : ∀ k, p k = r k * v k := fun k => by
    rw [hp, hr, hv]
    change √(e k / ups e ι k) = √(e k) * (√(ups e ι k))⁻¹
    rw [Real.sqrt_div (h.e0 k), div_eq_mul_inv]
  have hvn : ‖dg v‖ ≤ (√ι)⁻¹ := by
    refine norm_dg_le (inv_nonneg.2 hsι.le) fun k => ?_
    rw [abs_of_nonneg (hv0 k)]
    exact inv_anti₀ hsι (Real.sqrt_le_sqrt (huι k))
  have hpn : ∀ k, |r k * v k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (mul_nonneg (hr0 k) (hv0 k)), ← hpv]
    exact Real.sqrt_le_one.2 ((div_le_one (hu k)).2 (hue k))
  have hrv : ‖dg r * dg v‖ ≤ 1 := by
    rw [dg_mul]
    exact norm_dg_le zero_le_one hpn
  have hvr : ‖dg v * dg r‖ ≤ 1 := by
    rw [dg_mul]
    exact norm_dg_le zero_le_one fun k => by rw [mul_comm]; exact hpn k
  -- `Φ = √e Z_Φ √e`
  set ZΦ : Matrix n n ℂ := Matrix.diagonal (fun k => φ k / (e k : ℂ)) + Z with hZΦ
  have hφ0 : ∀ k, e k = 0 → φ k = 0 := fun k hk => by
    have h1 := h.phi_le k
    rw [hk, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hfac : Φ = dg r * ZΦ * dg r := by
    rw [hΦ, phiOf, hZΦ, mul_add, add_mul, ← hr]
    congr 1
    rw [dg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rcases eq_or_ne (e k) 0 with hk | hk
    · simp [hφ0 k hk, hk]
    have h2 : ((r k : ℂ)) ^ 2 = (e k : ℂ) := by exact_mod_cast Real.sq_sqrt (h.e0 k)
    have h3 : (e k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
    calc φ k = (r k : ℂ) ^ 2 * (φ k / (e k : ℂ)) := by rw [h2, mul_div_cancel₀ _ h3]
      _ = _ := by ring
  have hZΦle : ‖ZΦ‖ ≤ A + 1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (h.Zle.trans (by linarith)))
    refine norm_diagonal_le (by linarith) fun k => ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.e0 k)]
    exact div_le_of_le_mul₀ (h.e0 k) (by linarith) (h.phi_le k)
  have hrn : ‖dg r‖ ≤ 1 := by
    refine norm_dg_le zero_le_one fun k => ?_
    rw [abs_of_nonneg (hr0 k)]
    exact Real.sqrt_le_one.2 (h.e1 k)
  have hΦn : ‖Φ‖ ≤ A + 1 := by
    rw [hfac]
    exact (norm_mul_le_of (norm_mul_le_of hrn hZΦle) hrn).trans (le_of_eq (by ring))
  have hΨn : ‖Ψ‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← dg_one]
      exact norm_dg_le zero_le_one fun _ => by simp
    exact (add_le_add h1 (h.Gle.trans (by linarith : b / 4 ≤ 1))).trans_eq (by norm_num)
  -- the rows in the kernel
  have hrows : ∀ X : Matrix n n ℂ, (∀ k, p k = 0 → ∀ j, X k j = 0) → dg p * (dg pi * X) = X := by
    intro X hX
    ext k j
    rw [← mul_assoc, dg_mul, dg, Matrix.diagonal_mul]
    by_cases hk : p k = 0
    · rw [hX k hk j, mul_zero]
    · simp [hpi, mul_inv_cancel₀ hk]
  have hp0 : ∀ k, p k = 0 → r k = 0 := fun k hk => by
    rw [hpv] at hk
    exact (mul_eq_zero.1 hk).resolve_right (inv_ne_zero (Real.sqrt_pos.2 (hu k)).ne')
  have hrowr : ∀ (X : Matrix n n ℂ) k, p k = 0 → ∀ j, (dg r * X) k j = 0 := by
    intro X k hk j
    rw [dg, Matrix.diagonal_mul, hp0 k hk, Complex.ofReal_zero, zero_mul]
  have hΦW : ∀ k, p k = 0 → ∀ j, (Φ * W⁻¹) k j = 0 := by
    intro k hk j
    rw [hfac, mul_assoc, mul_assoc]
    exact hrowr _ k hk j
  have hid : (ι : ℂ) • (Ψ * W⁻¹) = 1 - ((1 - ι : ℝ) : ℂ) • (Φ * W⁻¹) := by
    have h1 : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hWu)
    have h2 := Matrix.add_mul ((ι : ℂ) • Ψ) (((1 - ι : ℝ) : ℂ) • Φ) W⁻¹
    rw [Matrix.smul_mul, Matrix.smul_mul] at h2
    rw [eq_sub_iff_add_eq, ← h2]
    exact h1
  have hιc : (ι : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hι.ne'
  have hΨWr : ∀ k, p k = 0 → ∀ j, (Ψ * W⁻¹ * dg r) k j = 0 := by
    intro k hk j
    have h1 : (ι : ℂ) • (Ψ * W⁻¹ * dg r) = dg r - ((1 - ι : ℝ) : ℂ) • (Φ * W⁻¹ * dg r) := by
      rw [← Matrix.smul_mul, hid, sub_mul, one_mul, Matrix.smul_mul]
    have h2 := congrFun (congrFun h1 k) j
    have h3 : dg r k j = 0 := by
      simpa using hrowr 1 k hk j
    have h4 : (Φ * W⁻¹ * dg r) k j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hΦW k hk i, zero_mul]
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, h3, h4, smul_zero, sub_zero, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hιc
  -- the splitting at `ι`
  have hsplit : dg pi = dg (fun k => (1 - χ k) * pi k) + dg (fun k => χ k * pi k) := by
    rw [dg, dg, dg, Matrix.diagonal_add]
    congr 1
    funext k
    push_cast
    ring
  have hlarge : ‖dg (fun k => (1 - χ k) * pi k)‖ ≤ 2 := by
    refine norm_dg_le zero_le_two fun k => ?_
    by_cases hk : e k ≤ ι
    · simp [hχ, hk]
    have hek : ι < e k := not_le.1 hk
    have hpk : (1 / 2 : ℝ) ≤ p k := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (hu k)]
      have : ups e ι k ≤ 2 * e k := by
        unfold ups
        nlinarith [mul_nonneg h.ι0 (h.e0 k)]
      nlinarith [h.e0 k]
    have hχk : χ k = 0 := by simp [hχ, hk]
    rw [hχk, sub_zero, one_mul, hpi, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact (inv_anti₀ (by norm_num) hpk).trans_eq (by norm_num)
  have hsmall : ‖dg (fun k => χ k * pi k) * dg r‖ ≤ 2 * √ι := by
    rw [dg_mul]
    refine norm_dg_le (by positivity) fun k => ?_
    by_cases hk : e k ≤ ι
    swap
    · have hχk : χ k = 0 := by simp [hχ, hk]
      rw [hχk, zero_mul, zero_mul, abs_zero]
      positivity
    have hχk : χ k = 1 := by simp [hχ, hk]
    rw [hχk, one_mul]
    have h1 : 0 ≤ pi k := inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (mul_nonneg h1 (hr0 k))]
    rcases eq_or_ne (r k) 0 with h0 | h0
    · rw [h0, mul_zero]
      positivity
    have h2 : pi k * r k = √(ups e ι k) := by
      change (p k)⁻¹ * r k = √(ups e ι k)
      rw [hpv, mul_inv]
      change (r k)⁻¹ * ((√(ups e ι k))⁻¹)⁻¹ * r k = _
      rw [inv_inv, mul_comm (r k)⁻¹, mul_assoc, inv_mul_cancel₀ h0, mul_one]
    have h3 : √(ups e ι k) ≤ √(2 ^ 2 * ι) := by
      refine Real.sqrt_le_sqrt ?_
      unfold ups
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_self 1 h.ι0) (h.e0 k),
        mul_le_mul_of_nonneg_right (sub_le_self 1 h.ι0) (h.e0 k)]
    rw [h2]
    refine h3.trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hM0 : (0 : ℝ) ≤ 2 / b := by positivity
  -- the bounded product
  set K1 : ℝ := 10 * (A + 1) / b with hK1
  have hK1' : 10 / b ≤ K1 := by
    rw [hK1]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hΦWn : ‖Φ * W⁻¹‖ ≤ K1 := by
    rcases le_or_gt ι (1 / 2) with hhalf | hhalf
    · have h1 : ‖(ι : ℂ) • W⁻¹‖ ≤ 2 / b := by
        have h2 : (ι : ℂ) • W⁻¹ = dg (fun k => √ι * v k) * M * dg (fun k => √ι * v k) := by
          have h3 : dg (fun k => √ι * v k) = (√ι : ℂ) • dg v := by
            rw [dg, dg, ← Matrix.diagonal_smul]
            congr 1
            funext k
            simp
          have h4 : (√ι : ℂ) * (√ι : ℂ) = (ι : ℂ) := by exact_mod_cast Real.mul_self_sqrt h.ι0
          rw [h3, hinv]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h4]
        have h5 : ‖dg (fun k => √ι * v k)‖ ≤ 1 := by
          refine norm_dg_le zero_le_one fun k => ?_
          rw [abs_of_nonneg (mul_nonneg hsι.le (hv0 k))]
          change √ι * (√(ups e ι k))⁻¹ ≤ 1
          rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 (hu k))]
          exact Real.sqrt_le_sqrt (huι k)
        rw [h2]
        exact (norm_mul_le_of (norm_mul_le_of h5 hM) h5).trans (le_of_eq (by ring))
      have h6 : ((1 - ι : ℝ) : ℂ) • (Φ * W⁻¹) = 1 - Ψ * ((ι : ℂ) • W⁻¹) := by
        rw [Matrix.mul_smul, hid, sub_sub_cancel]
      have h7 : ‖((1 - ι : ℝ) : ℂ) • (Φ * W⁻¹)‖ ≤ 1 + 2 * (2 / b) := by
        rw [h6]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le_of hΨn h1))
        rw [← dg_one]
        exact norm_dg_le zero_le_one fun _ => by simp
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1ι] at h7
      have h8 : 1 ≤ 1 / b := (one_le_div hb).2 hb1
      have h9 : ‖Φ * W⁻¹‖ ≤ 2 * (1 + 2 * (2 / b)) := by
        nlinarith [norm_nonneg (Φ * W⁻¹)]
      refine h9.trans (le_trans ?_ hK1')
      have h10 : 10 / b = 10 * (1 / b) := by ring
      have h11 : 2 * (1 + 2 * (2 / b)) = 2 + 8 * (1 / b) := by ring
      linarith
    · have h1 : ‖dg v‖ ≤ 2 := by
        refine hvn.trans ?_
        have h2 : (1 / 2 : ℝ) ≤ √ι := Real.le_sqrt_of_sq_le (by nlinarith)
        exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
      have h3 : ‖W⁻¹‖ ≤ 2 * (2 / b) * 2 := by
        rw [hinv]
        exact norm_mul_le_of (norm_mul_le_of h1 hM) h1
      refine (norm_mul_le_of hΦn h3).trans (le_of_eq_of_le (b := (A + 1) * (8 / b)) (by ring) ?_)
      rw [hK1, mul_comm (10 : ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hb.le) (by linarith)
  have hWinv : W⁻¹ = dg v * M * dg v := hinv
  -- the small part of `Φ W⁻¹`
  have hsmallΦ : ‖dg (fun k => χ k * pi k) * (Φ * W⁻¹)‖ ≤ 4 * (A + 1) * (2 / b) := by
    have h1 : dg (fun k => χ k * pi k) * (Φ * W⁻¹) =
        (dg (fun k => χ k * pi k) * dg r) * ZΦ * (dg r * dg v) * M * dg v := by
      rw [hfac, hWinv]
      simp only [mul_assoc]
    rw [h1]
    refine (norm_mul_le_of (norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hsmall hZΦle) hrv) hM) hvn).trans ?_
    have h2 : 2 * √ι * (A + 1) * 1 * (2 / b) * (√ι)⁻¹ = 2 * (A + 1) * (2 / b) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hM0
  refine ⟨dg pi * (Ψ * W⁻¹ * dg r), dg pi * (Φ * W⁻¹), ?_, ?_, ?_, ?_⟩
  · have hl : ‖dg (fun k => (1 - χ k) * pi k) * (Ψ * W⁻¹ * dg r)‖ ≤ 8 / b / √ι := by
      have h1 : Ψ * W⁻¹ * dg r = Ψ * dg v * M * (dg v * dg r) := by
        rw [hWinv]
        simp only [mul_assoc]
      rw [h1]
      refine (norm_mul_le_of hlarge (norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hΨn hvn) hM) hvr)).trans
        (le_of_eq ?_)
      ring
    have hs : ‖dg (fun k => χ k * pi k) * (Ψ * W⁻¹ * dg r)‖ ≤ (2 + 4 * (A + 1) * (2 / b)) / √ι := by
      have h1 : (ι : ℂ) • (dg (fun k => χ k * pi k) * (Ψ * W⁻¹ * dg r)) =
          dg (fun k => χ k * pi k) * dg r -
            ((1 - ι : ℝ) : ℂ) • ((dg (fun k => χ k * pi k) * dg r) * ZΦ * (dg r * dg v) * M * (dg v * dg r)) := by
        have h2 : (ι : ℂ) • (Ψ * W⁻¹ * dg r) = dg r - ((1 - ι : ℝ) : ℂ) • (Φ * W⁻¹ * dg r) := by
          rw [← Matrix.smul_mul, hid, sub_mul, one_mul, Matrix.smul_mul]
        rw [← Matrix.mul_smul, h2, mul_sub, Matrix.mul_smul]
        congr 2
        rw [hfac, hWinv]
        simp only [mul_assoc]
      have h3 := congrArg norm h1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hι] at h3
      have h4 : ‖((1 - ι : ℝ) : ℂ) • ((dg (fun k => χ k * pi k) * dg r) * ZΦ * (dg r * dg v) * M * (dg v * dg r))‖
          ≤ 2 * √ι * (A + 1) * 1 * (2 / b) * 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1ι]
        refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h.ι0)).trans ?_
        exact norm_mul_le_of (norm_mul_le_of (norm_mul_le_of (norm_mul_le_of hsmall hZΦle) hrv) hM) hvr
      have h5 := (le_of_eq h3).trans ((norm_sub_le _ _).trans (add_le_add hsmall h4))
      rw [le_div_iff₀ hsι]
      have h6 : √ι * √ι = ι := Real.mul_self_sqrt h.ι0
      refine le_of_mul_le_mul_left ?_ hsι
      have h7 : 0 ≤ √ι * ((A + 1) * (2 / b)) := by positivity
      calc √ι * (‖dg (fun k => χ k * pi k) * (Ψ * W⁻¹ * dg r)‖ * √ι)
          = (√ι * √ι) * ‖dg (fun k => χ k * pi k) * (Ψ * W⁻¹ * dg r)‖ := by ring
        _ = ι * ‖dg (fun k => χ k * pi k) * (Ψ * W⁻¹ * dg r)‖ := by rw [h6]
        _ ≤ 2 * √ι + 2 * √ι * (A + 1) * 1 * (2 / b) * 1 := h5
        _ ≤ √ι * (2 + 4 * (A + 1) * (2 / b)) := by nlinarith
    rw [hsplit, add_mul]
    refine (norm_add_le _ _).trans ((add_le_add hl hs).trans ?_)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hsι.le
    have h8 : 1 ≤ 1 / b := (one_le_div hb).2 hb1
    have h9 : 8 / b + (2 + 4 * (A + 1) * (2 / b)) = 2 + (16 + 8 * A) * (1 / b) := by ring
    have h10 : 100 * (A + 1) / b = (100 * A + 100) * (1 / b) := by ring
    rw [h9, h10]
    nlinarith [mul_le_mul_of_nonneg_left h8 (by linarith : (0 : ℝ) ≤ A)]
  · have hl : ‖dg (fun k => (1 - χ k) * pi k) * (Φ * W⁻¹)‖ ≤ 2 * K1 := norm_mul_le_of hlarge hΦWn
    rw [hsplit, add_mul]
    refine (norm_add_le _ _).trans ((add_le_add hl hsmallΦ).trans ?_)
    have h9 : 2 * K1 + 4 * (A + 1) * (2 / b) = 28 * ((A + 1) / b) := by
      rw [hK1]
      ring
    have h10 : 100 * (A + 1) / b = 100 * ((A + 1) / b) := by ring
    have h11 : 0 ≤ (A + 1) / b := div_nonneg (by linarith) hb.le
    rw [h9, h10]
    linarith
  · exact hrows _ hΨWr
  · exact hrows _ hΦW

/-- The resolvent identity which replaces the differentiation of Step 3. -/
lemma segment_identity (Φ Ψ Φ' Ψ' : Matrix n n ℂ) (hW : IsUnit (interpW ι Φ Ψ)) (hW' : IsUnit (interpW ι Φ' Ψ')) :
    Φ * (interpW ι Φ Ψ)⁻¹ * Ψ - Φ' * (interpW ι Φ' Ψ')⁻¹ * Ψ' =
      (ι : ℂ) • (Ψ * (interpW ι Φ Ψ)⁻¹ * (Φ - Φ') * ((interpW ι Φ' Ψ')⁻¹ * Ψ')) +
      ((1 - ι : ℝ) : ℂ) • (Φ * (interpW ι Φ Ψ)⁻¹ * (Ψ - Ψ') * ((interpW ι Φ' Ψ')⁻¹ * Φ')) := by
  set c : ℂ := (ι : ℂ) with hc
  set d : ℂ := ((1 - ι : ℝ) : ℂ) with hd
  set V := (interpW ι Φ Ψ)⁻¹ with hV
  set V' := (interpW ι Φ' Ψ')⁻¹ with hV'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hW
  have hdet' := (Matrix.isUnit_iff_isUnit_det _).1 hW'
  have h1 : c • (Ψ * V) + d • (Φ * V) = 1 := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← add_mul]
    exact Matrix.mul_nonsing_inv _ hdet
  have h2 : c • (V' * Ψ') + d • (V' * Φ') = 1 := by
    rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add]
    exact Matrix.nonsing_inv_mul _ hdet'
  have h3 : Ψ * V * Φ = Φ * V * Ψ := by
    rcases eq_or_ne ι 1 with h | h
    · have hVΨ : V = Ψ⁻¹ := by simp [hV, interpW, h]
      have hΨ : IsUnit Ψ.det := by
        have : interpW ι Φ Ψ = Ψ := by simp [interpW, h]
        rwa [this] at hdet
      rw [hVΨ, Matrix.mul_nonsing_inv _ hΨ, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ hΨ, mul_one]
    have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
    have h4 : c • (V * Ψ) + d • (V * Φ) = 1 := by
      rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add]
      exact Matrix.nonsing_inv_mul _ hdet
    refine smul_right_injective (Matrix n n ℂ) hd0 ?_
    have h5 : d • (V * Φ) = 1 - c • (V * Ψ) := eq_sub_of_add_eq' h4
    have h6 : d • (Φ * V) = 1 - c • (Ψ * V) := eq_sub_of_add_eq' h1
    change d • (Ψ * V * Φ) = d • (Φ * V * Ψ)
    rw [← Matrix.smul_mul d (Φ * V), h6, mul_assoc, ← Matrix.mul_smul, h5, mul_sub, sub_mul, mul_one, one_mul,
      Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have key : Φ * V * Ψ - Φ' * V' * Ψ' =
      Φ * V * Ψ * (c • (V' * Ψ') + d • (V' * Φ')) - (c • (Ψ * V) + d • (Φ * V)) * (Ψ' * V' * Φ') := by
    have h7 : Ψ' * V' * Φ' = Φ' * V' * Ψ' := by
      rcases eq_or_ne ι 1 with h | h
      · have hVΨ : V' = Ψ'⁻¹ := by simp [hV', interpW, h]
        have hΨ : IsUnit Ψ'.det := by
          have : interpW ι Φ' Ψ' = Ψ' := by simp [interpW, h]
          rwa [this] at hdet'
        rw [hVΨ, Matrix.mul_nonsing_inv _ hΨ, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ hΨ, mul_one]
      have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
      have h4 : c • (Ψ' * V') + d • (Φ' * V') = 1 := by
        rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← add_mul]
        exact Matrix.mul_nonsing_inv _ hdet'
      refine smul_right_injective (Matrix n n ℂ) hd0 ?_
      have h5 : d • (V' * Φ') = 1 - c • (V' * Ψ') := eq_sub_of_add_eq' h2
      have h6 : d • (Φ' * V') = 1 - c • (Ψ' * V') := eq_sub_of_add_eq' h4
      change d • (Ψ' * V' * Φ') = d • (Φ' * V' * Ψ')
      rw [← Matrix.smul_mul d (Φ' * V'), h6, mul_assoc, ← Matrix.mul_smul, h5, mul_sub, sub_mul, mul_one, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    rw [h1, h2, mul_one, one_mul, h7]
  rw [key]
  have e1 : Φ * V * Ψ * (V' * Φ') = Φ * V * (Ψ * (V' * Φ')) := by simp only [mul_assoc]
  have e2 : Φ * V * Ψ * (V' * Ψ') = Ψ * V * Φ * (V' * Ψ') := by rw [h3]
  have e3 : Ψ * V * (Ψ' * V' * Φ') = Ψ * V * Φ' * (V' * Ψ') := by
    have h7 : Ψ' * V' * Φ' = Φ' * (V' * Ψ') := by
      rcases eq_or_ne ι 1 with h | h
      · have hVΨ : V' = Ψ'⁻¹ := by simp [hV', interpW, h]
        have hΨ : IsUnit Ψ'.det := by
          have : interpW ι Φ' Ψ' = Ψ' := by simp [interpW, h]
          rwa [this] at hdet'
        rw [hVΨ, Matrix.mul_nonsing_inv _ hΨ, one_mul, Matrix.nonsing_inv_mul _ hΨ, mul_one]
      have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h.symm)
      have h4 : c • (Ψ' * V') + d • (Φ' * V') = 1 := by
        rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← add_mul]
        exact Matrix.mul_nonsing_inv _ hdet'
      refine smul_right_injective (Matrix n n ℂ) hd0 ?_
      have h5 : d • (V' * Ψ') = V' * (d • Ψ') := (Matrix.mul_smul _ _ _).symm
      have h6 : d • (Φ' * V') = 1 - c • (Ψ' * V') := eq_sub_of_add_eq' h4
      have h8 : d • (V' * Φ') = 1 - c • (V' * Ψ') := eq_sub_of_add_eq' h2
      change d • (Ψ' * V' * Φ') = d • (Φ' * (V' * Ψ'))
      rw [← mul_assoc Φ', ← Matrix.smul_mul d (Φ' * V'), h6, mul_assoc, ← Matrix.mul_smul, h8, mul_sub, sub_mul, mul_one,
        one_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    rw [h7]
    simp only [mul_assoc]
  have e4 : Φ * V * (Ψ' * V' * Φ') = Φ * V * (Ψ' * (V' * Φ')) := by simp only [mul_assoc]
  have e5 : Ψ * V * (Φ - Φ') * (V' * Ψ') = Ψ * V * Φ * (V' * Ψ') - Ψ * V * Φ' * (V' * Ψ') := by
    rw [mul_sub, sub_mul]
  have e6 : Φ * V * (Ψ - Ψ') * (V' * Φ') = Φ * V * (Ψ * (V' * Φ')) - Φ * V * (Ψ' * (V' * Φ')) := by
    rw [mul_sub, sub_mul]
    simp only [mul_assoc]
  rw [e5, e6, mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, e1, e2, e3, e4,
    smul_sub, smul_sub]
  abel

/-- The lemma in the diagonal basis. -/
lemma diagonal_case {e : n → ℝ} {ι A b : ℝ} {φ : n → ℂ} {Z G Z' G' : Matrix n n ℂ}
    (h : NearData e ι A b φ Z G) (h' : NearData e ι A b φ Z' G') {δ γ : ℝ} {Z12 : Matrix n n ℂ}
    (hZ12 : ‖Z12‖ ≤ δ) (hΔ : phiOf e φ Z - phiOf e φ Z' = dg (fun k => √(e k)) * Z12 * dg (fun k => √(e k)))
    (hγ : ‖(1 + G) - (1 + G')‖ ≤ γ) :
    relNorm (dg fun k => e k / ups e ι k)
        (phiOf e φ Z * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ * (1 + G) -
          phiOf e φ Z' * (interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * (1 + G')) ≤
      ENNReal.ofReal ((100 * (A + 1) / b) ^ 2 * (δ + γ)) := by
  have hu : ∀ k, 0 < ups e ι k := h.pos
  have he' : ∀ k, 0 ≤ e k / ups e ι k := fun k => div_nonneg (h.e0 k) (hu k).le
  set K := 100 * (A + 1) / b with hK
  have hb := h.b0
  have hA := h.A1
  have hK1 : 1 ≤ K := by
    rw [hK, le_div_iff₀ hb]
    linarith [h.b1]
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hZ12
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  obtain ⟨hWu, -⟩ := interpW_inv h
  obtain ⟨hWu', -⟩ := interpW_inv h'
  rcases h.ι0.eq_or_lt with hι | hι
  · have hF : ∀ (Φ Ψ : Matrix n n ℂ), IsUnit (interpW ι Φ Ψ) → Φ * (interpW ι Φ Ψ)⁻¹ * Ψ = Ψ := by
      intro Φ Ψ hU
      have h1 : interpW ι Φ Ψ = Φ := by simp [interpW, ← hι]
      rw [h1] at hU ⊢
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU), one_mul]
    rw [hF _ _ hWu, hF _ _ hWu']
    have h1 : (fun k => √(e k / ups e ι k)) = fun _ => 1 := by
      funext k
      have h2 : ups e ι k = e k := by simp [ups, ← hι]
      rw [h2, div_self (h2 ▸ hu k).ne', Real.sqrt_one]
    refine relNorm_le_of_fac he' (Z := (1 + G) - (1 + G')) (hγ.trans ?_) ?_
    · nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hK1) (add_nonneg hδ hγ0)]
    · rw [h1, dg_one, one_mul, mul_one]
  obtain ⟨P, -, hP, -, hPe, -⟩ := products h hι
  obtain ⟨-, R, -, hR, -, hRe⟩ := products h hι
  obtain ⟨P', -, hP', -, hPe', -⟩ := products (star_data h') hι
  obtain ⟨-, R', -, hR', -, hRe'⟩ := products (star_data h') hι
  set p : n → ℝ := fun k => √(e k / ups e ι k) with hp
  set r : n → ℝ := fun k => √(e k) with hr
  have hsW : star (interpW ι (phiOf e φ Z') (1 + G'))⁻¹ =
      (interpW ι (phiOf e (fun k => conj (φ k)) (star Z')) (1 + star G'))⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose, star_interpW,
      star_phiOf, star_add, star_one]
  have hB : dg r * ((interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * (1 + G')) = star P' * dg p := by
    have h1 := congrArg star hPe'
    rw [star_mul, dg_star, star_mul, star_mul, dg_star, ← hsW, star_star, star_add, star_one, star_star] at h1
    exact h1.symm
  have hD : (interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * phiOf e φ Z' = star R' * dg p := by
    have h1 := congrArg star hRe'
    rw [star_mul, dg_star, star_mul, ← hsW, star_star, ← star_phiOf, star_star] at h1
    exact h1.symm
  have hsι : 0 < √ι := Real.sqrt_pos.2 hι
  refine relNorm_le_of_fac he'
    (Z := (ι : ℂ) • (P * Z12 * star P') + ((1 - ι : ℝ) : ℂ) • (R * ((1 + G) - (1 + G')) * star R')) ?_ ?_
  · have h1 : ‖(ι : ℂ) • (P * Z12 * star P')‖ ≤ K ^ 2 * δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hι]
      have h2 : ‖star P'‖ ≤ K / √ι := by rwa [norm_star]
      refine (mul_le_mul_of_nonneg_left (norm_mul_le_of (norm_mul_le_of hP hZ12) h2) hι.le).trans (le_of_eq ?_)
      have h3 : √ι ^ 2 = ι := Real.sq_sqrt hι.le
      rw [hK]
      field_simp
      rw [h3]
    have h2 : ‖((1 - ι : ℝ) : ℂ) • (R * ((1 + G) - (1 + G')) * star R')‖ ≤ K ^ 2 * γ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h.ι1)]
      have h3 : ‖star R'‖ ≤ K := by rwa [norm_star]
      refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h.ι0)).trans ?_
      exact (norm_mul_le_of (norm_mul_le_of hR hγ) h3).trans (le_of_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  · have h1 : (1 + G) * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ * (phiOf e φ Z - phiOf e φ Z') *
        ((interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * (1 + G')) = dg p * (P * Z12 * star P') * dg p := by
      calc _ = ((1 + G) * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ * dg r) * Z12 *
            (dg r * ((interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * (1 + G'))) := by
            rw [hΔ]
            simp only [mul_assoc]
        _ = _ := by
            rw [← hPe, hB]
            simp only [mul_assoc]
    have h2 : phiOf e φ Z * (interpW ι (phiOf e φ Z) (1 + G))⁻¹ * ((1 + G) - (1 + G')) *
        ((interpW ι (phiOf e φ Z') (1 + G'))⁻¹ * phiOf e φ Z') =
          dg p * (R * ((1 + G) - (1 + G')) * star R') * dg p := by
      rw [← hRe, hD]
      simp only [mul_assoc]
    rw [segment_identity _ _ _ _ hWu hWu', h1, h2]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

end QD.M1Segment
