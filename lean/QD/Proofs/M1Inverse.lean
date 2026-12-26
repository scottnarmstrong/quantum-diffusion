module

public import QD.Statements.M1.M1Inverse
public import QD.Statements.M1.M1Ward
public import QD.Statements.M1.Stability
public import QD.Lib.Walk
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lemma 5.4: the proof

The two Ward identities of Lemma 5.2 give `|Y| v ≤ v` and `|Y|ᵗ (S v) ≤ S v` for `Y = τ X^{++} S`, hence the row and column
sums of every power of `Y` are at most `ϱ`. The Neumann series is cut after `⌈log₂(|Λ| + 1)⌉` terms.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M1Inverse

variable {M : ℕ}

/-- `|X^{++}ₓᵧ| ≤ (X⁺ₓᵧ + X⁺ᵧₓ) / 2`. -/
lemma norm_twoRes_le {n : Type*} (G : Matrix (n × Fin M) (n × Fin M) ℂ) (x y : n) :
    ‖twoRes G G x y‖ ≤ ((twoRes G Gᴴ x y).re + (twoRes G Gᴴ y x).re) / 2 := by
  have hre : ∀ a b : n, (twoRes G Gᴴ a b).re = (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, ‖G (a, i) (b, j)‖ ^ 2 := by
    intro a b
    have h : twoRes G Gᴴ a b = (((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M, ‖G (a, i) (b, j)‖ ^ 2 : ℝ) : ℂ) := by
      simp [twoRes, Matrix.conjTranspose_apply, Complex.mul_conj']
    rw [h, Complex.ofReal_re]
  have hcomm : ∑ i : Fin M, ∑ j : Fin M, ‖G (y, i) (x, j)‖ ^ 2 = ∑ i : Fin M, ∑ j : Fin M, ‖G (y, j) (x, i)‖ ^ 2 :=
    Finset.sum_comm
  rw [hre, hre, hcomm, ← mul_add, mul_div_assoc]
  unfold twoRes
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  linarith [two_mul_le_add_sq ‖G (x, i) (y, j)‖ ‖G (y, j) (x, i)‖]

/-- `X^{++}` is symmetric. -/
lemma twoRes_self_symm {n : Type*} (G : Matrix (n × Fin M) (n × Fin M) ℂ) (x y : n) : twoRes G G x y = twoRes G G y x := by
  unfold twoRes
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `|Y| u ≤ u` entrywise, the same holds for every power of `Y`. -/
lemma sum_norm_pow_mul_le (Y : Matrix n n ℂ) (u : n → ℝ) (h : ∀ x, ∑ y, ‖Y x y‖ * u y ≤ u x) (j : ℕ) (x : n)
    (hu : ∀ y, 0 ≤ u y) : ∑ y, ‖(Y ^ j) x y‖ * u y ≤ u x := by
  induction j with
  | zero =>
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  | succ j ih =>
    refine le_trans ?_ ih
    calc ∑ y, ‖(Y ^ (j + 1)) x y‖ * u y
        ≤ ∑ y, ∑ k, ‖(Y ^ j) x k‖ * (‖Y k y‖ * u y) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [pow_succ, Matrix.mul_apply]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hu y)).trans_eq ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_assoc]
      _ = ∑ k, ‖(Y ^ j) x k‖ * ∑ y, ‖Y k y‖ * u y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k, ‖(Y ^ j) x k‖ * u k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

/-- The row sums of the powers of `Y` are at most `ϱ` when `|Y| u ≤ u` for a positive `u` of oscillation ratio `ϱ`. -/
lemma sum_norm_pow_le (Y : Matrix n n ℂ) (u : n → ℝ) (h : ∀ x, ∑ y, ‖Y x y‖ * u y ≤ u x) (hu : ∀ y, 0 < u y)
    (ϱ : ℝ) (hϱ : ∀ x y, u x ≤ ϱ * u y) (j : ℕ) (x : n) : ∑ y, ‖(Y ^ j) x y‖ ≤ ϱ := by
  refine le_of_mul_le_mul_right ?_ (hu x)
  calc (∑ y, ‖(Y ^ j) x y‖) * u x
      ≤ ∑ y, ϱ * (‖(Y ^ j) x y‖ * u y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hϱ x y) (norm_nonneg _)
    _ = ϱ * ∑ y, ‖(Y ^ j) x y‖ * u y := (Finset.mul_sum _ _ _).symm
    _ ≤ ϱ * u x := by
        refine mul_le_mul_of_nonneg_left (sum_norm_pow_mul_le Y u h j x fun y => (hu y).le) ?_
        exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (hu x).le.trans (hϱ x x)) (hu x)

/-- A column of a matrix has Euclidean norm at most the operator norm. -/
lemma sum_norm_col_le (R : Matrix n n ℂ) (y : n) : ∑ x, ‖R x y‖ ≤ √(Fintype.card n) * ‖R‖ := by
  have h := Matrix.l2_opNorm_mulVec R (WithLp.toLp 2 (Pi.single y 1))
  rw [PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
  have h2 : ∑ x, ‖R x y‖ ^ 2 ≤ ‖R‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x => ‖R x y‖)
  rw [Finset.card_univ] at h3
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- A row of a matrix has Euclidean norm at most the operator norm. -/
lemma sum_norm_row_le (R : Matrix n n ℂ) (x : n) : ∑ y, ‖R x y‖ ≤ √(Fintype.card n) * ‖R‖ := by
  have h := sum_norm_col_le Rᴴ x
  simpa [Matrix.conjTranspose_apply, Matrix.l2_opNorm_conjTranspose] using h

/-- The Neumann series of `(1 - Y)⁻¹` cut after `⌈log₂(N + 1)⌉` terms. -/
lemma sum_norm_inv_le (Y : Matrix n n ℂ) (hY : ‖Y‖ ≤ 1 / 2) (ϱ : ℝ) :
    let bound := (⌈Real.logb 2 ((Fintype.card n : ℝ) + 1)⌉ : ℝ) * ϱ + 1
    ((∀ j x, ∑ y, ‖(Y ^ j) x y‖ ≤ ϱ) → ∀ x, ∑ y, ‖(1 - Y)⁻¹ x y‖ ≤ bound) ∧
      ((∀ j y, ∑ x, ‖(Y ^ j) x y‖ ≤ ϱ) → ∀ y, ∑ x, ‖(1 - Y)⁻¹ x y‖ ≤ bound) := by
  intro bound
  have hinv := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hY (by rw [norm_one]; norm_num)
  rw [one_smul, norm_one] at hinv
  set X := (1 - Y)⁻¹ with hX
  have hX2 : ‖X‖ ≤ 2 := hinv.2.trans_eq (by norm_num)
  have hmul : (1 - Y) * X = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hinv.1)
  have hstep : X = 1 + Y * X := by
    rw [sub_mul, one_mul] at hmul
    rw [← hmul, sub_add_cancel]
  have hiter : ∀ k : ℕ, X = (∑ j ∈ Finset.range k, Y ^ j) + Y ^ k * X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : Y ^ k * X = Y ^ k + Y ^ (k + 1) * X := by
        conv_lhs => rw [hstep]
        rw [mul_add, mul_one, pow_succ, mul_assoc]
      rw [Finset.sum_range_succ, add_assoc, ← this, ← ih]
  have hpow : ∀ k : ℕ, ‖Y ^ k * X‖ ≤ (1 / 2) ^ k * 2 := by
    intro k
    induction k with
    | zero => simpa using hX2
    | succ k ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul hY ih (norm_nonneg _) (by norm_num))
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.logb 2 (N + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.ceil_nonneg hlog)
  have hk2 : N + 1 ≤ (2 : ℝ) ^ k := by
    have h := Int.le_ceil (Real.logb 2 (N + 1))
    rw [hk, Int.cast_natCast, Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast] at h
    exact h
  have hrem : √N * ‖Y ^ k * X‖ ≤ 1 := by
    have h1 : 2 * √N ≤ (2 : ℝ) ^ k := by
      nlinarith [sq_nonneg (√N - 1), Real.sq_sqrt hN0]
    refine (mul_le_mul_of_nonneg_left (hpow k) (Real.sqrt_nonneg _)).trans ?_
    rw [one_div, inv_pow, mul_left_comm, inv_mul_le_one₀ (by positivity), mul_comm]
    exact h1
  have hbound : bound = (∑ _j ∈ Finset.range k, ϱ) + 1 := by
    simp only [bound, ← hN, hk, Int.cast_natCast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hentry : ∀ x y, ‖X x y‖ ≤ (∑ j ∈ Finset.range k, ‖(Y ^ j) x y‖) + ‖(Y ^ k * X) x y‖ := by
    intro x y
    conv_lhs => rw [hiter k]
    rw [Matrix.add_apply, Matrix.sum_apply]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  constructor
  · intro h x
    refine (Finset.sum_le_sum fun y _ => hentry x y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, hbound]
    exact add_le_add (Finset.sum_le_sum fun j _ => h j x) ((sum_norm_row_le _ x).trans hrem)
  · intro h y
    refine (Finset.sum_le_sum fun x _ => hentry x y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, hbound]
    exact add_le_add (Finset.sum_le_sum fun j _ => h j y) ((sum_norm_col_le _ y).trans hrem)

/-- The core of the lemma: the two Ward identities with weights `w ≥ τ S v` give the bounds on `(1 - τ X^{++} S)⁻¹`. -/
lemma bounds_of_ward (G : Matrix (n × Fin M) (n × Fin M) ℂ) (S : Matrix n n ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hsymm : ∀ x y, S x y = S y x) (hnn : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    (v w : n → ℝ) (hv : ∀ x, 0 < v x) (hw : ∀ x, τ * (S *ᵥ v) x ≤ w x)
    (h1 : ∀ x, ((v x : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ x y * ((w y : ℝ) : ℂ))
    (h2 : ∀ x, ((v x : ℝ) : ℂ) = ∑ y, twoRes G Gᴴ y x * ((w y : ℝ) : ℂ))
    (Y : Matrix n n ℂ) (hY : Y = (τ : ℂ) • (twoRes G G * cplx S)) (hnorm : ‖Y‖ ≤ 1 / 2)
    (ϱ : ℝ) (hϱ : ∀ x y, v x ≤ ϱ * v y) :
    let bound := (⌈Real.logb 2 ((Fintype.card n : ℝ) + 1)⌉ : ℝ) * ϱ + 1
    (∀ x, ∑ y, ‖(1 - Y)⁻¹ x y‖ ≤ bound) ∧ (∀ y, ∑ x, ‖(1 - Y)⁻¹ x y‖ ≤ bound) := by
  intro bound
  set u : n → ℝ := S *ᵥ v with hu_def
  have hu_apply : ∀ x, u x = ∑ y, S x y * v y := fun x => rfl
  have hu : ∀ x, 0 < u x := by
    intro x
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun y => S x y)
      (by rw [hrow]; exact one_ne_zero)
    rw [hu_apply]
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hnn x z) (hv z).le)
      ⟨y, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hnn x y) (Ne.symm hy)) (hv y)⟩
  have huϱ : ∀ a b, u a ≤ ϱ * u b := by
    intro a b
    have hb : ∀ k, v k ≤ ϱ * u b := by
      intro k
      calc v k = ∑ l, S b l * v k := by rw [← Finset.sum_mul, hrow, one_mul]
        _ ≤ ∑ l, S b l * (ϱ * v l) := Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hϱ k l) (hnn b l)
        _ = ϱ * u b := by
            rw [hu_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    calc u a = ∑ k, S a k * v k := hu_apply a
      _ ≤ ∑ k, S a k * (ϱ * u b) := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k) (hnn a k)
      _ = ϱ * u b := by rw [← Finset.sum_mul, hrow, one_mul]
  set X := twoRes G G with hX
  -- `τ |X^{++}| S v ≤ v`
  have hXu : ∀ x, τ * ∑ y, ‖X x y‖ * u y ≤ v x := by
    intro x
    have r1 : v x = ∑ y, (twoRes G Gᴴ x y).re * w y := by
      simpa [Complex.re_sum, Complex.re_mul_ofReal] using congrArg Complex.re (h1 x)
    have r2 : v x = ∑ y, (twoRes G Gᴴ y x).re * w y := by
      simpa [Complex.re_sum, Complex.re_mul_ofReal] using congrArg Complex.re (h2 x)
    have key : ∑ y, ((twoRes G Gᴴ x y).re + (twoRes G Gᴴ y x).re) / 2 * w y = v x := by
      have e : ∀ y, ((twoRes G Gᴴ x y).re + (twoRes G Gᴴ y x).re) / 2 * w y =
          ((twoRes G Gᴴ x y).re * w y + (twoRes G Gᴴ y x).re * w y) / 2 := fun y => by ring
      simp_rw [e]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← r1, ← r2, add_self_div_two]
    rw [Finset.mul_sum, ← key]
    refine Finset.sum_le_sum fun y _ => ?_
    have hXle := norm_twoRes_le G x y
    rw [mul_left_comm]
    exact mul_le_mul hXle (hw y) (mul_nonneg hτ (hu y).le) ((norm_nonneg _).trans hXle)
  have hYle : ∀ x y, ‖Y x y‖ ≤ τ * ∑ k, ‖X x k‖ * S k y := by
    intro x y
    rw [hY, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ, Matrix.mul_apply]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)) hτ
    rw [norm_mul]
    simp [cplx, abs_of_nonneg (hnn k y)]
  have hrowY : ∀ x, ∑ y, ‖Y x y‖ * v y ≤ v x := by
    intro x
    refine le_trans ?_ (hXu x)
    calc ∑ y, ‖Y x y‖ * v y
        ≤ ∑ y, ∑ k, τ * (‖X x k‖ * (S k y * v y)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine (mul_le_mul_of_nonneg_right (hYle x y) (hv y).le).trans_eq ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = τ * ∑ k, ‖X x k‖ * u k := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hu_apply, Finset.mul_sum, Finset.mul_sum]
  have hcolY : ∀ y, ∑ x, ‖Yᵀ y x‖ * u x ≤ u y := by
    intro y
    calc ∑ x, ‖Yᵀ y x‖ * u x
        ≤ ∑ x, ∑ k, S y k * (τ * (‖X k x‖ * u x)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Matrix.transpose_apply]
          refine (mul_le_mul_of_nonneg_right (hYle x y) (hu x).le).trans_eq ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hX, twoRes_self_symm G x k, hsymm k y]
          ring
      _ = ∑ k, S y k * (τ * ∑ x, ‖X k x‖ * u x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ k, S y k * v k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hXu k) (hnn y k)
      _ = u y := (hu_apply y).symm
  have H := sum_norm_inv_le Y hnorm ϱ
  refine ⟨H.1 fun j x => sum_norm_pow_le Y v hrowY hv ϱ hϱ j x, H.2 fun j y => ?_⟩
  have := sum_norm_pow_le Yᵀ u hcolY hu ϱ huϱ j y
  simpa [← Matrix.transpose_pow] using this

/-- **Lemma 5.4**, from Lemma 5.2 and Proposition 5.1. -/
theorem proof : QD.M1Ward.Stmt → QD.Stability.Stmt → QD.M1Inverse.Stmt := by
  intro hward hstab cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 E η hη g hg S G Y A hY bound
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hsymm : ∀ x y, S x y = S y x := fun x y => QD.Lib.Walk.walkMatrix_symm x y
  have hnn : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg hcnn hdeg x y
  have hrow : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  have hτ : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have facts : SolvesShifted H' S s ⟨E, η⟩ g ∧ (∀ x, 0 < (g x).im) ∧
      ∀ x, 0 < η + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
    have hst := hstab cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1
    rcases hg with ⟨hηpos, hup⟩ | ⟨hη0, hpb⟩
    · have hpos := (hst.2.1 ⟨E, η⟩ g hup).2.1
      refine ⟨hup.2.1, hpos, fun x => ?_⟩
      refine add_pos_of_pos_of_nonneg hηpos (mul_nonneg hτ ?_)
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hnn x y) (hpos y).le
    · have hτpos : 0 < 1 - s := sub_pos.2 hpb.1
      have hz : (⟨E, η⟩ : ℂ) = (E : ℂ) := by
        rw [hη0]
        rfl
      refine ⟨hz ▸ hpb.2.1, (hst.2.2 hτpos E g hpb).2.1, fun x => ?_⟩
      rw [hη0, zero_add]
      exact mul_pos hτpos (hpb.2.2.1 x)
  obtain ⟨hsol, hv, hwpos⟩ := facts
  have hW := hward cstar hc0 hc12 Λ hΛ c hc hdeg M hM H' hH' s hs0 hs1 ⟨E, η⟩ hη g hsol hwpos
  obtain ⟨-, -, -, hW1, hW2⟩ := hW
  have hnorm : ‖Y‖ ≤ 1 / 2 := by
    rw [Matrix.cstar_norm_def]
    exact hY
  have hunit : IsUnit A := by
    refine isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt ?_)
    norm_num
  refine ⟨hunit, hv, fun ϱ hϱ => ?_⟩
  exact bounds_of_ward G S (1 - s) hτ hsymm hnn hrow (fun x => (g x).im)
    (fun x => η + (1 - s) * (S *ᵥ fun y => (g y).im) x) hv (fun x => le_add_of_nonneg_left hη) hW1 hW2 Y rfl hnorm ϱ hϱ

end QD.M1Inverse
