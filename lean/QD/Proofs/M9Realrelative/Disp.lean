module

public import QD.Statements.M9.M9MultiplierClaim
public import QD.Lib.Schur
public import QD.Lib.MatrixBasics
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Displacement calculus for block decay

proof of Lemma 14.22: the block decay of `𝒞⁰` and `𝒰⁰` comes from the displacement estimates. `disp J i k Z` is the
matrix `((x_i - y_i)/J)^k Z_{xy}`; `DB J b Z` bounds these for `k ≤ 200` in operator norm. The bounds pass to products, inverses
and transposes, and are interpolated from `k = 0` and `k = 200` by `M9MultiplierClaim`.
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ContDiff

namespace QD.M9Realrelative

variable {Λ : Finset (Fin 3 → ℤ)} {J a b β : ℝ} {A B Z : Matrix Λ Λ ℂ}

/-- The scaled displacement `(x_i - y_i)/J`. -/
noncomputable def du (J : ℝ) (i : Fin 3) (x y : Λ) : ℝ :=
  ((x.1 i - y.1 i : ℤ) : ℝ) / J

/-- The matrix `((x_i - y_i)/J)^k Z_{xy}`. -/
noncomputable def disp (J : ℝ) (i : Fin 3) (k : ℕ) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => (du J i x y : ℂ) ^ k * Z x y

/-- All displacements of order at most `200` are bounded by `b` in operator norm. -/
def DB (J b : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  ∀ i : Fin 3, ∀ k ≤ 200, ‖disp J i k Z‖ ≤ b

lemma du_add (i : Fin 3) (x z y : Λ) : du J i x z + du J i z y = du J i x y := by
  unfold du
  push_cast
  ring

lemma du_swap (i : Fin 3) (x y : Λ) : du J i y x = -du J i x y := by
  unfold du
  push_cast
  ring

lemma disp_zero (i : Fin 3) (Z : Matrix Λ Λ ℂ) : disp J i 0 Z = Z := by
  ext x y
  simp [disp]

lemma disp_add (i : Fin 3) (k : ℕ) (A B : Matrix Λ Λ ℂ) : disp J i k (A + B) = disp J i k A + disp J i k B := by
  ext x y
  simp [disp, mul_add]

lemma disp_sub (i : Fin 3) (k : ℕ) (A B : Matrix Λ Λ ℂ) : disp J i k (A - B) = disp J i k A - disp J i k B := by
  ext x y
  simp [disp, mul_sub]

lemma disp_smul (i : Fin 3) (k : ℕ) (c : ℂ) (A : Matrix Λ Λ ℂ) : disp J i k (c • A) = c • disp J i k A := by
  ext x y
  simp [disp, mul_left_comm]

lemma disp_mul (i : Fin 3) (k : ℕ) (A B : Matrix Λ Λ ℂ) :
    disp J i k (A * B) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • (disp J i j A * disp J i (k - j) B) := by
  ext x y
  simp only [disp, of_apply, Matrix.sum_apply, Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : (du J i x y : ℂ) = (du J i x z : ℂ) + (du J i z y : ℂ) := by
    rw [← du_add i x z y]
    push_cast
    ring
  rw [e, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma disp_transpose (i : Fin 3) (k : ℕ) (A : Matrix Λ Λ ℂ) : disp J i k Aᵀ = (-1 : ℂ) ^ k • (disp J i k A)ᵀ := by
  ext x y
  simp only [disp, of_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [du_swap i x y, Complex.ofReal_neg, neg_pow (du J i x y : ℂ), ← mul_assoc, ← mul_assoc, ← mul_pow]
  simp

lemma DB.nonneg (h : DB J b Z) : 0 ≤ b :=
  (norm_nonneg _).trans (h 0 0 (Nat.zero_le _))

lemma DB.norm_le (h : DB J b Z) : ‖Z‖ ≤ b := by
  simpa only [disp_zero] using h 0 0 (Nat.zero_le _)

lemma DB.mono (h : DB J a Z) (hab : a ≤ b) : DB J b Z :=
  fun i k hk => (h i k hk).trans hab

lemma DB.add (hA : DB J a A) (hB : DB J b B) : DB J (a + b) (A + B) := fun i k hk => by
  rw [disp_add]
  exact (norm_add_le _ _).trans (add_le_add (hA i k hk) (hB i k hk))

lemma DB.sub (hA : DB J a A) (hB : DB J b B) : DB J (a + b) (A - B) := fun i k hk => by
  rw [disp_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hA i k hk) (hB i k hk))

lemma DB.smul (hA : DB J a A) (c : ℂ) : DB J (‖c‖ * a) (c • A) := fun i k hk => by
  rw [disp_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hA i k hk) (norm_nonneg _)

lemma DB.transpose (hA : DB J a A) : DB J a Aᵀ := fun i k hk => by
  rw [disp_transpose, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans (hA i k hk)

/-- The sum of the binomial coefficients of order `k ≤ 200` is at most `2^200`. -/
lemma sum_choose_le {k : ℕ} (hk : k ≤ 200) : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ≤ 2 ^ 200 := by
  have h : ∑ j ∈ Finset.range (k + 1), k.choose j ≤ 2 ^ 200 :=
    (Nat.sum_range_choose k).le.trans (Nat.pow_le_pow_right two_pos hk)
  exact_mod_cast h

lemma DB.mul (hA : DB J a A) (hB : DB J b B) : DB J (2 ^ 200 * (a * b)) (A * B) := fun i k hk => by
  have hab : 0 ≤ a * b := mul_nonneg hA.nonneg hB.nonneg
  rw [disp_mul]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ j ∈ Finset.range (k + 1), ‖(k.choose j : ℂ) • (disp J i j A * disp J i (k - j) B)‖ ≤
      (k.choose j : ℝ) * (a * b) := fun j hj => by
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [norm_smul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_mul (hA i j (hj'.trans hk)) (hB i (k - j) ((Nat.sub_le _ _).trans hk))
      (norm_nonneg _) hA.nonneg)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_choose_le hk) hab

lemma norm_one_le : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma DB_one : DB J 1 (1 : Matrix Λ Λ ℂ) := fun i k _ => by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [disp_zero]
    exact norm_one_le
  · have e : disp J i k (1 : Matrix Λ Λ ℂ) = 0 := by
      ext x y
      rcases eq_or_ne x y with rfl | h
      · simp [disp, du, zero_pow hk.ne']
      · simp [disp, one_apply_ne h]
    rw [e, norm_zero]
    exact zero_le_one

/-- The constant of the inverse rule. -/
noncomputable def invC (a β : ℝ) : ℝ :=
  β * (1 + 2 ^ 200 * (a * β)) ^ 200

lemma invC_nonneg (ha : 0 ≤ a) (hβ : 0 ≤ β) : 0 ≤ invC a β := by
  unfold invC
  positivity

lemma DB.inv (hA : DB J a A) (hu : IsUnit A) (hβ : ‖A⁻¹‖ ≤ β) : DB J (invC a β) A⁻¹ := fun i k hk => by
  have ha : 0 ≤ a := hA.nonneg
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  set q : ℝ := 1 + 2 ^ 200 * (a * β) with hq
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  have key : ∀ k ≤ 200, ‖disp J i k A⁻¹‖ ≤ β * q ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [disp_zero, pow_zero, mul_one]
        exact hβ
      have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hu
      have h0 : disp J i k (A * A⁻¹) = 0 := by
        rw [mul_nonsing_inv _ hdet]
        ext x y
        rcases eq_or_ne x y with rfl | h
        · simp [disp, du, zero_pow hk0.ne']
        · simp [disp, one_apply_ne h]
      rw [disp_mul, Finset.sum_range_succ'] at h0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, disp_zero, Nat.sub_zero] at h0
      set R := ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℂ) • (disp J i (j + 1) A * disp J i (k - (j + 1)) A⁻¹)
        with hR
      have e : disp J i k A⁻¹ = -(A⁻¹ * R) := by
        have h1 : A * disp J i k A⁻¹ = -R := eq_neg_of_add_eq_zero_right h0
        rw [← Matrix.mul_neg, ← h1, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
      have hRb : ‖R‖ ≤ (2 ^ 200) * (a * (β * q ^ (k - 1))) := by
        refine (norm_sum_le _ _).trans ?_
        have h : ∀ j ∈ Finset.range k, ‖(k.choose (j + 1) : ℂ) • (disp J i (j + 1) A * disp J i (k - (j + 1)) A⁻¹)‖ ≤
            (k.choose (j + 1) : ℝ) * (a * (β * q ^ (k - 1))) := fun j hj => by
          have hj' : j < k := Finset.mem_range.1 hj
          rw [norm_smul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine (norm_mul_le _ _).trans (mul_le_mul (hA i (j + 1) (by omega)) ?_ (norm_nonneg _) ha)
          refine (ih (k - (j + 1)) (by omega) (by omega)).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) hβ0
        refine (Finset.sum_le_sum h).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans ?_ (sum_choose_le hk)
        rw [Finset.sum_range_succ' _ k]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      rw [e, norm_neg]
      refine (norm_mul_le _ _).trans ((mul_le_mul hβ hRb (norm_nonneg _) hβ0).trans ?_)
      have e2 : q ^ k = q ^ (k - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel hk0]
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      have h2 : 2 ^ 200 * (a * β) ≤ q := by
        rw [hq]
        exact le_add_of_nonneg_left zero_le_one
      calc (2 : ℝ) ^ 200 * (a * (β * q ^ (k - 1))) = q ^ (k - 1) * (2 ^ 200 * (a * β)) := by ring
        _ ≤ q ^ (k - 1) * q := mul_le_mul_of_nonneg_left h2 (pow_nonneg hq0 _)
  exact (key k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hk) hβ0)

/-! ### Interpolation and separated sets -/

/-- A smooth cutoff, `1` on `[-1/2, 1/2]` and supported in `[-1, 1]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

lemma bump_one {u : ℝ} (hu : |u| ≤ 1 / 2) : bump u = 1 :=
  bump.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])

lemma bump_zero {u : ℝ} (hu : 1 ≤ |u|) : bump u = 0 :=
  bump.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])

/-- The far part `(1 - χ(u)) u^{-m}`. -/
noncomputable def farPart (m : ℕ) (u : ℝ) : ℝ :=
  (1 - bump u) * u ^ (-(m : ℤ))

lemma farPart_near {m : ℕ} {u : ℝ} (hu : |u| < 1 / 2) : farPart m u = 0 := by
  rw [farPart, bump_one hu.le, sub_self, zero_mul]

lemma farPart_far {m : ℕ} {u : ℝ} (hu : 1 ≤ |u|) : farPart m u = u ^ (-(m : ℤ)) := by
  rw [farPart, bump_zero hu, sub_zero, one_mul]

lemma contDiff_farPart (m : ℕ) : ContDiff ℝ ∞ (farPart m) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases lt_or_ge |u| (1 / 2) with hu | hu
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : ∀ᶠ v in nhds u, |v| < 1 / 2 := (continuous_abs.tendsto u).eventually (gt_mem_nhds hu)
    filter_upwards [h] with v hv
    exact farPart_near hv
  · have hu0 : u ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hu
      linarith
    have e : farPart m = fun v => (1 - bump v) * (v ^ m)⁻¹ := by
      funext v
      rw [farPart, _root_.zpow_neg, zpow_natCast]
    rw [e]
    exact (contDiffAt_const.sub bump.contDiffAt).mul ((contDiffAt_id.pow m).inv (pow_ne_zero m hu0))

/-- The near part `u^k χ(u)`. -/
noncomputable def nearPart (k : ℕ) (u : ℝ) : ℝ :=
  u ^ k * bump u

lemma contDiff_nearPart (k : ℕ) : ContDiff ℝ ∞ (nearPart k) :=
  (contDiff_id.pow k).mul bump.contDiff

lemma hasCompactSupport_nearPart (k : ℕ) : HasCompactSupport (nearPart k) :=
  bump.hasCompactSupport.mul_left

lemma split_pow {k : ℕ} (hk : k < 200) (u : ℝ) : nearPart k u + farPart (200 - k) u * u ^ 200 = u ^ k := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [nearPart, farPart_near (by norm_num), zero_mul, add_zero, bump_one (by norm_num), mul_one]
  have e : u ^ 200 = u ^ (200 - k) * u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk.le]
  rw [nearPart, farPart, _root_.zpow_neg, zpow_natCast, e]
  field_simp
  ring

/-- **Interpolation** between the displacements of order `0` and `200`, from `M9MultiplierClaim`. -/
lemma exists_interp (hm : QD.M9MultiplierClaim.Stmt) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (J b₀ b₁ : ℝ) (Z : Matrix Λ Λ ℂ), 0 < J → ‖Z‖ ≤ b₀ →
      (∀ i, ‖disp J i 200 Z‖ ≤ b₁) → DB J (κ * (b₀ + b₁)) Z := by
  obtain ⟨⟨C, hC⟩, hfar⟩ := hm
  have hF : ∀ k : ℕ, k < 200 → ∃ Cψ : ℝ, ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
      matOpNorm (entryMultiplier (farPart (200 - k)) a i Y) ≤ Cψ * matOpNorm Y := fun k hk =>
    hfar (200 - k) (by omega) _ (contDiff_farPart _) ⟨1 / 2, by norm_num, fun u hu => farPart_near hu⟩
      fun u hu => farPart_far hu
  choose! Cf hCf using hF
  set Cn : ℕ → ℝ := fun k => C * ∫ ξ, ‖FourierTransform.fourier (fun t : ℝ => (nearPart k t : ℂ)) ξ‖ with hCn
  refine ⟨1 + ∑ k ∈ Finset.range 200, (|Cn k| + |Cf k|), le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity),
    fun Λ J b₀ b₁ Z hJ h0 h1 i k hk => ?_⟩
  have hb0 : 0 ≤ b₀ := (norm_nonneg _).trans h0
  have hb1 : 0 ≤ b₁ := (norm_nonneg _).trans (h1 0)
  have hsum : 0 ≤ ∑ k ∈ Finset.range 200, (|Cn k| + |Cf k|) := Finset.sum_nonneg fun _ _ => by positivity
  rcases hk.lt_or_eq with hk | rfl
  swap
  · refine (h1 i).trans ?_
    nlinarith
  have e : disp J i k Z = entryMultiplier (nearPart k) J i Z + entryMultiplier (farPart (200 - k)) J i (disp J i 200 Z) := by
    ext x y
    simp only [disp, entryMultiplier, du, of_apply, Matrix.add_apply]
    rw [← mul_assoc, ← add_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      split_pow hk]
  have hn : ‖entryMultiplier (nearPart k) J i Z‖ ≤ |Cn k| * b₀ := by
    have h := hC (nearPart k) (contDiff_nearPart k) (hasCompactSupport_nearPart k) Λ J i Z hJ
    rw [matOpNorm, matOpNorm, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def] at h
    exact h.trans (mul_le_mul (le_abs_self _) h0 (norm_nonneg _) (abs_nonneg _))
  have hf : ‖entryMultiplier (farPart (200 - k)) J i (disp J i 200 Z)‖ ≤ |Cf k| * b₁ := by
    have h := hCf k hk Λ J i (disp J i 200 Z) hJ
    rw [matOpNorm, matOpNorm, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def] at h
    exact h.trans (mul_le_mul (le_abs_self _) (h1 i) (norm_nonneg _) (abs_nonneg _))
  have hle : |Cn k| + |Cf k| ≤ ∑ k ∈ Finset.range 200, (|Cn k| + |Cf k|) :=
    Finset.single_le_sum (f := fun k => |Cn k| + |Cf k|) (fun _ _ => by positivity) (Finset.mem_range.2 hk)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add hn hf).trans ?_)
  have h2 : |Cn k| * b₀ + |Cf k| * b₁ ≤ (|Cn k| + |Cf k|) * (b₀ + b₁) := by
    nlinarith [abs_nonneg (Cn k), abs_nonneg (Cf k)]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- The entries of `Z` with rows in `Q` and columns in `Q'`. -/
def cut (Q Q' : Finset (Fin 3 → ℤ)) (Z : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => if x.1 ∈ Q ∧ y.1 ∈ Q' then Z x y else 0

lemma norm_cut_le (Q Q' : Finset (Fin 3 → ℤ)) (Z : Matrix Λ Λ ℂ) : ‖cut Q Q' Z‖ ≤ ‖Z‖ := by
  have h : ∀ P : Finset (Fin 3 → ℤ), ‖diagonal fun x : Λ => if x.1 ∈ P then (1 : ℂ) else 0‖ ≤ 1 := fun P => by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    split_ifs <;> simp
  have e : cut Q Q' Z = (diagonal fun x : Λ => if x.1 ∈ Q then (1 : ℂ) else 0) * Z *
      diagonal fun x : Λ => if x.1 ∈ Q' then (1 : ℂ) else 0 := by
    ext x y
    rw [mul_diagonal, diagonal_mul]
    simp only [cut, of_apply, ite_and]
    split_ifs <;> simp
  rw [e]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (h Q') (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (h Q)

/-- **Separated sets**: the block between sets at coordinate distance `≥ a` is bounded by the displacement of order `200`. -/
lemma exists_sep (hm : QD.M9MultiplierClaim.Stmt) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (J a : ℝ) (Z : Matrix Λ Λ ℂ) (i : Fin 3) (Q Q' : Finset (Fin 3 → ℤ)),
      0 < J → 0 < a → (∀ x ∈ Q, ∀ y ∈ Q', a ≤ |((x i - y i : ℤ) : ℝ)|) →
      ‖cut Q Q' Z‖ ≤ κ * (J / a) ^ 200 * ‖disp J i 200 Z‖ := by
  obtain ⟨-, hfar⟩ := hm
  obtain ⟨Cψ, hCψ⟩ := hfar 200 (by norm_num) _ (contDiff_farPart 200) ⟨1 / 2, by norm_num, fun u hu => farPart_near hu⟩
    fun u hu => farPart_far hu
  refine ⟨|Cψ|, abs_nonneg _, fun Λ J a Z i Q Q' hJ ha hsep => ?_⟩
  set Y := disp J i 200 Z with hY
  have e : cut (Λ := Λ) Q Q' Z = (((J / a) ^ 200 : ℝ) : ℂ) • cut Q Q' (entryMultiplier (farPart 200) a i Y) := by
    ext x y
    simp only [cut, of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    split_ifs with h
    swap
    · rfl
    have hd := hsep x.1 h.1 y.1 h.2
    set d : ℝ := ((x.1 i - y.1 i : ℤ) : ℝ) with hdd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hd
      linarith
    have h1 : 1 ≤ |d / a| := by
      rw [abs_div, abs_of_pos ha, le_div_iff₀ ha, one_mul]
      exact hd
    have key : (J / a) ^ 200 * (farPart 200 (d / a) * (d / J) ^ 200) = 1 := by
      rw [farPart_far h1, _root_.zpow_neg, zpow_natCast]
      have e2 : (J / a) ^ 200 * (d / J) ^ 200 = (d / a) ^ 200 := by
        rw [← mul_pow]
        congr 1
        field_simp
      rw [mul_left_comm, e2]
      exact inv_mul_cancel₀ (pow_ne_zero _ (div_ne_zero hd0 ha.ne'))
    have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
    push_cast at keyC
    simp only [entryMultiplier, hY, disp, du, of_apply, ← hdd]
    push_cast
    linear_combination (-(Z x y)) * keyC
  have h := hCψ Λ a i Y ha
  rw [matOpNorm, matOpNorm, ← Matrix.cstar_norm_def, ← Matrix.cstar_norm_def] at h
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (J / a) ^ 200 * ‖cut Q Q' (entryMultiplier (farPart 200) a i Y)‖ ≤ (J / a) ^ 200 * (|Cψ| * ‖Y‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_cut_le _ _ _).trans (h.trans ?_)) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ = |Cψ| * (J / a) ^ 200 * ‖Y‖ := by ring

end QD.M9Realrelative
