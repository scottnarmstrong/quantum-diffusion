module

public import QD.Statements.M1.M1Oscillation
public import QD.Statements.M1.M1Walk
public import QD.Statements.Background.DelmotteHeatKernel
public import QD.Statements.Background.DelmotteOscillation
public import QD.Lib.Folding
public import QD.Lib.Walk
public import QD.Lib.Box
public import QD.Lib.DirichletForms
public import QD.Lib.Semicircle
public import QD.Lib.BranchRegularity.Margin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QD.Lib.CornerShared
public import QD.Lib.M8TailShared

/-!
# Lemma 5.6: the oscillation of the rows

Step 1 is the decay of the oscillation of harmonic functions, folded back to the box. Step 2
solves the problem on the box `Q_R` with the killed walk. Step 3 iterates the decay.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M1Oscillation

open QD.Lib (card_filter_mem)

open QD.Lib.Box QD.Lib.Folding Finset

/-! ### Step 1: the decay of the oscillation of harmonic functions -/

open QD.Lib.M8TailShared (supDist_le_iff)

/-- (5.17) on a box, faces included. -/
lemma contraction (hD : QD.DelmotteOscillation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) :
    ∃ (R₀ : ℕ) (θ : ℝ), 1 / 2 ≤ θ ∧ θ < 1 ∧
      ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ x : box lo hi, ∀ R : ℕ, R₀ ≤ R → ∀ u : box lo hi → ℝ,
        (∀ y : box lo hi, supDist x.1 y.1 + 1 ≤ 4 * R → ∑ w, walkMatrix cf (box lo hi) y w * u w = u y) →
        ∀ B : ℝ, (∀ y y' : box lo hi, supDist x.1 y.1 ≤ 4 * R → supDist x.1 y'.1 ≤ 4 * R → u y - u y' ≤ B) →
          ∀ y y' : box lo hi, supDist x.1 y.1 ≤ R → supDist x.1 y'.1 ≤ R → u y - u y' ≤ θ * B := by
  obtain ⟨R₀, θ, hθ, h⟩ := hD cstar hc0
  refine ⟨R₀, max θ (1 / 2), le_max_right _ _, max_lt hθ (by norm_num), ?_⟩
  intro lo hi hlo cf hell hdeg x R hR u hu B hB y y' hy hy'
  have hxm := (mem_box_iff _ _ _).1 x.2
  have hmem : ∀ z : Fin 3 → ℤ, phi lo hi z ∈ box lo hi := fun z =>
    (mem_box_iff _ _ _).2 fun i => fc_mem (hlo i) (z i)
  have hfix : ∀ z : box lo hi, phi lo hi z.1 = z.1 := fun z => by
    have hz := (mem_box_iff _ _ _).1 z.2
    exact funext fun i => fc_id (hz i).1 (hz i).2
  have hdist : ∀ z : Fin 3 → ℤ, supDist x.1 (phi lo hi z) ≤ supDist x.1 z := by
    intro z
    rw [supDist_le_iff]
    intro i
    have h1 := fc_lip (hlo i) (z i) (x.1 i)
    rw [fc_id (hxm i).1 (hxm i).2] at h1
    exact h1.trans ((supDist_le_iff _ _ _).1 le_rfl i)
  set ub : (Fin 3 → ℤ) → ℝ := fun z => if hz : z ∈ box lo hi then u ⟨z, hz⟩ else 0 with hub
  have hubv : ∀ z : box lo hi, ub z.1 = u z := fun z => by
    change (if hz : z.1 ∈ box lo hi then u ⟨z.1, hz⟩ else 0) = u z
    rw [dite_eq_left z.2]
  have hubphi : ∀ z : Fin 3 → ℤ, ub (phi lo hi z) = u ⟨phi lo hi z, hmem z⟩ := fun z => hubv ⟨_, hmem z⟩
  set T : Finset (box lo hi) := Finset.univ.filter (fun z => supDist x.1 z.1 ≤ 4 * R) with hT
  have hxT : x ∈ T := by
    rw [hT, mem_filter]
    refine ⟨mem_univ _, (supDist_le_iff _ _ _).2 fun i => by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := exists_min_image T u ⟨x, hxT⟩
  have hz₀' : supDist x.1 z₀.1 ≤ 4 * R := (mem_filter.1 hz₀).2
  have hbound : ∀ z : Fin 3 → ℤ, supDist x.1 z ≤ 4 * R →
      u z₀ ≤ ub (phi lo hi z) ∧ ub (phi lo hi z) ≤ u z₀ + B := by
    intro z hz
    have hz' : supDist x.1 (phi lo hi z) ≤ 4 * R := (hdist z).trans hz
    rw [hubphi]
    refine ⟨hmin _ (mem_filter.2 ⟨mem_univ _, hz'⟩), ?_⟩
    have := hB ⟨_, hmem z⟩ z₀ hz' hz₀'
    linarith
  have hharm : ∀ z : Fin 3 → ℤ, supDist x.1 z + 1 ≤ 4 * R →
      ∑ w ∈ box (z - 1) (z + 1), walk (fcond cf cstar lo hi) z w * ub (phi lo hi w) = ub (phi lo hi z) := by
    intro z hz
    rw [lift_step (cf := cf) (cstar := cstar) hlo ub z ⟨_, hmem z⟩ rfl, hubphi]
    simp only [hubv]
    exact hu ⟨_, hmem z⟩ (le_trans (Nat.add_le_add_right (hdist z) 1) hz)
  have key := h (fcond cf cstar lo hi) (fun a j => le_fcond hlo hc0 hell a j)
    (fun a => fcond_degree hlo hell hdeg a) x.1 R hR (fun z => ub (phi lo hi z)) hharm (u z₀) (u z₀ + B) hbound
    y.1 y'.1 hy hy'
  rw [hfix y, hfix y', hubv, hubv, add_sub_cancel_left] at key
  have hB0 : 0 ≤ B := by
    have := hB x x (mem_filter.1 hxT).2 (mem_filter.1 hxT).2
    linarith
  exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB0)

/-! ### Step 2: the resolvent equation and the problem with the killed walk -/

section Matrices

variable {n : Type*} [Fintype n]

/-- A symmetric stochastic matrix does not increase the Euclidean norm. -/
lemma sum_sq_stochastic_le {T : Matrix n n ℝ} (hsymm : ∀ x y, T x y = T y x) (hnn : ∀ x y, 0 ≤ T x y)
    (hrow : ∀ x, ∑ y, T x y = 1) (u : n → ℝ) : ∑ x, (∑ y, T x y * u y) ^ 2 ≤ ∑ x, u x ^ 2 := by
  have h1 : ∀ x, (∑ y, T x y * u y) ^ 2 ≤ ∑ y, T x y * u y ^ 2 := by
    intro x
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun y => T x y * u y) (f := fun y => T x y)
      (g := fun y => T x y * u y ^ 2) (fun y _ => hnn x y) (fun y _ => mul_nonneg (hnn x y) (sq_nonneg _))
      (fun y _ => le_of_eq (by ring))
    rwa [hrow, one_mul] at h
  refine (sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hcol : ∑ x, T x y = 1 := by
    simp_rw [hsymm _ y]
    exact hrow y
  rw [← sum_mul, hcol, one_mul]

/-- `‖(1 - S) u‖ ≤ ‖(r - s S) u‖` for `r ≥ 1`, `0 ≤ s ≤ 1` and `S = (1 + T)/2`. -/
lemma sum_sq_sub_le [DecidableEq n] {S : Matrix n n ℝ} (hsymm : ∀ x y, S x y = S y x)
    (hrow : ∀ x, ∑ y, S x y = 1) (hnn : ∀ x y, 0 ≤ S x y) (hdiag : ∀ x, 1 / 2 ≤ S x x)
    {r s : ℝ} (hr : 1 ≤ r) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : n → ℝ) :
    ∑ x, (u x - ∑ y, S x y * u y) ^ 2 ≤ ∑ x, (r * u x - s * ∑ y, S x y * u y) ^ 2 := by
  set T : Matrix n n ℝ := fun x y => 2 * S x y - (1 : Matrix n n ℝ) x y with hT
  have hTs : ∀ x y, T x y = T y x := by
    intro x y
    simp only [hT, hsymm x y, Matrix.one_apply, eq_comm]
  have hTnn : ∀ x y, 0 ≤ T x y := by
    intro x y
    simp only [hT, Matrix.one_apply]
    split_ifs with h
    · have := hdiag x
      rw [← h]
      linarith
    · have := hnn x y
      linarith
  have hTrow : ∀ x, ∑ y, T x y = 1 := by
    intro x
    simp only [hT, Matrix.one_apply, sum_sub_distrib, ← mul_sum, hrow, sum_ite_eq, mem_univ, ite_true]
    norm_num
  have h := sum_sq_stochastic_le hTs hTnn hTrow u
  set b : n → ℝ := fun x => ∑ y, S x y * u y with hb
  have hTu : ∀ x, ∑ y, T x y * u y = 2 * b x - u x := by
    intro x
    simp only [hT, hb, sub_mul, sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, mul_assoc, ← mul_sum]
  simp only [hTu] at h
  set a : n → ℝ := fun x => u x - b x with ha
  change ∑ x, a x ^ 2 ≤ ∑ x, (r * u x - s * b x) ^ 2
  have hsq : ∑ x, b x ^ 2 ≤ ∑ x, u x * b x := by
    have h1 : ∑ x, (2 * b x - u x) ^ 2 = ∑ x, u x ^ 2 - 4 * (∑ x, u x * b x - ∑ x, b x ^ 2) := by
      rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    linarith
  have hab : ∑ x, a x ^ 2 ≤ ∑ x, u x * a x := by
    have h1 : ∑ x, u x * a x - ∑ x, a x ^ 2 = ∑ x, u x * b x - ∑ x, b x ^ 2 := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by simp only [ha]; ring
    linarith
  have hau : ∑ x, u x * a x ≤ ∑ x, u x ^ 2 := by
    have h1 : ∑ x, u x ^ 2 - ∑ x, u x * a x = ∑ x, u x * b x := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by simp only [ha]; ring
    have h2 : 0 ≤ ∑ x, b x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hexp : ∑ x, (r * u x - s * b x) ^ 2 =
      (r - s) ^ 2 * ∑ x, u x ^ 2 + 2 * (r - s) * s * ∑ x, u x * a x + s ^ 2 * ∑ x, a x ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [ha]; ring
  have hrs : 1 - s ≤ r - s := by linarith
  have h1s : 0 ≤ 1 - s := by linarith
  have hA : 0 ≤ ∑ x, a x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : (1 - s) ^ 2 * ∑ x, a x ^ 2 ≤ (r - s) ^ 2 * ∑ x, u x ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ h1s hrs 2) (hab.trans hau) hA (sq_nonneg _)
  have e2 : 2 * (1 - s) * s * ∑ x, a x ^ 2 ≤ 2 * (r - s) * s * ∑ x, u x * a x :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hs0) hab hA
      (mul_nonneg (by linarith) hs0)
  rw [hexp]
  linear_combination e1 + e2

/-- The entry of `T^j g` is bounded by the Euclidean norm of the row of a majorant of `T^j`. -/
lemma abs_mulVec_le_row {A B : Matrix n n ℝ} (hA : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y) (g : n → ℝ)
    (x : n) : |(A *ᵥ g) x| ≤ √(∑ y, B x y ^ 2) * √(∑ y, g y ^ 2) := by
  have h1 : |(A *ᵥ g) x| ≤ ∑ y, B x y * |g y| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hA x y)]
    exact mul_le_mul_of_nonneg_right (hAB x y) (abs_nonneg _)
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => B x y) fun y => |g y|).trans_eq ?_)
  simp only [sq_abs]

/-- Entrywise domination passes to the powers. -/
lemma pow_le_pow_entry [DecidableEq n] {A B : Matrix n n ℝ} (hA : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y)
    (j : ℕ) : ∀ x y, 0 ≤ (A ^ j) x y ∧ (A ^ j) x y ≤ (B ^ j) x y := by
  induction j with
  | zero =>
    intro x y
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ j ih =>
    intro x y
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨sum_nonneg fun z _ => mul_nonneg (ih x z).1 (hA z y),
      sum_le_sum fun z _ => mul_le_mul (ih x z).2 (hAB z y) (hA z y) ((ih x z).1.trans (ih x z).2)⟩

/-- The expansion of the solution of `w = g + T w`. -/
lemma solution_expand [DecidableEq n] {T : Matrix n n ℝ} {w g : n → ℝ} (h : w = g + T *ᵥ w) (J : ℕ) :
    w = ∑ j ∈ range J, (T ^ j) *ᵥ g + (T ^ J) *ᵥ w := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : (T ^ J) *ᵥ w = (T ^ J) *ᵥ g + (T ^ (J + 1)) *ᵥ w := by
      conv_lhs => rw [h]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
    rw [sum_range_succ, add_assoc, ← h1]
    exact ih

end Matrices

/-- `∑_{j<m} (1+j)^{-3/4} ≤ 4 m^{1/4}`. -/
lemma sum_rpow_le (m : ℕ) : ∑ j ∈ range m, (1 + (j : ℝ)) ^ (-(3 / 4 : ℝ)) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) ≤ 1 + (m : ℝ) := by linarith
    set a : ℝ := (m : ℝ) ^ (1 / 4 : ℝ) with ha
    set b : ℝ := (1 + (m : ℝ)) ^ (1 / 4 : ℝ) with hb
    have ha0 : 0 ≤ a := Real.rpow_nonneg hm0 _
    have hb0 : 0 < b := Real.rpow_pos_of_pos (by linarith) _
    have ha4 : a ^ 4 = m := by
      rw [ha, ← Real.rpow_mul_natCast hm0]
      norm_num
    have hb4 : b ^ 4 = 1 + m := by
      rw [hb, ← Real.rpow_mul_natCast hm1]
      norm_num
    have hab : a ≤ b := Real.rpow_le_rpow hm0 (by linarith) (by norm_num)
    have h3 : (1 + (m : ℝ)) ^ (-(3 / 4 : ℝ)) = (b ^ 3)⁻¹ := by
      rw [hb, ← Real.rpow_mul_natCast hm1, Real.rpow_neg hm1]
      norm_num
    have h4 : (b ^ 3)⁻¹ ≤ 4 * (b - a) := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hb0 3)]
      have h1 : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by
        linear_combination hb4 - ha4
      have h2 : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
        have e1 : b ^ 2 * a ≤ b ^ 3 := by
          rw [pow_succ b 2]
          exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
        have e2 : b * a ^ 2 ≤ b ^ 3 := by
          rw [pow_succ' b 2]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hab 2) hb0.le
        have e3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha0 hab 3
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hab)
      rw [h1] at h5
      linear_combination h5
    rw [sum_range_succ, Nat.cast_succ, add_comm (m : ℝ) 1, ← hb, h3]
    linarith

/-! ### Boxes: coercivity of `1 - S` on functions supported on `Q_R` -/

lemma card_box (lo hi : Fin 3 → ℤ) : (box lo hi).card = ∏ i, (hi i + 1 - lo i).toNat := by
  unfold box
  rw [Pi.card_Icc]
  simp only [Int.card_Icc]

/-- The coercivity of `1 - S` on functions supported on `Q_R`, from (5.13) on `Q_{2R}`. -/
lemma sum_sq_le_dirichlet {lo hi : Fin 3 → ℤ} {S : Matrix (box lo hi) (box lo hi) ℝ}
    (hnn : ∀ x y, 0 ≤ S x y) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ Q : Finset (Fin 3 → ℤ), ∀ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' → Q = box lo' hi' → Q ⊆ box lo hi →
      ∀ R : ℝ, (∀ i, (boxSide lo' hi' i : ℝ) ≤ R) → ∀ f : box lo hi → ℂ,
        let fQ : ℂ := (∑ y : box lo hi with y.1 ∈ Q, f y) / (Q.card : ℂ)
        ∑ x : box lo hi with x.1 ∈ Q, ‖f x - fQ‖ ^ 2 ≤
          C * R ^ 2 * ∑ x : box lo hi with x.1 ∈ Q, ∑ y : box lo hi with y.1 ∈ Q, S x y * ‖f x - f y‖ ^ 2)
    (x : box lo hi) (R : ℕ) (hR : 1 ≤ R) (hside : 8 * (R : ℤ) ≤ hi 0 - lo 0 + 1) (w : box lo hi → ℝ)
    (hw : ∀ y : box lo hi, R < supDist x.1 y.1 → w y = 0) :
    ∑ y, w y ^ 2 ≤ 300 * C * (R : ℝ) ^ 2 * ∑ a, ∑ b, S a b * (w a - w b) ^ 2 := by
  have hxm := (mem_box_iff _ _ _).1 x.2
  set lo' : Fin 3 → ℤ := fun i => max (lo i) (x.1 i - 2 * R) with hlo'
  set hi' : Fin 3 → ℤ := fun i => min (hi i) (x.1 i + 2 * R) with hhi'
  have hle' : lo' ≤ hi' := fun i => by
    have := hxm i
    simp only [hlo', hhi']
    omega
  set Q : Finset (Fin 3 → ℤ) := box lo' hi' with hQ
  have hQsub : Q ⊆ box lo hi := by
    intro z hz
    rw [hQ, mem_box_iff] at hz
    rw [mem_box_iff]
    intro i
    have := hz i
    simp only [hlo', hhi'] at this
    omega
  set F : Finset (box lo hi) := univ.filter fun y => y.1 ∈ Q with hF
  have hsupp : ∀ y, y ∉ F → w y = 0 := by
    intro y hy
    refine hw y (not_le.1 fun hd => hy ?_)
    rw [hF, mem_filter, hQ, mem_box_iff]
    refine ⟨mem_univ _, fun i => ?_⟩
    have h1 := (supDist_le_iff _ _ _).1 hd i
    have h2 := (mem_box_iff _ _ _).1 y.2 i
    simp only [hlo', hhi']
    omega
  set m : ℝ := (∑ y ∈ F, w y) / Q.card with hm
  set E₁ : ℝ := ∑ y ∈ F, (w y - m) ^ 2 with hE₁
  have hPo : E₁ ≤ C * (5 * (R : ℝ)) ^ 2 * ∑ a ∈ F, ∑ b ∈ F, S a b * (w a - w b) ^ 2 := by
    have hsides : ∀ i, (boxSide lo' hi' i : ℝ) ≤ 5 * (R : ℝ) := by
      intro i
      have h1 : boxSide lo' hi' i ≤ 5 * (R : ℤ) := by
        simp only [boxSide, hlo', hhi']
        omega
      exact_mod_cast h1
    have h := hP Q lo' hi' hle' rfl hQsub _ hsides (fun y => (w y : ℂ))
    have hfq : (∑ y : box lo hi with y.1 ∈ Q, (w y : ℂ)) / (Q.card : ℂ) = (m : ℂ) := by
      rw [hm]
      push_cast
      rfl
    simp only [hfq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  have h0 : lo 0 ≤ x.1 0 ∧ x.1 0 ≤ hi 0 := hxm 0
  obtain ⟨a0, ha1, ha2, ha3⟩ : ∃ a0 : ℤ, lo' 0 ≤ a0 ∧ a0 + R - 1 ≤ hi' 0 ∧
      (x.1 0 + R < a0 ∨ a0 + R - 1 < x.1 0 - R) := by
    simp only [hlo', hhi']
    by_cases h : x.1 0 + 2 * R ≤ hi 0
    · exact ⟨x.1 0 + R + 1, by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨x.1 0 - 2 * R, by omega, by omega, Or.inr (by omega)⟩
  set lo'' : Fin 3 → ℤ := Function.update lo' 0 a0 with hlo''
  set hi'' : Fin 3 → ℤ := Function.update hi' 0 (a0 + R - 1) with hhi''
  set Z : Finset (Fin 3 → ℤ) := box lo'' hi'' with hZ
  have hZQ : Z ⊆ Q := by
    intro z hz
    rw [hZ, mem_box_iff] at hz
    rw [hQ, mem_box_iff]
    intro i
    have h1 := hz i
    by_cases hi0 : i = 0
    · subst hi0
      simp only [hlo'', hhi'', Function.update_self] at h1
      omega
    · simp only [hlo'', hhi'', Function.update_of_ne hi0] at h1
      exact h1
  have hZ0 : ∀ y : box lo hi, y.1 ∈ Z → w y = 0 := by
    intro y hy
    refine hw y (not_le.1 fun hd => ?_)
    rw [hZ, mem_box_iff] at hy
    have h1 := hy 0
    have h2 := (supDist_le_iff _ _ _).1 hd 0
    simp only [hlo'', hhi'', Function.update_self] at h1
    omega
  have hcard : Q.card ≤ 5 * Z.card := by
    rw [hQ, hZ, card_box, card_box, Fin.prod_univ_three, Fin.prod_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hlo'', hhi'', Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20]
    have h1 : (hi' 0 + 1 - lo' 0).toNat ≤ 5 * (a0 + R - 1 + 1 - a0).toNat := by
      simp only [hlo', hhi']
      omega
    have := Nat.mul_le_mul_right (hi' 1 + 1 - lo' 1).toNat h1
    have := Nat.mul_le_mul_right (hi' 2 + 1 - lo' 2).toNat this
    refine this.trans_eq ?_
    ring
  set G : Finset (box lo hi) := univ.filter fun y => y.1 ∈ Z with hG
  have hGF : G ⊆ F := fun y hy => by
    rw [hF, mem_filter]
    exact ⟨mem_univ _, hZQ (mem_filter.1 hy).2⟩
  have hGc : G.card = Z.card := card_filter_mem (hZQ.trans hQsub)
  have hFc : F.card = Q.card := card_filter_mem hQsub
  have hZm : (Z.card : ℝ) * m ^ 2 ≤ E₁ := by
    have h1 : ∑ y ∈ G, (w y - m) ^ 2 = (Z.card : ℝ) * m ^ 2 := by
      rw [← hGc, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      rw [hZ0 y (mem_filter.1 hy).2]
      ring
    rw [← h1]
    exact sum_le_sum_of_subset_of_nonneg hGF fun _ _ _ => sq_nonneg _
  have hQm : (Q.card : ℝ) * m ^ 2 ≤ 5 * E₁ := by
    have h1 : (Q.card : ℝ) ≤ 5 * (Z.card : ℝ) := by exact_mod_cast hcard
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg m)
    linear_combination h2 + 5 * hZm
  have hsum : ∑ y, w y ^ 2 ≤ 12 * E₁ := by
    have h1 : ∑ y, w y ^ 2 = ∑ y ∈ F, w y ^ 2 :=
      (sum_subset (subset_univ F) fun y _ hy => by rw [hsupp y hy]; ring).symm
    have h2 : ∑ y ∈ F, w y ^ 2 ≤ ∑ y ∈ F, (2 * (w y - m) ^ 2 + 2 * m ^ 2) := by
      refine sum_le_sum fun y _ => ?_
      linarith [two_mul_le_add_sq (w y - m) (-m), sq_nonneg (w y - 2 * m)]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hE₁, hFc] at h2
    rw [h1]
    linear_combination h2 + 2 * hQm
  have hsub : ∑ a ∈ F, ∑ b ∈ F, S a b * (w a - w b) ^ 2 ≤ ∑ a, ∑ b, S a b * (w a - w b) ^ 2 := by
    refine (sum_le_sum fun a _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun a _ _ =>
      sum_nonneg fun b _ => mul_nonneg (hnn a b) (sq_nonneg _))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ F) fun b _ _ => mul_nonneg (hnn a b) (sq_nonneg _)
  have h1 := hPo.trans (mul_le_mul_of_nonneg_left hsub (mul_nonneg hC (sq_nonneg _)))
  linear_combination hsum + 12 * h1

/-- The bound `√R` for the solution of the problem on `Q_R` with a source of norm at most `1` (proof of Lemma 5.6). -/
lemma dirichlet_solution {lo hi : Fin 3 → ℤ} {S : Matrix (box lo hi) (box lo hi) ℝ}
    (hsymm : ∀ x y, S x y = S y x) (hrow : ∀ x, ∑ y, S x y = 1) (hnn : ∀ x y, 0 ≤ S x y) {C : ℝ} (hC : 0 < C)
    {n : ℕ}
    (hrowk : ∀ k : ℕ, ∀ x : box lo hi,
      √(∑ y, ((S ^ k) y x) ^ 2) ≤ C * ((1 + (k : ℝ)) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ))))
    (hP : ∀ Q : Finset (Fin 3 → ℤ), ∀ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' → Q = box lo' hi' → Q ⊆ box lo hi →
      ∀ R : ℝ, (∀ i, (boxSide lo' hi' i : ℝ) ≤ R) → ∀ f : box lo hi → ℂ,
        let fQ : ℂ := (∑ y : box lo hi with y.1 ∈ Q, f y) / (Q.card : ℂ)
        ∑ x : box lo hi with x.1 ∈ Q, ‖f x - fQ‖ ^ 2 ≤
          C * R ^ 2 * ∑ x : box lo hi with x.1 ∈ Q, ∑ y : box lo hi with y.1 ∈ Q, S x y * ‖f x - f y‖ ^ 2)
    (x : box lo hi) (R : ℕ) (hR : 1 ≤ R) (hRn : 8 * R ≤ n) (hside : 8 * (R : ℤ) ≤ hi 0 - lo 0 + 1)
    (v : box lo hi → ℝ) (hv : ∑ y, v y ^ 2 ≤ 1) :
    ∃ w : box lo hi → ℝ, (∀ y, |w y| ≤ C * (5 + 2 * (600 * C)) * √(R : ℝ)) ∧
      ∀ y : box lo hi, supDist x.1 y.1 ≤ R → w y - ∑ z, S y z * w z = v y := by
  set q : box lo hi → Prop := fun y => supDist x.1 y.1 ≤ R with hq
  set T : Matrix (box lo hi) (box lo hi) ℝ := fun a b => if q a ∧ q b then S a b else 0 with hT
  set g : box lo hi → ℝ := fun a => if q a then v a else 0 with hg
  have hTnn : ∀ a b, 0 ≤ T a b := fun a b => by
    simp only [hT]
    split_ifs
    exacts [hnn a b, le_rfl]
  have hTS : ∀ a b, T a b ≤ S a b := fun a b => by
    simp only [hT]
    split_ifs
    exacts [le_rfl, hnn a b]
  have hsupp : ∀ (w g' : box lo hi → ℝ), (∀ a, ¬ q a → g' a = 0) → w = g' + T *ᵥ w → ∀ a, ¬ q a → w a = 0 := by
    intro w g' hg' h a ha
    have h1 := congrFun h a
    rw [Pi.add_apply, hg' a ha, zero_add] at h1
    rw [h1]
    exact sum_eq_zero fun b _ => by
      simp only [hT, ha, false_and, ite_false, zero_mul]
  have hTS' : ∀ w : box lo hi → ℝ, (∀ a, ¬ q a → w a = 0) → ∀ a, q a → (T *ᵥ w) a = ∑ b, S a b * w b := by
    intro w hw a ha
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : q b
    · simp only [hT, ha, hb, and_self, ite_true]
    · rw [hw b hb, mul_zero, mul_zero]
  have hco : ∀ w : box lo hi → ℝ, (∀ a, ¬ q a → w a = 0) →
      ∑ a, w a ^ 2 ≤ 600 * C * (R : ℝ) ^ 2 * ∑ a, w a * (w a - (T *ᵥ w) a) := by
    intro w hw
    have h1 := sum_sq_le_dirichlet hnn hC.le hP x R hR hside w
      (fun y hy => hw y (by simp only [hq]; omega))
    have h2 : ∑ a, ∑ b, S a b * (w a - w b) ^ 2 = 2 * ∑ a, w a * (w a - (T *ᵥ w) a) := by
      have h3 : ∀ a, w a * (w a - (T *ᵥ w) a) = w a ^ 2 - ∑ b, S a b * (w a * w b) := by
        intro a
        by_cases ha : q a
        · have e : ∑ b, S a b * (w a * w b) = w a * ∑ b, S a b * w b := by
            rw [mul_sum]
            exact sum_congr rfl fun b _ => by ring
          rw [hTS' w hw a ha, e]
          ring
        · simp [hw a ha]
      have h4 : ∑ a, ∑ b, S a b * w a ^ 2 = ∑ a, w a ^ 2 :=
        sum_congr rfl fun a _ => by rw [← sum_mul, hrow, one_mul]
      have h5 : ∑ a, ∑ b, S a b * w b ^ 2 = ∑ a, w a ^ 2 := by
        rw [sum_comm, ← h4]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hsymm]
      have h6 : ∀ a b, S a b * (w a - w b) ^ 2 =
          S a b * w a ^ 2 + S a b * w b ^ 2 - 2 * (S a b * (w a * w b)) := fun a b => by ring
      simp_rw [h3, h6, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [h4, h5]
      ring
    rw [h2] at h1
    linear_combination h1
  have hdet : (1 - T).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    have hsw := hsupp w 0 (fun _ _ => rfl) (by rw [zero_add, ← hw])
    have h1 := hco w hsw
    rw [← hw] at h1
    simp only [sub_self, mul_zero, sum_const_zero] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (w a)).1
      (le_antisymm h1 (sum_nonneg fun _ _ => sq_nonneg _))
    exact hw0 (funext fun a => eq_zero_of_pow_eq_zero (h2 a (mem_univ a)))
  set w : box lo hi → ℝ := (1 - T)⁻¹ *ᵥ g with hw
  have hweq : w = g + T *ᵥ w := by
    have h1 : (1 - T) *ᵥ w = g := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h1
    exact h1
  have hg0 : ∀ a, ¬ q a → g a = 0 := fun a ha => by simp only [hg, ha, ite_false]
  have hwsupp := hsupp w g hg0 hweq
  have hgv : ∑ a, g a ^ 2 ≤ 1 := by
    refine (sum_le_sum fun a _ => ?_).trans hv
    simp only [hg]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hw2 : √(∑ a, w a ^ 2) ≤ 600 * C * (R : ℝ) ^ 2 := by
    have h1 := hco w hwsupp
    have h2 : ∀ a, w a - (T *ᵥ w) a = g a := fun a => by
      have := congrFun hweq a
      rw [Pi.add_apply] at this
      linarith
    simp only [h2] at h1
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt univ w g
    have h4 : √(∑ a, g a ^ 2) ≤ 1 := Real.sqrt_le_one.2 hgv
    set N := √(∑ a, w a ^ 2) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hNN : N * N = ∑ a, w a ^ 2 := Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    have hK : 0 ≤ 600 * C * (R : ℝ) ^ 2 := by positivity
    have h5 : N * N ≤ (600 * C * (R : ℝ) ^ 2) * N := by
      rw [hNN]
      refine h1.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hK)
      exact (mul_le_mul_of_nonneg_left h4 hN0).trans_eq (mul_one _)
    rcases hN0.lt_or_eq with h | h
    · exact le_of_mul_le_mul_right h5 h
    · rw [← h]
      exact hK
  have hsymmk : ∀ k : ℕ, ∀ a b, (S ^ k) a b = (S ^ k) b a := by
    intro k a b
    have h : S.IsSymm := Matrix.IsSymm.ext fun i j => hsymm j i
    exact (h.pow k).apply b a
  have hrowk' : ∀ k : ℕ, ∀ a, √(∑ b, ((S ^ k) a b) ^ 2) ≤
      C * ((1 + (k : ℝ)) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro k a
    have h := hrowk k a
    simp_rw [hsymmk k _ a] at h
    exact h
  have hentry : ∀ (k : ℕ) (g' : box lo hi → ℝ) (a), |((T ^ k) *ᵥ g') a| ≤
      C * ((1 + (k : ℝ)) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ))) * √(∑ b, g' b ^ 2) := by
    intro k g' a
    refine (abs_mulVec_le_row (A := T ^ k) (B := S ^ k) (fun c d => (pow_le_pow_entry hTnn hTS k c d).1)
      (fun c d => (pow_le_pow_entry hTnn hTS k c d).2) g' a).trans ?_
    exact mul_le_mul_of_nonneg_right (hrowk' k a) (Real.sqrt_nonneg _)
  have hpow : ∀ t : ℝ, (R : ℝ) ≤ t → t ^ (-(3 / 2 : ℝ)) * (R : ℝ) ^ 2 ≤ √(R : ℝ) := by
    intro t ht
    have h1 := Real.rpow_le_rpow_of_nonpos hR0 ht (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
    refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_add hR0, Real.sqrt_eq_rpow]
    norm_num
  have hnR : (R : ℝ) ≤ n := by
    have : R ≤ n := by omega
    exact_mod_cast this
  have hcast : ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 := by push_cast; ring
  have hsum1 : ∑ j ∈ range (R ^ 2), (1 + (j : ℝ)) ^ (-(3 / 4 : ℝ)) ≤ 4 * √(R : ℝ) := by
    refine (sum_rpow_le (R ^ 2)).trans_eq ?_
    rw [hcast, ← Real.rpow_natCast_mul hR0.le, Real.sqrt_eq_rpow]
    norm_num
  have hJ : (1 + (R : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * (R : ℝ) ^ 2 ≤ √(R : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos hR0 2) (show (R : ℝ) ^ 2 ≤ 1 + (R : ℝ) ^ 2 by linarith)
      (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
    have h2 : ((R : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) = (R : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast_mul hR0.le]
      norm_num
    rw [h2] at h1
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (hpow _ le_rfl)
  refine ⟨w, fun y => ?_, fun y hy => ?_⟩
  · have hexp := congrFun (solution_expand hweq (R ^ 2)) y
    rw [Pi.add_apply, Finset.sum_apply] at hexp
    have h1 : |∑ j ∈ range (R ^ 2), ((T ^ j) *ᵥ g) y| ≤
        ∑ j ∈ range (R ^ 2), C * ((1 + (j : ℝ)) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hentry j g y).trans ?_)
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hgv) ?_).trans_eq (mul_one _)
      exact mul_nonneg hC.le (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hcast] at h1
    have h2 := (hentry (R ^ 2) w y).trans (mul_le_mul_of_nonneg_left hw2 (mul_nonneg hC.le
      (add_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))
    rw [hcast] at h2
    have h3 : (R : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ √(R : ℝ) := by
      rw [mul_comm]
      exact hpow _ hnR
    have h4 : ∑ j ∈ range (R ^ 2), (1 + (j : ℝ)) ^ (-(3 / 4 : ℝ)) + (R : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        5 * √(R : ℝ) := by linarith
    have h5 : ((1 + (R : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ))) * (R : ℝ) ^ 2 ≤ 2 * √(R : ℝ) := by
      have h6 := hpow _ hnR
      linear_combination hJ + h6
    have h7 := h1.trans (mul_le_mul_of_nonneg_left h4 hC.le)
    have h8 : |((T ^ (R ^ 2)) *ᵥ w) y| ≤ C * (600 * C) * (2 * √(R : ℝ)) := by
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C * (600 * C) by positivity)
      linear_combination this
    rw [hexp]
    refine (abs_add_le _ _).trans ?_
    linear_combination h7 + h8
  · have h1 := congrFun hweq y
    rw [Pi.add_apply, hTS' w hwsupp y hy] at h1
    have h2 : g y = v y := by
      have : q y := hy
      simp only [hg, this, ite_true]
    linarith

/-! ### Step 3: the iteration -/

/-- The iteration of the decay along the radii `R_top / 8^k` and the choice of the smallest box. -/
lemma iterate {ι : Type*} (u : ι → ℝ) (d : ι → ι → ℕ) (hd0 : ∀ x, d x x = 0) {Rtop R₁ : ℕ} (hR₁ : 1 ≤ R₁)
    {θ ϑ K W h κ : ℝ} (hϑ0 : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2) (hW : 0 ≤ W) (hK : 0 ≤ K) (hh : 0 < h)
    (hκ : 1 ≤ κ) (hgap : 4 * W ≤ K * ((1 / 8 : ℝ) ^ ϑ - θ)) (hfull : ∀ x y, u x - u y ≤ K * √h)
    (hRtop : (Rtop : ℝ) ≤ h) (hhκ : ∀ D : ℕ, Rtop < D → h ≤ κ * D) (hhκ' : 1 ≤ Rtop → h ≤ 2 * κ * Rtop)
    (x y : ι)
    (hstep : ∀ R : ℕ, R₁ ≤ R → R ≤ Rtop → ∀ B : ℝ,
      (∀ a b, d x a ≤ R → d x b ≤ R → u a - u b ≤ B) →
        ∀ a b, d x a ≤ R / 8 → d x b ≤ R / 8 → u a - u b ≤ θ * B + 4 * W * √(R : ℝ)) :
    u x - u y ≤ 16 * κ * R₁ * K * √h * ((1 + (d x y : ℝ)) / h) ^ ϑ := by
  set D : ℕ := max (d x y) R₁ with hD
  set t : ℝ := (1 + (d x y : ℝ)) / h with ht
  have ht0 : 0 < t := div_pos (by positivity) hh
  have hR₁r : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hDr : (D : ℝ) ≤ R₁ * (1 + (d x y : ℝ)) := by
    have h1 : D ≤ R₁ * (1 + d x y) := by
      have h2 : d x y ≤ R₁ * d x y := Nat.le_mul_of_pos_left _ hR₁
      have h3 : R₁ * (1 + d x y) = R₁ + R₁ * d x y := by ring
      omega
    exact_mod_cast h1
  set M : ℝ := 16 * κ * R₁ with hM
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ κ * R₁ := one_le_mul_of_one_le_of_one_le hκ hR₁r
    rw [hM, mul_assoc]
    linarith
  have hfinal : ∀ z : ℝ, 0 ≤ z → z ≤ M * t → z ^ ϑ ≤ M * t ^ ϑ := by
    intro z hz hzt
    refine (Real.rpow_le_rpow hz hzt hϑ0.le).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hM1) ht0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : ϑ ≤ 1)).trans_eq (Real.rpow_one M)
  suffices hz : ∃ z : ℝ, 0 ≤ z ∧ z ≤ M * t ∧ u x - u y ≤ K * √h * z ^ ϑ by
    obtain ⟨z, hz0, hzt, hz⟩ := hz
    refine hz.trans ((mul_le_mul_of_nonneg_left (hfinal z hz0 hzt) (mul_nonneg hK (Real.sqrt_nonneg _))).trans_eq ?_)
    ring
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  by_cases hcase : D ≤ Rtop
  swap
  · refine ⟨M * t, mul_nonneg (zero_le_one.trans hM1) ht0.le, le_rfl, (hfull x y).trans ?_⟩
    refine le_mul_of_one_le_right (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.one_le_rpow ?_ hϑ0.le)
    have h1 := hhκ D (not_le.1 hcase)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hDr hκ0.le)
    have h3 : (1 : ℝ) ≤ κ * R₁ * t := by
      rw [ht, mul_div_assoc', le_div_iff₀ hh, one_mul, mul_assoc]
      exact h2
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ ht0.le)
    rw [hM, mul_assoc]
    have : (0 : ℝ) ≤ κ * R₁ := by positivity
    linarith
  have hD1 : 1 ≤ D := hR₁.trans (le_max_right _ _)
  have hRtop1 : 1 ≤ Rtop := hD1.trans hcase
  have hex : ∃ k : ℕ, Rtop / 8 ^ k < D :=
    ⟨Rtop, by
      rw [Nat.div_eq_of_lt (Nat.lt_pow_self (by norm_num))]
      exact hD1⟩
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, pow_zero, Nat.div_one] at this
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hbelow : ∀ i ≤ k, D ≤ Rtop / 8 ^ i := fun i hi => not_lt.1 (Nat.find_min hex (by omega))
  have hnext : Rtop / 8 ^ (k + 1) < D := by
    have := Nat.find_spec hex
    rwa [hk] at this
  set q : ℝ := (1 / 8 : ℝ) ^ ϑ with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hqk : ∀ j : ℕ, q ^ j = ((1 / 8 : ℝ) ^ j) ^ ϑ := fun j => Real.rpow_pow_comm (by norm_num) _ _
  have hcast : ∀ j : ℕ, ((Rtop / 8 ^ j : ℕ) : ℝ) ≤ h * (1 / 8 : ℝ) ^ j := by
    intro j
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow, div_eq_mul_inv, ← inv_pow, Nat.cast_ofNat, one_div]
    exact mul_le_mul_of_nonneg_right hRtop (by positivity)
  have hind : ∀ j ≤ k, ∀ a b, d x a ≤ Rtop / 8 ^ j → d x b ≤ Rtop / 8 ^ j → u a - u b ≤ K * √h * q ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ a b _ _
      rw [pow_zero, mul_one]
      exact hfull a b
    | succ j ih =>
      intro hj a b ha hb
      have hR : R₁ ≤ Rtop / 8 ^ j := (le_max_right _ _).trans (hbelow j (by omega))
      have hdiv : Rtop / 8 ^ j / 8 = Rtop / 8 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have h1 := hstep _ hR (Nat.div_le_self _ _) _ (ih (by omega)) a b (hdiv ▸ ha) (hdiv ▸ hb)
      have hsq : √((Rtop / 8 ^ j : ℕ) : ℝ) ≤ √h * q ^ j := by
        refine (Real.sqrt_le_sqrt (hcast j)).trans ?_
        rw [Real.sqrt_mul hh.le, hqk, Real.sqrt_eq_rpow ((1 / 8 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)) hϑ2) (Real.sqrt_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * W by linarith)
      have h3 := mul_le_mul_of_nonneg_right hgap (show 0 ≤ √h * q ^ j from
        mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0.le _))
      rw [pow_succ]
      linear_combination h1 + h2 + h3
  have hx : d x x ≤ Rtop / 8 ^ k := by
    rw [hd0]
    exact Nat.zero_le _
  have hy : d x y ≤ Rtop / 8 ^ k := (le_max_left _ _).trans (hbelow k le_rfl)
  have h1 := hind k le_rfl x y hx hy
  rw [hqk] at h1
  refine ⟨(1 / 8 : ℝ) ^ k, by positivity, ?_, h1⟩
  have h2 : Rtop < D * 8 ^ (k + 1) := (Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _)).1 hnext
  have h3 : (Rtop : ℝ) ≤ D * 8 ^ (k + 1) := by exact_mod_cast h2.le
  have h4 : h ≤ 2 * κ * (D * 8 ^ (k + 1)) :=
    (hhκ' hRtop1).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : h ≤ M * (1 + (d x y : ℝ)) * 8 ^ k := by
    refine h4.trans ?_
    have h6 := mul_le_mul_of_nonneg_left hDr (show 0 ≤ 16 * κ * 8 ^ k by positivity)
    rw [hM, pow_succ]
    linear_combination h6
  rw [one_div, inv_pow, ht, mul_div_assoc', le_div_iff₀ hh, inv_mul_le_iff₀ (pow_pos (by norm_num) _)]
  linear_combination h5

/-- **Lemma 5.6**. -/
theorem proof : QD.M1Walk.Stmt → QD.DelmotteHeatKernel.Stmt → QD.DelmotteOscillation.Stmt → QD.M1Oscillation.Stmt := by
  intro h₁ _ h₃ cstar hc0 hc12 A hA
  obtain ⟨R₀, θ, hθ2, hθ1, hcon⟩ := contraction h₃ hc0
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ2
  have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  set ϑ : ℝ := min (1 / 4) (-Real.log θ / (2 * Real.log 8)) with hϑ
  have hϑ0 : 0 < ϑ := lt_min (by norm_num) (div_pos (neg_pos.2 hlog) (mul_pos two_pos hlog8))
  have hϑ4 : ϑ ≤ 1 / 4 := min_le_left _ _
  have hq : θ < (1 / 8 : ℝ) ^ ϑ := by
    have h1 : ϑ * (2 * Real.log 8) ≤ -Real.log θ :=
      (le_div_iff₀ (mul_pos two_pos hlog8)).1 (min_le_right _ _)
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
    refine (Real.log_lt_iff_lt_exp hθ0).1 ?_
    linarith
  refine ⟨ϑ, hϑ0, by linarith, ?_⟩
  intro a b ha hab hb C₀ hC₀
  obtain ⟨C, c, hC, hc, Cm, h₁⟩ := h₁ cstar hc0 hc12 a b ha hab hb A hA C₀ hC₀
  set R₁ : ℕ := 4 * R₀ + 4 with hR₁
  set W : ℝ := C * (5 + 2 * (600 * C)) with hW
  have hW0 : 0 < W := by rw [hW]; positivity
  set K : ℝ := max (2 * C) (4 * W / ((1 / 8 : ℝ) ^ ϑ - θ)) with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set κ : ℝ := max 1 (8 * A * C₀) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hR₁r : (1 : ℝ) ≤ R₁ := by
    have : 1 ≤ R₁ := by omega
    exact_mod_cast this
  have hM1 : 1 ≤ 16 * κ * (R₁ : ℝ) := by
    have h1 : (1 : ℝ) ≤ κ * R₁ := one_le_mul_of_one_le_of_one_le hκ1 hR₁r
    rw [mul_assoc]
    linarith
  refine ⟨16 * κ * R₁ * K, mul_pos (one_pos.trans_le hM1) hK0, ?_⟩
  intro Λ lo hi n hlo hΛ hn hnA cf hell hdeg E η hE hη0 hη1 s hs0 hs1 hτη S m₁ m₂ Km h hh₀ x y
  subst hΛ
  have hh : 0 < h := Real.rpow_pos_of_pos hτη _
  have hnn : ∀ z j, 0 ≤ cf z j := fun z j => hc0.le.trans (hell z j)
  obtain ⟨-, hrowk, hP, -, hres⟩ := h₁ _ lo hi n hlo rfl hn hnA cf hell hdeg
  have hres := hres E E η hE hE hη0 hη1 true false s hs0 hs1 hτη
  have hSsymm : ∀ z w, S z w = S w z := QD.Lib.Walk.walkMatrix_symm
  have hSrow : ∀ z, ∑ w, S z w = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hSnn : ∀ z w, 0 ≤ S z w := QD.Lib.Walk.walkMatrix_nonneg hnn hdeg
  have hSdiag : ∀ z, 1 / 2 ≤ S z z := QD.Lib.Walk.half_le_walkMatrix_diag hnn hdeg
  -- the semicircle values and `λ = |m|⁻²`
  set m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E with hm
  have hm₁ : m₁ = m := rfl
  have hm₂ : m₂ = conj m := by
    change (if 0 < η then scStieltjes ⟨E, -η⟩ else conj (mscBoundary E)) = conj m
    rw [hm]
    split_ifs
    · rw [← QD.Lib.Semicircle.scStieltjes_conj]
      rfl
    · rfl
  have hE2 : |E| < 2 := by
    rw [abs_lt]
    exact ⟨ha.trans_le hE.1, hE.2.trans_lt hb⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have := (QD.Lib.Semicircle.param_root hE2 hη0 true ⟨E, η⟩ m rfl (by rw [hm]; rfl)).2.2.1
    rw [h0, Complex.zero_im] at this
    exact this rfl
  set r : ℝ := (‖m‖ ^ 2)⁻¹ with hr
  have hsq0 : 0 < ‖m‖ ^ 2 := pow_pos (norm_pos_iff.2 hm0) 2
  have hr1 : 1 ≤ r ∧ s < r := by
    by_cases hη : 0 < η
    · have h1 : ‖m‖ < 1 := by
        rw [hm, ite_eq_left hη]
        exact (QD.Lib.Semicircle.scStieltjes_equation (z := ⟨E, η⟩) hη).2
      have h2 : 1 < r := (one_lt_inv₀ hsq0).2 (pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero)
      exact ⟨h2.le, hs1.trans_lt h2⟩
    · have h1 : ‖m‖ = 1 := by
        rw [hm, ite_eq_right hη]
        refine QD.Lib.BranchRegularity.norm_mscBoundary ?_
        have := abs_lt.1 hE2
        nlinarith
      have h2 : r = 1 := by rw [hr, h1]; norm_num
      have h3 : η = 0 := le_antisymm (not_lt.1 hη) hη0
      exact ⟨h2.ge, by linarith⟩
  have hlam : walkLambda m (conj m) = (r : ℂ) := by
    rw [walkLambda, Complex.mul_conj', hr]
    push_cast
    rfl
  -- the resolvent is the real matrix `N = (r - s S)⁻¹`
  simp only [ite_true, Bool.false_eq_true, ite_false] at hres
  change h ≤ C₀ * n → IsUnit (walkLambda m₁ m₂ • (1 : Matrix (box lo hi) (box lo hi) ℂ) - (s : ℂ) • cplx S) ∧
    (∀ z w : box lo hi, ‖Km z w‖ ≤ C / (1 + (supDist z.1 w.1 : ℝ)) * Real.exp (-c * (supDist z.1 w.1 : ℝ) / h)) ∧
    (∀ z w : box lo hi, √(∑ v, ‖Km v w‖ ^ 2) + √(∑ v, ‖Km z v‖ ^ 2) ≤ C * √h) ∧ _ at hres
  obtain ⟨hunit, -, hcol, -⟩ := hres hh₀
  set M : Matrix (box lo hi) (box lo hi) ℝ := r • 1 - s • S with hM
  have hcM : walkLambda m₁ m₂ • (1 : Matrix (box lo hi) (box lo hi) ℂ) - (s : ℂ) • cplx S =
      Complex.ofRealHom.mapMatrix M := by
    rw [hm₁, hm₂, hlam]
    ext z w
    simp only [hM, cplx, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    split_ifs <;> push_cast <;> ring
  have hMdet : M.det ≠ 0 := by
    intro h0
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hunit
    rw [hcM, ← RingHom.map_det, h0, map_zero] at h1
    exact not_isUnit_zero h1
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.2 hMdet
  set N := M⁻¹ with hN
  have hKN : ∀ z w, Km z w = (N z w : ℂ) := by
    intro z w
    have h1 : Km = Complex.ofRealHom.mapMatrix N := by
      change (walkLambda m₁ m₂ • (1 : Matrix (box lo hi) (box lo hi) ℂ) - (s : ℂ) • cplx S)⁻¹ = _
      rw [hcM]
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul, hN, Matrix.mul_nonsing_inv _ hMunit, map_one]
    rw [h1]
    rfl
  have hNsymm : ∀ z w, N z w = N w z := by
    have h1 : M.IsSymm := by
      refine Matrix.IsSymm.ext fun i j => ?_
      simp only [hM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hSsymm j i, eq_comm]
    have h2 : N.IsSymm := by rw [Matrix.IsSymm, hN, Matrix.transpose_nonsing_inv, h1.eq]
    exact fun z w => h2.apply w z
  have hrownorm : ∀ z, √(∑ w, N z w ^ 2) ≤ C * √h := by
    intro z
    have h1 := hcol z z
    simp only [hKN, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h1
  -- the test vector
  set δ : box lo hi → ℝ := fun w => N x w - N y w with hδ
  have hgoal : √(∑ w, ‖Km x w - Km y w‖ ^ 2) = √(∑ w, δ w ^ 2) := by
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [hKN, hKN, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hgoal]
  set L := √(∑ w, δ w ^ 2) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLL : L ^ 2 = ∑ w, δ w ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  set f : box lo hi → ℝ := fun w => δ w / L with hf
  have hf2 : ∑ w, f w ^ 2 ≤ 1 := by
    simp only [hf, div_pow, ← sum_div, ← hLL]
    exact div_self_le_one _
  set u : box lo hi → ℝ := N *ᵥ f with hu
  have huxy : u x - u y = L := by
    have h1 : u x - u y = ∑ w, δ w * f w := by
      simp only [hu, Matrix.mulVec, dotProduct, hδ, sub_mul, sum_sub_distrib]
    have h2 : ∑ w, δ w * f w = L ^ 2 / L := by
      rw [hLL, sum_div]
      exact sum_congr rfl fun w _ => by simp only [hf]; ring
    rw [h1, h2, sq, mul_self_div_self]
  have hMu : ∀ z, r * u z - s * ∑ w, S z w * u w = f z := by
    intro z
    have h1 : M *ᵥ u = f := by
      rw [hu, Matrix.mulVec_mulVec, hN, Matrix.mul_nonsing_inv _ hMunit, Matrix.one_mulVec]
    have h2 := congrFun h1 z
    rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    exact h2
  have hubound : ∀ z, |u z| ≤ C * √h := by
    intro z
    have h1 := abs_mulVec_le_row (A := 1) (B := 1) (n := box lo hi)
      (fun c d => by rw [Matrix.one_apply]; split_ifs <;> norm_num) (fun _ _ => le_rfl) u z
    have h2 : |u z| ≤ √(∑ w, N z w ^ 2) * √(∑ w, f w ^ 2) := by
      have h3 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun w => |N z w|) fun w => |f w|
      simp only [sq_abs, ← abs_mul] at h3
      exact (abs_sum_le_sum_abs _ _).trans h3
    refine h2.trans ?_
    refine (mul_le_mul (hrownorm z) (Real.sqrt_le_one.2 hf2) (Real.sqrt_nonneg _)
      (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans_eq (mul_one _)
  have hfull : ∀ z w, u z - u w ≤ K * √h := by
    intro z w
    have h1 := (abs_le.1 (hubound z)).2
    have h2 := (abs_le.1 (hubound w)).1
    have h3 := mul_le_mul_of_nonneg_right (show 2 * C ≤ K from le_max_left _ _) (Real.sqrt_nonneg h)
    linarith
  set v : box lo hi → ℝ := fun z => u z - ∑ w, S z w * u w with hv
  have hv2 : ∑ z, v z ^ 2 ≤ 1 := by
    have h1 := sum_sq_sub_le hSsymm hSrow hSnn hSdiag hr1.1 hs0 hs1 u
    simp only [hMu] at h1
    exact h1.trans hf2
  -- the radii
  have hA0 : 0 < A := one_pos.trans_le hA
  have h8A : 0 < 8 * A := by linarith
  set Rtop : ℕ := min ⌊h⌋₊ ⌊(n : ℝ) / (8 * A)⌋₊ with hRtop
  have hn8 : 0 ≤ (n : ℝ) / (8 * A) := div_nonneg (Nat.cast_nonneg _) h8A.le
  have hRtoph : (Rtop : ℝ) ≤ h := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hh.le)
  have hRtopn : (Rtop : ℝ) ≤ (n : ℝ) / (8 * A) := (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le hn8)
  have hnear : ∀ D : ℕ, Rtop < D → h ≤ κ * D := by
    intro D hD
    have h1 : (Rtop : ℝ) + 1 ≤ D := by exact_mod_cast hD
    have h2 : min h ((n : ℝ) / (8 * A)) < Rtop + 1 := by
      rcases le_total ⌊h⌋₊ ⌊(n : ℝ) / (8 * A)⌋₊ with hle | hle
      · rw [hRtop, min_eq_left hle]
        exact (min_le_left _ _).trans_lt (Nat.lt_floor_add_one _)
      · rw [hRtop, min_eq_right hle]
        exact (min_le_right _ _).trans_lt (Nat.lt_floor_add_one _)
    have h3 : h ≤ κ * min h ((n : ℝ) / (8 * A)) := by
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hκ1)]
      refine le_min (le_mul_of_one_le_left hh.le hκ1) (hh₀.trans ?_)
      have h4 : C₀ * (n : ℝ) = 8 * A * C₀ * ((n : ℝ) / (8 * A)) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hn8
    exact h3.trans (mul_le_mul_of_nonneg_left (h2.le.trans h1) (zero_le_one.trans hκ1))
  have hnear' : 1 ≤ Rtop → h ≤ 2 * κ * Rtop := by
    intro h1
    have h2 := hnear (Rtop + 1) (Nat.lt_succ_self _)
    have h3 : ((Rtop + 1 : ℕ) : ℝ) ≤ 2 * Rtop := by
      have : Rtop + 1 ≤ 2 * Rtop := by omega
      exact_mod_cast this
    exact h2.trans ((mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hκ1)).trans_eq (by ring))
  -- one step of the decay
  have hstep : ∀ z : box lo hi, ∀ R : ℕ, R₁ ≤ R → R ≤ Rtop → ∀ B : ℝ,
      (∀ a b : box lo hi, supDist z.1 a.1 ≤ R → supDist z.1 b.1 ≤ R → u a - u b ≤ B) →
        ∀ a b : box lo hi, supDist z.1 a.1 ≤ R / 8 → supDist z.1 b.1 ≤ R / 8 →
          u a - u b ≤ θ * B + 4 * W * √(R : ℝ) := by
    intro z R hR hRt B hB p q hp hq'
    have hR1 : 1 ≤ R := by omega
    have h8 : 8 * A * (R : ℝ) ≤ n := by
      have h1 : (R : ℝ) ≤ (n : ℝ) / (8 * A) := (Nat.cast_le.2 hRt).trans hRtopn
      rw [le_div_iff₀ h8A] at h1
      linarith
    have h8n : 8 * R ≤ n := by
      have h1 : (8 : ℝ) * R ≤ n := by
        refine le_trans ?_ h8
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact_mod_cast h1
    have hside : 8 * (R : ℤ) ≤ hi 0 - lo 0 + 1 := by
      have h1 : A * (8 * (R : ℝ)) ≤ A * (boxSide lo hi 0 : ℝ) := by
        refine le_trans (le_of_eq ?_) (h8.trans (hnA 0))
        ring
      have h2 := le_of_mul_le_mul_left h1 hA0
      have h3 : 8 * (R : ℤ) ≤ boxSide lo hi 0 := by exact_mod_cast h2
      exact h3
    obtain ⟨w, hwb, hweq⟩ := dirichlet_solution hSsymm hSrow hSnn hC hrowk hP z R hR1 h8n hside v hv2
    rw [← hW] at hwb
    have hr4 : R₀ ≤ R / 4 := by omega
    have h4r : 4 * (R / 4) ≤ R := Nat.mul_div_le R 4
    have h84 : R / 8 ≤ R / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
    set g : box lo hi → ℝ := fun a => u a - w a with hg
    have hharm : ∀ a : box lo hi, supDist z.1 a.1 + 1 ≤ 4 * (R / 4) → ∑ b, S a b * g b = g a := by
      intro a ha
      have h1 := hweq a (by omega)
      have h2 : ∑ b, S a b * g b = ∑ b, S a b * u b - ∑ b, S a b * w b := by
        simp only [hg, mul_sub, sum_sub_distrib]
      simp only [hv] at h1
      simp only [h2]
      simp only [hg]
      linarith
    have hosc : ∀ a b : box lo hi, supDist z.1 a.1 ≤ 4 * (R / 4) → supDist z.1 b.1 ≤ 4 * (R / 4) →
        g a - g b ≤ B + 2 * (W * √(R : ℝ)) := by
      intro a b ha hb
      have h1 := hB a b (ha.trans h4r) (hb.trans h4r)
      have h2 := (abs_le.1 (hwb a)).1
      have h3 := (abs_le.1 (hwb b)).2
      simp only [hg]
      linarith
    have h1 := hcon lo hi hlo cf hell hdeg z (R / 4) hr4 g hharm _ hosc p q (hp.trans h84) (hq'.trans h84)
    have h2 := (abs_le.1 (hwb p)).2
    have h3 := (abs_le.1 (hwb q)).1
    have h4 : θ * (W * √(R : ℝ)) ≤ W * √(R : ℝ) :=
      mul_le_of_le_one_left (mul_nonneg hW0.le (Real.sqrt_nonneg _)) hθ1.le
    simp only [hg] at h1
    linear_combination h1 + h2 + h3 + 2 * h4
  have hgap : 4 * W ≤ K * ((1 / 8 : ℝ) ^ ϑ - θ) := by
    rw [← div_le_iff₀ (sub_pos.2 hq)]
    exact le_max_right _ _
  have hdecay := iterate u (fun a b => supDist a.1 b.1) (fun a => Nat.le_zero.1
      ((supDist_le_iff _ _ _).2 fun i => by simp)) (show 1 ≤ R₁ by omega) hϑ0 (by linarith : ϑ ≤ 1 / 2)
    hW0.le hK0.le hh hκ1 hgap hfull hRtoph hnear hnear' x y (hstep x)
  rw [huxy] at hdecay
  have htriv : L ≤ 16 * κ * R₁ * K * √h := by
    rw [← huxy]
    refine (hfull x y).trans ?_
    rw [mul_assoc (16 * κ * (R₁ : ℝ))]
    exact le_mul_of_one_le_left (mul_nonneg hK0.le (Real.sqrt_nonneg _)) hM1
  rcases le_total (((1 + (supDist x.1 y.1 : ℝ)) / h) ^ ϑ) 1 with hmin | hmin
  · rw [min_eq_right hmin]
    exact hdecay
  · rw [min_eq_left hmin, mul_one]
    exact htriv

end QD.M1Oscillation
