module

public import QD.Defs.M6.Profiles
public import QD.Defs.M1.Shifted
public import QD.Lib.Walk
public import QD.Lib.Schur
public import QD.Lib.SupDist
public import QD.Lib.Shells
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Jacobian of the trace equation near the reference ((10.12), §10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Finset

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The `ℓ^∞` distance of two sites of `Λ`. -/
@[expose] def dist3 (x y : Λ) : ℕ := supDist x.1 y.1

lemma dist3_comm (x y : Λ) : dist3 x y = dist3 y x := QD.Lib.SupDist.supDist_comm _ _

lemma dist3_self (x : Λ) : dist3 x x = 0 := QD.Lib.Walk.supDist_self _

lemma dist3_triangle (x y z : Λ) : dist3 x z ≤ dist3 x y + dist3 y z :=
  QD.Lib.Walk.supDist_triangle _ _ _

/-! ### The reference inverse `(1 - a S)⁻¹` -/

lemma ref_inverse {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B))
    (hB : ‖B‖ ≤ 1) (hBr : ∀ x y : Λ, B x y ≠ 0 → supDist x.1 y.1 ≤ 1) {a : ℂ} {κ : ℝ}
    (ha : ‖a‖ ≤ 1) (hre : a.re ≤ 1 - 2 * κ ^ 2) (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) :
    IsUnit (1 - a • cplx S) ∧ ‖(1 - a • cplx S)⁻¹‖ ≤ 2 * (1 - √(1 - 8 * κ ^ 2 / 9))⁻¹ ∧
      ∀ x y : Λ, ‖(1 - a • cplx S)⁻¹ x y‖
        ≤ 2 * (1 - √(1 - 8 * κ ^ 2 / 9))⁻¹ * √(1 - 8 * κ ^ 2 / 9) ^ dist3 x y := by
  set ρ := √(1 - 8 * κ ^ 2 / 9) with hρ
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = 1 - 8 * κ ^ 2 / 9 := Real.sq_sqrt (by linarith)
  have hρ1 : ρ < 1 := by nlinarith only [hρ2, hκ2, hρ0]
  have h2a : (1 : ℝ) ≤ ‖2 - a‖ := by
    have h := norm_sub_norm_le (2 : ℂ) a
    rw [Complex.norm_ofNat] at h
    linarith
  have h2a0 : (2 - a : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2a3 : ‖2 - a‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith
  have hratio : ‖a / (2 - a)‖ ≤ ρ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hρ0 ?_
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), hρ2]
    have e : ‖2 - a‖ ^ 2 = ‖a‖ ^ 2 + 4 - 4 * a.re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have h9 : ‖2 - a‖ ^ 2 ≤ 9 := by nlinarith only [h2a3, h2a]
    nlinarith only [e, h9, hre, hκ2]
  set A : Matrix Λ Λ ℂ := (a / (2 - a)) • B with hA
  have hAn : ‖A‖ ≤ ρ := by
    rw [hA, norm_smul]
    exact (mul_le_mul hratio hB (norm_nonneg _) hρ0).trans_eq (mul_one _)
  have hAr : ∀ x y : Λ, A x y ≠ 0 → dist3 x y ≤ 1 := fun x y h => by
    refine hBr x y fun h0 => h ?_
    simp [hA, h0]
  have h1a : (1 - a / 2 : ℂ) ≠ 0 := by
    have e : (1 - a / 2 : ℂ) = (2 - a) / 2 := by ring
    rw [e]
    exact div_ne_zero h2a0 two_ne_zero
  have hfac : 1 - a • cplx S = (1 - a / 2) • (1 - A) := by
    have e : (1 - a / 2) * (a / (2 - a)) = a / 2 := by field_simp
    rw [hSB, hA, smul_sub, smul_smul, smul_smul, e]
    module
  have hinv1 := QD.Lib.Walk.isUnit_and_norm_inv_le (A := A) (a := 1) hAn (by simpa using hρ1)
  rw [one_smul, norm_one] at hinv1
  have hdet : IsUnit (1 - A).det := (Matrix.isUnit_iff_isUnit_det _).1 hinv1.1
  have hinv : (1 - a • cplx S)⁻¹ = (1 - a / 2)⁻¹ • (1 - A)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1a, one_smul,
      Matrix.mul_nonsing_inv _ hdet]
  have hc : ‖(1 - a / 2 : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : (1 / 2 : ℝ) ≤ ‖1 - a / 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (a / 2)
      rw [norm_one, norm_div, Complex.norm_ofNat] at h
      linarith
    exact (inv_anti₀ (by norm_num) this).trans_eq (by norm_num)
  have hρi : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨?_, ?_, fun x y => ?_⟩
  · rw [hfac]
    exact hinv1.1.smul (Units.mk0 _ h1a)
  · rw [hinv, norm_smul]
    exact mul_le_mul hc hinv1.2 (norm_nonneg _) zero_le_two
  · rw [hinv, Matrix.smul_apply, norm_smul]
    have := QD.Lib.Walk.norm_inv_one_sub_apply_le hAn hρ1 (dist3 (Λ := Λ)) dist3_self
      dist3_triangle hAr x y
    refine (mul_le_mul hc this (norm_nonneg _) zero_le_two).trans_eq ?_
    ring

/-! ### Exponential sums -/

lemma exp_sum_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (T : Finset (Fin 3 → ℤ)) (y : Fin 3 → ℤ),
      ∑ w ∈ T, ρ ^ supDist w y * (1 + (supDist w y : ℝ)) ^ p ≤ E := by
  set k := ⌈p⌉₊ with hk
  set F : ℕ → ℝ := fun j => ρ ^ j * (1 + (j : ℝ)) ^ p with hF
  set G : ℕ → ℝ := fun j => 27 * (1 + (j : ℝ)) ^ 2 * (ρ ^ j * (1 + (j : ℝ)) ^ k) with hG
  have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (pow_nonneg hρ0 _)
    (Real.rpow_nonneg (by positivity) _)
  have hG0 : ∀ j, 0 ≤ G j := fun j => by positivity
  have hsum : Summable G := by
    have h1 : Summable fun j : ℕ => (j : ℝ) ^ (k + 2) * ρ ^ j :=
      summable_pow_mul_geometric_of_norm_lt_one _ (by rwa [Real.norm_of_nonneg hρ0])
    have h2 : Summable fun j : ℕ => ρ ^ j := summable_geometric_of_lt_one hρ0 hρ1
    refine Summable.of_nonneg_of_le hG0 (fun j => ?_)
      (((h1.add h2).mul_left (27 * 2 ^ (k + 2))))
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have key : (1 + (j : ℝ)) ^ (k + 2) ≤ 2 ^ (k + 2) * ((j : ℝ) ^ (k + 2) + 1) := by
      have h3 : 1 + (j : ℝ) ≤ 2 * max (j : ℝ) 1 := by
        have := le_max_left (j : ℝ) 1
        have := le_max_right (j : ℝ) 1
        linarith
      refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total (j : ℝ) 1 with h | h
      · rw [max_eq_right h, one_pow]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right zero_le_one
    calc G j = 27 * ρ ^ j * (1 + (j : ℝ)) ^ (k + 2) := by
          simp only [hG]
          ring
      _ ≤ 27 * ρ ^ j * (2 ^ (k + 2) * ((j : ℝ) ^ (k + 2) + 1)) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg (by norm_num) (pow_nonneg hρ0 _))
      _ = _ := by ring
  have hG1 : 0 ≤ ∑' j, G j := tsum_nonneg hG0
  refine ⟨(∑' j, G j) + 1, by linarith, fun T y => ?_⟩
  obtain ⟨N, hN⟩ := QD.Lib.Shells.sum_radial_le T y F hF0
  refine le_trans hN (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  refine le_trans (sum_le_sum fun j _ => ?_) (hsum.sum_le_tsum (range N) fun j _ => hG0 j)
  have h1 : (1 : ℝ) ≤ 1 + j := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have h2 : (1 + (j : ℝ)) ^ p ≤ (1 + (j : ℝ)) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ0 _))
    (by positivity)

/-! ### Profiles -/

/-- The squared profile on the sites of `Λ`. -/
@[expose] noncomputable def prof (Cpr q h : ℝ) (x y : Λ) : ℝ := M6.sqProfile Cpr q h x.1 y.1

lemma prof_comm (Cpr q h : ℝ) (x y : Λ) : prof Cpr q h x y = prof Cpr q h y x := by
  unfold prof M6.sqProfile
  rw [QD.Lib.SupDist.supDist_comm]

variable {Cpr q h : ℝ}

lemma prof_pos (hL : 0 < Cpr * q * h) (x y : Λ) : 0 < prof Cpr q h x y := by
  unfold prof M6.sqProfile
  have : 0 ≤ (supDist x.1 y.1 : ℝ) / (Cpr * q * h) := div_nonneg (Nat.cast_nonneg _) hL.le
  exact mul_pos (inv_pos.2 (by positivity)) (Real.rpow_pos_of_pos (by linarith) _)

lemma prof_self (x : Λ) : prof Cpr q h x x = 1 := by
  simp [prof, M6.sqProfile, QD.Lib.Walk.supDist_self]

/-- Changing the first site costs a polynomial factor in the distance moved. -/
lemma prof_ratio (hL : 1 ≤ Cpr * q * h) (hq : 0 ≤ q) (x u w : Λ) :
    prof Cpr q h u w ≤ (1 + (dist3 x u : ℝ)) ^ (q + 1) * prof Cpr q h x w := by
  have htri : (dist3 x w : ℝ) ≤ dist3 x u + dist3 u w := by
    exact_mod_cast dist3_triangle x u w
  unfold prof M6.sqProfile
  change (1 + (dist3 u w : ℝ))⁻¹ * (1 + (dist3 u w : ℝ) / (Cpr * q * h)) ^ (-q)
    ≤ (1 + (dist3 x u : ℝ)) ^ (q + 1) * ((1 + (dist3 x w : ℝ))⁻¹
      * (1 + (dist3 x w : ℝ) / (Cpr * q * h)) ^ (-q))
  have hr : (0 : ℝ) ≤ dist3 x u := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ dist3 u w := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ dist3 x w := Nat.cast_nonneg _
  generalize (dist3 x u : ℝ) = r at *
  generalize (dist3 u w : ℝ) = t at *
  generalize (dist3 x w : ℝ) = d at *
  generalize Cpr * q * h = L at *
  have hL0 : 0 < L := by linarith
  have htL : 0 ≤ t / L := div_nonneg ht hL0.le
  have hdL : 0 ≤ d / L := div_nonneg hd hL0.le
  have h1 : (1 + t)⁻¹ ≤ (1 + r) * (1 + d)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [htri, mul_nonneg hr ht]
  have h2 : 1 + d / L ≤ (1 + t / L) * (1 + r) := by
    have e1 : d / L ≤ r / L + t / L := by
      rw [← add_div]
      gcongr
    have e2 : r / L ≤ r := div_le_self hr hL
    nlinarith only [e1, e2, mul_nonneg htL hr]
  have h3 : (1 + t / L) ^ (-q) ≤ (1 + r) ^ q * (1 + d / L) ^ (-q) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith), ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
      ← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) h2 hq
  refine (mul_le_mul h1 h3 (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg (by linarith) (inv_nonneg.2 (by linarith)))).trans_eq ?_
  rw [Real.rpow_add_one (by linarith : (1 + r) ≠ 0)]
  ring

/-! ### The Neumann step -/

/-- If `N` is small against the profile, then `1 - N` is invertible and `(1 - N)⁻¹ - 1` is small against the profile. -/
lemma neumann {f : Λ → Λ → ℝ} (hf : ∀ x y, 0 < f x y) {N : Matrix Λ Λ ℂ} {κ Ss V : ℝ}
    (hκ : 0 ≤ κ) (hsum : ∀ x, ∑ y, f x y ≤ Ss) (hconv : ∀ x y, ∑ u, f x u * f u y ≤ V * f x y)
    (hN : ∀ x y, ‖N x y‖ ≤ κ * f x y) (h1 : κ * Ss ≤ 1 / 2) (h2 : κ * V ≤ 1 / 2) :
    IsUnit (1 - N) ∧ ∀ x y, ‖((1 - N)⁻¹ - 1) x y‖ ≤ 2 * κ * f x y := by
  have hunit : IsUnit (1 - N) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    rw [← sub_eq_zero]
    set z := v - w with hz
    have hz0 : (1 - N) *ᵥ z = 0 := by rw [hz, Matrix.mulVec_sub, hvw, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz0
    have hb : ‖z‖ ≤ 1 / 2 * ‖z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
      conv_lhs => rw [hz0]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y, ‖N x y * z y‖ ≤ ∑ y, κ * f x y * ‖z‖ := by
            refine sum_le_sum fun y _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hN x y) (norm_le_pi_norm z y) (norm_nonneg _)
              (mul_nonneg hκ (hf x y).le)
        _ = κ * (∑ y, f x y) * ‖z‖ := by rw [mul_sum, sum_mul]
        _ ≤ 1 / 2 * ‖z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (mul_le_mul_of_nonneg_left (hsum x) hκ).trans h1
    have : ‖z‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact norm_eq_zero.1 this
  refine ⟨hunit, ?_⟩
  set Z := (1 - N)⁻¹ - 1 with hZ
  have hdet : IsUnit (1 - N).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hfix : Z = N + N * Z := by
    have h3 := Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h3
    rw [hZ, Matrix.mul_sub, Matrix.mul_one]
    conv_lhs => rw [h3]
    abel
  intro x y
  have : Nonempty (Λ × Λ) := ⟨(x, y)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Λ × Λ => ‖Z p.1 p.2‖ / f p.1 p.2
  set φ := ‖Z p.1 p.2‖ / f p.1 p.2 with hφ
  have hφ0 : 0 ≤ φ := div_nonneg (norm_nonneg _) (hf _ _).le
  have hZb : ∀ a b, ‖Z a b‖ ≤ φ * f a b := fun a b => (div_le_iff₀ (hf a b)).1 (hp (a, b))
  have hstep : ∀ a b, ‖Z a b‖ ≤ (κ + φ / 2) * f a b := by
    intro a b
    have e : Z a b = N a b + ∑ u, N a u * Z u b := by
      conv_lhs => rw [hfix]
      rfl
    have hs : ‖∑ u, N a u * Z u b‖ ≤ κ * φ * (V * f a b) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ u, ‖N a u * Z u b‖ ≤ ∑ u, κ * φ * (f a u * f u b) := by
            refine sum_le_sum fun u _ => ?_
            rw [norm_mul]
            refine (mul_le_mul (hN a u) (hZb u b) (norm_nonneg _)
              (mul_nonneg hκ (hf a u).le)).trans_eq ?_
            ring
        _ ≤ κ * φ * (V * f a b) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hconv a b) (mul_nonneg hκ hφ0)
    have h4 : κ * φ * (V * f a b) ≤ φ / 2 * f a b := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hφ0 (hf a b).le)
      linear_combination this
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := hN a b
    linear_combination this + hs + h4
  have hφ2 : φ ≤ 2 * κ := by
    have : φ ≤ κ + φ / 2 := (div_le_iff₀ (hf _ _)).2 (hstep p.1 p.2)
    linarith
  exact (hZb x y).trans (mul_le_mul_of_nonneg_right hφ2 (hf x y).le)

/-! ### The Jacobian -/

/-- The Jacobian near the reference. `J₀ = (1 - a S)⁻¹ (1 - s a S)` and `1 - τ X S = J₀⁻¹ - τ E S`. -/
lemma jacobian_step {S : Matrix Λ Λ ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hSs : ∀ x y, S x y = S y x)
    (hS1 : ∀ x, ∑ y, S x y = 1) (hSr : ∀ x y : Λ, S x y ≠ 0 → dist3 x y ≤ 1)
    (hL : 1 ≤ Cpr * q * h) (hq : 0 ≤ q)
    {X K J₀ : Matrix Λ Λ ℂ} {τ ε ρ C₀ E₀ Cs Cv h2 : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ)
    (hC₀ : 0 ≤ C₀) (hτh : τ * h2 ≤ 1) (hCs : 0 ≤ Cs) (hCv : 0 ≤ Cv)
    (hJ : J₀ * (1 - (τ : ℂ) • (K * cplx S)) = 1)
    (hJe : ∀ x y : Λ, ‖J₀ x y‖ ≤ C₀ * ρ ^ dist3 x y)
    (hE : ∀ x y, ‖(X - K) x y‖ ≤ ε * prof Cpr q h x y)
    (hE0 : 0 ≤ E₀)
    (hexp : ∀ x : Λ, ∑ u : Λ, ρ ^ dist3 x u * (1 + (dist3 x u : ℝ)) ^ (q + 1) ≤ E₀)
    (hsum : ∀ x : Λ, ∑ y, prof Cpr q h x y ≤ Cs * h2)
    (hconv : ∀ x y : Λ, ∑ u, prof Cpr q h x u * prof Cpr q h u y ≤ Cv * h2 * prof Cpr q h x y)
    (small1 : C₀ * 2 ^ (q + 1) * E₀ * ε * Cs ≤ 1 / 2)
    (small2 : C₀ * 2 ^ (q + 1) * E₀ * ε * Cv ≤ 1 / 2) :
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
      (∀ x y, ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹ x y‖ ≤ ‖J₀ x y‖
        + 2 * C₀ * E₀ * (C₀ * 2 ^ (q + 1) * E₀) * τ * ε * prof Cpr q h x y) ∧
      ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹‖ ≤ 2 * ‖J₀‖ := by
  have hL0 : 0 < Cpr * q * h := by linarith
  set f : Λ → Λ → ℝ := prof Cpr q h with hfd
  have hf : ∀ x y, 0 < f x y := fun x y => prof_pos hL0 x y
  set C₁ : ℝ := C₀ * 2 ^ (q + 1) * E₀ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set E : Matrix Λ Λ ℂ := X - K with hEd
  set N : Matrix Λ Λ ℂ := (τ : ℂ) • (J₀ * (E * cplx S)) with hNd
  have hfar : ∀ (x w y : Λ), ρ ^ dist3 x w * f w y
      ≤ (ρ ^ dist3 x w * (1 + (dist3 x w : ℝ)) ^ (q + 1)) * f x y := by
    intro x w y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (prof_ratio hL hq x w y) (pow_nonneg hρ0 _)
  have hES : ∀ u w, ‖(E * cplx S) u w‖ ≤ ε * 2 ^ (q + 1) * f u w := by
    intro u w
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v, ‖E u v * cplx S v w‖ ≤ ∑ v, ε * 2 ^ (q + 1) * f u w * S w v := by
          refine sum_le_sum fun v _ => ?_
          have e : ‖cplx S v w‖ = S w v := by
            simp only [cplx, Matrix.map_apply, Complex.norm_real]
            rw [Real.norm_of_nonneg (hS0 v w), hSs]
          rw [norm_mul, e]
          rcases eq_or_ne (S w v) 0 with h0 | h0
          · simp [h0]
          refine mul_le_mul_of_nonneg_right ?_ (hS0 _ _)
          have h3 : f u v ≤ 2 ^ (q + 1) * f u w := by
            have h4 := prof_ratio hL hq w v u
            rw [prof_comm Cpr q h v u, prof_comm Cpr q h w u, ← hfd] at h4
            refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hf u w).le)
            have h5 : (dist3 w v : ℝ) ≤ 1 := by exact_mod_cast hSr w v h0
            refine Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          rw [mul_assoc]
          exact (hE u v).trans (mul_le_mul_of_nonneg_left h3 hε)
      _ = ε * 2 ^ (q + 1) * f u w := by rw [← mul_sum, hS1, mul_one]
  have hN : ∀ x y, ‖N x y‖ ≤ (τ * ε * C₁) * f x y := by
    intro x y
    rw [hNd, Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have : ‖(J₀ * (E * cplx S)) x y‖ ≤ ε * C₁ * f x y := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w, ‖J₀ x w * (E * cplx S) w y‖
          ≤ ∑ w, C₀ * (ε * 2 ^ (q + 1))
              * ((ρ ^ dist3 x w * (1 + (dist3 x w : ℝ)) ^ (q + 1)) * f x y) := by
            refine sum_le_sum fun w _ => ?_
            rw [norm_mul]
            refine (mul_le_mul (hJe x w) (hES w y) (norm_nonneg _)
              (mul_nonneg hC₀ (pow_nonneg hρ0 _))).trans ?_
            have := mul_le_mul_of_nonneg_left (hfar x w y)
              (show 0 ≤ C₀ * (ε * 2 ^ (q + 1)) by positivity)
            linear_combination this
        _ ≤ C₀ * (ε * 2 ^ (q + 1)) * (E₀ * f x y) := by
            rw [← mul_sum, ← sum_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hexp x) (hf x y).le) (by positivity)
        _ = ε * C₁ * f x y := by
            rw [hC₁]
            ring
    refine (mul_le_mul_of_nonneg_left this hτ).trans_eq ?_
    ring
  have hκ : 0 ≤ τ * ε * C₁ := by positivity
  have hsmall : ∀ W : ℝ, 0 ≤ W → C₁ * ε * W ≤ 1 / 2 → τ * ε * C₁ * (W * h2) ≤ 1 / 2 := by
    intro W hW h
    have e : τ * ε * C₁ * (W * h2) = (τ * h2) * (C₁ * ε * W) := by ring
    rw [e]
    exact (mul_le_of_le_one_left (by positivity) hτh).trans h
  obtain ⟨hunit, hZ⟩ := neumann (f := f) hf (N := N) (Ss := Cs * h2) (V := Cv * h2) hκ hsum hconv
    hN (hsmall Cs hCs small1) (hsmall Cv hCv small2)
  set Z := (1 - N)⁻¹ - 1 with hZd
  have hdet : IsUnit (1 - N).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hfac : J₀ * (1 - (τ : ℂ) • (X * cplx S)) = 1 - N := by
    have e : (1 : Matrix Λ Λ ℂ) - (τ : ℂ) • (X * cplx S)
        = (1 - (τ : ℂ) • (K * cplx S)) - (τ : ℂ) • (E * cplx S) := by
      rw [hEd, Matrix.sub_mul, smul_sub]
      abel
    rw [e, Matrix.mul_sub, hJ, Matrix.mul_smul]
  have hleft : ((1 - N)⁻¹ * J₀) * (1 - (τ : ℂ) • (X * cplx S)) = 1 := by
    rw [Matrix.mul_assoc, hfac, Matrix.nonsing_inv_mul _ hdet]
  have hinv : (1 - (τ : ℂ) • (X * cplx S))⁻¹ = J₀ + Z * J₀ := by
    rw [Matrix.inv_eq_left_inv hleft, hZd, Matrix.sub_mul, Matrix.one_mul]
    abel
  refine ⟨?_, fun x y => ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_left_inverse hleft
  · rw [hinv, Matrix.add_apply]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ w, ‖Z x w * J₀ w y‖
        ≤ ∑ w, 2 * (τ * ε * C₁) * C₀
            * ((ρ ^ dist3 y w * (1 + (dist3 y w : ℝ)) ^ (q + 1)) * f x y) := by
          refine sum_le_sum fun w _ => ?_
          rw [norm_mul]
          refine (mul_le_mul (hZ x w) (hJe w y) (norm_nonneg _)
            (mul_nonneg (by positivity) (hf x w).le)).trans ?_
          have h3 := hfar y w x
          rw [show f w x = f x w from prof_comm _ _ _ w x,
            show f y x = f x y from prof_comm _ _ _ y x] at h3
          rw [dist3_comm w y]
          have := mul_le_mul_of_nonneg_left h3
            (show 0 ≤ 2 * (τ * ε * C₁) * C₀ by positivity)
          linear_combination this
      _ ≤ 2 * (τ * ε * C₁) * C₀ * (E₀ * f x y) := by
          rw [← mul_sum, ← sum_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hexp y) (hf x y).le) (by positivity)
      _ = 2 * C₀ * E₀ * C₁ * τ * ε * f x y := by ring
  · rw [hinv]
    have hZn : ‖Z‖ ≤ 1 := by
      have hrow : ∀ x, ∑ y, ‖Z x y‖ ≤ 1 := by
        intro x
        refine (sum_le_sum fun y _ => hZ x y).trans ?_
        rw [← mul_sum]
        have := (mul_le_mul_of_nonneg_left (hsum x) hκ).trans (hsmall Cs hCs small1)
        linarith
      refine QD.Lib.Schur.norm_le_of_row_col_sum Z zero_le_one hrow fun y => ?_
      refine (sum_le_sum fun x _ => hZ x y).trans ?_
      simp only [fun x => show f x y = f y x from prof_comm _ _ _ x y]
      rw [← mul_sum]
      have := (mul_le_mul_of_nonneg_left (hsum y) hκ).trans (hsmall Cs hCs small1)
      linarith
    refine (norm_add_le _ _).trans ?_
    have := (norm_mul_le Z J₀).trans (mul_le_mul_of_nonneg_right hZn (norm_nonneg _))
    linarith

end QD.M6ToStopClaim
