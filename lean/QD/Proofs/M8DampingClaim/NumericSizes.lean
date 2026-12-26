module

public import QD.Proofs.M8DampingClaim.FarCut
public import QD.Lib.PersistShared
public import QD.Lib.CubeDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Helper (E) of (13.21): the sizes, the far value and the tail bound `b_tail`

The size `K = ℓ_in^{3C_vol}` bounds `|Λ|`, the number of directions, `ℓ²` (hence `‖G‖ ≤ η_j⁻¹ ≤ ℓ²`) and the `ℓ^∞`
diameter of `Λ` (`size_facts`, from (13.10)). The block test at `q_* eᵢ` with `d = h̃(s_a)ℓ_in^{4·10⁻⁸}/4` gives
far blocks at most `ℓ_in^{-10^{-8} q_*}` (`far_value_le`, (13.19)), and these absorb the polynomial losses of
`FarCut`: `36 K^{417} F² ≤ b_tail` and `86 K^{218} F ≤ b_tail` with `b_tail = ℓ_in^{-10⁵ C_vol}` (`far_poly_le`).
-/

public section

open scoped Matrix

namespace QD.M8DampingClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Counting and diameters -/

/-- At most `9 |Λ| M²` directions. -/
lemma card_cubeDirection_le : Fintype.card (CubeDirection Λ M) ≤ 9 * Λ.card * M ^ 2 := by
  have h1 : Fintype.card (SiteOffIndex Λ M) ≤ Λ.card * (M * M) :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod])
  have h2 : Fintype.card (BondIndex Λ) ≤ Λ.card * 3 := (Fintype.card_subtype_le _).trans_eq (by simp)
  simp only [CubeDirection, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe]
  have hM : M ≤ M * M := Nat.le_mul_self M
  nlinarith

/-- The size `K = ℓ_in^{3 C_vol}` bounds all counts and lengths (from (13.10)). -/
lemma size_facts {L Cvol ℓ : ℝ} (hL : 1 ≤ L) {n : ℕ} (hord : ℓ ^ 2 + (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ L ^ Cvol)
    (h9 : 9 ≤ L ^ Cvol) (hΛ : IsCubeOfSide Λ n) :
    1 ≤ L ^ (3 * Cvol) ∧ (Λ.card : ℝ) ≤ L ^ (3 * Cvol) ∧
      (Fintype.card (CubeDirection Λ M) : ℝ) ≤ L ^ (3 * Cvol) ∧ ℓ ^ 2 ≤ L ^ (3 * Cvol) ∧
      ∀ x y : Λ, (supDist x.1 y.1 : ℝ) ≤ L ^ (3 * Cvol) := by
  set P := L ^ Cvol with hP
  have hL0 : 0 ≤ L := by linarith
  have e : L ^ (3 * Cvol) = P ^ 3 := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
    ring_nf
  have hP1 : 1 ≤ P := by linarith
  have hPP : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
  have hn3 : (n : ℝ) ^ 3 ≤ P := by nlinarith [sq_nonneg ℓ, sq_nonneg (M : ℝ)]
  have hM2 : (M : ℝ) ^ 2 ≤ P := by nlinarith [sq_nonneg ℓ, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  have hl2 : ℓ ^ 2 ≤ P := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, sq_nonneg (M : ℝ)]
  have hN : (Λ.card : ℝ) ≤ P := by rw [QD.Lib.PersistShared.card_cube hΛ]; push_cast; exact hn3
  rw [e]
  refine ⟨one_le_pow₀ hP1, hN.trans hPP, ?_, hl2.trans hPP, fun x y => ?_⟩
  · have h1 : (Fintype.card (CubeDirection Λ M) : ℝ) ≤ 9 * Λ.card * (M : ℝ) ^ 2 := by
      exact_mod_cast card_cubeDirection_le
    have h2 : 9 * (Λ.card : ℝ) * (M : ℝ) ^ 2 ≤ P * P * P :=
      mul_le_mul (mul_le_mul h9 hN (Nat.cast_nonneg _) (by linarith)) hM2 (sq_nonneg _) (by positivity)
    exact h1.trans (h2.trans_eq (by ring))
  · have hn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
    exact ((QD.Lib.CubeDist.supDist_le_of_cube hΛ x y).trans (hn.trans hn3)).trans hPP

/-! ### The far value and the tail bound -/

/-- The tail bound `b_tail = ℓ_in^{-10⁵ C_vol}` (proof of Lemma 13.8). -/
@[expose] noncomputable def bTail (L Cvol : ℝ) : ℝ :=
  L ^ (-((10 : ℝ) ^ (5 : ℕ) * Cvol))

lemma bTail_nonneg {L : ℝ} (hL : 0 ≤ L) (Cvol : ℝ) : 0 ≤ bTail L Cvol := Real.rpow_nonneg hL _

lemma rpow_pow_eq {L : ℝ} (hL : 0 ≤ L) (a : ℝ) (k : ℕ) : (L ^ a) ^ k = L ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]

/-- The denominator `γ_{q_*}` of (7.16). -/
lemma jumpDenominators_self (L ht : ℝ) (q : ℕ) : M3.jumpDenominators L ht q q = ht ^ q * L ^ (2 / 10 ^ 8 * (q : ℝ)) := by
  simp [M3.jumpDenominators]

/-- (13.19): the far value of the block test at `d = h̃_a ℓ_in^{4·10⁻⁸}/4` is at most `ℓ_in^{-10^{-8} q}` while
`h̃ ≤ 2 h̃_a` and `ℓ_in^{10^{-8}} ≥ 8`. -/
lemma far_value_le {L ht hta : ℝ} {q : ℕ} (hL : 1 ≤ L) (h8 : 8 ≤ L ^ ((10 : ℝ) ^ (-8 : ℤ))) (hta0 : 0 < hta)
    (ht0 : 0 ≤ ht) (htt : ht ≤ 2 * hta) :
    M4.bJump L * M3.jumpDenominators L ht q q / (hta * L ^ (4 / 10 ^ 8 : ℝ) / 4) ^ q ≤
      L ^ (-((10 : ℝ) ^ (-8 : ℤ) * q)) := by
  have hL0 : 0 < L := by linarith
  set r := L ^ ((10 : ℝ) ^ (-8 : ℤ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hL0 _
  have e2 : L ^ (2 / 10 ^ 8 * (q : ℝ)) = (r ^ 2) ^ q := by
    rw [hr, rpow_pow_eq hL0.le, rpow_pow_eq hL0.le]
    congr 1
    norm_num
  have e4 : L ^ (4 / 10 ^ 8 : ℝ) = r ^ 4 := by
    rw [hr, rpow_pow_eq hL0.le]
    norm_num
  have eneg : L ^ (-((10 : ℝ) ^ (-8 : ℤ) * q)) = (r⁻¹) ^ q := by
    rw [hr, inv_pow, rpow_pow_eq hL0.le, Real.rpow_neg hL0.le]
  have hb : M4.bJump L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hb0 : 0 ≤ M4.bJump L := Real.rpow_nonneg hL0.le _
  rw [jumpDenominators_self, e2, e4, eneg]
  have hbase : ht * r ^ 2 / (hta * r ^ 4 / 4) ≤ r⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ht * r ^ 2 ≤ 2 * hta * r ^ 2 := mul_le_mul_of_nonneg_right htt (by positivity)
    have h2 : 2 * hta * r ^ 2 * 4 ≤ r * (hta * r ^ 2) := by nlinarith [mul_pos hta0 (pow_pos hr0 2)]
    have e : r⁻¹ * (hta * r ^ 4 / 4) = r * (hta * r ^ 2) / 4 := by field_simp
    rw [e]
    linarith
  have hq : ht ^ q * (r ^ 2) ^ q / (hta * r ^ 4 / 4) ^ q = (ht * r ^ 2 / (hta * r ^ 4 / 4)) ^ q := by
    simp only [div_pow, mul_pow]
  have h3 : (ht * r ^ 2 / (hta * r ^ 4 / 4)) ^ q ≤ (r⁻¹) ^ q := pow_le_pow_left₀ (by positivity) hbase q
  calc M4.bJump L * (ht ^ q * (r ^ 2) ^ q) / (hta * r ^ 4 / 4) ^ q
      = M4.bJump L * (ht * r ^ 2 / (hta * r ^ 4 / 4)) ^ q := by rw [mul_div_assoc, hq]
    _ ≤ 1 * (r⁻¹) ^ q := mul_le_mul hb h3 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- The far values absorb the polynomial losses: `36 K^{417} F² ≤ b_tail` and `86 K^{218} F ≤ b_tail`, from
`10^{10} C_vol < 10^{-8} q_*` ((13.10)). -/
lemma far_poly_le {L Cvol K F : ℝ} {q : ℕ} (hL : 1 ≤ L) (hC : 0 < Cvol)
    (hq : (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * q) (hK0 : 0 ≤ K) (hK : K ≤ L ^ (3 * Cvol))
    (hF0 : 0 ≤ F) (hF : F ≤ L ^ (-((10 : ℝ) ^ (-8 : ℤ) * q))) (h86 : 86 ≤ L ^ Cvol) :
    36 * K ^ 417 * F ^ 2 ≤ bTail L Cvol ∧ 86 * K ^ 218 * F ≤ bTail L Cvol := by
  have hL0 : 0 < L := by linarith
  set e := (10 : ℝ) ^ (-8 : ℤ) * q with he
  have hK417 : K ^ 417 ≤ L ^ (3 * Cvol * 417) := by
    have h := pow_le_pow_left₀ hK0 hK 417
    rwa [rpow_pow_eq hL0.le, Nat.cast_ofNat] at h
  have hK218 : K ^ 218 ≤ L ^ (3 * Cvol * 218) := by
    have h := pow_le_pow_left₀ hK0 hK 218
    rwa [rpow_pow_eq hL0.le, Nat.cast_ofNat] at h
  have hF2 : F ^ 2 ≤ L ^ (-e * 2) := by
    have h := pow_le_pow_left₀ hF0 hF 2
    rwa [rpow_pow_eq hL0.le, Nat.cast_ofNat] at h
  have h10 : (10 : ℝ) ^ (10 : ℕ) = 10 ^ 10 := rfl
  constructor
  · calc 36 * K ^ 417 * F ^ 2 ≤ L ^ Cvol * L ^ (3 * Cvol * 417) * L ^ (-e * 2) :=
          mul_le_mul (mul_le_mul (by linarith) hK417 (pow_nonneg hK0 _) (Real.rpow_nonneg hL0.le _)) hF2
            (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
      _ = L ^ (Cvol + 3 * Cvol * 417 + -e * 2) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]
      _ ≤ bTail L Cvol := by
          refine Real.rpow_le_rpow_of_exponent_le hL ?_
          norm_num at hq ⊢
          linarith
  · calc 86 * K ^ 218 * F ≤ L ^ Cvol * L ^ (3 * Cvol * 218) * L ^ (-e) :=
          mul_le_mul (mul_le_mul h86 hK218 (pow_nonneg hK0 _) (Real.rpow_nonneg hL0.le _)) hF hF0
            (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
      _ = L ^ (Cvol + 3 * Cvol * 218 + -e) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]
      _ ≤ bTail L Cvol := by
          refine Real.rpow_le_rpow_of_exponent_le hL ?_
          norm_num at hq ⊢
          linarith

/-- `2d + 1 ≤ n'` for `d = n'/4` once `n' ≥ 2`. -/
lemma two_mul_quarter_add_one_le {n' : ℝ} (h : 2 ≤ n') : 2 * (n' / 4) + 1 ≤ n' := by linarith

end QD.M8DampingClaim
