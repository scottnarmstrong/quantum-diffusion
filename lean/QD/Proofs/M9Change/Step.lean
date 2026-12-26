module

public import QD.Proofs.M9Change.Blocks
public import QD.Proofs.M9Change.Large
public import QD.Proofs.M9Change.Tails
public import QD.Lib.MatImPart

/-!
# Lemma 14.19: the blocks of the new resolvent

From the identities `G = G₀ + GΥG₀ = G₀ + G₀ΥG` with `‖Υ‖ ≤ (2ρ+1)J^{-9}`: the middle
profile with the constant `2C₁`, the lower bound of `Im G_{xx}` with `(2C₁)^{-1}`, and both tails beyond the larger radius.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The lower bound `(2R)^{-1}` of `Im G_{xx}` from the lower bound `R^{-1}` of `Im (G₀)_{xx}`. -/
lemma posSemidef_block_persist {C : Consts} {J : ℝ} (hL : Large C J) (hC₁ : 0 < C.C₁) {B B₀ : Matrix (Fin M) (Fin M) ℂ}
    (h₀ : (matImPart B₀ - (((C.C₁ * J ^ C.γ₁)⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (h : ‖B - B₀‖ ≤ J ^ (-7 : ℝ)) :
    (matImPart B - ((((C.C₁ * J ^ C.γ₁)⁻¹ / 2 : ℝ)) : ℂ) • 1).PosSemidef := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) hL.h16
  set R : ℝ := C.C₁ * J ^ C.γ₁ with hR
  have hR0 : 0 < R := mul_pos hC₁ (Real.rpow_pos_of_pos hJ0 _)
  have h7 : J ^ (-7 : ℝ) ≤ R⁻¹ / 2 := by
    have h2 : 2 * R * J ^ (-7 : ℝ) ≤ 1 := by
      refine le_trans (le_of_eq ?_) hL.floor
      rw [hR, sub_eq_add_neg, Real.rpow_add hJ0]
      ring
    have h3 : J ^ (-7 : ℝ) = (2 * R)⁻¹ * (2 * R * J ^ (-7 : ℝ)) := by
      rw [inv_mul_cancel_left₀ (mul_pos two_pos hR0).ne']
    have h4 : (2 * R)⁻¹ = R⁻¹ / 2 := by
      rw [mul_inv, div_eq_inv_mul]
    rw [h3, ← h4]
    exact mul_le_of_le_one_right (inv_nonneg.2 (mul_pos two_pos hR0).le) h2
  have key := posSemidef_matImPart_add (inv_pos.2 hR0) B₀ (B - B₀) h₀
    ((QD.Lib.MatImPart.norm_matImPart_le _).trans (h.trans h7))
  rwa [add_sub_cancel] at key

/-- **The blocks of the new resolvent**: the profile, the lower bound and the tails beyond the larger radius. -/
lemma blocks_step {C : Consts} {J Cpr q N r₁ r₂ : ℝ} (hL : Large C J) {n n' : ℕ} (hcube : IsCubeOfSide Λ n')
    (hn' : n' ≤ n) (hn : (n : ℝ) ≤ J ^ (C.B ^ 3)) (hB : 1 ≤ C.B) (hC₁ : 0 < C.C₁) (hρ : 0 ≤ C.ρ) (hCpp : 0 ≤ C.Cpp)
    (hCpr : 1 ≤ Cpr) (hq : 8 ≤ q) (hV : C.V = 54 * (Cpr * q) ^ (5 / 2 : ℝ))
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr q J x u * profile Cpr q J u y ≤
      C.Cpp * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y))
    (hN : 0 ≤ N) {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ}
    (hf : ∀ u, ‖f u‖ ≤ (2 * C.ρ + 1) * J ^ (-9 : ℝ))
    (hid : G = G₀ + G * orbDiag f * G₀ ∧ G = G₀ + G₀ * orbDiag f * G)
    (hblock : ∀ x y : Λ, ‖block G₀ x y‖ ≤ C.C₁ * J ^ C.γ₁ * profile Cpr q J x.1 y.1)
    (hpsd : ∀ x : Λ, (matImPart (block G₀ x x) - (((C.C₁ * J ^ C.γ₁)⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hGG : ∀ x : Λ, ‖block G x x - block G₀ x x‖ ≤ J ^ (-7 : ℝ))
    (hr₁ : 0 ≤ r₁) (hr₂ : J ≤ r₂) (hkr : (C.k : ℝ) * r₁ ≤ r₂) (hk : (N + 4) * C.B ^ 3 / 6 ≤ C.k)
    (htail : BlockTailsAtMost r₁ ((n : ℝ) ^ (-(N + 1))) G₀) :
    (∀ x y : Λ, ‖block G x y‖ ≤ 2 * (C.C₁ * J ^ C.γ₁) * profile Cpr q J x.1 y.1) ∧
      (∀ x : Λ, (matImPart (block G x x) - ((((C.C₁ * J ^ C.γ₁)⁻¹ / 2 : ℝ)) : ℂ) • 1).PosSemidef) ∧
      (∀ x : Λ, ∑ y with r₂ < (supDist x.1 y.1 : ℝ), ‖block G x y‖ ≤ (n : ℝ) ^ (-N)) ∧
      ∀ y : Λ, ∑ x with r₂ < (supDist x.1 y.1 : ℝ), ‖block G x y‖ ≤ (n : ℝ) ^ (-N) := by
  have hJ16 : 16 ≤ J := hL.h16
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hCpr0 : 0 ≤ Cpr := by linarith
  set υ : ℝ := (2 * C.ρ + 1) * J ^ (-9 : ℝ) with hυ
  have hυ0 : 0 ≤ υ := mul_nonneg (by linarith) (Real.rpow_nonneg hJ0.le _)
  have hrec₁ := norm_block_le_of_eq hf hid.1
  have hrec₂ : ∀ x y : Λ, ‖block G y x‖ ≤ ‖block G₀ y x‖ + ∑ u, ‖block G u x‖ * υ * ‖block G₀ y u‖ := by
    intro x y
    refine (norm_block_le_of_eq hf hid.2 y x).trans_eq (congrArg _ (Finset.sum_congr rfl fun u _ => ?_))
    ring
  set R : ℝ := C.C₁ * J ^ C.γ₁ with hR
  have hR0 : 0 < R := mul_pos hC₁ (Real.rpow_pos_of_pos hJ0 _)
  have hV0 : 0 ≤ C.V := by
    rw [hV]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hCpr0 (by linarith)) _)
  have hqJ : 2 ≤ Cpr * q * J := by
    have h2 : 1 * 8 * 1 ≤ Cpr * q * J :=
      mul_le_mul (mul_le_mul hCpr hq (by norm_num) hCpr0) hJ1 zero_le_one (mul_nonneg hCpr0 (by linarith))
    linarith
  set X : ℝ := υ * (R * C.V * J ^ (5 / 2 : ℝ)) with hX
  have hX0 : 0 ≤ X := mul_nonneg hυ0 (mul_nonneg (mul_nonneg hR0.le hV0) (Real.rpow_nonneg hJ0.le _))
  have hXbig : X * (1 + 2 * C.Cpp) ≤ J ^ (-6 : ℝ) := by
    refine le_trans (le_of_eq ?_) hL.ratio
    have e : J ^ (-9 + C.γ₁ + 5 / 2) = J ^ (-9 : ℝ) * J ^ C.γ₁ * J ^ (5 / 2 : ℝ) := by
      rw [Real.rpow_add hJ0, Real.rpow_add hJ0]
    rw [e, hX, hυ, hR]
    ring
  have hXle : X ≤ J ^ (-6 : ℝ) := (le_mul_of_one_le_right hX0 (by linarith)).trans hXbig
  have hJ6 : J ^ (-6 : ℝ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hJ1 (show (-6 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith)
  have hsmall : υ * R * (|C.Cpp| * (2 * (54 * (Cpr * q * J) ^ (5 / 2 : ℝ)))) ≤ 1 / 2 := by
    refine le_trans ?_ (hXbig.trans hJ6)
    have e : υ * R * (|C.Cpp| * (2 * (54 * (Cpr * q * J) ^ (5 / 2 : ℝ)))) = X * (2 * C.Cpp) := by
      rw [abs_of_nonneg hCpp, Real.mul_rpow (mul_nonneg hCpr0 (by linarith)) hJ0.le, hX, hV]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hX0
  have hrow : R * C.V * J ^ (5 / 2 : ℝ) ≤ J ^ (3 : ℝ) := by
    refine le_trans (le_of_eq ?_) hL.row
    rw [Real.rpow_add hJ0, hR]
    ring
  have htails := tails_persist (N := N) (k := C.k) (V := C.V) (a := fun x y => ‖block G x y‖) hcube hn' hn
    hB hJ16 hCpr0 hq hqJ hR0.le hV hN (fun _ _ => norm_nonneg _) hυ0 hblock hrec₁ hrec₂ hXle hrow hr₁ hr₂ hkr hk
    htail
  exact ⟨profile_persist hCpr0 hq hJ0.le hqJ hR0.le hprod (fun _ _ => norm_nonneg _) hυ0 hblock hrec₁ hsmall,
    fun x => posSemidef_block_persist hL hC₁ (hpsd x) (hGG x), htails.1, htails.2⟩

end QD.M9Change
