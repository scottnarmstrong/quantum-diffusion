module

public import QD.Defs.M4.Tests
public import QD.Defs.Setting.Inputs
public import QD.Lib.ProfileBounds
public import QD.Lib.ColumnWeight
public import QD.Lib.Resolvent
public import QD.Lib.BlockNorm
public import QD.Lib.SiteFacts
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.4: the multiplier of (8.1) against the profile and the exponential decay (proof of Lemma 13.4)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open QD.M3

namespace QD.M8Init

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The two block bounds of the initial resolvent: the profile of order `q` and the exponential decay. -/
@[expose] def Decays (Cpr q L R : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, ‖block G x y‖ ≤ R * profile Cpr q L x.1 y.1 ∧
    ‖block G x y‖ ≤ 2 * R * L ^ 2 * Real.exp (-((supDist x.1 y.1 : ℝ) / (108 * R ^ 2 * L ^ 2)))

/-- The bounds hold for the adjoint as well. -/
lemma Decays.conjTranspose {Cpr q L R : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : Decays Cpr q L R G) :
    Decays Cpr q L R Gᴴ := by
  intro x y
  have e : block Gᴴ x y = (block G y x)ᴴ := by
    ext a b
    rfl
  have hd : supDist y.1 x.1 = supDist x.1 y.1 := by
    unfold supDist
    exact Finset.sup_congr rfl fun i _ => by omega
  have hp : profile Cpr q L y.1 x.1 = profile Cpr q L x.1 y.1 := by
    unfold profile
    rw [hd]
  rw [e, Matrix.l2_opNorm_conjTranspose, ← hp, ← hd]
  exact h y x

/-- The numerical facts on a large length `L` used below. -/
structure Large (Cpr Cvol θ L : ℝ) (qStar qin : ℕ) : Prop where
  base : 1000000 ≤ L
  room : (55 : ℝ) ≤ L ^ (1 / 10 : ℝ)
  const : (Cpr * qin) ^ qin ≤ L
  small : L ^ (-(2 / 10 ^ 8 : ℝ)) ≤ θ / 100
  cpr : 1 ≤ Cpr
  vol : 2 ≤ Cvol
  star : (10 : ℝ) ^ (18 : ℕ) * Cvol < qStar
  inn : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < qin
  theta : θ ≤ 1 / 2

namespace Large

variable {Cpr Cvol θ L : ℝ} {qStar qin : ℕ}

lemma one_lt (h : Large Cpr Cvol θ L qStar qin) : 1 < L := lt_of_lt_of_le (by norm_num) h.base

lemma one_le (h : Large Cpr Cvol θ L qStar qin) : 1 ≤ L := h.one_lt.le

lemma pos (h : Large Cpr Cvol θ L qStar qin) : 0 < L := zero_lt_one.trans h.one_lt

lemma mono (h : Large Cpr Cvol θ L qStar qin) {a b : ℝ} (hab : a ≤ b) : L ^ a ≤ L ^ b :=
  Real.rpow_le_rpow_of_exponent_le h.one_le hab

lemma radius_le (h : Large Cpr Cvol θ L qStar qin) : L ^ ((10 : ℝ) ^ (-16 : ℤ)) ≤ L ^ (1 / 100 : ℝ) :=
  h.mono (by norm_num)

lemma one_le_radius (h : Large Cpr Cvol θ L qStar qin) : 1 ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ)) :=
  Real.one_le_rpow h.one_le (by positivity)

lemma radius_le_self (h : Large Cpr Cvol θ L qStar qin) : L ^ ((10 : ℝ) ^ (-16 : ℤ)) ≤ L :=
  (h.radius_le.trans (h.mono (by norm_num : (1 / 100 : ℝ) ≤ 1))).trans_eq (Real.rpow_one L)

/-- `L⁻¹` is below the threshold. -/
lemma inv_le (h : Large Cpr Cvol θ L qStar qin) : L ^ (-1 : ℝ) ≤ θ / 100 :=
  (h.mono (by norm_num)).trans h.small

lemma theta_pos (h : Large Cpr Cvol θ L qStar qin) : 0 < θ := by
  have := (Real.rpow_pos_of_pos h.pos (-1)).trans_le h.inv_le
  linarith

lemma star_big (h : Large Cpr Cvol θ L qStar qin) : 100 * Cvol + 100 ≤ (qStar : ℝ) / 10 ^ 8 := by
  have h1 := h.star
  have h2 := h.vol
  rw [le_div_iff₀ (by positivity)]
  norm_num at h1 ⊢
  linarith

lemma const_one_le (h : Large Cpr Cvol θ L qStar qin) : 1 ≤ Cpr * qin := by
  have h1 := h.inn
  have h2 : (0 : ℝ) ≤ qStar := Nat.cast_nonneg _
  have h3 : (1 : ℝ) ≤ qin := by
    norm_num at h1
    linarith
  nlinarith [h.cpr]

/-- Beyond the distance `L D` the profile is a high negative power of `D`. -/
lemma profile_far (h : Large Cpr Cvol θ L qStar qin) {x y : Fin 3 → ℤ} {c : ℝ}
    (hd : L ^ (1 + c) ≤ (supDist x y : ℝ)) {a : ℕ} (ha : 2 * (a : ℝ) ≤ qin) :
    ((supDist x y : ℝ) / L) ^ (a : ℝ) * profile Cpr qin L x y ≤ L * L ^ (c * ((a : ℝ) - qin / 2)) := by
  have hL := h.pos
  have hA := h.const_one_le
  set d : ℝ := (supDist x y : ℝ) with hdd
  set A : ℝ := Cpr * qin with hAd
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hd0 : 0 < d := (Real.rpow_pos_of_pos hL _).trans_le hd
  have hdL : L ^ c ≤ d / L := by
    rw [le_div_iff₀ hL]
    refine le_trans (le_of_eq ?_) hd
    rw [Real.rpow_add hL, Real.rpow_one, mul_comm]
  have hdL0 : 0 < d / L := div_pos hd0 hL
  have hq0 : (0 : ℝ) ≤ (qin : ℝ) / 2 := by positivity
  have h1 : profile Cpr qin L x y ≤ (d / (A * L)) ^ (-((qin : ℝ) / 2)) := by
    unfold profile
    rw [← hdd, ← hAd]
    have h2 : (1 + d) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h3 : (1 + d / (A * L)) ^ (-((qin : ℝ) / 2)) ≤ (d / (A * L)) ^ (-((qin : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hd0 (mul_pos hA0 hL)) (by linarith) (by linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) h2).trans h3
  have h4 : (d / (A * L)) ^ (-((qin : ℝ) / 2)) = (d / L) ^ (-((qin : ℝ) / 2)) * A ^ ((qin : ℝ) / 2) := by
    have e : d / (A * L) = d / L / A := by rw [div_div, mul_comm]
    rw [e, Real.div_rpow hdL0.le hA0.le, Real.rpow_neg hA0.le, div_inv_eq_mul]
  have h5 : A ^ ((qin : ℝ) / 2) ≤ L := by
    refine le_trans ?_ h.const
    rw [← Real.rpow_natCast, ← hAd]
    exact Real.rpow_le_rpow_of_exponent_le hA (by linarith [(Nat.cast_nonneg qin : (0 : ℝ) ≤ qin)])
  have h6 : (d / L) ^ ((a : ℝ) - qin / 2) ≤ L ^ (c * ((a : ℝ) - qin / 2)) := by
    rw [Real.rpow_mul hL.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL _) hdL (by linarith)
  calc (d / L) ^ (a : ℝ) * profile Cpr qin L x y
      ≤ (d / L) ^ (a : ℝ) * ((d / L) ^ (-((qin : ℝ) / 2)) * A ^ ((qin : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h4) (Real.rpow_nonneg hdL0.le _)
    _ = A ^ ((qin : ℝ) / 2) * (d / L) ^ ((a : ℝ) - qin / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hdL0]
        ring
    _ ≤ L * L ^ (c * ((a : ℝ) - qin / 2)) :=
        mul_le_mul h5 h6 (Real.rpow_nonneg hdL0.le _) hL.le

end Large

/-- The lower bound for the denominators (7.16) with `h̃ = L`. -/
lemma jumpDen_ge {L : ℝ} (hL : 1 ≤ L) (qStar a : ℕ) :
    L ^ ((a : ℝ) * (1 + 2 / 10 ^ 8) + 10 * ((a - qStar : ℕ) : ℝ)) ≤ jumpDenominators L L qStar a := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have e : L ^ ((a : ℝ) * (1 + 2 / 10 ^ 8) + 10 * ((a - qStar : ℕ) : ℝ)) =
      L ^ a * L ^ (2 / 10 ^ 8 * (a : ℝ) + 10 * ((a - qStar : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast L a, ← Real.rpow_add hL0]
    congr 1
    ring
  rw [e, jumpDenominators]
  refine le_mul_of_one_le_right (mul_nonneg (pow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)) (one_le_pow₀ ?_)
  exact_mod_cast Nat.factorial_pos a

lemma jumpDen_pos {L : ℝ} (hL : 1 ≤ L) (qStar a : ℕ) : 0 < jumpDenominators L L qStar a :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le (jumpDen_ge hL qStar a)

/-- `d^a e^{-td} ≤ (a/t)^a`. -/
lemma pow_mul_exp_le {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) {a : ℕ} (ha : 1 ≤ a) :
    d ^ a * Real.exp (-(d * t)) ≤ ((a : ℝ) / t) ^ a := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : d ≤ (a : ℝ) / t * Real.exp (d * t / a) := by
    have h2 : d * t / a ≤ Real.exp (d * t / a) := by
      linarith [Real.add_one_le_exp (d * t / a)]
    have e : d = (a : ℝ) / t * (d * t / a) := by field_simp
    exact e.le.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg ha0.le ht.le))
  have h3 := pow_le_pow_left₀ hd h1 a
  rw [mul_pow, ← Real.exp_nat_mul] at h3
  have e : (a : ℝ) * (d * t / a) = d * t := by field_simp
  rw [e] at h3
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h3

variable {Cpr Cvol θ L : ℝ} {qStar qin : ℕ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- Beyond `L^{1+10⁻⁸}`, orders up to `2 q_*`: the profile absorbs the multiplier. -/
lemma far_bound (h : Large Cpr Cvol θ L qStar qin) (hG : Decays Cpr qin L (L ^ ((10 : ℝ) ^ (-16 : ℤ))) G)
    (x y : Λ) {a : ℕ} (ha : a ≤ 2 * qStar) (hd : L ^ (1 + 1 / 10 ^ 8 : ℝ) ≤ (supDist x.1 y.1 : ℝ)) :
    (supDist x.1 y.1 : ℝ) ^ a / jumpDenominators L L qStar a * ‖block G x y‖ ≤ L ^ (-(10 * Cvol + 10)) := by
  have hL := h.pos
  set R := L ^ ((10 : ℝ) ^ (-16 : ℤ)) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL.le _
  set d : ℝ := (supDist x.1 y.1 : ℝ) with hdd
  have haq : (a : ℝ) ≤ 2 * qStar := by exact_mod_cast ha
  have hinn := h.inn
  have hq0 : (0 : ℝ) ≤ qStar := Nat.cast_nonneg _
  have h2a : 2 * (a : ℝ) ≤ qin := by
    norm_num at hinn
    linarith
  have h1 := h.profile_far (x := x.1) (y := y.1) (c := 1 / 10 ^ 8) hd h2a
  have hden : L ^ (a : ℝ) ≤ jumpDenominators L L qStar a := by
    refine (h.mono ?_).trans (jumpDen_ge h.one_le qStar a)
    have h0 : (0 : ℝ) ≤ ((a - qStar : ℕ) : ℝ) := Nat.cast_nonneg _
    have h9 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    nlinarith
  have h2 : d ^ a / jumpDenominators L L qStar a ≤ (d / L) ^ (a : ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hL.le, Real.rpow_natCast d]
    exact div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_pos_of_pos hL _) hden
  have hexp : 1 / 100 + (1 + 1 / 10 ^ 8 * ((a : ℝ) - qin / 2)) ≤ -(10 * Cvol + 10) := by
    have hb := h.star_big
    have hv := h.vol
    norm_num at hinn hb ⊢
    linarith
  calc d ^ a / jumpDenominators L L qStar a * ‖block G x y‖
      ≤ (d / L) ^ (a : ℝ) * (R * profile Cpr qin L x.1 y.1) :=
        mul_le_mul h2 (hG x y).1 (norm_nonneg _) (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le) _)
    _ = R * ((d / L) ^ (a : ℝ) * profile Cpr qin L x.1 y.1) := by ring
    _ ≤ L ^ (1 / 100 : ℝ) * (L * L ^ (1 / 10 ^ 8 * ((a : ℝ) - qin / 2))) :=
        mul_le_mul h.radius_le h1 (mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le) _)
          (by
            have : 0 ≤ Cpr := zero_le_one.trans h.cpr
            unfold profile
            positivity))
          (Real.rpow_nonneg hL.le _)
    _ = L ^ (1 / 100 + (1 + 1 / 10 ^ 8 * ((a : ℝ) - qin / 2))) := by
        rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
    _ ≤ L ^ (-(10 * Cvol + 10)) := h.mono hexp

/-- The multiplier of (8.1) at the tested orders times the blocks is a high negative power of `L`. -/
lemma mult_bound (h : Large Cpr Cvol θ L qStar qin) (hG : Decays Cpr qin L (L ^ ((10 : ℝ) ^ (-16 : ℤ))) G)
    (x y : Λ) {a : ℕ} (ha : qStar ≤ a) (haL : (a : ℝ) ≤ L) :
    (supDist x.1 y.1 : ℝ) ^ a / jumpDenominators L L qStar a * ‖block G x y‖ ≤ L ^ (-(10 * Cvol + 10)) := by
  have hL := h.pos
  have hb := h.star_big
  have hv := h.vol
  have hrad := h.radius_le
  have hR1 := h.one_le_radius
  obtain ⟨h1, h2⟩ := hG x y
  set R := L ^ ((10 : ℝ) ^ (-16 : ℤ)) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL.le _
  set d : ℝ := (supDist x.1 y.1 : ℝ) with hdd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hden := jumpDen_ge h.one_le qStar a
  have hden0 := jumpDen_pos h.one_le qStar a
  have haq : (qStar : ℝ) ≤ a := by exact_mod_cast ha
  by_cases hd : d ≤ L ^ (1 + 1 / 10 ^ 8 : ℝ)
  · have h3 : d ^ a / jumpDenominators L L qStar a ≤ L ^ (-((a : ℝ) / 10 ^ 8)) := by
      rw [div_le_iff₀ hden0]
      refine (pow_le_pow_left₀ hd0 hd a).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hL.le _))
      rw [← Real.rpow_natCast (L ^ (1 + 1 / 10 ^ 8 : ℝ)), ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
      refine h.mono ?_
      have h0 : (0 : ℝ) ≤ ((a - qStar : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h4 : ‖block G x y‖ ≤ L ^ (1 / 100 : ℝ) :=
      (h1.trans (mul_le_of_le_one_right hR0 (QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans h.cpr)
        (Nat.cast_nonneg _) hL.le _ _))).trans hrad
    refine (mul_le_mul h3 h4 (norm_nonneg _) (Real.rpow_nonneg hL.le _)).trans ?_
    rw [← Real.rpow_add hL]
    refine h.mono ?_
    have : (qStar : ℝ) / 10 ^ 8 ≤ a / 10 ^ 8 := by gcongr
    linarith
  push Not at hd
  by_cases ha2 : a ≤ 2 * qStar
  · exact far_bound h hG x y ha2 hd.le
  push Not at ha2
  have ha1 : 1 ≤ a := by omega
  set t : ℝ := 1 / (108 * R ^ 2 * L ^ 2) with ht
  have hR0' : 0 < R := zero_lt_one.trans_le hR1
  have ht0 : 0 < t := by positivity
  have h5 : d ^ a * ‖block G x y‖ ≤ 2 * R * L ^ 2 * ((a : ℝ) / t) ^ a := by
    have e : d / (108 * R ^ 2 * L ^ 2) = d * t := by rw [ht, mul_one_div]
    rw [e] at h2
    refine (mul_le_mul_of_nonneg_left h2 (pow_nonneg hd0 _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pow_mul_exp_le hd0 ht0 ha1) (by positivity)
  have h6 : (a : ℝ) / t ≤ L ^ (4 : ℕ) := by
    have e : (a : ℝ) / t = a * (108 * R ^ 2) * L ^ 2 := by
      rw [ht, div_div_eq_mul_div, div_one]
      ring
    have h7 : 108 * R ^ 2 ≤ L := by
      have h8 : R ^ 2 ≤ L ^ (1 / 2 : ℝ) := by
        refine (pow_le_pow_left₀ hR0 hrad 2).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        exact h.mono (by norm_num)
      have h9 : (108 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.le_sqrt_of_sq_le ?_
        exact le_trans (by norm_num) h.base
      refine (mul_le_mul h9 h8 (sq_nonneg _) (Real.rpow_nonneg hL.le _)).trans_eq ?_
      rw [← Real.rpow_add hL]
      norm_num
    rw [e]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul haL h7 (by positivity) hL.le) (sq_nonneg L)).trans_eq ?_
    ring
  have h10 : d ^ a * ‖block G x y‖ ≤ L ^ ((4 : ℝ) + 4 * a) := by
    refine h5.trans ?_
    have h11 : ((a : ℝ) / t) ^ a ≤ L ^ (4 * a) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) ht0.le) h6 a
    have h12 : 2 * R * L ^ 2 ≤ L ^ (4 : ℕ) := by
      have h13 : 2 * R ≤ L ^ 2 := by
        rw [sq]
        exact mul_le_mul (le_trans (by norm_num) h.base) h.radius_le_self hR0 hL.le
      exact (mul_le_mul_of_nonneg_right h13 (sq_nonneg L)).trans_eq (by ring)
    refine (mul_le_mul h12 h11 (pow_nonneg (div_nonneg (Nat.cast_nonneg _) ht0.le) _) (by positivity)).trans_eq ?_
    rw [← pow_add, ← Real.rpow_natCast]
    push_cast
    rfl
  rw [div_mul_eq_mul_div, div_le_iff₀ hden0]
  refine h10.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hL.le _)))
  rw [← Real.rpow_add hL]
  refine h.mono ?_
  have e : ((a - qStar : ℕ) : ℝ) = (a : ℝ) - qStar := Nat.cast_sub ha
  have ha3 : 2 * (qStar : ℝ) + 1 ≤ a := by exact_mod_cast ha2
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  rw [e]
  have h14 : 1000 * Cvol + 1000 ≤ (qStar : ℝ) := by
    norm_num at hb
    have h15 := h.star
    norm_num at h15
    linarith
  linarith

/-- `𝒳(Z, Z^*)ₓᵧ` is at most the square of the block norm. -/
lemma blockSq_le (hM : 1 ≤ M) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    QD.Lib.Resolvent.blockSq Z x y ≤ ‖block Z x y‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ∀ b : Fin M, ∑ a, ‖Z (x, a) (y, b)‖ ^ 2 ≤ ‖block Z x y‖ ^ 2 := by
    intro b
    refine le_trans (le_of_eq ?_) (QD.Lib.SiteFacts.columnWeight_le Z y x _ (QD.Lib.isUnitVec_single b))
    rw [QD.Lib.columnWeight_single]
  rw [QD.Lib.Resolvent.blockSq, Finset.sum_comm, inv_mul_le_iff₀ hM0]
  refine (Finset.sum_le_sum fun b _ => h1 b).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end QD.M8Init
