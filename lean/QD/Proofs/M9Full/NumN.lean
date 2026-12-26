module

public import QD.Proofs.M9Full.NumJ
public import QD.Proofs.M9Full.AgrSite

/-!
# Lemma 14.20: the agreement and band remainders

`tinyC`, `tinyU`, `tinyO`: the agreement errors of `𝒞` and `𝒰` and the bound of (14.38), as polynomials in `J`,
the degree `m ≤ J` and `(1 + b)^m ≤ a` times the agreement precision `s`, plus the remainders `e^{-c'm}`, `(1 + J^{-2})^{-L}`
and the tails, at most `J^{-1}`.
-/

@[expose] public section

open Filter

namespace QD.M9Full

open QD.Lib.M9FullCore

lemma mono_s {J a s : ℝ} (hJ : 1 ≤ J) (ha : 1 ≤ a) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ 17) :
    J ^ k * s ≤ J ^ 17 * a * s := by
  have h1 := pw hJ hk
  have h2 : J ^ 17 ≤ J ^ 17 * a := le_mul_of_one_le_right (by positivity) ha
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hs

lemma mono_as {J a s : ℝ} (hJ : 1 ≤ J) (ha : 1 ≤ a) (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ 17) :
    J ^ k * a * s ≤ J ^ 17 * a * s :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pw hJ hk) (by linarith)) hs

/-- The agreement error of `𝒞`. -/
lemma tinyC {P w Y D md bb C tt ex J s a q e₂ : ℝ} (hP0 : 0 ≤ P) (hw0 : 0 ≤ w) (hY0 : 0 ≤ Y) (hD0 : 0 ≤ D)
    (hmd0 : 0 ≤ md) (hC0 : 0 ≤ C) (hs0 : 0 ≤ s) (hJ : 1 ≤ J) (ha : 1 ≤ a)
    (hP : P ≤ J * s) (hw : w ≤ 3 * J ^ 10 * s) (hY : Y ≤ a) (hD : D ≤ J ^ 3) (hmd : md ≤ J) (hbb : bb ≤ J)
    (hCJ : C ≤ J) (htt : tt ≤ e₂) (hex : ex ≤ e₂) (hq : J ^ 17 * a * s ≤ q)
    (hfin : 1000 * q + (72 * C + 48) * e₂ ≤ J ^ (-1 : ℝ)) :
    (P * (1 + (6 + C * 3) * 3) + 2 * (bb * (md * (Y * D * (1 * (w * 2)))) * 3 +
      (6 + C * (2 * 1 + 1)) * (1 * w))) * 2 + 2 * (1 + (6 + C * 3) * 3) * P +
      8 * (C * (2 * tt + ex) * 3 + 6 * tt) ≤ J ^ (-1 : ℝ) := by
  have hJ0 : 0 ≤ J := by linarith
  have h1 : bb * (md * (Y * D * (1 * (w * 2)))) ≤ J * (J * (a * J ^ 3 * (1 * (3 * J ^ 10 * s * 2)))) := by
    have := mul_le_mul hY hD hD0 (by linarith)
    have h2 := mul_le_mul this (show 1 * (w * 2) ≤ 1 * (3 * J ^ 10 * s * 2) by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul hmd h2 (by positivity) hJ0
    exact mul_le_mul hbb h3 (by positivity) hJ0
  have h4 : (6 + C * (2 * 1 + 1)) * (1 * w) ≤ (6 + J * (2 * 1 + 1)) * (1 * (3 * J ^ 10 * s)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h5 : P * (1 + (6 + C * 3) * 3) ≤ J * s * (1 + (6 + J * 3) * 3) :=
    mul_le_mul hP (by linarith) (by positivity) (by positivity)
  have h6 : 2 * (1 + (6 + C * 3) * 3) * P ≤ 2 * (1 + (6 + J * 3) * 3) * (J * s) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have h7 : C * (2 * tt + ex) * 3 ≤ C * (2 * e₂ + e₂) * 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) (by norm_num)
  have m1 := mono_s hJ ha hs0 (show 1 ≤ 17 by norm_num)
  have m2 := mono_s hJ ha hs0 (show 2 ≤ 17 by norm_num)
  have m10 := mono_s hJ ha hs0 (show 10 ≤ 17 by norm_num)
  have m11 := mono_s hJ ha hs0 (show 11 ≤ 17 by norm_num)
  have m15 := mono_as hJ ha hs0 (show 15 ≤ 17 by norm_num)
  rw [pow_one] at m1
  nlinarith

/-- The agreement error of `𝒰`. -/
lemma tinyU {P Y D md bb C δ ex J s a q e₂ : ℝ} (hP0 : 0 ≤ P) (hY0 : 0 ≤ Y) (hD0 : 0 ≤ D)
    (hmd0 : 0 ≤ md) (hC0 : 0 ≤ C) (hs0 : 0 ≤ s) (hJ : 1 ≤ J) (ha : 1 ≤ a)
    (hP : P ≤ J * s) (hY : Y ≤ a) (hD : D ≤ J ^ 3) (hmd : md ≤ J) (hbb : bb ≤ J)
    (hCJ : C ≤ J) (hδ : δ ≤ e₂) (hex : ex ≤ e₂) (hq : J ^ 17 * a * s ≤ q)
    (hfin : 2000 * q + (128 * C + 64) * e₂ ≤ J ^ (-1 : ℝ)) :
    P * 4 + ((P * 4 * ((2 + C * 2) * 2) + 4 * (bb * (md * (Y * D * (2 * (P * 4)))) * 2)) * 4 +
      4 * (2 + C * 2) * 2 * (P * 4)) + 2 * (4 * (C * (δ + ex) + (2 + C * 2) * δ) * 4) ≤ J ^ (-1 : ℝ) := by
  have hJ0 : 0 ≤ J := by linarith
  have h1 : bb * (md * (Y * D * (2 * (P * 4)))) ≤ J * (J * (a * J ^ 3 * (2 * (J * s * 4)))) := by
    have := mul_le_mul hY hD hD0 (by linarith)
    have h2 := mul_le_mul this (show 2 * (P * 4) ≤ 2 * (J * s * 4) by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul hmd h2 (by positivity) hJ0
    exact mul_le_mul hbb h3 (by positivity) hJ0
  have h4 : P * 4 * ((2 + C * 2) * 2) ≤ J * s * 4 * ((2 + J * 2) * 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h5 : 4 * (2 + C * 2) * 2 * (P * 4) ≤ 4 * (2 + J * 2) * 2 * (J * s * 4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h7 : C * (δ + ex) ≤ C * (e₂ + e₂) := mul_le_mul_of_nonneg_left (by linarith) hC0
  have h8 : (2 + C * 2) * δ ≤ (2 + C * 2) * e₂ := mul_le_mul_of_nonneg_left hδ (by positivity)
  have m1 := mono_s hJ ha hs0 (show 1 ≤ 17 by norm_num)
  have m2 := mono_s hJ ha hs0 (show 2 ≤ 17 by norm_num)
  have m6 := mono_as hJ ha hs0 (show 6 ≤ 17 by norm_num)
  rw [pow_one] at m1
  nlinarith

/-- The bound of (14.38). -/
lemma tinyO {bE caE s27 C tt ex τ5 q e₂ J : ℝ} (hbE0 : 0 ≤ bE) (hcaE0 : 0 ≤ caE) (h27 : s27 ≤ 6)
    (hC0 : 0 ≤ C) (hbE : bE ≤ C * (2 * tt + ex) * 3 + 6 * tt) (htt : tt ≤ e₂) (hex : ex ≤ e₂) (hτ5 : τ5 ≤ e₂)
    (hτ50 : 0 ≤ τ5) (hcaE : caE ≤ 45 * q) (hfin : 2160 * q + (504 * C + 24864) * e₂ ≤ J ^ (-1 : ℝ)) :
    4 * (2 * ((6 + 2 * 6 ^ 3) * τ5) + (2 * (0 + bE) + s27 * ((2 * bE + (2 * ((6 + 2 * 6 ^ 3) * τ5) + 0)) +
      2 * caE))) ≤ J ^ (-1 : ℝ) := by
  have hX0 : 0 ≤ (2 * bE + (2 * ((6 + 2 * 6 ^ 3) * τ5) + 0)) + 2 * caE := by positivity
  have h1 := mul_le_mul_of_nonneg_right h27 hX0
  have h2 : C * (2 * tt + ex) * 3 ≤ C * (2 * e₂ + e₂) * 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) (by norm_num)
  nlinarith

/-- The agreement precision at `n ≥ J^{90}`. -/
lemma prec_le {J n CN N' X : ℝ} (hJ : 1 ≤ J) (hn : J ^ (90 : ℝ) ≤ n) (hCNJ : CN ≤ J)
    (hN : X + 900 ≤ 90 * N') (hX : 0 ≤ X) :
    n ^ (6 : ℕ) * (CN * n ^ (-N')) ≤ J ^ (-X) := by
  have hJ0 : 0 < J := by linarith
  have h90 : 1 ≤ J ^ (90 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hn0 : 0 < n := by linarith
  have e1 : n ^ (6 : ℕ) * (CN * n ^ (-N')) = CN * n ^ (6 - N') := by
    rw [Real.rpow_sub hn0, Real.rpow_neg hn0.le, ← Real.rpow_natCast]; push_cast; field_simp
  rw [e1]
  have h1 : n ^ (6 - N') ≤ (J ^ (90 : ℝ)) ^ (6 - N') :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hn (by linarith)
  have e2 : (J ^ (90 : ℝ)) ^ (6 - N') = J ^ (90 * (6 - N')) := by rw [← Real.rpow_mul hJ0.le]
  have h2 : J ^ (90 * (6 - N')) ≤ J ^ (-X - 1) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have e3 : J * J ^ (-X - 1) = J ^ (-X) := by
    rw [show J * J ^ (-X - 1) = J ^ (1 : ℝ) * J ^ (-X - 1) by rw [Real.rpow_one], ← Real.rpow_add hJ0]; ring_nf
  have h3 : 0 ≤ J ^ (-X - 1) := Real.rpow_nonneg hJ0.le _
  have h4 : n ^ (6 - N') ≤ J ^ (-X - 1) := h1.trans (e2 ▸ h2)
  rcases le_total 0 CN with hC | hC
  · calc CN * n ^ (6 - N') ≤ J * J ^ (-X - 1) := mul_le_mul hCNJ h4 (Real.rpow_nonneg hn0.le _) hJ0.le
      _ = J ^ (-X) := e3
  · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hn0.le _)).trans (Real.rpow_nonneg hJ0.le _)

/-- The precisions: `η = C n^{-N'}` against `s = J^{-(Q+49)}`, and the band tails. -/
lemma prec_all {J n CN N' N₀ Q : ℝ} (hJ : 200 ≤ J) (hn : J ^ (90 : ℝ) ≤ n) (hCN : 0 ≤ CN) (hCNJ : CN ≤ J)
    (hQ : 0 ≤ Q) (hN' : (Q + 49) / 90 + 10 ≤ N') (hN₀ : 1 ≤ N₀) :
    0 ≤ CN * n ^ (-N') ∧ CN * n ^ (-N') ≤ J ^ (-(Q + 49)) ∧ n ^ (3 : ℕ) * (CN * n ^ (-N')) ≤ J ^ (-(Q + 49)) ∧
      n ^ (6 : ℕ) * (CN * n ^ (-N')) ≤ J ^ (-(Q + 49)) ∧ J ^ (-(Q + 49)) ≤ J ^ (-7 : ℝ) ∧
      tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ J ^ (-82 : ℝ) ∧ 1 ≤ n ∧ 0 ≤ tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hn1 : 1 ≤ n := (Real.one_le_rpow hJ1 (by norm_num)).trans hn
  have hn0 : 0 < n := by linarith
  have hη0 : 0 ≤ CN * n ^ (-N') := mul_nonneg hCN (Real.rpow_nonneg hn0.le _)
  have h6 : n ^ (6 : ℕ) * (CN * n ^ (-N')) ≤ J ^ (-(Q + 49)) := prec_le hJ1 hn hCNJ (by
    have := mul_le_mul_of_nonneg_left hN' (show (0 : ℝ) ≤ 90 by norm_num)
    rw [mul_add, mul_div_cancel₀ _ (by norm_num : (90 : ℝ) ≠ 0)] at this; linarith) (by linarith)
  have hn3 : 1 ≤ n ^ (3 : ℕ) := one_le_pow₀ hn1
  have h36 : n ^ (3 : ℕ) ≤ n ^ (6 : ℕ) := pow_le_pow_right₀ hn1 (by norm_num)
  have h3 : n ^ (3 : ℕ) * (CN * n ^ (-N')) ≤ J ^ (-(Q + 49)) :=
    (mul_le_mul_of_nonneg_right h36 hη0).trans h6
  have h1 : CN * n ^ (-N') ≤ J ^ (-(Q + 49)) := (le_mul_of_one_le_left hη0 hn3).trans h3
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have htt : tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ J ^ (-82 : ℝ) := by
    have h1 : n ^ (-N₀) ≤ (J ^ (90 : ℝ)) ^ (-N₀) := Real.rpow_le_rpow_of_nonpos (by positivity) hn (by linarith)
    have h2 : (J ^ (90 : ℝ)) ^ (-N₀) ≤ J ^ (-90 : ℝ) := by
      rw [← Real.rpow_mul hJ0.le]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)
    have e : tauOf J * (J ^ (10 : ℝ) * J ^ (-90 : ℝ)) = J ^ (-82 : ℝ) := by
      unfold tauOf; rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]; norm_num
    rw [← e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)) hτ0.le
  exact ⟨hη0, h1, h3, h6, Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith), htt, hn1, by positivity⟩

/-- The degree power below `a = J^{Q'+1}`. -/
lemma deg_a {J L Q Q' : ℝ} {md : ℕ} (hJ : 1 ≤ J) (hLJ : L ^ 2 ≤ J) (hQ : Q ≤ Q')
    (h : L ^ md ≤ L ^ 2 * J ^ Q) : L ^ md ≤ J ^ (Q' + 1) := by
  have hJ0 : 0 < J := by linarith
  refine h.trans ?_
  calc L ^ 2 * J ^ Q ≤ J * J ^ Q' :=
        mul_le_mul hLJ (Real.rpow_le_rpow_of_exponent_le hJ hQ) (Real.rpow_nonneg hJ0.le _) hJ0.le
    _ = J ^ (Q' + 1) := by rw [Real.rpow_add hJ0, Real.rpow_one, mul_comm]

lemma deg_D {J md b c : ℝ} (hJ : 200 ≤ J) (hmd : md ≤ J) (hmd0 : 0 ≤ md) (hb : 0 ≤ b) (hbJ : b ≤ J)
    (hc : c ≤ 49) : 2 * md * b * c + 1 ≤ J ^ 3 := by
  have h1 : md * b ≤ J * J := mul_le_mul hmd hbJ hb (by linarith)
  have h2 : 200 * J ^ 2 ≤ J ^ 3 := pow_big hJ 2
  have h3 : 0 ≤ md * b := mul_nonneg hmd0 hb
  have h4 : md * b * c ≤ md * b * 49 := mul_le_mul_of_nonneg_left hc h3
  nlinarith

lemma pow_q {J Q : ℝ} (hJ : 0 < J) : J ^ 17 * J ^ (Q + 1) * J ^ (-(Q + 49)) = J ^ (-31 : ℝ) := by
  rw [show J ^ 17 = J ^ (17 : ℝ) by rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hJ,
    ← Real.rpow_add hJ]; ring_nf

lemma fin_le {J c : ℝ} (hJ : 0 < J) (hc : c ≤ J) : c * J ^ (-2 : ℝ) ≤ J ^ (-1 : ℝ) := by
  have e : J * J ^ (-2 : ℝ) = J ^ (-1 : ℝ) := by
    rw [show J * J ^ (-2 : ℝ) = J ^ (1 : ℝ) * J ^ (-2 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hJ]; norm_num
  rw [← e]; exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hJ.le _)

lemma w_le {J s η cd : ℝ} (hJ : 1 ≤ J) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcd : 0 ≤ cd) (h : cd * η ≤ s) :
    cd * (η * (2 * J ^ (10 : ℝ) + η)) ≤ 3 * J ^ 10 * s := by
  have hJ10 : 1 ≤ J ^ (10 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have e10 : J ^ (10 : ℝ) = J ^ 10 := by rw [← Real.rpow_natCast]; norm_num
  rw [← e10, ← mul_assoc]
  have hs : 0 ≤ s := (mul_nonneg hcd hη0).trans h
  exact (mul_le_mul h (show 2 * J ^ (10 : ℝ) + η ≤ 3 * J ^ (10 : ℝ) by linarith) (by positivity) hs).trans
    (le_of_eq (by ring))

/-- The `𝒞` remainder. -/
lemma num_C {J n CN N' N₀ v₀ Cb c₁ Q cd : ℝ} {md : ℕ} (β : ℂ) (hJ : 200 ≤ J) (hv₀ : 0 < v₀) (hvJ : 1 / v₀ ≤ J)
    (hCb : 0 ≤ Cb) (hCbJ : 1000 + 72 * Cb + 48 ≤ J) (hβJ : ‖β‖ ≤ J) (hmdJ : (md : ℝ) ≤ J)
    (hη : 0 ≤ CN * n ^ (-N')) (hηs : CN * n ^ (-N') ≤ J ^ (-(Q + 49))) (hcd0 : 0 ≤ cd)
    (h3η : cd * (CN * n ^ (-N')) ≤ J ^ (-(Q + 49))) (hs7 : J ^ (-(Q + 49)) ≤ J ^ (-7 : ℝ))
    (htt : tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ J ^ (-82 : ℝ))
    (hex : Real.exp (-(c₁ * md)) ≤ J ^ (-2 : ℝ)) (hY : (1 + ‖β‖ * 7 ^ 2) ^ md ≤ J ^ (Q + 1)) :
    ((CN * n ^ (-N') / v₀) * (1 + (6 + Cb * 3) * 3) +
        2 * (‖β‖ * (md * ((1 + ‖β‖ * 7 ^ 2) ^ md * (2 * md * ‖β‖ * 7 ^ 2 + 1) *
          (1 * ((cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))) * 2)))) * 3 +
          (6 + Cb * (2 * 1 + 1)) * (1 * (cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N'))))))) * 2 +
        2 * (1 + (6 + Cb * 3) * 3) * (CN * n ^ (-N') / v₀) +
        8 * (Cb * (2 * (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀))) + Real.exp (-(c₁ * md))) * 3 +
          6 * (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)))) ≤ J ^ (-1 : ℝ) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hs0 : 0 ≤ J ^ (-(Q + 49)) := Real.rpow_nonneg hJ0.le _
  have hs1 : J ^ (-7 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have ha1 : 1 ≤ J ^ (Q + 1) := le_trans (one_le_pow₀ (by have := norm_nonneg β; nlinarith)) hY
  have hP : CN * n ^ (-N') / v₀ ≤ J * J ^ (-(Q + 49)) := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul hvJ hηs hη hJ0.le
  have h822 : J ^ (-82 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hq2 : J ^ (-31 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hf := fin_le hJ0 hCbJ
  exact tinyC (by positivity) (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg md) hCb hs0 hJ1 ha1
    hP (w_le hJ1 hη (by linarith) hcd0 h3η) hY (deg_D hJ hmdJ (Nat.cast_nonneg md) (norm_nonneg β) hβJ (by norm_num))
    hmdJ hβJ (by linarith) (htt.trans h822) hex (pow_q hJ0).le (by linarith only [hf, hq2])

/-- The `𝒰` remainder. -/
lemma num_U {J n CN N' v₀ Cu b₂ c₂ Q δ : ℝ} {md : ℕ} (hJ : 200 ≤ J) (hv₀ : 0 < v₀) (hvJ : 1 / v₀ ≤ J)
    (hCu : 0 ≤ Cu) (hCuJ : 2000 + 128 * Cu + 64 ≤ J) (hb₂ : 0 ≤ b₂) (hbJ : b₂ ≤ J) (hmdJ : (md : ℝ) ≤ J)
    (hη : 0 ≤ CN * n ^ (-N')) (hηs : CN * n ^ (-N') ≤ J ^ (-(Q + 49))) (hδ : δ ≤ J ^ (-2 : ℝ))
    (hex : Real.exp (-(c₂ * md)) ≤ J ^ (-2 : ℝ)) (hY : (1 + b₂ * 3 ^ 2) ^ md ≤ J ^ (Q + 1)) :
    (CN * n ^ (-N') / v₀) * 4 + (((CN * n ^ (-N') / v₀) * 4 * ((2 + Cu * 2) * 2) +
        4 * (b₂ * (md * ((1 + b₂ * 3 ^ 2) ^ md * (2 * md * b₂ * 3 ^ 2 + 1) *
          (2 * ((CN * n ^ (-N') / v₀) * 4)))) * 2)) * 4 +
          4 * (2 + Cu * 2) * 2 * ((CN * n ^ (-N') / v₀) * 4)) +
        2 * (4 * (Cu * (δ + Real.exp (-(c₂ * md))) + (2 + Cu * 2) * δ) * 4) ≤ J ^ (-1 : ℝ) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hs0 : 0 ≤ J ^ (-(Q + 49)) := Real.rpow_nonneg hJ0.le _
  have ha1 : 1 ≤ J ^ (Q + 1) := le_trans (one_le_pow₀ (by nlinarith)) hY
  have hP : CN * n ^ (-N') / v₀ ≤ J * J ^ (-(Q + 49)) := by
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul hvJ hηs hη hJ0.le
  have hq2 : J ^ (-31 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hf := fin_le hJ0 hCuJ
  exact tinyU (by positivity) (by positivity) (by positivity) (Nat.cast_nonneg md) hCu hs0 hJ1 ha1 hP hY
    (deg_D hJ hmdJ (Nat.cast_nonneg md) hb₂ hbJ (by norm_num)) hmdJ hbJ (by linarith) hδ hex (pow_q hJ0).le
    (by linarith only [hf, hq2])

/-- The agreement error of (14.38), against `J^{-31}`. -/
lemma num_agr {J n CN N' N₀ Cb c₁ Q cd : ℝ} {md : ℕ} (β : ℂ) (hJ : 200 ≤ J) (hCb : 0 ≤ Cb) (hc₁ : 0 ≤ c₁)
    (hCbJ : 6 + Cb * 3 ≤ J) (hβJ : ‖β‖ ≤ J) (hmdJ : (md : ℝ) ≤ J)
    (hη : 0 ≤ CN * n ^ (-N')) (hη1 : CN * n ^ (-N') ≤ 1) (hcd0 : 0 ≤ cd)
    (h6η : cd * (cd * (CN * n ^ (-N'))) ≤ J ^ (-(Q + 49)))
    (htt0 : 0 ≤ tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀))) (htt1 : tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ 1)
    (hY : (1 + ‖β‖ * 7 ^ 2) ^ md ≤ J ^ (Q + 1)) :
    cd * agrErr β md Cb c₁ (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀))) 2 6 (tauOf J)
      (cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))) ≤ 45 * J ^ (-31 : ℝ) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  set η := CN * n ^ (-N') with hηd
  set s := J ^ (-(Q + 49)) with hsd
  set a := J ^ (Q + 1) with had
  have hs0 : 0 ≤ s := Real.rpow_nonneg hJ0.le _
  have ha1 : 1 ≤ a := le_trans (one_le_pow₀ (by have := norm_nonneg β; nlinarith)) hY
  have hX0 : 0 ≤ cd * (η * (2 * J ^ (10 : ℝ) + η)) := by positivity
  have haE := agrErr_le β md hCb hc₁ htt0 htt1 hτ0.le
    (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)) hX0
  refine (mul_le_mul_of_nonneg_left haE hcd0).trans ?_
  have hW : cd * (cd * (η * (2 * J ^ (10 : ℝ) + η))) ≤ 3 * J ^ 10 * s := by
    have h := w_le (s := s) hJ1 hη hη1 (mul_nonneg hcd0 hcd0) (by rw [mul_assoc]; exact h6η)
    rwa [mul_assoc cd cd] at h
  have e : cd * (‖β‖ * (md * ((1 + ‖β‖ * 7 ^ 2) ^ md * (2 * md * ‖β‖ * 7 ^ 2 + 1) *
      (1 * ((cd * (η * (2 * J ^ (10 : ℝ) + η))) * 2)))) * 3 + (6 + Cb * (2 * 1 + 1)) * (1 * (cd * (η * (2 * J ^ (10 : ℝ) + η))))) =
      ‖β‖ * (md * ((1 + ‖β‖ * 7 ^ 2) ^ md * (2 * md * ‖β‖ * 7 ^ 2 + 1) * (1 * ((cd * (cd * (η * (2 * J ^ (10 : ℝ) + η)))) * 2))))
      * 3 + (6 + Cb * (2 * 1 + 1)) * (1 * (cd * (cd * (η * (2 * J ^ (10 : ℝ) + η))))) := by ring
  rw [e]
  have hDb := deg_D hJ hmdJ (Nat.cast_nonneg md) (norm_nonneg β) hβJ (show (7 : ℝ) ^ 2 ≤ 49 by norm_num)
  have hW0 : 0 ≤ cd * (cd * (η * (2 * J ^ (10 : ℝ) + η))) := by positivity
  have h1 : ‖β‖ * (md * ((1 + ‖β‖ * 7 ^ 2) ^ md * (2 * md * ‖β‖ * 7 ^ 2 + 1) * (1 * ((cd * (cd * (η * (2 * J ^ (10 : ℝ) + η)))) *
      2)))) ≤ J * (J * (a * J ^ 3 * (1 * (3 * J ^ 10 * s * 2)))) := by
    have := mul_le_mul hY hDb (by positivity) (by linarith)
    have h2 := mul_le_mul this (show 1 * ((cd * (cd * (η * (2 * J ^ (10 : ℝ) + η)))) * 2) ≤
      1 * (3 * J ^ 10 * s * 2) by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul hmdJ h2 (by positivity) hJ0.le
    exact mul_le_mul hβJ h3 (by positivity) hJ0.le
  have h4 : (6 + Cb * (2 * 1 + 1)) * (1 * (cd * (cd * (η * (2 * J ^ (10 : ℝ) + η))))) ≤
      J * (1 * (3 * J ^ 10 * s)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) hJ0.le
  have e10 : J ^ (10 : ℝ) = J ^ 10 := by rw [← Real.rpow_natCast]; norm_num
  rw [e10] at h1 h4 ⊢
  have m11 := mono_s hJ1 ha1 hs0 (show 11 ≤ 17 by norm_num)
  have m15 := mono_as hJ1 ha1 hs0 (show 15 ≤ 17 by norm_num)
  have hq := pow_q (Q := Q) hJ0
  rw [← had, ← hsd] at hq
  have k1 : J * (J * (a * J ^ 3 * (1 * (3 * J ^ 10 * s * 2)))) = 6 * (J ^ 15 * a * s) := by ring
  have k2 : J * (1 * (3 * J ^ 10 * s)) = 3 * (J ^ 11 * s) := by ring
  have hq0 : 0 ≤ J ^ (-31 : ℝ) := Real.rpow_nonneg hJ0.le _
  linarith only [h1, h4, m11, m15, hq, k1, k2, hq0]

/-- The bound of (14.38). -/
lemma num_O {J n CN N' N₀ Cb c₁ Q cd : ℝ} {md : ℕ} (β : ℂ) (hJ : 200 ≤ J) (hCb : 0 ≤ Cb) (hc₁ : 0 ≤ c₁)
    (hCbJ : 2160 + 504 * Cb + 24864 ≤ J) (hβJ : ‖β‖ ≤ J) (hmdJ : (md : ℝ) ≤ J)
    (hη : 0 ≤ CN * n ^ (-N')) (hη1 : CN * n ^ (-N') ≤ 1) (hcd0 : 0 ≤ cd)
    (h6η : cd * (cd * (CN * n ^ (-N'))) ≤ J ^ (-(Q + 49)))
    (htt : tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ J ^ (-82 : ℝ)) (htt0 : 0 ≤ tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)))
    (hex : Real.exp (-(c₁ * md)) ≤ J ^ (-2 : ℝ)) (hY : (1 + ‖β‖ * 7 ^ 2) ^ md ≤ J ^ (Q + 1)) :
    4 * (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) +
        (2 * (0 + bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * n ^ (-N₀))) 2 6 md) +
          √27 * ((2 * bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * n ^ (-N₀))) 2 6 md +
            (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) + 0)) +
            cd * (2 * agrErr β md Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) *
              n ^ (-N₀))) 2 6 ‖((tauOf J : ℝ) : ℂ)‖
              (cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))))))) ≤ J ^ (-1 : ℝ) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτn : ‖((tauOf J : ℝ) : ℂ)‖ = tauOf J := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  rw [hτn, mul_left_comm cd (2 : ℝ)]
  have h822 : J ^ (-82 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have h21 : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hbE := bandErr_le (c' := c₁) md hCb htt0 (by linarith)
  have hcaE := num_agr β hJ hCb hc₁ (by linarith) hβJ hmdJ hη hη1 hcd0 h6η htt0 (by linarith) hY
  have hτ5 : tauOf J * J ^ (-5 : ℝ) ≤ J ^ (-2 : ℝ) := by
    unfold tauOf; rw [← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hq2 : J ^ (-31 : ℝ) ≤ J ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hf := fin_le hJ0 hCbJ
  exact tinyO (by unfold bandErr; positivity) (by unfold agrErr; positivity)
    QD.Lib.M9FullCore.sqrt27_le hCb hbE (htt.trans h822) hex hτ5 (by positivity) hcaE
    (by linarith only [hf, hq2])

/-- The (G2) remainder. -/
lemma num_G2 {J CN n N' Cg γ₁ : ℝ} (hJ : 1 ≤ J) (hγ₁ : 2 * γ₁ < 0.0005)
    (hηJ : CN * n ^ (-N') ≤ J ^ (-7 : ℝ)) (hMJ : 3 * max Cg 1 ^ 2 ≤ J) :
    (2 * J ^ (-7 : ℝ) + CN * n ^ (-N')) / ((max Cg 1 * J ^ γ₁)⁻¹) ^ 2 ≤ J ^ (-0.0001 : ℝ) := by
  have hJ0 : 0 < J := by linarith
  set Mg := max Cg 1 with hMg
  have hMg1 : 1 ≤ Mg := le_max_right _ _
  have e : (2 * J ^ (-7 : ℝ) + CN * n ^ (-N')) / ((Mg * J ^ γ₁)⁻¹) ^ 2 =
      (2 * J ^ (-7 : ℝ) + CN * n ^ (-N')) * Mg ^ 2 * J ^ (2 * γ₁) := by
    have hpow : (J ^ γ₁) ^ 2 = J ^ (2 * γ₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; ring_nf
    rw [inv_pow, div_inv_eq_mul, mul_pow, hpow]; ring
  rw [e]
  have h0 : 0 ≤ J ^ (2 * γ₁) := Real.rpow_nonneg hJ0.le _
  have h1 : (2 * J ^ (-7 : ℝ) + CN * n ^ (-N')) * Mg ^ 2 * J ^ (2 * γ₁) ≤
      3 * Mg ^ 2 * (J ^ (-7 : ℝ) * J ^ (2 * γ₁)) := by
    have h : 2 * J ^ (-7 : ℝ) + CN * n ^ (-N') ≤ 3 * J ^ (-7 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg Mg)) h0
    linarith only [this]
  have h2 : J ^ (-7 : ℝ) * J ^ (2 * γ₁) ≤ J ^ (-6 : ℝ) * J ^ (-0.0001 : ℝ) := by
    rw [← Real.rpow_add hJ0, ← Real.rpow_add hJ0]
    exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have h3 : 3 * Mg ^ 2 * J ^ (-6 : ℝ) ≤ 1 := by
    have h6 : J ≤ J ^ (6 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hJ (show (1 : ℝ) ≤ 6 by norm_num); rwa [Real.rpow_one] at this
    rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h4 : 0 ≤ J ^ (-0.0001 : ℝ) := Real.rpow_nonneg hJ0.le _
  calc _ ≤ 3 * Mg ^ 2 * (J ^ (-7 : ℝ) * J ^ (2 * γ₁)) := h1
    _ ≤ 3 * Mg ^ 2 * (J ^ (-6 : ℝ) * J ^ (-0.0001 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 3 * Mg ^ 2 * J ^ (-6 : ℝ) * J ^ (-0.0001 : ℝ) := by ring
    _ ≤ 1 * J ^ (-0.0001 : ℝ) := mul_le_mul_of_nonneg_right h3 h4
    _ = J ^ (-0.0001 : ℝ) := one_mul _

/-- The conditions on `J` of the remainders. -/
lemma lenN_ev (K Cb Cu v₀ b₂ CN Cg εb : ℝ) (β : ℂ) (hεb : 0 < εb) :
    ∀ᶠ J : ℝ in atTop, 200 ≤ J ∧ CN ≤ J ∧ ‖β‖ ≤ J ∧ b₂ ≤ J ∧ 1 / v₀ ≤ J ∧ (1 + ‖β‖ * 7 ^ 2) ^ 2 ≤ J ∧
      (1 + b₂ * 3 ^ 2) ^ 2 ≤ J ∧ 1000 + 72 * Cb + 48 ≤ J ∧ 2000 + 128 * Cu + 64 ≤ J ∧
      2160 + 504 * Cb + 24864 ≤ J ∧ 3 * max Cg 1 ^ 2 ≤ J ∧ K * Real.log J + 2 ≤ J ∧ 2 * J ^ (-82 : ℝ) ≤ εb := by
  have hlog : ∀ᶠ J : ℝ in atTop, K * Real.log J + 2 ≤ J := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (2 * |K| + 2)] with J hJ hJh
    have h1 := Real.log_le_rpow_div (show 0 ≤ J by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : J = J ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have h2 : 1 ≤ J ^ (1 / 2 : ℝ) := Real.one_le_rpow hJ (by norm_num)
    have hl0 : 0 ≤ Real.log J := Real.log_nonneg hJ
    have h3 : K * Real.log J ≤ |K| * Real.log J := mul_le_mul_of_nonneg_right (le_abs_self K) hl0
    have h4 : |K| * Real.log J ≤ |K| * (J ^ (1 / 2 : ℝ) / (1 / 2)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
    have h5 : J ^ (1 / 2 : ℝ) / (1 / 2) = 2 * J ^ (1 / 2 : ℝ) := by ring
    rw [h5] at h4
    have h6 : (2 * |K| + 2) * J ^ (1 / 2 : ℝ) ≤ J ^ (1 / 2 : ℝ) * J ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hJh (by positivity)
    nlinarith [abs_nonneg K]
  have t := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 82 by norm_num)).const_mul 2)
  rw [mul_zero] at t
  filter_upwards [eventually_ge_atTop 200, eventually_ge_atTop CN, eventually_ge_atTop ‖β‖, eventually_ge_atTop b₂,
    eventually_ge_atTop (1 / v₀), eventually_ge_atTop ((1 + ‖β‖ * 7 ^ 2) ^ 2), eventually_ge_atTop ((1 + b₂ * 3 ^ 2) ^ 2),
    eventually_ge_atTop (1000 + 72 * Cb + 48), eventually_ge_atTop (2000 + 128 * Cu + 64),
    eventually_ge_atTop (2160 + 504 * Cb + 24864), eventually_ge_atTop (3 * max Cg 1 ^ 2), hlog,
    t.eventually (ge_mem_nhds hεb)] with J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **The remainders of the band and agreement steps.** -/
theorem tiny_all {K Cb Cu v₀ b₂ CN Cg εb c₁ c₂ J n N' N₀ δ cd γ₁ : ℝ} {md : ℕ} (β : ℂ) (hK : 0 ≤ K) (hCb : 0 ≤ Cb)
    (hCu : 0 ≤ Cu) (hv₀ : 0 < v₀) (hb₂ : 0 ≤ b₂) (hc₁ : 0 ≤ c₁) (hCN : 0 ≤ CN) (hγ₁ : 2 * γ₁ < 0.0005)
    (hJ : 200 ≤ J ∧ CN ≤ J ∧ ‖β‖ ≤ J ∧ b₂ ≤ J ∧ 1 / v₀ ≤ J ∧ (1 + ‖β‖ * 7 ^ 2) ^ 2 ≤ J ∧
      (1 + b₂ * 3 ^ 2) ^ 2 ≤ J ∧ 1000 + 72 * Cb + 48 ≤ J ∧ 2000 + 128 * Cu + 64 ≤ J ∧
      2160 + 504 * Cb + 24864 ≤ J ∧ 3 * max Cg 1 ^ 2 ≤ J ∧ K * Real.log J + 2 ≤ J ∧ 2 * J ^ (-82 : ℝ) ≤ εb)
    (hn : J ^ (90 : ℝ) ≤ n)
    (hN' : (K * Real.log (1 + ‖β‖ * 7 ^ 2) + K * Real.log (1 + b₂ * 3 ^ 2) + 49) / 90 + 10 ≤ N') (hN₀ : 1 ≤ N₀)
    (hmd : (md : ℝ) ≤ K * Real.log J + 2) (hex₁ : Real.exp (-(c₁ * md)) ≤ J ^ (-2 : ℝ))
    (hex₂ : Real.exp (-(c₂ * md)) ≤ J ^ (-2 : ℝ))
    (hY₁ : (1 + ‖β‖ * 7 ^ 2) ^ md ≤ (1 + ‖β‖ * 7 ^ 2) ^ 2 * J ^ (K * Real.log (1 + ‖β‖ * 7 ^ 2)))
    (hY₂ : (1 + b₂ * 3 ^ 2) ^ md ≤ (1 + b₂ * 3 ^ 2) ^ 2 * J ^ (K * Real.log (1 + b₂ * 3 ^ 2)))
    (hδ : δ ≤ J ^ (-2 : ℝ)) (hcd : cd = n ^ (3 : ℕ)) :
    2 * (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀))) ≤ εb ∧
    tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)) ≤ 1 ∧
    (((CN * n ^ (-N') / v₀) * (1 + (6 + Cb * 3) * 3) +
        2 * (‖β‖ * (md * ((1 + ‖β‖ * 7 ^ 2) ^ md * (2 * md * ‖β‖ * 7 ^ 2 + 1) *
          (1 * ((cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))) * 2)))) * 3 +
          (6 + Cb * (2 * 1 + 1)) * (1 * (cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N'))))))) * 2 +
        2 * (1 + (6 + Cb * 3) * 3) * (CN * n ^ (-N') / v₀) +
        8 * (Cb * (2 * (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀))) + Real.exp (-(c₁ * md))) * 3 +
          6 * (tauOf J * (J ^ (10 : ℝ) * n ^ (-N₀)))) ≤ J ^ (-1 : ℝ)) ∧
    ((CN * n ^ (-N') / v₀) * 4 + (((CN * n ^ (-N') / v₀) * 4 * ((2 + Cu * 2) * 2) +
        4 * (b₂ * (md * ((1 + b₂ * 3 ^ 2) ^ md * (2 * md * b₂ * 3 ^ 2 + 1) *
          (2 * ((CN * n ^ (-N') / v₀) * 4)))) * 2)) * 4 +
          4 * (2 + Cu * 2) * 2 * ((CN * n ^ (-N') / v₀) * 4)) +
        2 * (4 * (Cu * (δ + Real.exp (-(c₂ * md))) + (2 + Cu * 2) * δ) * 4) ≤ J ^ (-1 : ℝ)) ∧
    4 * (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) +
        (2 * (0 + bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * n ^ (-N₀))) 2 6 md) +
          √27 * ((2 * bandErr Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) * n ^ (-N₀))) 2 6 md +
            (2 * ((6 + 2 * 6 ^ 3) * (tauOf J * J ^ (-5 : ℝ))) + 0)) +
            cd * (2 * agrErr β md Cb c₁ (‖((tauOf J : ℝ) : ℂ)‖ * (J ^ (10 : ℝ) *
              n ^ (-N₀))) 2 6 ‖((tauOf J : ℝ) : ℂ)‖
              (cd * (CN * n ^ (-N') * (2 * J ^ (10 : ℝ) + CN * n ^ (-N')))))))) ≤ J ^ (-1 : ℝ) ∧
    (2 * J ^ (-7 : ℝ) + CN * n ^ (-N')) / ((max Cg 1 * J ^ γ₁)⁻¹) ^ 2 ≤ J ^ (-0.0001 : ℝ) := by
  obtain ⟨h200, hCNJ, hβJ, hb₂J, hvJ, hL₁J, hL₂J, hC1, hC2, hC3, hMg, hlog, h82⟩ := hJ
  have hJ1 : 1 ≤ J := by linarith
  have hL₁ : 1 ≤ 1 + ‖β‖ * 7 ^ 2 := by have := norm_nonneg β; nlinarith
  have hL₂ : 1 ≤ 1 + b₂ * 3 ^ 2 := by nlinarith
  have hQ₁ : 0 ≤ K * Real.log (1 + ‖β‖ * 7 ^ 2) := mul_nonneg hK (Real.log_nonneg hL₁)
  have hQ₂ : 0 ≤ K * Real.log (1 + b₂ * 3 ^ 2) := mul_nonneg hK (Real.log_nonneg hL₂)
  obtain ⟨hη0, hηs, h3η, h6η, hs7, htt, -, htt0⟩ := prec_all (N₀ := N₀) h200 hn hCN hCNJ (by linarith) hN' hN₀
  have hmdJ : (md : ℝ) ≤ J := hmd.trans hlog
  have hY₁' := deg_a hJ1 hL₁J (show _ ≤ K * Real.log (1 + ‖β‖ * 7 ^ 2) + K * Real.log (1 + b₂ * 3 ^ 2) by
    linarith) hY₁
  have hY₂' := deg_a hJ1 hL₂J (show _ ≤ K * Real.log (1 + ‖β‖ * 7 ^ 2) + K * Real.log (1 + b₂ * 3 ^ 2) by
    linarith) hY₂
  have hn1 : 1 ≤ n := (Real.one_le_rpow hJ1 (by norm_num : (0 : ℝ) ≤ 90)).trans hn
  have hcd0 : 0 ≤ cd := by rw [hcd]; exact pow_nonneg (by linarith) 3
  have h3η' : cd * (CN * n ^ (-N')) ≤
      J ^ (-(K * Real.log (1 + ‖β‖ * 7 ^ 2) + K * Real.log (1 + b₂ * 3 ^ 2) + 49)) := by rw [hcd]; exact h3η
  have h6η' : cd * (cd * (CN * n ^ (-N'))) ≤
      J ^ (-(K * Real.log (1 + ‖β‖ * 7 ^ 2) + K * Real.log (1 + b₂ * 3 ^ 2) + 49)) := by
    rw [← mul_assoc, hcd, ← pow_add]; exact h6η
  have hs1 : J ^ (-7 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h821 : J ^ (-82 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  refine ⟨by linarith, by linarith, num_C β h200 hv₀ hvJ hCb hC1 hβJ hmdJ hη0 hηs hcd0 h3η' hs7 htt hex₁ hY₁',
    num_U h200 hv₀ hvJ hCu hC2 hb₂ hb₂J hmdJ hη0 hηs hδ hex₂ hY₂',
    num_O β h200 hCb hc₁ hC3 hβJ hmdJ hη0 (by linarith) hcd0 h6η' htt htt0 hex₁ hY₁',
    num_G2 hJ1 hγ₁ (hηs.trans hs7) hMg⟩

end QD.M9Full
