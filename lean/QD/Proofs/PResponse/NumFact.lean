module

public import QD.Proofs.PResponse.NumBound
public import QD.Proofs.PResponse.Large
public import QD.Lib.PersistShared

/-!
# Proposition 17.1: the numerical conditions at the chosen constants

`num_fact`: with `x = J^ν`, `u = J^{-c}`, `J^{200} ≤ r`, `n ≤ 2r⁴` and the size conditions on `J` (each true for all large `J`),
`numOK_of` applies to the errors `δ`, `ε₁ = C₁₂J^{-3}`, `ε₂ = C₁₁J^{-3γ₃}`, `d = C₁₂J^{-5}`, `γ`, `b = 2C_pJ^{-0.1}`, the height
`h = r^{-10}`, `Υ = J^{ν₀/2}/v₀` and the Lipschitz constant `C_L x^N`.
-/

@[expose] public section

open MeasureTheory

namespace QD.PResponse

lemma rpow_le_of_exp {J a b : ℝ} (hJ : 1 ≤ J) (h : a ≤ b) : J ^ a ≤ J ^ b :=
  Real.rpow_le_rpow_of_exponent_le hJ h

lemma rpow_pow_eq {J a : ℝ} (hJ : 0 < J) (k : ℕ) : (J ^ a) ^ k = J ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]

theorem num_fact {Λ : Finset Site} {n : ℕ} (hΛ : IsCubeOfSide Λ n)
    {J r ν c v₀ vs ρ γ₃ ch C11 C12 Ch Cp CL kk b₅ ν₀ δ γ : ℝ} {N : ℕ}
    (hJ : 18 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hn : (n : ℝ) ≤ 2 * r ^ 4)
    (hν : 0 < ν) (hνc : 10 * ν ≤ c) (hνN : ν * (N + 4) ≤ 1) (hc1 : 4 * c ≤ 3 * γ₃) (hc2 : 4 * c ≤ ch)
    (hc3 : 4 * c ≤ 0.1) (hv₀ : 0 < v₀) (hv : v₀ ≤ vs) (hν₀1 : ν₀ ≤ 1) (hρ : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 2)
    (h11 : 0 ≤ C11) (h12 : 0 ≤ C12) (hCh : 0 ≤ Ch) (hCp : 0 ≤ Cp) (hCL : 0 ≤ CL) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hγ : γ ≤ Ch * J ^ (-ch)) (j5 : 3 / v₀ * J ^ (-698 : ℝ) ≤ J ^ (-c)) (j6 : 4 * C12 * J ^ (-5 : ℝ) ≤ J ^ (0 : ℝ))
    (j7 : 4 * constE C11 C12 v₀ * J ^ (-(3 * c)) ≤ J ^ (0 : ℝ)) (j8 : 4 * kk * J ^ (-2 : ℝ) ≤ J ^ (0 : ℝ))
    (hb₅ : b₅ ≤ 1 / 4) :
    NumOK J r ν vs (Fintype.card Λ) ρ δ (C12 * J ^ (-3 : ℝ)) (C11 * J ^ (-(3 * γ₃))) (C12 * J ^ (-5 : ℝ)) γ
      (6 * (J ^ ν) ^ 3) (2 * Cp * J ^ (-0.1 : ℝ)) b₅ kk (J ^ (ν₀ / 2) / v₀) (CL * (J ^ ν) ^ N) (r ^ (-10 : ℝ))
      (constTot C11 C12 Ch (2 * Cp) CL
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal v₀ * J ^ (-c)) := by
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr
  have hr0 : 0 < r := by linarith
  set x := J ^ ν with hx
  set u := J ^ (-c) with hu
  have hx1 : 1 ≤ x := Real.one_le_rpow hJ1 hν.le
  have hu0 : 0 < u := Real.rpow_pos_of_pos hJ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith)
  have hu4 : u ^ 4 = J ^ (-(4 * c)) := by rw [hu, rpow_pow_eq hJ0]; ring_nf
  have hu3 : u ^ 3 = J ^ (-(3 * c)) := by rw [hu, rpow_pow_eq hJ0]; ring_nf
  have hJ00 : J ^ (0 : ℝ) = 1 := Real.rpow_zero J
  -- powers of `r`
  have hrn : ∀ a : ℝ, 0 ≤ a → r ^ (-a) ≤ J ^ (-(200 * a)) := fun a ha => rpow_neg_le_of_le hJ1 hr ha
  have hr2 : (r : ℝ) ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
  have hr4 : (r : ℝ) ^ 4 = r ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hV := volume_closedBall_eq (x := x) (by linarith)
  refine numOK_of (x := x) (u := u) (v₀ := v₀) (C11 := C11) (C12 := C12) (Ch := Ch) (Cp := 2 * Cp) (CL := CL)
    (V₁ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal) (N := N) hJ0 hr0 rfl hx1 ?_ hu0 hu1 hv₀ hv hτ0
    ?_ h11 h12 hCh (by positivity) hCL ENNReal.toReal_nonneg hδ0 hδ (by positivity) ?_ (by positivity) ?_ ?_ ?_ ?_
    (by positivity) ?_ (Real.rpow_nonneg hr0.le _) ?_ (by positivity) le_rfl (by positivity) ?_ hV.le ?_ ?_ ?_ ?_
  · -- `x^{10} u ≤ 1`
    rw [hx, rpow_pow_eq hJ0, hu, ← Real.rpow_add hJ0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by push_cast; linarith)
  · -- `(r²τ)⁻¹ ≤ u⁴`
    rw [hu4, hr2, tauOf, mul_inv, ← Real.rpow_neg hr0.le, ← Real.rpow_neg hJ0.le]
    calc r ^ (-(2 : ℝ)) * J ^ (-(-2 : ℝ)) ≤ J ^ (-((200 : ℝ) * 2)) * J ^ (-(-2 : ℝ)) := by
          gcongr; exact hrn 2 (by norm_num)
      _ = J ^ (-(398 : ℝ)) := by rw [← Real.rpow_add hJ0]; norm_num
      _ ≤ J ^ (-(4 * c)) := rpow_le_of_exp hJ1 (by linarith)
  · -- `ε₁`
    rw [hu4]; exact mul_le_mul_of_nonneg_left (rpow_le_of_exp hJ1 (by linarith)) h12
  · -- `ε₂`
    rw [hu4]; exact mul_le_mul_of_nonneg_left (rpow_le_of_exp hJ1 (by linarith)) h11
  · rw [hu4]; exact mul_le_mul_of_nonneg_left (rpow_le_of_exp hJ1 (by linarith)) h12
  · -- `d ≤ 1/4`
    rw [hJ00] at j6; linarith
  · refine hγ.trans ?_
    rw [hu4]; exact mul_le_mul_of_nonneg_left (rpow_le_of_exp hJ1 (by linarith)) hCh
  · rw [hu4]
    exact mul_le_mul_of_nonneg_left (rpow_le_of_exp hJ1 (by linarith)) (by positivity)
  · -- `h r⁴ ≤ u⁴`
    rw [hu4, hr4, ← Real.rpow_add hr0]
    calc r ^ ((-10 : ℝ) + 4) = r ^ (-(6 : ℝ)) := by norm_num
      _ ≤ J ^ (-((200 : ℝ) * 6)) := hrn 6 (by norm_num)
      _ ≤ J ^ (-(4 * c)) := rpow_le_of_exp hJ1 (by linarith)
  · rw [abs_of_nonneg (by linarith)]; exact hρ2
  · -- f5
    rw [hx, rpow_pow_eq hJ0, hr2, ← Real.rpow_add hr0]
    calc J ^ (ν * ((N + 4 : ℕ) : ℝ)) * r ^ ((2 : ℝ) + -10) ≤ J ^ (1 : ℝ) * J ^ (-((200 : ℝ) * 8)) := by
          gcongr
          · push_cast; linarith
          · calc r ^ ((2 : ℝ) + -10) = r ^ (-(8 : ℝ)) := by norm_num
              _ ≤ J ^ (-((200 : ℝ) * 8)) := hrn 8 (by norm_num)
      _ = J ^ (-(1599 : ℝ)) := by rw [← Real.rpow_add hJ0]; norm_num
      _ ≤ u := rpow_le_of_exp hJ1 (by linarith)
  · -- f6
    have hcard : (Fintype.card Λ : ℝ) ≤ 9 * (r ^ (6 : ℝ)) ^ 2 := by
      rw [Fintype.card_coe, QD.Lib.PersistShared.card_cube hΛ]
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e : (r ^ (6 : ℝ)) ^ 2 = (r ^ 4) ^ 3 := by
        rw [hr4, rpow_pow_eq hr0, rpow_pow_eq hr0]; norm_num
      rw [e]
      calc (n : ℝ) ^ 3 ≤ (2 * r ^ 4) ^ 3 := by gcongr
        _ = 8 * (r ^ 4) ^ 3 := by ring
        _ ≤ 9 * (r ^ 4) ^ 3 := by gcongr; norm_num
    have hsq : √(Fintype.card Λ : ℝ) ≤ 3 * r ^ (6 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    have hΥ : J ^ (ν₀ / 2) / v₀ * x ^ N ≤ J ^ (2 : ℝ) / v₀ := by
      rw [div_mul_eq_mul_div, hx, rpow_pow_eq hJ0, ← Real.rpow_add hJ0]
      gcongr
      nlinarith
    have h0 : 0 ≤ J ^ (ν₀ / 2) / v₀ * x ^ N := by positivity
    calc r ^ (-(3 / 2 : ℝ)) * (√(Fintype.card Λ : ℝ) * (J ^ (ν₀ / 2) / v₀ * x ^ N)) * (r ^ 2 * r ^ (-10 : ℝ))
        ≤ r ^ (-(3 / 2 : ℝ)) * (3 * r ^ (6 : ℝ) * (J ^ (2 : ℝ) / v₀)) * (r ^ 2 * r ^ (-10 : ℝ)) := by
          gcongr
      _ = 3 / v₀ * J ^ (2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r ^ (6 : ℝ) * (r ^ (2 : ℝ) * r ^ (-10 : ℝ))) := by
          rw [hr2]; ring
      _ = 3 / v₀ * J ^ (2 : ℝ) * r ^ (-(7 / 2 : ℝ)) := by
          rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
      _ ≤ 3 / v₀ * J ^ (2 : ℝ) * J ^ (-((200 : ℝ) * (7 / 2))) := by gcongr; exact hrn _ (by norm_num)
      _ = 3 / v₀ * J ^ (-698 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hJ0]; norm_num
      _ ≤ u := j5
  · -- `4 C_E u³ ≤ 1`
    rw [hu3]; rw [hJ00] at j7; exact j7
  · -- `τ k + b₅ ≤ 1/2`
    rw [hJ00] at j8
    unfold tauOf
    linarith

end QD.PResponse
