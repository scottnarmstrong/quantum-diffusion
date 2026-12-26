module

public import QD.Proofs.M6Relative.CentredCond
public import QD.Proofs.M6Relative.CentredArith
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 10.7 for `C°_{τ'}`: the constants

* `circCond_mono`: the closed conditions are monotone in the constant `K` (so `K ≥ 1` may be assumed).
* `mesh_err_le`: with the mesh `δ = (n+M)^{-(3+2bκ)}` and `L = M^{2b}`, Step 5 turns `β ≤ B M^{-0.516}` into
  `((1 + C_m)B + (1 + C_m)2C_d13^κ)M^{-0.516}`.
* `circ_count`: the union over at most `C_b(1 + log M) + 1` doubling intervals, `(n+M)^{k'} + 2` horizons each, of events of
  probability `6n⁶e^{-M^{0.96}/2}` is at most `(n+M)^{C_q}e^{-M^{0.96}/2}` for `C_q ≥ k' + 9`.
* `eventually_thresholds`: the thresholds on `M` (`M^{0.001} ≥ 2`, `C_p(1 + log M)^C ≤ M^{0.001}`, `M^{-0.49} ≤ c`).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The closed conditions of `C°` are monotone in `K`. -/
lemma circCond_mono {S : Matrix Λ Λ ℝ} {η : ℝ} {m : ℂ} {T ε K K' : ℝ} {len : ℝ → ℝ} (hK : K ≤ K')
    (hlen : ∀ t, 0 ≤ len t) : circCond (M := M) S η m T ε K len ⊆ circCond S η m T ε K' len := by
  have hle : ∀ y d : ℝ, 0 ≤ y → 0 ≤ d → K * y / d ≤ K' * y / d := fun y d hy hd =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hy) hd
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rintro p ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10⟩⟩
  refine ⟨⟨h1, h2, h3, h4.trans (hle _ _ (pow_nonneg (hlen _) 3) hM),
    h5.trans (hle _ _ (pow_nonneg (hlen _) 4) (by positivity))⟩,
    ⟨h6, fun x => (h7 x).trans (hle _ _ (hlen _) (by positivity)),
      fun x => (h8 x).trans (hle _ _ (Real.rpow_nonneg (hlen _) _) (by positivity)),
      fun ℬ => (h9 ℬ).trans (hle _ _ (pow_nonneg (hlen _) 3) hM),
      fun ℬ => (h10 ℬ).trans (hle _ _ (pow_nonneg (hlen _) 4) (by positivity))⟩⟩

/-- **The error of Step 5** with `δ = (n+M)^{-(3+2bκ)}` and `L = M^{2b}`. -/
lemma mesh_err_le {n : ℕ} {Cm Cd κ b β Bc : ℝ} (hM : 1 ≤ (M : ℝ)) (hCm : 0 ≤ Cm) (hCd : 0 ≤ Cd) (hκ : 0 ≤ κ)
    (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ : β ≤ Bc * (M : ℝ) ^ (-0.516 : ℝ)) :
    (1 + Cm * n ^ 2 * ((n : ℝ) + M) ^ (-(3 + 2 * b * κ))) * β +
        (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ)) * ((n : ℝ) + M) ^ (-(3 + 2 * b * κ)) ≤
      ((1 + Cm) * Bc + (1 + Cm) * (2 * (Cd * 13 ^ κ))) * (M : ℝ) ^ (-0.516 : ℝ) := by
  set Wn : ℝ := (n : ℝ) + M with hWn
  have hM0 : (0 : ℝ) < M := by linarith
  have hW : 1 ≤ Wn := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW0 : 0 < Wn := by linarith
  have hMW : (M : ℝ) ≤ Wn := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hn2 : (n : ℝ) ^ 2 ≤ Wn ^ (2 : ℝ) := by
    rw [show Wn ^ (2 : ℝ) = Wn ^ 2 by norm_cast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
  have hδ0 : 0 ≤ Wn ^ (-(3 + 2 * b * κ)) := by positivity
  have hW2 : 1 ≤ Wn ^ (2 : ℝ) := Real.one_le_rpow hW (by norm_num)
  have hnδ : (n : ℝ) ^ 2 * Wn ^ (-(3 + 2 * b * κ)) ≤ 1 := by
    have h1 : Wn ^ (2 : ℝ) * Wn ^ (-(3 + 2 * b * κ)) ≤ 1 := by
      rw [← Real.rpow_add hW0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hW (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hn2 hδ0).trans h1
  have t1 : (1 + Cm * n ^ 2 * Wn ^ (-(3 + 2 * b * κ))) * β ≤ (1 + Cm) * Bc * (M : ℝ) ^ (-0.516 : ℝ) := by
    have h1 : 1 + Cm * n ^ 2 * Wn ^ (-(3 + 2 * b * κ)) ≤ 1 + Cm := by
      have := mul_le_mul_of_nonneg_left hnδ hCm
      nlinarith
    calc (1 + Cm * n ^ 2 * Wn ^ (-(3 + 2 * b * κ))) * β ≤ (1 + Cm) * (Bc * (M : ℝ) ^ (-0.516 : ℝ)) :=
          mul_le_mul h1 hβ hβ0 (by linarith)
      _ = _ := by ring
  have hL : (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ ≤ 13 ^ κ * Wn ^ (2 * b * κ) := by
    have h1 : 1 ≤ (M : ℝ) ^ (2 * b) := Real.one_le_rpow hM (by linarith)
    have h2 : (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ ≤ (13 * (M : ℝ) ^ (2 * b)) ^ κ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hκ
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hM0.le] at h2
    have h3 : (M : ℝ) ^ (2 * b * κ) ≤ Wn ^ (2 * b * κ) := Real.rpow_le_rpow hM0.le hMW (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have t2 : (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ)) * Wn ^ (-(3 + 2 * b * κ)) ≤
      (1 + Cm) * (2 * (Cd * 13 ^ κ)) * (M : ℝ) ^ (-0.516 : ℝ) := by
    have h1 : 1 + Cm * n ^ 2 ≤ (1 + Cm) * Wn ^ (2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn2 hCm
      nlinarith
    have h4 : Wn ^ (2 : ℝ) * Wn ^ (2 * b * κ) * Wn ^ (-(3 + 2 * b * κ)) * Wn ^ (0 : ℝ) ≤ Wn ^ (-1 : ℝ) :=
      rpow_four_le hW (by linarith)
    rw [Real.rpow_zero, mul_one] at h4
    have h5 : Wn ^ (-1 : ℝ) ≤ (M : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      exact inv_anti₀ hM0 hMW
    have h6 : (M : ℝ) ^ (-1 : ℝ) ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    have hK : 0 ≤ (1 + Cm) * (2 * (Cd * 13 ^ κ)) := by positivity
    calc (1 + Cm * n ^ 2) * (2 * (Cd * (10 * (M : ℝ) ^ (2 * b) + 3) ^ κ)) * Wn ^ (-(3 + 2 * b * κ))
        ≤ ((1 + Cm) * Wn ^ (2 : ℝ)) * (2 * (Cd * (13 ^ κ * Wn ^ (2 * b * κ)))) * Wn ^ (-(3 + 2 * b * κ)) := by
          gcongr
      _ = (1 + Cm) * (2 * (Cd * 13 ^ κ)) *
          (Wn ^ (2 : ℝ) * Wn ^ (2 * b * κ) * Wn ^ (-(3 + 2 * b * κ))) := by ring
      _ ≤ (1 + Cm) * (2 * (Cd * 13 ^ κ)) * (M : ℝ) ^ (-0.516 : ℝ) :=
          mul_le_mul_of_nonneg_left (h4.trans (h5.trans h6)) hK
  have e : ((1 + Cm) * Bc + (1 + Cm) * (2 * (Cd * 13 ^ κ))) * (M : ℝ) ^ (-0.516 : ℝ) =
      (1 + Cm) * Bc * (M : ℝ) ^ (-0.516 : ℝ) + (1 + Cm) * (2 * (Cd * 13 ^ κ)) * (M : ℝ) ^ (-0.516 : ℝ) := by ring
  rw [e]
  exact add_le_add t1 t2

/-- **The union bound over the doubling intervals and the mesh horizons.** -/
lemma circ_count {n : ℕ} {Cb k' Cq : ℝ} (hCb : 0 ≤ Cb) (hM : 2 * Cb + 2 ≤ (M : ℝ)) (hM9 : 9 ≤ (M : ℝ))
    (hk' : 0 ≤ k') (hCq : k' + 9 ≤ Cq) :
    ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) *
        ((1 / ((n : ℝ) + M) ^ (-k') + 2) * (6 * (n : ℝ) ^ 6 * Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2))) ≤
      ((n : ℝ) + M) ^ Cq * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
  set Wn : ℝ := (n : ℝ) + M with hWn
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hW : 1 ≤ Wn := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW0 : 0 < Wn := by linarith
  have hMW : (M : ℝ) ≤ Wn := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hK : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    have h1 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM0
    have h2 : 0 ≤ Cb * (1 + Real.log M) := mul_nonneg hCb (by linarith [Real.log_nonneg hM1])
    have h3 := Nat.floor_le h2
    have h4 : Cb * (1 + Real.log M) ≤ Cb * M := mul_le_mul_of_nonneg_left (by linarith) hCb
    push_cast
    nlinarith
  have hinv : 1 / Wn ^ (-k') = Wn ^ k' := by rw [Real.rpow_neg hW0.le, one_div, inv_inv]
  rw [hinv]
  have hk1 : 1 ≤ Wn ^ k' := Real.one_le_rpow hW hk'
  have hn6 : (n : ℝ) ^ 6 ≤ Wn ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 6
  have hexp : Real.exp (-((M : ℝ) ^ (0.96 : ℝ)) / 2) = Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
    congr 1; ring
  rw [hexp]
  set e := Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) with he
  have he0 : 0 < e := Real.exp_pos _
  have hM3 : (M : ℝ) ^ 2 * 9 ≤ Wn ^ 3 := by
    have : (M : ℝ) ^ 2 * 9 ≤ (M : ℝ) ^ 3 := by nlinarith
    exact this.trans (pow_le_pow_left₀ hM0.le hMW 3)
  have h1 : ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) * ((Wn ^ k' + 2) * (6 * (n : ℝ) ^ 6 * e)) ≤
      (M : ℝ) ^ 2 / 2 * ((3 * Wn ^ k') * (6 * Wn ^ 6 * e)) := by
    refine mul_le_mul hK (mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)) (by positivity)
      (by positivity)
  refine h1.trans ?_
  have h2 : (M : ℝ) ^ 2 / 2 * ((3 * Wn ^ k') * (6 * Wn ^ 6 * e)) = ((M : ℝ) ^ 2 * 9) * Wn ^ 6 * Wn ^ k' * e := by ring
  rw [h2]
  have h3 : Wn ^ 3 * Wn ^ 6 * Wn ^ k' ≤ Wn ^ Cq := by
    have := rpow_four_le (a := 3) (b := 6) (c := k') (d := 0) (e := Cq) hW (by linarith)
    rw [Real.rpow_zero, mul_one, show Wn ^ (3 : ℝ) = Wn ^ 3 by norm_cast,
      show Wn ^ (6 : ℝ) = Wn ^ 6 by norm_cast] at this
    exact this
  have h4 : (M : ℝ) ^ 2 * 9 * Wn ^ 6 * Wn ^ k' ≤ Wn ^ 3 * Wn ^ 6 * Wn ^ k' := by gcongr
  exact mul_le_mul_of_nonneg_right (h4.trans h3) he0.le

/-- **The thresholds on `M`.** -/
lemma eventually_thresholds {X Cp C c : ℝ} (hCp : 0 ≤ Cp) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → X ≤ M ∧ 2 ≤ (M : ℝ) ^ (0.001 : ℝ) ∧
      Cp * (1 + Real.log M) ^ C ≤ (M : ℝ) ^ (0.001 : ℝ) ∧ (M : ℝ) ^ (-0.49 : ℝ) ≤ c := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have e1 : ∀ᶠ M : ℕ in atTop, X ≤ (M : ℝ) := hN.eventually_ge_atTop X
  have e2 : ∀ᶠ M : ℕ in atTop, 2 ≤ (M : ℝ) ^ (0.001 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp hN).eventually_ge_atTop 2
  have e4 : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-0.49 : ℝ) ≤ c :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.49)).comp hN).eventually_lt_const hc).mono
      fun M h => h.le
  have hlo := isLittleO_log_rpow_rpow_atTop C (show (0 : ℝ) < 0.001 by norm_num)
  have hb := hlo.bound (show (0 : ℝ) < (Cp * 2 ^ C + 1)⁻¹ by positivity)
  have h3 : ∀ᶠ x : ℝ in atTop, Cp * (1 + Real.log x) ^ C ≤ x ^ (0.001 : ℝ) := by
    filter_upwards [hb, eventually_ge_atTop (Real.exp 1)] with x hx hxe
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
    have hl : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    have h1 : (1 + Real.log x) ^ C ≤ (2 * Real.log x) ^ C := Real.rpow_le_rpow (by linarith) (by linarith) hC
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    have h2 : Cp * 2 ^ C * (Cp * 2 ^ C + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith
    calc Cp * (1 + Real.log x) ^ C ≤ Cp * (2 ^ C * Real.log x ^ C) := mul_le_mul_of_nonneg_left h1 hCp
      _ = (Cp * 2 ^ C) * Real.log x ^ C := by ring
      _ ≤ (Cp * 2 ^ C) * ((Cp * 2 ^ C + 1)⁻¹ * x ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (Cp * 2 ^ C * (Cp * 2 ^ C + 1)⁻¹) * x ^ (0.001 : ℝ) := by ring
      _ ≤ 1 * x ^ (0.001 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := one_mul _
  have e3 : ∀ᶠ M : ℕ in atTop, Cp * (1 + Real.log M) ^ C ≤ (M : ℝ) ^ (0.001 : ℝ) := hN.eventually h3
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (((e1.and e2).and e3).and e4)
  exact ⟨M₀, fun M hM => ⟨(hM₀ M hM).1.1.1, (hM₀ M hM).1.1.2, (hM₀ M hM).1.2, (hM₀ M hM).2⟩⟩

end QD.M6Relative
