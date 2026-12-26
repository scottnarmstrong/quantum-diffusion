module

public import QD.Proofs.M9Change.Scalar

/-!
# Lemma 14.19: the conditions "`J` large"

All conditions on the length `J` used by the proof of Lemma 14.19, and the fact that they
hold for `J` large. The constants are: `h₀` of Proposition 12.1; `A = max |a| |b| < 2` for the energy interval `[a, b]`; `E_b`
the
bulk bound of the parameters; `ρ = |C_par|`; `C₁`, `γ₁`, `γ₄`, `B` of the statement; `V = 54(C_pr q_mid)^{5/2}` of the shell
bound; `Π` of the profile product; `C_w, c_w` of (14.32); `C_ψ` of the multiplier; `D` of the change of the two-resolvent
matrices; `k` the number of iterations.
-/

public section

open Filter Topology QD.Lib.RpowEventually

namespace QD.M9Change

/-- The fixed constants of the proof. -/
structure Consts where
  h₀ : ℝ
  A : ℝ
  Eb : ℝ
  Cbulk : ℝ
  ρ : ℝ
  C₁ : ℝ
  γ₁ : ℝ
  γ₄ : ℝ
  B : ℝ
  V : ℝ
  Cpp : ℝ
  Cw : ℝ
  cw : ℝ
  Cψ : ℝ
  D : ℝ
  δ : ℝ
  k : ℕ

/-- The conditions on the constants under which `J` large is possible. -/
structure Consts.Good (C : Consts) : Prop where
  hA : C.A < 2
  hγ₁0 : 0 ≤ C.γ₁
  hγ₁ : C.γ₁ ≤ 1 / 10000
  hγ₄0 : 0 < C.γ₄
  hγ₄ : C.γ₄ ≤ 1 / 1000
  hB : 2 ≤ C.B
  hcw : 0 < C.cw
  hδ : 0 < C.δ

/-- The conditions "`J` large". -/
structure Large (C : Consts) (J : ℝ) : Prop where
  h16 : 16 ≤ J
  h0 : C.h₀ ≤ J
  ref : J ^ (-2 : ℝ) * (256 / (4 - C.Eb ^ 2)) ≤ 1 / 4
  bulk : C.Cbulk * (2 * J ^ (-2 : ℝ)) ≤ (2 - C.A) / 8
  near : C.ρ * J ^ (-10 : ℝ) ≤ (2 - C.A) / 8
  height : C.ρ * J ^ (-8 : ℝ) ≤ 1
  endnorm : ∀ n : ℕ, (n : ℝ) ≤ J ^ (C.B ^ 3) →
    1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (C.C₁ * J ^ C.γ₁) ^ 2 < J ^ (0.001 : ℝ)
  crude : C.C₁ * J ^ C.γ₁ < J ^ (0.001 : ℝ)
  floor : 2 * C.C₁ * J ^ (C.γ₁ - 7) ≤ 1
  ratio : (2 * C.ρ + 1) * C.C₁ * C.V * (1 + 2 * C.Cpp) * J ^ (-9 + C.γ₁ + 5 / 2) ≤ J ^ (-6 : ℝ)
  row : C.C₁ * C.V * J ^ (C.γ₁ + 5 / 2) ≤ J ^ (3 : ℝ)
  iter : (C.k : ℝ) ≤ J ^ (C.γ₄ / 20)
  length : ((1 + C.ρ * J ^ (-8 : ℝ)) ^ 101 - 1) * C.C₁ ≤ C.δ / 2
  far : 2 * C.Cw * J ^ (203 * C.B ^ 3) * Real.exp (-C.cw * J ^ (C.γ₄ / 4)) ≤ 1
  disp : 2 ^ 101 * (C.Cψ * C.D * J ^ (-7 + 50 * C.γ₄) + 3 * J ^ (-202 : ℝ)) ≤ C.δ / 2

lemma eventually_large {C : Consts} (h : C.Good) : ∀ᶠ J : ℝ in atTop, Large C J := by
  have hε : 0 < (2 - C.A) / 8 := by
    have := h.hA
    linarith
  have hδ2 : 0 < C.δ / 2 := half_pos h.hδ
  have hγ₁ := h.hγ₁
  have hγ₄ := h.hγ₄
  have hγ₄0 := h.hγ₄0
  have small : ∀ (K : ℝ) {a ε : ℝ}, a < 0 → 0 < ε → ∀ᶠ J : ℝ in atTop, K * J ^ a ≤ ε := fun K _ _ ha hε' =>
    (eventually_const_mul_rpow_lt K ha hε').mono fun _ h => h.le
  have power : ∀ (K : ℝ) {a b : ℝ}, a < b → ∀ᶠ J : ℝ in atTop, K * J ^ a < J ^ b := fun K _ _ hab =>
    (eventually_const_mul_rpow_lt_mul_rpow K hab one_pos).mono fun _ h => h.trans_eq (one_mul _)
  have eref := small (256 / (4 - C.Eb ^ 2)) (a := -2) (ε := 1 / 4) (by norm_num) (by norm_num)
  have ebulk := small (C.Cbulk * 2) (a := -2) (by norm_num) hε
  have enear := small C.ρ (a := -10) (by norm_num) hε
  have eheight := small C.ρ (a := -8) (by norm_num) one_pos
  have eend := eventually_endnorm C.C₁ (B := C.B) (γ := C.γ₁) (by linarith [h.hB]) h.hγ₁0 h.hγ₁
  have ecrude := power C.C₁ (a := C.γ₁) (b := 0.001) (by norm_num; linarith)
  have efloor := small (2 * C.C₁) (a := C.γ₁ - 7) (by linarith) one_pos
  have eratio := (power ((2 * C.ρ + 1) * C.C₁ * C.V * (1 + 2 * C.Cpp)) (a := -9 + C.γ₁ + 5 / 2)
    (b := -6) (by linarith)).mono fun _ h => h.le
  have erow := (power (C.C₁ * C.V) (a := C.γ₁ + 5 / 2) (b := 3) (by linarith)).mono fun _ h => h.le
  have eiter := (tendsto_rpow_atTop (y := C.γ₄ / 20) (by linarith)).eventually_ge_atTop (C.k : ℝ)
  have h8 : Tendsto (fun J : ℝ => J ^ (-8 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have elen : ∀ᶠ J : ℝ in atTop, ((1 + C.ρ * J ^ (-8 : ℝ)) ^ 101 - 1) * C.C₁ ≤ C.δ / 2 := by
    have ht := ((((h8.const_mul C.ρ).const_add 1).pow 101).sub_const 1).mul_const C.C₁
    rw [mul_zero, add_zero, one_pow, sub_self, zero_mul] at ht
    exact ht.eventually_le_const hδ2
  have efar := eventually_mul_rpow_mul_exp_le (2 * C.Cw) (203 * C.B ^ 3) (c := C.cw) (α := C.γ₄ / 4) h.hcw
    (by linarith)
  have edisp : ∀ᶠ J : ℝ in atTop,
      2 ^ 101 * (C.Cψ * C.D * J ^ (-7 + 50 * C.γ₄) + 3 * J ^ (-202 : ℝ)) ≤ C.δ / 2 := by
    have h1 : Tendsto (fun J : ℝ => J ^ (-7 + 50 * C.γ₄)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := 7 - 50 * C.γ₄) (by linarith)
      rwa [neg_sub, sub_eq_neg_add] at this
    have h2 : Tendsto (fun J : ℝ => J ^ (-202 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have ht := ((h1.const_mul (C.Cψ * C.D)).add (h2.const_mul 3)).const_mul (2 ^ 101 : ℝ)
    rw [mul_zero, mul_zero, add_zero, mul_zero] at ht
    exact ht.eventually_le_const hδ2
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop C.h₀, eref, ebulk, enear, eheight, eend, ecrude,
    efloor, eratio, erow, eiter, elen, efar, edisp] with J j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  refine ⟨j1, j2, ?_, ?_, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15⟩
  · rwa [mul_comm]
  · rwa [← mul_assoc]

end QD.M9Change
