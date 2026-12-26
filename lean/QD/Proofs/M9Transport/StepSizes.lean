module

public import QD.Proofs.M9Transport.Sizes
public import QD.Defs.M6.Initial
public import QD.Defs.Setting.Lengths
public import QD.Lib.LengthLarge

/-!
# Lemma 14.8, Step 1: the sizes at one step

"For a step from a level `J_-` let `n'` be the next side. By `B > 1000b₅` we have `J_-^{90} ≤ n' ≤ J_-^{B³}`,
`(J_-^{b₄})^{20} ≤ n'` and both imaginary parts are in `[(n')^{-2}, J_-^{-10b₄}]` … In both cases `M, log(n' + M) ≤ J_-^{ν₀}`."

`ImagSizes` collects the size hypotheses of Lemma 14.7 at one step (`J_- = e^λ`, larger imaginary part
`η₁ = e^{-2b₅λ}`). `level_sizes` gives them for a level step with `e^{80Bλ} ≤ n' ≤ 3e^{100b₅Bλ}` (also `n' ≤ J_-^{B³}`), and
`first_sizes` for the first step from `Θ^{b₀} < J₀` to the side `⌈J₀^{100b₅}⌉`.
-/

@[expose] public section

open Filter

namespace QD.M9Transport

/-- The size hypotheses of Lemma 14.7 at one step, `hs = J_-^{b₄}`. -/
structure ImagSizes (p : M9.Params) (M : ℕ) (Θ Jm : ℝ) (n' : ℕ) (η₁ : ℝ) : Prop where
  hΘb : Θ ^ p.b₀ ≤ Jm
  hΘ : Θ ≤ Jm
  h20 : (Jm ^ p.b₄) ^ (20 : ℝ) ≤ n'
  h90 : Jm ^ (90 : ℝ) ≤ n'
  hM : (M : ℝ) ≤ Jm ^ p.ν₀
  hlog : Real.log ((n' : ℝ) + M) ≤ Jm ^ p.ν₀
  hinit : M6.IsInitialSetup p.ν₀ Jm n' M
  hη : η₁ ≤ (Jm ^ p.b₄) ^ (-10 : ℝ)
  hη' : η₁ ≤ Jm ^ (-10 : ℝ)
  hJ : 1 ≤ Jm
  hell : (ellOf Jm : ℝ) ≤ n'
  hell0 : 0 < ellOf Jm

/-- `a + bλ ≤ e^{νλ}` for all large `λ`. -/
lemma eventually_lin_le_exp (a b : ℝ) {ν : ℝ} (hν : 0 < ν) : ∀ᶠ t : ℝ in atTop, a + b * t ≤ Real.exp (ν * t) := by
  have h := Real.tendsto_exp_atTop.eventually (QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (|a| + |b|) hν)
  filter_upwards [h, eventually_ge_atTop 1] with t ht ht1
  rw [Real.log_exp, ← Real.exp_mul, mul_comm t ν] at ht
  have h1 : a ≤ |a| * t := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) ht1)
  have h2 : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  nlinarith

lemma exp_rpow (t y : ℝ) : Real.exp t ^ y = Real.exp (t * y) := (Real.exp_mul t y).symm

/-- The common sizes from the bounds `e^{80λ} ≤ n'`, `log(n' + M) ≤ e^{ν₀λ}`. -/
lemma imagSizes_of {p : M9.Params} (hs : SizeFacts p) {M : ℕ} {Θ t : ℝ} {n' : ℕ} (ht : 1 ≤ t) (hΘ1 : 1 ≤ Θ)
    (hΘ : Θ ^ p.b₀ ≤ Real.exp t) (hM : (M : ℝ) ≤ Real.exp (p.ν₀ * t)) (hn : Real.exp (100 * t) ≤ n')
    (hlog : Real.log ((n' : ℝ) + M) ≤ Real.exp (p.ν₀ * t)) (h20 : Real.exp (20 * p.b₄ * t) ≤ n') :
    ImagSizes p M Θ (Real.exp t) n' (Real.exp (-2 * p.b₅ * t)) := by
  have hb₀ := hs.b₀_ge
  have hν := hs.ν₀_pos
  have hb₄ := hs.b₄_ge
  have hb₅ := hs.b₅_b₄
  have ht0 : 0 ≤ t := by linarith
  have h90 : Real.exp t ^ (90 : ℝ) ≤ n' := by
    rw [exp_rpow]; exact (Real.exp_le_exp.2 (by nlinarith)).trans hn
  have hMν : (M : ℝ) ≤ Real.exp t ^ p.ν₀ := by rw [exp_rpow, mul_comm]; exact hM
  have hlog' : Real.log ((n' : ℝ) + M) ≤ Real.exp t ^ p.ν₀ := by rw [exp_rpow, mul_comm]; exact hlog
  have hΘle : Θ ≤ Real.exp t := (Real.self_le_rpow_of_one_le hΘ1 hb₀).trans hΘ
  have h2 : (2 : ℝ) ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    linarith
  refine ⟨hΘ, hΘle, ?_, h90, hMν, hlog', ⟨h2, hν, hs.ν₀_le, h90, max_le hMν hlog'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exp_rpow, exp_rpow]; convert h20 using 2; ring
  · rw [exp_rpow, exp_rpow, Real.exp_le_exp]; nlinarith
  · rw [exp_rpow, Real.exp_le_exp]; nlinarith
  · exact Real.one_le_exp ht0
  · have hc : Numbers.cellExp = 0.6 := rfl
    unfold ellOf
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [exp_rpow]
    refine le_trans ?_ ((Real.exp_le_exp.2 (by nlinarith : t * Numbers.cellExp + 1 ≤ 100 * t)).trans hn)
    rw [Real.exp_add]
    have := Real.add_one_le_exp (t * Numbers.cellExp)
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have h3 : 1 ≤ Real.exp (t * Numbers.cellExp) := Real.one_le_exp (by rw [hc]; positivity)
    nlinarith
  · unfold ellOf
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Real.exp_pos t) _)

/-- **The sizes at a level step** `J_- = e^λ`, `e^{80Bλ} ≤ n' ≤ 3e^{100b₅Bλ}`. -/
theorem level_sizes {p : M9.Params} (hs : SizeFacts p) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ (M : ℕ) (Θ : ℝ) (n' : ℕ), 1 ≤ Θ → Θ ^ p.b₀ ≤ Real.exp t →
      (M : ℝ) ≤ Real.exp (p.ν₀ * t) → Real.exp (80 * p.B * t) ≤ n' → (n' : ℝ) ≤ 3 * Real.exp (100 * p.b₅ * p.B * t) →
      ImagSizes p M Θ (Real.exp t) n' (Real.exp (-2 * p.b₅ * t)) ∧ (n' : ℝ) ≤ Real.exp t ^ (p.B ^ 3) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_lin_le_exp (Real.log 4) (100 * p.b₅ * p.B) hs.ν₀_pos)
  refine ⟨max t₀ 1, fun t ht M Θ n' hΘ1 hΘ hM hn1 hn2 => ?_⟩
  have ht1 : 1 ≤ t := le_of_max_le_right ht
  have hB := hs.B_ge
  have hB5 := hs.B_b₅
  have hb₅ := hs.b₅_ge
  have hb₄ := hs.b₅_b₄
  have hν := hs.ν₀_pos
  have hν1 : p.ν₀ ≤ 1 := hs.ν₀_le.trans (by norm_num)
  have h3 : (3 : ℝ) ≤ Real.exp (2 * t) := by have := Real.add_one_le_exp (2 * t); linarith
  have hlog : Real.log ((n' : ℝ) + M) ≤ Real.exp (p.ν₀ * t) := by
    have hνt : p.ν₀ * t ≤ 100 * p.b₅ * p.B * t := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have hM' : (M : ℝ) ≤ Real.exp (100 * p.b₅ * p.B * t) := hM.trans (Real.exp_le_exp.2 hνt)
    have hpos : (0 : ℝ) < n' + M := by
      have := (Real.exp_pos (80 * p.B * t)).trans_le hn1
      positivity
    refine ((Real.log_le_log hpos (by linarith : (n' : ℝ) + M ≤ 4 * Real.exp (100 * p.b₅ * p.B * t))).trans
      (le_of_eq ?_)).trans (ht₀ t (le_of_max_le_left ht))
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨imagSizes_of hs ht1 hΘ1 hΘ hM ((Real.exp_le_exp.2 (by nlinarith)).trans hn1) hlog
    ((Real.exp_le_exp.2 (by nlinarith)).trans hn1), ?_⟩
  rw [exp_rpow]
  refine hn2.trans ?_
  calc 3 * Real.exp (100 * p.b₅ * p.B * t) ≤ Real.exp (2 * t) * Real.exp (100 * p.b₅ * p.B * t) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((100 * p.b₅ * p.B + 2) * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (t * p.B ^ 3) := by
        rw [Real.exp_le_exp, mul_comm t]
        exact mul_le_mul_of_nonneg_right hs.B_cube (by linarith)

/-- **The sizes at the first step** from `J_- = e^x < J₀ = e^m` to the side `⌈e^{100b₅m}⌉`. -/
theorem first_sizes {p : M9.Params} (hs : SizeFacts p) :
    ∃ m₀ : ℝ, ∀ m : ℝ, m₀ ≤ m → ∀ x : ℝ, p.b₀ * Real.log m ≤ x → x < m → ∀ (M : ℕ) (Θ : ℝ), 1 ≤ Θ →
      Θ ^ p.b₀ ≤ Real.exp x → (M : ℝ) ≤ Real.exp (p.ν₀ * x) → (M : ℝ) ≤ Real.exp m →
      ImagSizes p M Θ (Real.exp x) ⌈Real.exp (100 * p.b₅ * m)⌉₊ (Real.exp (-2 * p.b₅ * x)) := by
  refine ⟨max (Real.exp 1) (Real.log 3 + 100 * p.b₅ + 1), fun m hm x hx hxm M Θ hΘ1 hΘ hMx hMm => ?_⟩
  have hme : Real.exp 1 ≤ m := le_of_max_le_left hm
  have hmb : Real.log 3 + 100 * p.b₅ + 1 ≤ m := le_of_max_le_right hm
  have hm0 : 0 < m := (Real.exp_pos 1).trans_le hme
  have hlogm1 : 1 ≤ Real.log m := by rw [Real.le_log_iff_exp_le hm0]; exact hme
  have hb₀ := hs.b₀_ge
  have hbν := hs.b₀_ν₀
  have hb₅ := hs.b₅_ge
  have hb₄ := hs.b₅_b₄
  have hν := hs.ν₀_pos
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hn : Real.exp (100 * p.b₅ * m) ≤ (⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) := Nat.le_ceil _
  have hlog : Real.log ((⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) + M) ≤ Real.exp (p.ν₀ * x) := by
    have hc : (⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) ≤ Real.exp (100 * p.b₅ * m) + 1 :=
      (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have hM' : (M : ℝ) ≤ Real.exp (100 * p.b₅ * m) := hMm.trans (Real.exp_le_exp.2 (by nlinarith))
    have h1 : (1 : ℝ) ≤ Real.exp (100 * p.b₅ * m) := Real.one_le_exp (by positivity)
    have hpos : (0 : ℝ) < (⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) + M := by
      have := (Real.exp_pos _).trans_le hn
      positivity
    calc Real.log ((⌈Real.exp (100 * p.b₅ * m)⌉₊ : ℝ) + M) ≤ Real.log (3 * Real.exp (100 * p.b₅ * m)) :=
          Real.log_le_log hpos (by linarith)
      _ = Real.log 3 + 100 * p.b₅ * m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ m * m := by
          have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          have hm1 : 1 ≤ m := by have := Real.add_one_le_exp 1; linarith
          nlinarith
      _ = Real.exp (2 * Real.log m) := by
          rw [two_mul, Real.exp_add, Real.exp_log hm0]
      _ ≤ Real.exp (p.ν₀ * x) := by
          rw [Real.exp_le_exp]
          nlinarith
  exact imagSizes_of hs hx1 hΘ1 hΘ hMx (hn.trans' (Real.exp_le_exp.2 (by nlinarith))) hlog
    (hn.trans' (Real.exp_le_exp.2 (by nlinarith)))

end QD.M9Transport
