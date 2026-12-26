module

public import QD.Proofs.Schatten.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The numerical estimates of the proof of Lemma 8.18

The far part of Step 2 is at most `1/4` ("Hilbert–Schmidt norm at most `h²`"); the contributions of Step 3 other than
the leading ones are at most `(3/4) h̃ 𝖿 h²` for `L` large ("all these contributions … are `o(h̃𝖿h²)`"); the
exponents of Step 4.
-/

@[expose] public section

namespace QD.Schatten

/-- `y⁴ ≤ 384 e^{y/2}`. -/
lemma pow_four_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 4 ≤ 384 * Real.exp (y / 2) := by
  have h := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 4
  have e : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e, div_le_iff₀ (by norm_num)] at h
  linarith [h]

/-- The constant of the far part. -/
noncomputable def farConst (kk : ℕ) (C cC : ℝ) : ℝ :=
  64 * ((43 + 2 * kk + 2 * C) + max 0 (Real.log (16 * (567 * 4096 * 384 / cC ^ 4)))) / cC

/-- **The far part is small.** -/
lemma far_numeric {N Mr R h L cC C d ν cI cL : ℝ} {kk : ℕ} (hN0 : 0 ≤ N) (hMr0 : 0 ≤ Mr)
    (hNM : N + Mr ≤ Real.exp R) (hNM1 : 1 ≤ N + Mr) (hR1 : 1 ≤ R) (hR4 : R ^ 4 ≤ L) (hh : L / 2 ≤ h) (hcC : 0 < cC)
    (hC : 0 ≤ C) (hd : h ^ 4 / 16 ≤ d) (hI : cI ≤ 7 * N ^ 3 * Mr ^ 2) (hcL : cL = N ^ 3)
    (hν : ν = N ^ kk) (hL : farConst kk C cC ≤ L) :
    cI * (cL * Mr) ^ 2 * (R * ν * (cL ^ 2 * ((3 * R * h ^ 2) ^ 2 * (N + Mr) ^ C *
      Real.exp (-(cC * d / (R ^ 3 * h ^ 2)))))) ^ 2 ≤ 1 / 16 := by
  set E := Real.exp R with hE
  have hE0 : 0 < E := Real.exp_pos R
  have hNE : N ≤ E := by linarith
  have hME : Mr ≤ E := by linarith
  have hRE : R ≤ E := by
    have := Real.add_one_le_exp R
    linarith
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < L := by linarith [pow_pos hR0 4]
  have hh0 : 0 < h := by linarith
  -- the polynomial part
  have hpowC : (N + Mr) ^ C ≤ Real.exp (R * C) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by linarith) hNM hC
  have hpowC0 : 0 ≤ (N + Mr) ^ C := Real.rpow_nonneg (by linarith) _
  -- the exponential part
  set y := cC * h ^ 2 / (8 * R ^ 3) with hy
  have hy0 : 0 ≤ y := by positivity
  have hexp : Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2 ≤ Real.exp (-y) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : y ≤ 2 * (cC * d / (R ^ 3 * h ^ 2)) := by
      have e : y = 2 * (cC * (h ^ 4 / 16) / (R ^ 3 * h ^ 2)) := by
        rw [hy]
        field_simp
        ring
      rw [e]
      gcongr
    push_cast
    linarith
  have hh8 : h ^ 8 = 4096 * R ^ 12 / cC ^ 4 * y ^ 4 := by
    rw [hy]
    field_simp
    ring
  have hy4 := pow_four_le_exp hy0
  have hR18 : R ^ 18 ≤ Real.exp (18 * R) := by
    have : R ^ 18 ≤ Real.exp R ^ 18 := pow_le_pow_left₀ hR0.le hRE 18
    calc R ^ 18 ≤ Real.exp R ^ 18 := this
      _ = Real.exp (18 * R) := by rw [← Real.exp_nat_mul]; norm_num
  -- `y/2 ≥ cC L R / 64`
  have hyL : cC * L * R / 64 ≤ y / 2 := by
    have h2 : L ^ 2 / 4 ≤ h ^ 2 := by nlinarith
    have h3 : L * R ^ 4 ≤ L ^ 2 := by nlinarith
    have e : y / 2 - cC * L * R / 64 = cC * (4 * h ^ 2 - L * R ^ 4) / (64 * R ^ 3) := by
      rw [hy]
      field_simp
      ring
    have : 0 ≤ cC * (4 * h ^ 2 - L * R ^ 4) / (64 * R ^ 3) :=
      div_nonneg (mul_nonneg hcC.le (by linarith)) (by positivity)
    linarith
  set K₀ : ℝ := 567 * 4096 * 384 / cC ^ 4 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set K₁ : ℝ := 43 + 2 * kk + 2 * C with hK₁
  set K₂ : ℝ := max 0 (Real.log (16 * K₀)) with hK₂
  have hLK : K₁ + K₂ ≤ cC * L / 64 := by
    have := hL
    unfold farConst at this
    rw [← hK₀, ← hK₁, ← hK₂, div_le_iff₀ hcC] at this
    linarith
  have hexpo : R * K₁ - y / 2 ≤ -Real.log (16 * K₀) := by
    have h1 : (K₁ + K₂) * R ≤ cC * L * R / 64 := by
      have := mul_le_mul_of_nonneg_right hLK hR0.le
      linarith
    have h2 : K₂ ≤ K₂ * R := le_mul_of_one_le_right (le_max_left _ _) hR1
    have h3 : Real.log (16 * K₀) ≤ K₂ := le_max_right _ _
    linarith
  -- assemble
  have hbig : cI * (cL * Mr) ^ 2 * (R * ν * (cL ^ 2 * ((3 * R * h ^ 2) ^ 2 * (N + Mr) ^ C *
      Real.exp (-(cC * d / (R ^ 3 * h ^ 2)))))) ^ 2 =
      (cI * (cL * Mr) ^ 2 * ν ^ 2 * cL ^ 4 * ((N + Mr) ^ C) ^ 2) * (81 * R ^ 6 * h ^ 8) *
        Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2 := by ring
  rw [hbig]
  have hP1 : cI * (cL * Mr) ^ 2 * ν ^ 2 * cL ^ 4 * ((N + Mr) ^ C) ^ 2 ≤
      7 * Real.exp (R * K₁ - 18 * R) := by
    rw [hcL, hν]
    have hE1 : N ^ 3 * N ^ 3 * N ^ kk * N ^ kk * (N ^ 3) ^ 4 * N ^ 3 ≤ E ^ (21 + 2 * kk) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact (pow_le_pow_left₀ hN0 hNE _).trans_eq (by ring_nf)
    have hM4 : Mr ^ 2 * Mr ^ 2 ≤ E ^ 4 := by
      rw [← pow_add]
      exact pow_le_pow_left₀ hMr0 hME _
    have hCC : ((N + Mr) ^ C) ^ 2 ≤ Real.exp (R * C) ^ 2 := pow_le_pow_left₀ hpowC0 hpowC 2
    have hEe : E ^ (21 + 2 * kk) * E ^ 4 * Real.exp (R * C) ^ 2 = Real.exp (R * K₁ - 18 * R) := by
      rw [hE, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hK₁]
      congr 1
      push_cast
      ring
    calc cI * (N ^ 3 * Mr) ^ 2 * (N ^ kk) ^ 2 * (N ^ 3) ^ 4 * ((N + Mr) ^ C) ^ 2
        ≤ (7 * N ^ 3 * Mr ^ 2) * (N ^ 3 * Mr) ^ 2 * (N ^ kk) ^ 2 * (N ^ 3) ^ 4 * ((N + Mr) ^ C) ^ 2 := by
          gcongr
      _ = 7 * ((N ^ 3 * N ^ 3 * N ^ kk * N ^ kk * (N ^ 3) ^ 4 * N ^ 3) * (Mr ^ 2 * Mr ^ 2) *
            ((N + Mr) ^ C) ^ 2) := by ring
      _ ≤ 7 * (E ^ (21 + 2 * kk) * E ^ 4 * Real.exp (R * C) ^ 2) := by
          gcongr
      _ = _ := by rw [hEe]
  have hP2 : 81 * R ^ 6 * h ^ 8 * Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2 ≤
      81 * (4096 * 384 / cC ^ 4) * Real.exp (18 * R) * Real.exp (-(y / 2)) := by
    calc 81 * R ^ 6 * h ^ 8 * Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2
        ≤ 81 * R ^ 6 * h ^ 8 * Real.exp (-y) := by gcongr
      _ = 81 * (4096 / cC ^ 4) * R ^ 18 * (y ^ 4 * Real.exp (-y)) := by rw [hh8]; ring
      _ ≤ 81 * (4096 / cC ^ 4) * Real.exp (18 * R) * (384 * Real.exp (y / 2) * Real.exp (-y)) := by gcongr
      _ = 81 * (4096 * 384 / cC ^ 4) * Real.exp (18 * R) * Real.exp (-(y / 2)) := by
          rw [mul_assoc 384, ← Real.exp_add]
          ring_nf
  have hP20 : 0 ≤ 81 * R ^ 6 * h ^ 8 * Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2 := by positivity
  calc (cI * (cL * Mr) ^ 2 * ν ^ 2 * cL ^ 4 * ((N + Mr) ^ C) ^ 2) * (81 * R ^ 6 * h ^ 8) *
        Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2
      = (cI * (cL * Mr) ^ 2 * ν ^ 2 * cL ^ 4 * ((N + Mr) ^ C) ^ 2) *
        (81 * R ^ 6 * h ^ 8 * Real.exp (-(cC * d / (R ^ 3 * h ^ 2))) ^ 2) := by ring
    _ ≤ (7 * Real.exp (R * K₁ - 18 * R)) * (81 * (4096 * 384 / cC ^ 4) * Real.exp (18 * R) * Real.exp (-(y / 2))) :=
        mul_le_mul hP1 hP2 hP20 (by positivity)
    _ = K₀ * Real.exp (R * K₁ - y / 2) := by
        have e : Real.exp (R * K₁ - 18 * R) * Real.exp (18 * R) * Real.exp (-(y / 2)) = Real.exp (R * K₁ - y / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        rw [hK₀]
        linear_combination (7 * 81 * (4096 * 384 / cC ^ 4)) * e
    _ ≤ K₀ * Real.exp (-Real.log (16 * K₀)) := by gcongr
    _ = 1 / 16 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- **`f^{0.9/q}` is large.** -/
lemma le_rpow_of_large {f L K : ℝ} {q : ℕ} (hq : 1 ≤ q) (hK : 0 ≤ K) (hL2 : 0 < L)
    (hf : (L / 2) ^ (1 / 10 ^ 4 : ℝ) ≤ f) (hL : 2 * K ^ ((q : ℝ) * 10 ^ 5 / 9) ≤ L) : K ≤ f ^ ((9 / 10 : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set a : ℝ := (q : ℝ) * 10 ^ 5 / 9 with ha
  have ha0 : 0 < a := by positivity
  have h1 : K ^ a ≤ L / 2 := by linarith
  have h2 : K = (K ^ a) ^ a⁻¹ := (Real.rpow_rpow_inv hK ha0.ne').symm
  have h3 : a⁻¹ = (1 / 10 ^ 4 : ℝ) * ((9 / 10 : ℝ) / q) := by
    rw [ha]
    field_simp
  calc K = (K ^ a) ^ a⁻¹ := h2
    _ ≤ (L / 2) ^ a⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hK _) h1 (inv_nonneg.2 ha0.le)
    _ = ((L / 2) ^ (1 / 10 ^ 4 : ℝ)) ^ ((9 / 10 : ℝ) / q) := by rw [h3, Real.rpow_mul (by positivity)]
    _ ≤ f ^ ((9 / 10 : ℝ) / q) := Real.rpow_le_rpow (by positivity) hf (by positivity)

/-! ### The exponents of the operator bound -/

lemma rpow_opexp_le_one {f : ℝ} (hf : 1 ≤ f) {q j : ℕ} (hjq : j ≤ q) :
    f ^ (1 / 10 + 9 / 10 * (j : ℝ) / q) ≤ f := by
  have : 1 / 10 + 9 / 10 * (j : ℝ) / q ≤ 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, div_zero, add_zero]
      norm_num
    · have hq0 : (0 : ℝ) < q := by exact_mod_cast h0
      have : (j : ℝ) ≤ q := by exact_mod_cast hjq
      rw [mul_div_assoc]
      have : (j : ℝ) / q ≤ 1 := (div_le_one hq0).2 this
      linarith
  calc f ^ (1 / 10 + 9 / 10 * (j : ℝ) / q) ≤ f ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hf this
    _ = f := Real.rpow_one f

lemma rpow_opexp_le_mix {f : ℝ} (hf : 1 ≤ f) {q j : ℕ} (hjq : j < q) :
    f ^ (1 / 10 + 9 / 10 * (j : ℝ) / q) ≤ f ^ (1 - (9 / 10 : ℝ) / q) := by
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hjq)
  have hj : (j : ℝ) + 1 ≤ q := by exact_mod_cast hjq
  have e1 : 1 / 10 + 9 / 10 * (j : ℝ) / q = 1 / 10 + 9 / 10 * ((j : ℝ) / q) := by ring
  have e2 : (1 : ℝ) - 9 / 10 / q = 1 / 10 + 9 / 10 * (((q : ℝ) - 1) / q) := by
    field_simp
    ring
  rw [e1, e2]
  have : (j : ℝ) / q ≤ ((q : ℝ) - 1) / q := div_le_div_of_nonneg_right (by linarith) hq0.le
  linarith

lemma rpow_opexp_le_half {f : ℝ} (hf : 1 ≤ f) {q j : ℕ} (hjq : 2 * j ≤ q) :
    f ^ (1 / 10 + 9 / 10 * (j : ℝ) / q) ≤ f ^ (55 / 100 : ℝ) := by
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0
    simp only [Nat.cast_zero, div_zero, add_zero]
    norm_num
  · have hq0 : (0 : ℝ) < q := by exact_mod_cast h0
    have : 2 * (j : ℝ) ≤ q := by exact_mod_cast hjq
    have : (j : ℝ) / q ≤ 1 / 2 := by rw [div_le_iff₀ hq0]; linarith
    rw [mul_div_assoc]
    linarith

end QD.Schatten
