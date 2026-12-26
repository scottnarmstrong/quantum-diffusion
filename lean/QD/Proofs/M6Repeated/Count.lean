module

public import QD.Lib.Walk
public import QD.Lib.ContinuationInverses
public import QD.Proofs.M6Repeated.Kernel
public import QD.Lib.M8TailShared

/-!
# Lemma 10.6: the constants and the counting

* `twoRes_smul_one`: `𝒳(μ, μ) = μ²` (the start `X_0 = m²`).
* `walkFacts_walkMatrix`: the walk facts of `Kernel.lean` for the walk matrix under (C3).
* `msc_parameter`: `‖m‖ ≤ 1`, `m ≠ 0` and `‖u m²‖ ≤ 1`, `Re(u m²) ≤ 1 - δ` on `[0, 1]`, `δ = (4 - A₀²)/32`.
* `count_le`, `forcing_const`, `union_count`: the number of doubling intervals, the forcing constant and the union bound.
-/

@[expose] public section

open Set
open scoped Matrix

namespace QD.M6Repeated

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

open QD.Lib.M8TailShared (twoRes_smul_one)

/-- The walk facts of the walk matrix under (C3). -/
lemma walkFacts_walkMatrix {cd : Cond} (h : ∀ x j, 0 ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) :
    WalkFacts (walkMatrix cd Λ) where
  symm := QD.Lib.Walk.walkMatrix_symm
  nonneg := QD.Lib.Walk.walkMatrix_nonneg h hdeg
  row := QD.Lib.Walk.walkMatrix_row_sum
  diag := QD.Lib.Walk.half_le_walkMatrix_diag h hdeg
  range := QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero

/-- The semicircle value in the repeated parameter: `‖u m²‖ ≤ 1` and `Re(u m²) ≤ 1 - δ` for `u ∈ [0, 1]`. -/
lemma msc_parameter {A E η : ℝ} (hA : A < 2) (hE : |E| ≤ A) (hη : 0 ≤ η) (hη1 : η ≤ 1) {m : ℂ}
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) :
    ‖m‖ ≤ 1 ∧ m ≠ 0 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ‖(u : ℂ) * m ^ 2‖ ≤ 1 ∧ ((u : ℂ) * m ^ 2).re ≤ 1 - (4 - A ^ 2) / 32 := by
  obtain ⟨h1, -, h3⟩ := QD.Lib.ContinuationInverses.msc_facts hA hE hη hη1 hm
  have hA0 : 0 ≤ A := (abs_nonneg E).trans hE
  have hd : 0 < (4 - A ^ 2) / 64 := by nlinarith
  have him : 0 < m.im := (Real.sqrt_pos.2 hd).trans_le h3
  have him2 : (4 - A ^ 2) / 64 ≤ m.im ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rwa [Real.sq_sqrt hd.le] at this
  have hm0 : m ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; exact lt_irrefl _ him
  have hnorm : m.re ^ 2 + m.im ^ 2 ≤ 1 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg m) h1 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h4
    nlinarith
  refine ⟨h1, hm0, fun u hu0 hu1 => ⟨?_, ?_⟩⟩
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0]
    calc u * ‖m‖ ^ 2 ≤ 1 * 1 := mul_le_mul hu1 (pow_le_one₀ (norm_nonneg _) h1) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · have hre : (m ^ 2).re = m.re ^ 2 - m.im ^ 2 := by
      rw [sq, Complex.mul_re]
      ring
    rw [Complex.re_ofReal_mul, hre]
    have hδ : (4 - A ^ 2) / 32 ≤ 1 / 8 := by nlinarith
    rcases le_total (m.re ^ 2 - m.im ^ 2) 0 with h | h
    · nlinarith
    · nlinarith

/-- The number of doubling intervals. -/
lemma count_le {Cb : ℝ} (hCb : 0 ≤ Cb) (hM : 1 ≤ M) :
    ((⌊Cb * (1 + Real.log M)⌋₊ + 1 : ℕ) : ℝ) ≤ (Cb + 1) * (1 + Real.log M) := by
  have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h1 := Nat.floor_le (mul_nonneg hCb (by linarith : (0 : ℝ) ≤ 1 + Real.log M))
  push_cast
  nlinarith

/-- The forcing constant: `4K2^qC M^{-0.52} + C(log 2 + 2 log h)/M² ≤ C_f (1 + log M) M^{-0.52}`. -/
lemma forcing_const {Cb Cq q b hs : ℝ} {K : ℕ} (hM : 1 ≤ M) (hCq : 0 ≤ Cq) (hb : 0 < b) (hhs : 0 < hs)
    (hK : (K : ℝ) ≤ (Cb + 1) * (1 + Real.log M)) (hsb : hs ≤ (M : ℝ) ^ b) :
    4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) + Cq * (Real.log 2 + 2 * Real.log hs) / (M : ℝ) ^ 2 ≤
      (4 * (Cb + 1) * 2 ^ q * Cq + Cq * (1 + 2 * b)) * (1 + Real.log M) * (M : ℝ) ^ (-0.52 : ℝ) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hl : 0 ≤ Real.log M := Real.log_nonneg hMr
  have hp : 0 < (M : ℝ) ^ (-0.52 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos two_pos _
  have hlog : Real.log hs ≤ b * Real.log M := by
    have := Real.log_le_log hhs hsb
    rwa [Real.log_rpow hM0] at this
  have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have hY : Real.log 2 + 2 * Real.log hs ≤ (1 + 2 * b) * (1 + Real.log M) := by nlinarith
  have hM2 : 1 / (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (-0.52 : ℝ) := by
    have e : (M : ℝ) ^ (-2 : ℝ) = 1 / (M : ℝ) ^ 2 := by rw [Real.rpow_neg hM0.le, Real.rpow_two, one_div]
    rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le hMr (by norm_num)
  have h1 : 4 * K * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) ≤
      4 * ((Cb + 1) * (1 + Real.log M)) * 2 ^ q * Cq * (M : ℝ) ^ (-0.52 : ℝ) := by
    gcongr
  have h3 : Cq * (Real.log 2 + 2 * Real.log hs) / (M : ℝ) ^ 2 ≤
      Cq * ((1 + 2 * b) * (1 + Real.log M)) * (M : ℝ) ^ (-0.52 : ℝ) := by
    rw [div_eq_mul_one_div]
    have h4 : Cq * (Real.log 2 + 2 * Real.log hs) ≤ Cq * ((1 + 2 * b) * (1 + Real.log M)) :=
      mul_le_mul_of_nonneg_left hY hCq
    have h5 : 0 ≤ Cq * ((1 + 2 * b) * (1 + Real.log M)) := by positivity
    calc Cq * (Real.log 2 + 2 * Real.log hs) * (1 / (M : ℝ) ^ 2)
        ≤ Cq * ((1 + 2 * b) * (1 + Real.log M)) * (1 / (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ Cq * ((1 + 2 * b) * (1 + Real.log M)) * (M : ℝ) ^ (-0.52 : ℝ) :=
          mul_le_mul_of_nonneg_left hM2 h5
  linarith

/-- **The union bound**: two choices of the second resolvent, `K` intervals and `n⁶` entries. -/
lemma union_count (n : ℕ) {Cb Cq : ℝ} {K : ℕ} (hM : 1 ≤ M) (hMC : 4 * (Cb + 1) ≤ M) (hCb : 0 ≤ Cb) (hCq : 8 ≤ Cq)
    (hK : (K : ℝ) ≤ (Cb + 1) * (1 + Real.log M)) :
    2 * (K * ((n ^ 3 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2))) ≤
      ((n : ℝ) + M) ^ Cq * Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : Real.exp (-(((M : ℝ) ^ (0.48 : ℝ)) ^ 2) / 2) = Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := by
    rw [← Real.rpow_mul_natCast hM0.le, show (0.48 : ℝ) * ((2 : ℕ) : ℝ) = 0.96 by norm_num]
    ring_nf
  have hlogM : 1 + Real.log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM0]
  have hK' : 4 * (K : ℝ) ≤ (M : ℝ) ^ 2 := by
    have h1 : (K : ℝ) ≤ (Cb + 1) * M := hK.trans (mul_le_mul_of_nonneg_left hlogM (by linarith))
    nlinarith
  have hpow : 4 * (K : ℝ) * (n : ℝ) ^ 6 ≤ ((n : ℝ) + M) ^ Cq := by
    have h1 : (M : ℝ) ^ 2 * (n : ℝ) ^ 6 ≤ ((n : ℝ) + M) ^ 2 * ((n : ℝ) + M) ^ 6 :=
      mul_le_mul (pow_le_pow_left₀ hM0.le (by linarith) 2) (pow_le_pow_left₀ hn0 (by linarith) 6) (by positivity)
        (by positivity)
    have h2 : ((n : ℝ) + M) ^ 2 * ((n : ℝ) + M) ^ 6 = ((n : ℝ) + M) ^ (8 : ℝ) := by
      rw [← pow_add, ← Real.rpow_natCast]
      norm_num
    have h3 : ((n : ℝ) + M) ^ (8 : ℝ) ≤ ((n : ℝ) + M) ^ Cq := Real.rpow_le_rpow_of_exponent_le (by linarith) hCq
    have h4 : 4 * (K : ℝ) * (n : ℝ) ^ 6 ≤ (M : ℝ) ^ 2 * (n : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_right hK' (pow_nonneg hn0 6)
    exact h4.trans (h1.trans (h2.le.trans h3))
  rw [hexp]
  have he : 0 < Real.exp (-(1 / 2 * (M : ℝ) ^ (0.96 : ℝ))) := Real.exp_pos _
  push_cast
  nlinarith [pow_nonneg hn0 6]

end QD.M6Repeated
