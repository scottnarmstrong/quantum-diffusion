module

public import QD.Proofs.FContinuation.BFeedGood

/-!
# Proposition 11.5, part (b): the error sum and the failure sum of the per-point bound

proof of Proposition 11.5. The error `feedErr` of `feed_mesh` is at most `(3 + 3K_F³ + 2/c) B + 2S'` when each of its
terms with `D` is at most `B`, `d ≤ B`, `|v_*| ≥ c/2` and the Step 2 bound is at most `S'` (`feedErr_le_of`); with
`a = J^{0.0005}`, `a¹⁴ h^{2·10⁻⁶} h^{-1/4} ≤ 2h^{-0.24}` for `J ≤ 2h` (`main_pow_le`). The failure probabilities add up to at most
`K e^{KR - κw}` for `n ≤ e^R` (`fail_total`). `meshEst` is monotone in the error (`meshEst_mono`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `meshEst` is monotone in the error. -/
lemma meshEst_mono {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {η : ℝ} {z₁ z₂ : ℂ}
    {G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℂ → ℝ≥0 → Λ → ℂ} {s₁ s₂ s' : ℝ≥0} {e e' : ℝ}
    (h : meshEst S 𝒬 η z₁ z₂ G g s₁ s₂ s' e) (he : e ≤ e') : meshEst S 𝒬 η z₁ z₂ G g s₁ s₂ s' e' :=
  ⟨h.1.trans he, h.2.1.trans (ENNReal.ofReal_le_ofReal he), fun h0 => (h.2.2 h0).trans (ENNReal.ofReal_le_ofReal he)⟩

/-- **The error sum.** -/
lemma feedErr_le_of {τ η ad vw D d St KF B S' cf : ℝ} (hKF : 0 ≤ KF) (hcf : 0 < cf) (hd : 0 ≤ d)
    (h1 : (τ + η) * D ≤ B) (h3 : (τ + ad) * D ≤ B) (h7 : τ * D ≤ B) (hdB : d ≤ B) (hvw : cf / 2 ≤ vw)
    (hSt : St ≤ S') : feedErr τ η ad vw D d St St KF ≤ (3 + 3 * KF ^ 3 + 2 / cf) * B + 2 * S' := by
  have hvw0 : 0 < vw := lt_of_lt_of_le (by positivity) hvw
  have hinv : vw⁻¹ ≤ 2 / cf := by
    rw [inv_le_comm₀ hvw0 (by positivity), inv_div]; exact hvw
  have h6 : vw⁻¹ * d ≤ 2 / cf * B := mul_le_mul hinv hdB hd (by positivity)
  have h7' : 3 * KF ^ 3 * (τ * D) ≤ 3 * KF ^ 3 * B := mul_le_mul_of_nonneg_left h7 (by positivity)
  unfold feedErr
  nlinarith

/-- `a¹⁴ h^{2·10⁻⁶} h^{-1/4} ≤ 2h^{-0.24}` for `a = J^{0.0005}`, `1 ≤ J ≤ 2h`. -/
lemma main_pow_le {J h : ℝ} (hJ : 1 ≤ J) (hh1 : 1 ≤ h) (hJh : J ≤ 2 * h) :
    (J ^ (0.0005 : ℝ)) ^ 14 * h ^ (2e-6 : ℝ) * h ^ (-(1 / 4 : ℝ)) ≤ 2 * h ^ (-0.24 : ℝ) := by
  have h0 : 0 < h := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have e1 : (J ^ (0.0005 : ℝ)) ^ 14 = J ^ (0.007 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0]; norm_num
  have h2 : J ^ (0.007 : ℝ) ≤ 2 * h ^ (0.007 : ℝ) := by
    calc J ^ (0.007 : ℝ) ≤ (2 * h) ^ (0.007 : ℝ) := Real.rpow_le_rpow hJ0 hJh (by norm_num)
      _ = 2 ^ (0.007 : ℝ) * h ^ (0.007 : ℝ) := Real.mul_rpow (by norm_num) h0.le
      _ ≤ 2 * h ^ (0.007 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (0.007 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have e2 : h ^ (0.007 : ℝ) * h ^ (2e-6 : ℝ) * h ^ (-(1 / 4 : ℝ)) = h ^ (0.007 + 2e-6 - 1 / 4 : ℝ) := by
    rw [← Real.rpow_add h0, ← Real.rpow_add h0]; ring_nf
  have h3 : h ^ (0.007 + 2e-6 - 1 / 4 : ℝ) ≤ h ^ (-0.24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num)
  rw [e1]
  calc J ^ (0.007 : ℝ) * h ^ (2e-6 : ℝ) * h ^ (-(1 / 4 : ℝ)) ≤
      2 * h ^ (0.007 : ℝ) * h ^ (2e-6 : ℝ) * h ^ (-(1 / 4 : ℝ)) := by gcongr
    _ = 2 * (h ^ (0.007 : ℝ) * h ^ (2e-6 : ℝ) * h ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ 2 * h ^ (-0.24 : ℝ) := by rw [e2]; gcongr

/-- `e^{x}` with `x ≤ y` is at most `e^{y}`, written for the failure terms. -/
lemma feed_exp_le {k R w c K κ : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (hk : k ≤ K) (hκ : κ ≤ c) :
    Real.exp (k * R - c * w) ≤ Real.exp (K * R - κ * w) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- A sum of failure terms in `ℝ≥0∞` from the real sum. -/
lemma ennreal_sum {x0 x1 x2 x3 N T : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hN : 0 ≤ N)
    (hT : x0 + 2 * x1 + 2 * (N * (x2 + x3 + x3)) ≤ T) :
    ENNReal.ofReal x0 + (2 * ENNReal.ofReal x1 + 2 * (ENNReal.ofReal N * (ENNReal.ofReal x2 + ENNReal.ofReal x3 +
      ENNReal.ofReal x3))) ≤ ENNReal.ofReal T := by
  rw [← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_add (by positivity) h3, ← ENNReal.ofReal_mul hN,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h0 (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The failure sum**: part (a), Step 1 and the tails, for `n ≤ e^R`. -/
lemma fail_total {n R w KA cA C₁ c₁ C c' : ℝ} (hn : 0 ≤ n) (hnR : n ≤ Real.exp R) (hR : 0 ≤ R) (hw : 0 ≤ w)
    (hKA : 0 ≤ KA) (hC₁ : 0 ≤ C₁) (hC : 0 ≤ C) :
    ENNReal.ofReal (KA * Real.exp (KA * R - cA * w)) +
        (2 * ENNReal.ofReal (C₁ * n ^ 3 * Real.exp (-(c₁ * w))) +
          2 * (ENNReal.ofReal (n ^ 3) * (ENNReal.ofReal (C * n ^ 3 * Real.exp (-(c' * w))) +
            ENNReal.ofReal (2 * n ^ 3 * Real.exp (-w)) + ENNReal.ofReal (2 * n ^ 3 * Real.exp (-w))))) ≤
      ENNReal.ofReal ((KA + 2 * C₁ + 2 * C + 8) * Real.exp ((KA + 6) * R - min (min cA c₁) (min c' 1) * w)) := by
  set κ := min (min cA c₁) (min c' 1) with hκ
  set K := KA + 6 with hK
  have hn3 : n ^ 3 ≤ Real.exp (3 * R) := by
    calc n ^ 3 ≤ Real.exp R ^ 3 := pow_le_pow_left₀ hn hnR 3
      _ = Real.exp (3 * R) := by rw [← Real.exp_nat_mul]; norm_num
  have hn6 : n ^ 3 * n ^ 3 ≤ Real.exp (6 * R) := by
    rw [show 6 * R = 3 * R + 3 * R by ring, Real.exp_add]
    exact mul_le_mul hn3 hn3 (by positivity) (by positivity)
  have hE : ∀ k c : ℝ, k ≤ K → κ ≤ c → Real.exp (k * R - c * w) ≤ Real.exp (K * R - κ * w) :=
    fun k c hk hc => feed_exp_le hR hw hk hc
  have hκA : κ ≤ cA := (min_le_left _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ' : κ ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hκw : κ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have t0 : KA * Real.exp (KA * R - cA * w) ≤ KA * Real.exp (K * R - κ * w) :=
    mul_le_mul_of_nonneg_left (hE _ _ (by linarith) hκA) hKA
  have t1 : C₁ * n ^ 3 * Real.exp (-(c₁ * w)) ≤ C₁ * Real.exp (K * R - κ * w) := by
    have : n ^ 3 * Real.exp (-(c₁ * w)) ≤ Real.exp (K * R - κ * w) := by
      calc n ^ 3 * Real.exp (-(c₁ * w)) ≤ Real.exp (3 * R) * Real.exp (-(c₁ * w)) := by gcongr
        _ = Real.exp (3 * R - c₁ * w) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := hE _ _ (by linarith) hκ1
    calc C₁ * n ^ 3 * Real.exp (-(c₁ * w)) = C₁ * (n ^ 3 * Real.exp (-(c₁ * w))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hC₁
  have six : ∀ c : ℝ, κ ≤ c → n ^ 3 * (n ^ 3 * Real.exp (-(c * w))) ≤ Real.exp (K * R - κ * w) := fun c hc => by
    calc n ^ 3 * (n ^ 3 * Real.exp (-(c * w))) = (n ^ 3 * n ^ 3) * Real.exp (-(c * w)) := by ring
      _ ≤ Real.exp (6 * R) * Real.exp (-(c * w)) := by gcongr
      _ = Real.exp (6 * R - c * w) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := hE _ _ (by linarith) hc
  have t2 : n ^ 3 * (C * n ^ 3 * Real.exp (-(c' * w))) ≤ C * Real.exp (K * R - κ * w) := by
    calc n ^ 3 * (C * n ^ 3 * Real.exp (-(c' * w))) = C * (n ^ 3 * (n ^ 3 * Real.exp (-(c' * w)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (six c' hκ') hC
  have t3 : n ^ 3 * (2 * n ^ 3 * Real.exp (-w)) ≤ 2 * Real.exp (K * R - κ * w) := by
    have := six 1 hκw
    rw [one_mul] at this
    nlinarith
  exact ennreal_sum (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by nlinarith)

end QD.FContinuation
