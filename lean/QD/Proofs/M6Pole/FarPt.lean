module

public import QD.Proofs.M6Pole.Point
public import QD.Proofs.M6Pole.FarArith
public import QD.Proofs.M6Pole.LevDrift
public import QD.Proofs.M6Pole.Coef

/-!
# Lemma 10.10, Step 2: the Itô drift and the martingale integrand of `ψ(λ/(8C_op))` at one far time (proof of Lemma 10.10)

At a time `t` of the far interval, with the far bounds of the noise blocks `‖∑ B B^*‖, ‖∑ B^* B‖ ≤ C_B C_op² h² f`, the tests
`≤ W h² f` (`W = C_B C_op⁴ C_P/M`), the drift `‖D‖ ≤ C_q/M² h² p`, the moment `M^{-1/8}‖Z‖₁₆² ≤ C_mom f`, `c = 1/p`, `c² f = 1`,
`c' = -d c` with `d ≥ q h²/8`: where `ψ'(λ/k) ≠ 0` the level is `≥ C_op/4` and the drift of the level is `≤ 0`
(`far_drift_nonpos`), so the Itô drift of `ψ(λ/k)` is at most `½ (K₀/k²)·2Wh²` (`far_point_drift`), and the square sum of its
martingale integrand is at most `(K₁/k)²·2Wh²` (`far_point_noise`), `k = 8 C_op`.
-/

@[expose] public section

open Matrix QD.Lib QD.Lib.BlockRun
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {M : ℕ} {κ : Type*} [Fintype κ] {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- The level bracket of `c B` written with arrays. -/
lemma sq_sum_le (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFd : Differentiable ℝ F)
    (Q : Matrix (Fin M) (Fin M) ℂ) (B : κ → Matrix (Fin M) (Fin M) ℂ) (c : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S) :
    ∑ i, fderiv ℝ F Q (c • Matrix.of (B i : Fin M → Fin M → ℂ)) ^ 2 ≤ 2 * (c ^ 2 * S) :=
  point_bracket hM hF hFd Q B c hS htest

variable {g c : ℝ → ℝ} {e t d q CB CP Cq Cm h p f : ℝ} {Z : Fin M → Fin M → ℂ}

/-- **The far drift of `ψ(λ/k)` at one time.** -/
theorem far_point_drift (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFs : ContDiff ℝ 2 F)
    (hlow : ∀ B, Cop / 16 ≤ F B) (hCop : 16 < Cop) {K₀ : ℝ} (hK₀ : ∀ r, |deriv (deriv trans) r| ≤ K₀)
    (hc : ∀ s, s < e → ContDiffAt ℝ 2 c s) (ht : t < e) (hc' : HasDerivAt c (-(d * c t)) t) (hc0 : 0 ≤ c t)
    (hcp : c t * p = 1) (hcf : c t ^ 2 * f = 1) (hd : q * h ^ 2 / 8 ≤ d) (hq0 : 0 ≤ q) (hq : 128 * (32 * CB + 1) ≤ q)
    (hf : 0 ≤ f) (hCB : 0 ≤ CB) (hCP : 0 ≤ CP) (hMr : (0 : ℝ) < M)
    (hsmall : Cq / (M : ℝ) ^ 2 + 192 * CB * CP * Cop ^ 3 / M + 384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5 ≤ 3 * Cop)
    (Z DZ : Fin M → Fin M → ℂ) (B : κ → Matrix (Fin M) (Fin M) ℂ)
    (h1 : ‖∑ i, B i * (B i)ᴴ‖ ≤ CB * Cop ^ 2 * h ^ 2 * f) (h1' : ‖∑ i, (B i)ᴴ * B i‖ ≤ CB * Cop ^ 2 * h ^ 2 * f)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ CB * Cop ^ 4 * CP / M * h ^ 2 * f)
    (hnD : ‖Matrix.of DZ‖ ≤ Cq / (M : ℝ) ^ 2 * (h ^ 2 * p))
    (hmom : (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of Z) ^ 2 ≤ Cm * f) :
    fderiv ℝ (farG (8 * Cop) ∘ lev F c) (t, Z) (1, DZ) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (farG (8 * Cop) ∘ lev F c)) (t, Z) (0, (B i : Fin M → Fin M → ℂ))
          (0, (B i : Fin M → Fin M → ℂ)) ≤
      (1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * CP / M * h ^ 2)) := by
  have hk : 0 < 8 * Cop := by linarith
  have hK0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have hS0 : 0 ≤ CB * Cop ^ 4 * CP / M * h ^ 2 * f := by positivity
  rw [drift_comp_lev (contDiff_farG _) hFs hc ht hc' Z DZ (fun i => (B i : Fin M → Fin M → ℂ))]
  have hsq := sq_sum_le hM hF hFd (c t • Matrix.of Z) B (c t) hS0 htest
  have hcS : c t ^ 2 * (CB * Cop ^ 4 * CP / M * h ^ 2 * f) = CB * Cop ^ 4 * CP / M * h ^ 2 := by
    calc c t ^ 2 * (CB * Cop ^ 4 * CP / M * h ^ 2 * f) = CB * Cop ^ 4 * CP / M * h ^ 2 * (c t ^ 2 * f) := by ring
      _ = _ := by rw [hcf, mul_one]
  rw [hcS] at hsq
  refine (far_drift_le hk hK₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) fun hlam => ?_).trans ?_
  · have hpd := point_drift hM hF hFs hCop (Matrix.of Z) (Matrix.of DZ) B hc0 ((by positivity : 0 ≤ q * h ^ 2 / 8).trans hd)
      hS0 (hlow _) h1 h1' htest (moment_scaled (by omega) hc0 hcf _ hmom)
    have hnp := far_drift_nonpos (q := q) (Cop := Cop) (CB := CB) (CP := CP) (Cq := Cq) (Cm := Cm) (Mr := M) (h := h)
      (d := d) (lam := F (c t • Matrix.of Z)) (c := c t) (p := p) (v₁ := CB * Cop ^ 2 * h ^ 2 * f)
      (S := CB * Cop ^ 4 * CP / M * h ^ 2 * f) (nD := ‖Matrix.of DZ‖) hCop hMr hc0 hcp hd hq0
      (by rw [show lev F c (t, Z) = F (c t • Matrix.of Z) from rfl] at hlam; linarith)
      (by
        calc c t ^ 2 * (CB * Cop ^ 2 * h ^ 2 * f) = CB * Cop ^ 2 * h ^ 2 * (c t ^ 2 * f) := by ring
          _ ≤ CB * Cop ^ 2 * h ^ 2 := by rw [hcf, mul_one])
      (by
        calc c t ^ 2 * (CB * Cop ^ 4 * CP / M * h ^ 2 * f) = CB * Cop ^ 4 * CP / M * h ^ 2 * (c t ^ 2 * f) := by ring
          _ ≤ CB * Cop ^ 4 * CP * h ^ 2 / M := by rw [hcf, mul_one]; ring_nf; rfl)
      hnD hq hsmall
    exact hpd.trans hnp
  · exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **The martingale integrand of `g(λ)` at one time**: `∑_ι (D(g ∘ λ)(0, B_ι))² ≤ G₁²·2c²S` if `|g'(λ)| ≤ G₁`. -/
theorem point_noise (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFd : Differentiable ℝ F)
    (hg : Differentiable ℝ g) {c' : ℝ} (hc' : HasDerivAt c c' t) {G₁ S : ℝ} (hS : 0 ≤ S)
    (hG : |deriv g (lev F c (t, Z))| ≤ G₁) (B : κ → Matrix (Fin M) (Fin M) ℂ)
    (htest : ∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
      ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ S) :
    ∑ i, fderiv ℝ (g ∘ lev F c) (t, Z) (0, (B i : Fin M → Fin M → ℂ)) ^ 2 ≤ G₁ ^ 2 * (2 * (c t ^ 2 * S)) := by
  have e : ∀ i, fderiv ℝ (g ∘ lev F c) (t, Z) (0, (B i : Fin M → Fin M → ℂ)) ^ 2 =
      deriv g (lev F c (t, Z)) ^ 2 * fderiv ℝ F (c t • Matrix.of Z) (c t • Matrix.of (B i : Fin M → Fin M → ℂ)) ^ 2 :=
    fun i => by rw [noise_comp_lev hg hFd hc' Z (B i), mul_pow]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  have h1 := sq_sum_le hM hF hFd (c t • Matrix.of Z) B (c t) hS htest
  have h2 : deriv g (lev F c (t, Z)) ^ 2 ≤ G₁ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hG 2
  exact mul_le_mul h2 h1 (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)

end QD.M6Pole
