module

public import QD.Proofs.M6Pole.Calc
public import QD.Lib.BlockRunTransition

/-!
# Lemma 10.10, Steps 2–3: the Itô drift and the martingale integrand of a function of the level (proof of Lemma 10.10)

For `φ = g ∘ λ` (`λ(t, Z) = F(c(t) Z)`), with `c' ` the derivative of `c` at `t`, the Itô drift in the direction `(1, D)` with
the noise `(0, B_ι)` is `g'(λ)·(DF(cZ)(c'Z + cD) + ½∑ D²F(cZ)[cB_ι, cB_ι]) + ½ g''(λ) ∑ (DF(cZ)(cB_ι))²` (`drift_comp_lev`), and
the martingale integrand is `g'(λ) DF(cZ)(cB_ι)` (`noise_comp_lev`). For the far run, `g = ψ(·/k)` with the transition `ψ`
(`farG`): `g' ≥ 0`, `g'(r) ≠ 0` only if `k/32 ≤ r`, `|g'| ≤ K₁/k`, `|g''| ≤ K₀/k²`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

open QD.Lib.BlockRun

variable {M : ℕ} {κ : Type*} [Fintype κ] {F : Matrix (Fin M) (Fin M) ℂ → ℝ} {g c : ℝ → ℝ}

/-- The martingale integrand of `g ∘ λ`. -/
lemma noise_comp_lev (hg : Differentiable ℝ g) (hF : Differentiable ℝ F) {c' t : ℝ} (hc : HasDerivAt c c' t)
    (Z V : Fin M → Fin M → ℂ) :
    fderiv ℝ (g ∘ lev F c) (t, Z) (0, V) = deriv g (lev F c (t, Z)) * fderiv ℝ F (c t • Matrix.of Z) (c t • Matrix.of V) := by
  rw [fderiv_comp_lev hg hF hc, zero_mul, zero_smul, zero_add]

/-- **The Itô drift of `g ∘ λ`.** -/
lemma drift_comp_lev (hg : ContDiff ℝ 2 g) (hF : ContDiff ℝ 2 F) {e t c' : ℝ} (hc : ∀ s, s < e → ContDiffAt ℝ 2 c s)
    (ht : t < e) (hc' : HasDerivAt c c' t) (Z DZ : Fin M → Fin M → ℂ) (B : κ → Fin M → Fin M → ℂ) :
    fderiv ℝ (g ∘ lev F c) (t, Z) (1, DZ) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (g ∘ lev F c)) (t, Z) (0, B i) (0, B i) =
      deriv g (lev F c (t, Z)) * (fderiv ℝ F (c t • Matrix.of Z) (c' • Matrix.of Z + c t • Matrix.of DZ) +
        (1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) (c t • Matrix.of Z) (c t • Matrix.of (B i)) (c t • Matrix.of (B i))) +
      (1 / 2) * deriv (deriv g) (lev F c (t, Z)) * ∑ i, fderiv ℝ F (c t • Matrix.of Z) (c t • Matrix.of (B i)) ^ 2 := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  rw [fderiv_comp_lev hg1 hF1 hc', one_mul, smul_eq_mul]
  simp only [fderiv_fderiv_comp_lev hg hF hc ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The function of the level of the far run: `g(r) = ψ(r/k)`. -/
noncomputable def farG (k : ℝ) (r : ℝ) : ℝ := trans (r / k)

lemma contDiff_farG (k : ℝ) : ContDiff ℝ 2 (farG k) :=
  contDiff_trans.comp (contDiff_id.div_const k)

lemma deriv_farG (k r : ℝ) : deriv (farG k) r = deriv trans (r / k) / k := by
  have h := (differentiable_trans (r / k)).hasDerivAt.comp r ((hasDerivAt_id r).div_const k)
  rw [show farG k = trans ∘ fun r => id r / k from rfl, h.deriv]
  simp [div_eq_mul_inv]

lemma deriv_deriv_farG (k r : ℝ) : deriv (deriv (farG k)) r = deriv (deriv trans) (r / k) / k / k := by
  have e : deriv (farG k) = fun r => deriv trans (r / k) / k := funext (deriv_farG k)
  have h := (differentiable_deriv_trans (r / k)).hasDerivAt.comp r ((hasDerivAt_id r).div_const k)
  have h2 := h.div_const k
  rw [e]
  rw [show (fun r => deriv trans (r / k) / k) = fun r => (deriv trans ∘ fun r => id r / k) r / k from rfl, h2.deriv]
  simp [div_eq_mul_inv]

lemma deriv_farG_nonneg {k : ℝ} (hk : 0 < k) (r : ℝ) : 0 ≤ deriv (farG k) r := by
  rw [deriv_farG]
  exact div_nonneg (deriv_trans_nonneg _) hk.le

/-- `g'(r) ≠ 0` only above `k/32`. -/
lemma le_of_deriv_farG_ne {k : ℝ} (hk : 0 < k) {r : ℝ} (h : deriv (farG k) r ≠ 0) : k / 32 ≤ r := by
  by_contra hr
  push Not at hr
  refine h ?_
  rw [deriv_farG, deriv_trans_eq_zero (Or.inl ?_), zero_div]
  rw [div_lt_iff₀ hk]
  linarith

lemma abs_deriv_farG_le {k K₁ : ℝ} (hk : 0 < k) (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (r : ℝ) :
    |deriv (farG k) r| ≤ K₁ / k := by
  rw [deriv_farG, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (hK₁ _) hk.le

lemma abs_deriv_deriv_farG_le {k K₀ : ℝ} (hk : 0 < k) (hK₀ : ∀ r, |deriv (deriv trans) r| ≤ K₀) (r : ℝ) :
    |deriv (deriv (farG k)) r| ≤ K₀ / k / k := by
  rw [deriv_deriv_farG, abs_div, abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hK₀ _) hk.le) hk.le

/-- **The far drift of `ψ(λ/k)`**: if the drift bracket of the level is nonpositive wherever `λ ≥ k/32`, the Itô drift of
`ψ(λ/k)` is at most `½ (K₀/k²) ∑ (DF(cZ)(cB_ι))²`. -/
lemma far_drift_le {k K₀ dr sq lam : ℝ} (hk : 0 < k) (hK₀ : ∀ r, |deriv (deriv trans) r| ≤ K₀) (hsq : 0 ≤ sq)
    (hdr : k / 32 ≤ lam → dr ≤ 0) :
    deriv (farG k) lam * dr + (1 / 2) * deriv (deriv (farG k)) lam * sq ≤ (1 / 2) * (K₀ / k / k) * sq := by
  have h1 : deriv (farG k) lam * dr ≤ 0 := by
    by_cases h : deriv (farG k) lam = 0
    · rw [h, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (deriv_farG_nonneg hk lam) (hdr (le_of_deriv_farG_ne hk h))
  have h2 : deriv (deriv (farG k)) lam ≤ K₀ / k / k := (le_abs_self _).trans (abs_deriv_deriv_farG_le hk hK₀ lam)
  have h3 : (1 / 2) * deriv (deriv (farG k)) lam * sq ≤ (1 / 2) * (K₀ / k / k) * sq := by
    have := mul_le_mul_of_nonneg_right h2 hsq
    linarith
  linarith

end QD.M6Pole
