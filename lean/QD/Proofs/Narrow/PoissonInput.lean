module

public import QD.Proofs.Narrow.Filter
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Proposition 21.4: the profiles to be Poisson-averaged are bounded and Lipschitz

proof of Proposition 21.4. `θ ↦ e^{-iaθ}χ(θ)` (Step 1, `a = r²tδ`) and `θ ↦ χ₁χ₂(θ)` (Step 3) are bounded, Lipschitz
with constant `L + B|a|` resp. `2BL`, and vanish for `|θ| > 1`: the hypotheses of `norm_sub_poisson_le_sq`.
-/

@[expose] public section

open Complex
open scoped ContDiff

namespace QD.Narrow

variable {χ χ₁ χ₂ : ℝ → ℝ} {B L : ℝ}

lemma exists_lipschitz (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t, |χ s - χ t| ≤ L * |s - t| := by
  obtain ⟨C, hC⟩ := hχ.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨C, C.2, fun s t => ?_⟩
  have h := hC.dist_le_mul s t
  rwa [Real.dist_eq, Real.dist_eq] at h

lemma exists_abs_le (hχ : Continuous χ) (hc : HasCompactSupport χ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, |χ s| ≤ B := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ
  exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩

lemma norm_cexp_sub_le (x y : ℝ) : ‖cexp (-(I * (x : ℂ))) - cexp (-(I * (y : ℂ)))‖ ≤ |x - y| := by
  have e : cexp (-(I * (x : ℂ))) - cexp (-(I * (y : ℂ))) = cexp (-(I * (x : ℂ))) * (1 - cexp (I * ((x - y : ℝ) : ℂ))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_cexp_neg_I_mul, one_mul, norm_sub_rev]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

lemma norm_phased_sub_le (hB : ∀ s, |χ s| ≤ B) (hL : ∀ s t, |χ s - χ t| ≤ L * |s - t|) (a s t : ℝ) :
    ‖phased χ a s - phased χ a t‖ ≤ (L + B * |a|) * |s - t| := by
  have e : phased χ a s - phased χ a t = cexp (-(I * ((a * s : ℝ) : ℂ))) * ((χ s - χ t : ℝ) : ℂ) +
      (cexp (-(I * ((a * s : ℝ) : ℂ))) - cexp (-(I * ((a * t : ℝ) : ℂ)))) * (χ t : ℂ) := by
    rw [phased, phased]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h2 := norm_cexp_sub_le (a * s) (a * t)
  have h3 : |a * s - a * t| = |a| * |s - t| := by rw [← mul_sub, abs_mul]
  rw [h3] at h2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  calc |χ s - χ t| + ‖cexp (-(I * ((a * s : ℝ) : ℂ))) - cexp (-(I * ((a * t : ℝ) : ℂ)))‖ * |χ t| ≤
        L * |s - t| + |a| * |s - t| * B :=
      add_le_add (hL s t) (mul_le_mul h2 (hB t) (abs_nonneg _) (by positivity))
    _ = (L + B * |a|) * |s - t| := by ring

lemma norm_prod_sub_le (hB₁ : ∀ s, |χ₁ s| ≤ B) (hB₂ : ∀ s, |χ₂ s| ≤ B) (hL₁ : ∀ s t, |χ₁ s - χ₁ t| ≤ L * |s - t|)
    (hL₂ : ∀ s t, |χ₂ s - χ₂ t| ≤ L * |s - t|) (s t : ℝ) :
    ‖((χ₁ s * χ₂ s : ℝ) : ℂ) - ((χ₁ t * χ₂ t : ℝ) : ℂ)‖ ≤ 2 * B * L * |s - t| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have e : χ₁ s * χ₂ s - χ₁ t * χ₂ t = (χ₁ s - χ₁ t) * χ₂ s + χ₁ t * (χ₂ s - χ₂ t) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB₁ 0)
  have hL0 : 0 ≤ L * |s - t| := (abs_nonneg _).trans (hL₁ s t)
  calc |χ₁ s - χ₁ t| * |χ₂ s| + |χ₁ t| * |χ₂ s - χ₂ t| ≤ L * |s - t| * B + B * (L * |s - t|) :=
        add_le_add (mul_le_mul (hL₁ s t) (hB₂ s) (abs_nonneg _) hL0) (mul_le_mul (hB₁ t) (hL₂ s t) (abs_nonneg _) hB0)
    _ = 2 * B * L * |s - t| := by ring

end QD.Narrow
