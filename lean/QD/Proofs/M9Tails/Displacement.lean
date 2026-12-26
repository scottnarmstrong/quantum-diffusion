module

public import QD.Defs.M9.Replacement
public import QD.Defs.Setting.Inputs
public import QD.Lib.MatrixNorms
public import QD.Lib.TailsBasics
public import QD.Lib.CubeDist
public import QD.Lib.OrbSiteFacts
public import QD.Lib.M9RemovalBlocks
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Lemma 14.18: the displacement errors

"Multiply the difference of the two-resolvent matrices in (14.28) by the pure displacement of order `200` with a smooth
cutoff at `2J^{1+γ₄/4}`. The normalized bound is `CJ^{-1/2+γ₁+200γ₄/4} = o(1)` by the multiplier estimate. Beyond this cutoff
the two tail estimates absorb even `n^{200}`."

The weight `((x_k - y_k)/h)^{200}` is `(R/h)^{200} φ((x_k - y_k)/R)` inside the cutoff, with the fixed smooth compactly supported
`φ(u) = u^{200} χ(u)`; outside it the entries of the difference are bounded one by one and the norm by `|Λ|` times their bound.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ContDiff

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The cutoff `χ`: `1` on `[-1, 1]`, supported in `[-2, 2]`. -/
noncomputable def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The multiplier `φ(u) = u^{200} χ(u)`. -/
noncomputable def phi (u : ℝ) : ℝ := u ^ Numbers.displacementPower * cutoff u

lemma phi_contDiff : ContDiff ℝ ∞ phi :=
  (contDiff_id.pow _).mul cutoff.contDiff

lemma phi_hasCompactSupport : HasCompactSupport phi :=
  cutoff.hasCompactSupport.mul_left

lemma cutoff_eq_one {u : ℝ} (hu : |u| ≤ 1) : cutoff u = 1 :=
  cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)

/-- The weight split at the cutoff radius `R`. -/
lemma weight_split {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (i : Fin 3) (Y : Matrix Λ Λ ℂ) :
    Matrix.of (fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower * Y x y)) =
      (((R / h) ^ Numbers.displacementPower : ℝ) : ℂ) • entryMultiplier phi R i Y +
      Matrix.of (fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower *
        (((1 - cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R) : ℝ) : ℂ) * Y x y))) := by
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, entryMultiplier, phi, smul_eq_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_intCast]
  set d : ℂ := ((x.1 i - y.1 i : ℤ) : ℂ)
  set c : ℂ := ((cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R) : ℝ) : ℂ)
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e : ((R : ℂ) / h) ^ Numbers.displacementPower * (d / R) ^ Numbers.displacementPower =
      (d / h) ^ Numbers.displacementPower := by
    rw [← mul_pow]
    congr 1
    field_simp
  linear_combination (-(c * Y x y)) * e

/-- A single block is at most the row tail beyond `r`. -/
lemma block_le_of_tails {r t : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : BlockTailsAtMost r t G) {x y : Λ}
    (hxy : r < (supDist x.1 y.1 : ℝ)) : ‖block G x y‖ ≤ t := by
  refine le_trans ?_ h.1
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove x)
  exact Finset.single_le_sum (f := fun y => matOpNorm (block G x y)) (fun _ _ => norm_nonneg _)
    (by simp [hxy])

/-- **The displacement error of `X` from that of `X̃` and the difference `X - X̃`.** -/
lemma displacement_le {X Xt K : Matrix Λ Λ ℂ} {τ R ε y0 β D Cφ : ℝ} (hτ : 0 < τ) (hR : 0 < R) (i : Fin 3)
    (hXt : displacementError τ 0 i Xt K ≤ ε) (hY : τ * ‖X - Xt‖ ≤ y0) (hβ : 0 ≤ β)
    (hfar : ∀ x y : Λ, R < |(((x.1 i - y.1 i : ℤ) : ℝ))| → ‖(X - Xt) x y‖ ≤ β)
    (hD : ∀ x y : Λ, |(((x.1 i - y.1 i : ℤ) : ℝ))| ≤ D) (hD0 : 0 ≤ D) (hCφ : 0 ≤ Cφ)
    (hmult : ‖entryMultiplier phi R i (X - Xt)‖ ≤ Cφ * ‖X - Xt‖) :
    displacementError τ 0 i X K ≤
      ε + (R / heightLength τ 0) ^ Numbers.displacementPower * Cφ * y0 +
        τ * (Λ.card * ((D / heightLength τ 0) ^ Numbers.displacementPower * β)) := by
  set h := heightLength τ 0 with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  have hh2 : h ^ (-2 : ℝ) = τ := by
    rw [hhdef, heightLength, add_zero, ← Real.rpow_mul hτ.le]
    norm_num
  set w : Λ → Λ → ℂ := fun x y => (((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower with hw
  have hsplit : Matrix.of (fun x y : Λ => w x y * (X - K) x y) =
      Matrix.of (fun x y : Λ => w x y * (X - Xt) x y) + Matrix.of (fun x y : Λ => w x y * (Xt - K) x y) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hw_le : ∀ x y : Λ, ‖w x y‖ ≤ (D / h) ^ Numbers.displacementPower := fun x y => by
    rw [hw, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_intCast]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hD x y) hh.le) _
  have hF : ‖Matrix.of (fun x y : Λ => w x y * (((1 - cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R) : ℝ) : ℂ) *
      (X - Xt) x y))‖ ≤ Λ.card * ((D / h) ^ Numbers.displacementPower * β) := by
    refine (QD.Lib.TailsBasics.norm_le_card_mul (β := (D / h) ^ Numbers.displacementPower * β) (by positivity)
      fun x y => ?_).trans_eq (by rw [Fintype.card_coe])
    rw [Matrix.of_apply, norm_mul, norm_mul, Complex.norm_real]
    by_cases hxy : R < |(((x.1 i - y.1 i : ℤ) : ℝ))|
    · have h01 : ‖1 - cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [cutoff.nonneg (x := ((((x.1 i - y.1 i : ℤ) : ℝ) / R))),
          cutoff.le_one (x := ((((x.1 i - y.1 i : ℤ) : ℝ) / R)))]
      calc ‖w x y‖ * (‖1 - cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R)‖ * ‖(X - Xt) x y‖)
          ≤ (D / h) ^ Numbers.displacementPower * (1 * β) :=
            mul_le_mul (hw_le x y) (mul_le_mul h01 (hfar x y hxy) (norm_nonneg _) zero_le_one) (by positivity)
              (by positivity)
        _ = (D / h) ^ Numbers.displacementPower * β := by ring
    · push Not at hxy
      have h1 : cutoff (((x.1 i - y.1 i : ℤ) : ℝ) / R) = 1 := by
        refine cutoff_eq_one ?_
        rw [abs_div, abs_of_pos hR, div_le_one hR]
        exact hxy
      rw [h1, sub_self, norm_zero, zero_mul, mul_zero]
      positivity
  have hE : ‖(((R / h) ^ Numbers.displacementPower : ℝ) : ℂ) • entryMultiplier phi R i (X - Xt)‖ ≤
      (R / h) ^ Numbers.displacementPower * (Cφ * ‖X - Xt‖) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hmult (by positivity)
  have h1 : ‖Matrix.of (fun x y : Λ => w x y * (X - Xt) x y)‖ ≤
      (R / h) ^ Numbers.displacementPower * (Cφ * ‖X - Xt‖) + Λ.card * ((D / h) ^ Numbers.displacementPower * β) := by
    rw [hw, weight_split hR hh i (X - Xt)]
    exact (norm_add_le _ _).trans (add_le_add hE hF)
  have hXt' : τ * ‖Matrix.of (fun x y : Λ => w x y * (Xt - K) x y)‖ ≤ ε := by
    have := hXt
    rwa [displacementError, ← hhdef, hh2] at this
  change h ^ (-2 : ℝ) * matOpNorm (Matrix.of fun x y : Λ => w x y * (X - K) x y) ≤ _
  rw [hh2]
  change τ * ‖Matrix.of fun x y : Λ => w x y * (X - K) x y‖ ≤ _
  rw [hsplit]
  have h2 := norm_add_le (Matrix.of (fun x y : Λ => w x y * (X - Xt) x y))
    (Matrix.of (fun x y : Λ => w x y * (Xt - K) x y))
  have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
  have h4 := mul_le_mul_of_nonneg_left h1 hτ.le
  have h5 : τ * ((R / h) ^ Numbers.displacementPower * (Cφ * ‖X - Xt‖)) ≤
      (R / h) ^ Numbers.displacementPower * Cφ * y0 := by
    have := mul_le_mul_of_nonneg_left hY (show 0 ≤ (R / h) ^ Numbers.displacementPower * Cφ by positivity)
    nlinarith
  nlinarith

end QD.M9Tails
