module

public import QD.Defs.M1.Transforms
public import QD.Defs.Setting.Inputs
public import QD.Lib.Semicircle
public import QD.Lib.FContinuationShared

/-!
# Lemma 11.3, Step 2: elementary facts behind the inverses

The distance from the walk controls `(τ + η)‖X - K‖`, and `|Δ| ≥ η` for a pair with common
imaginary part `η`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.ContinuationLocal

/-- `|Δ| ≥ η` for two upper parameters of imaginary part `η`, `Δ = (z₁ - z̄₂)/(2i)`. -/
lemma le_norm_specGap {η : ℝ} {z₁ z₂ : ℂ} (h₁ : z₁.im = η) (h₂ : z₂.im = η) (hη : 0 ≤ η) :
    η ≤ ‖specGap z₁ (conj z₂)‖ := by
  unfold specGap
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, le_div_iff₀ two_pos]
  have him : (z₁ - conj z₂).im = 2 * η := by
    rw [Complex.sub_im, Complex.conj_im, h₁, h₂]
    ring
  calc η * 2 = |(z₁ - conj z₂).im| := by rw [him, abs_of_nonneg (by linarith)]; ring
    _ ≤ ‖z₁ - conj z₂‖ := Complex.abs_im_le_norm _

/-- The second term of the distance from the walk. -/
lemma distOpp_second_le {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Matrix σ σ ℝ} {𝒬 : Matrix σ σ ℂ} {τ : ℝ}
    {Δ vStar : ℂ} {v v' : σ → ℂ} {X X' : Matrix σ σ ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : distOpp S 𝒬 τ Δ vStar v X v' X' ≤ ENNReal.ofReal ε) : (τ + ‖Δ‖) * matOpNorm (X - X') ≤ ε := by
  unfold distOpp at h
  have h2 : ENNReal.ofReal ((τ + ‖Δ‖) * matOpNorm (X - X')) ≤ ENNReal.ofReal ε :=
    le_trans (le_trans le_add_self le_self_add) h
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 h2

/-- The lower semicircle value is the conjugate of the upper one. -/
lemma mscLow_eq (z : ℂ) :
    (if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)) =
      conj (if 0 < z.im then scStieltjes z else mscBoundary z.re) := by
  split_ifs
  · exact QD.Lib.Semicircle.scStieltjes_conj z
  · rfl

end QD.ContinuationLocal
