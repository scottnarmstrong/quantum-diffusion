module

public import QD.Proofs.Blocks.Window
public import QD.Proofs.Blocks.Tests
public import QD.Proofs.Blocks.Quad
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Proposition 21.1: the main term of Proposition 21.4 for the cut-off characters

proof of Proposition 21.1. With `w = |f̂|²`, `τ(s) = |t - s/(r²δ')|` and the heat flows `h_c, h_s` of the cut-off
cosine and sine tests at the mesh frequency `q_k`,
`|∫ w (h_c + i h_s) - (∫ w) e^{iq·u - |t| q·𝒟q}| ≤ 288(T∫w + ∫w|s|)/ρ² + 3|q_k|² ∫w|s|/(r²δ') + ∫w (|q_k - q||u| + 3T|q_k - q||q_k + q|)`:
the heat-flow lemma, the Lipschitz bound of `τ ↦ e^{-τa}` (in place of the paper's Gaussian coupling), and the move from `q_k` to
`q`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DMGood
open scoped RealInnerProductSpace ComplexConjugate

namespace QD.Blocks

open QD.Lib.DMGoodQuad

/-- `∫ |f̂|²`. -/
noncomputable def sF : ℝ :=
  ∫ s, ‖fhat s‖ ^ 2

/-- `∫ |f̂(s)|² |s|`. -/
noncomputable def sF1 : ℝ :=
  ∫ s, ‖fhat s‖ ^ 2 * |s|

lemma sF_nonneg : 0 ≤ sF := integral_nonneg fun _ => sq_nonneg _

lemma sF1_nonneg : 0 ≤ sF1 := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)

/-- The integrand of Proposition 21.4 for a real test `f` (profiles `χ₁ = χ₂ = f_window`). -/
noncomputable def gNar (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (t rr : ℝ) (u : R3) (s : ℝ) : ℂ :=
  star (fhat s) * fhat s * ((heatFlow D f |t - s / rr| u : ℝ) : ℂ)

/-- `e^{iq·u - |t| q·𝒟q}`. -/
noncomputable def eChar (D : Matrix (Fin 3) (Fin 3) ℝ) (q : R3) (t : ℝ) (u : R3) : ℂ :=
  cexp (I * (⟪q, u⟫ : ℂ) - ((|t| * quadForm D q : ℝ) : ℂ))

lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 := Real.add_one_le_exp (-(b - a))
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 < Real.exp (-a) := Real.exp_pos _
    rw [h2]
    nlinarith
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (by have := Real.exp_le_exp.2 (neg_le_neg h); linarith), abs_sub_comm, abs_of_nonneg
      (by linarith)]
    exact key x y hx h
  · rw [abs_sub_comm, abs_of_nonneg (by have := Real.exp_le_exp.2 (neg_le_neg h); linarith), abs_of_nonneg
      (by linarith)]
    exact key y x hy h

lemma norm_cexp_I_sub_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖cexp (I * (a : ℂ) - (x : ℂ)) - cexp (I * (b : ℂ) - (y : ℂ))‖ ≤ |a - b| + |x - y| := by
  have hsplit : ∀ c z : ℝ, cexp (I * (c : ℂ) - (z : ℂ)) = cexp (I * (c : ℂ)) * (Real.exp (-z) : ℂ) := by
    intro c z
    rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg]
  have hn : ∀ c : ℝ, ‖cexp (I * (c : ℂ))‖ = 1 := fun c => by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I c
  rw [hsplit, hsplit]
  have e : cexp (I * (a : ℂ)) * (Real.exp (-x) : ℂ) - cexp (I * (b : ℂ)) * (Real.exp (-y) : ℂ) =
      cexp (I * (b : ℂ)) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) * (Real.exp (-x) : ℂ) +
        cexp (I * (b : ℂ)) * ((Real.exp (-x) - Real.exp (-y) : ℝ) : ℂ) := by
    have : cexp (I * (a : ℂ)) = cexp (I * (b : ℂ)) * cexp (I * ((a - b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
    rw [Real.norm_eq_abs] at h1
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [norm_nonneg (cexp (I * ((a - b : ℝ) : ℂ)) - 1), Real.exp_pos (-x)]
  · rw [norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_neg_sub_le hx hy

lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- **The main term**: `∫ w(h_c + i h_s)` against `(∫ w) e^{iq·u - |t|q·𝒟q}`. -/
lemma norm_integral_heat_sub_le {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) {ρ : ℝ} (hρ : 0 < ρ) {u : R3}
    (hu : ‖u‖ ≤ ρ / 4) {t T rr : ℝ} (hrr : 1 ≤ rr) (ht : |t| ≤ T) (q qk : R3)
    (hgc : Integrable (gNar D (cosTest zeta ρ qk) t rr u)) (hgs : Integrable (gNar D (sinTest zeta ρ qk) t rr u)) :
    ‖(∫ s, gNar D (cosTest zeta ρ qk) t rr u s) + I * (∫ s, gNar D (sinTest zeta ρ qk) t rr u s) -
        (sF : ℂ) * eChar D q t u‖ ≤
      288 * (T * sF + sF1) / ρ ^ 2 + 3 * ‖qk‖ ^ 2 * sF1 / rr +
        sF * (‖qk - q‖ * ‖u‖ + T * (3 * ‖qk - q‖ * ‖qk + q‖)) := by
  set w : ℝ → ℝ := fun s => ‖fhat s‖ ^ 2 with hw
  set τ : ℝ → ℝ := fun s => |t - s / rr| with hτ
  set hc : ℝ → ℂ := fun s => ((heatFlow D (cosTest zeta ρ qk) (τ s) u : ℝ) : ℂ) +
    I * ((heatFlow D (sinTest zeta ρ qk) (τ s) u : ℝ) : ℂ) with hhc
  set e1 : ℝ → ℂ := fun s => cexp (I * (⟪qk, u⟫ : ℂ) - ((τ s * quadForm D qk : ℝ) : ℂ)) with he1
  set e2 : ℂ := eChar D qk t u with he2
  have hwi : Integrable w := integrable_fhat_sq
  have hws : Integrable fun s => w s * |s| := integrable_fhat_sq_mul_abs
  have hrr0 : 0 < rr := by linarith
  have hτc : Continuous τ := by rw [hτ]; fun_prop
  have hτ0 : ∀ s, 0 ≤ τ s := fun s => abs_nonneg _
  have hτle : ∀ s, τ s ≤ T + |s| := by
    intro s
    have h1 : |s / rr| ≤ |s| := by
      rw [abs_div, abs_of_pos hrr0]
      exact div_le_self (abs_nonneg _) hrr
    exact (abs_sub _ _).trans (by linarith)
  have hτt : ∀ s, |τ s - abs t| ≤ |s| / rr := by
    intro s
    have h1 := abs_abs_sub_abs_le_abs_sub (t - s / rr) t
    rw [show t - s / rr - t = -(s / rr) by ring, abs_neg, abs_div, abs_of_pos hrr0] at h1
    exact h1
  -- the combined integrand
  have hcomb : (∫ s, gNar D (cosTest zeta ρ qk) t rr u s) + I * (∫ s, gNar D (sinTest zeta ρ qk) t rr u s) =
      ∫ s, (w s : ℂ) * hc s := by
    rw [← integral_const_mul, ← integral_add hgc (hgs.const_mul I)]
    congr 1
    ext s
    simp only [gNar, hhc, hw, star_mul_self_eq]
    ring
  have hi_hc : Integrable fun s => (w s : ℂ) * hc s := by
    have : (fun s => (w s : ℂ) * hc s) = fun s => gNar D (cosTest zeta ρ qk) t rr u s +
        I * gNar D (sinTest zeta ρ qk) t rr u s := by
      ext s
      simp only [gNar, hhc, hw, star_mul_self_eq]
      ring
    rw [this]
    exact hgc.add (hgs.const_mul I)
  have he1c : Continuous e1 := by rw [he1]; fun_prop
  have hne1 : ∀ s, ‖e1 s‖ ≤ 1 := by
    intro s
    rw [he1, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, zero_sub]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hτ0 s) (quadForm_nonneg hD qk)))
  have hi_e1 : Integrable fun s => (w s : ℂ) * e1 s := by
    refine hwi.mono' ((Complex.continuous_ofReal.comp (continuous_fhat.norm.pow 2)).mul he1c).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (hne1 s)
  have hi_e2 : Integrable fun s => (w s : ℂ) * e2 := hwi.ofReal.mul_const _
  have hsplit : (∫ s, (w s : ℂ) * hc s) - (sF : ℂ) * eChar D q t u =
      (∫ s, ((w s : ℂ) * hc s - (w s : ℂ) * e1 s)) + (∫ s, ((w s : ℂ) * e1 s - (w s : ℂ) * e2)) +
        (sF : ℂ) * (e2 - eChar D q t u) := by
    rw [integral_sub hi_hc hi_e1, integral_sub hi_e1 hi_e2, integral_mul_const, integral_complex_ofReal]
    simp only [sF, hw]
    ring
  rw [hcomb, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · -- the heat flow of the cut-off character
    have hpt : ∀ s, ‖(w s : ℂ) * hc s - (w s : ℂ) * e1 s‖ ≤ 288 / ρ ^ 2 * (T * w s + w s * |s|) := by
      intro s
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_heat_cut_sub_le hD (hτ0 s) contDiff_zeta.continuous zeta_nonneg zeta_le_one
        (fun y hy => zeta_eq_one hy) hρ hu qk
      have hw0 : 0 ≤ w s := sq_nonneg _
      calc w s * ‖hc s - e1 s‖ ≤ w s * (288 * τ s / ρ ^ 2) := mul_le_mul_of_nonneg_left h hw0
        _ ≤ w s * (288 * (T + |s|) / ρ ^ 2) := by gcongr; exact hτle s
        _ = 288 / ρ ^ 2 * (T * w s + w s * |s|) := by ring
    refine (norm_integral_le_of_norm_le (((hwi.const_mul T).add hws).const_mul _)
      (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul, Pi.add_def, integral_add (hwi.const_mul T) hws, integral_const_mul]
    simp only [sF, sF1, hw]
    ring
  · -- the time spread
    have hpt : ∀ s, ‖(w s : ℂ) * e1 s - (w s : ℂ) * e2‖ ≤ 3 * ‖qk‖ ^ 2 / rr * (w s * |s|) := by
      intro s
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hQ0 := quadForm_nonneg hD qk
      have hQ3 := quadForm_le hD qk
      have h1 : ‖e1 s - e2‖ ≤ |τ s * quadForm D qk - |t| * quadForm D qk| := by
        have := norm_cexp_I_sub_le (a := ⟪qk, u⟫) (b := ⟪qk, u⟫) (mul_nonneg (hτ0 s) hQ0)
          (mul_nonneg (abs_nonneg t) hQ0)
        simpa [he1, he2, eChar] using this
      have h2 : |τ s * quadForm D qk - |t| * quadForm D qk| ≤ 3 * ‖qk‖ ^ 2 * (|s| / rr) := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hQ0]
        calc |τ s - abs t| * quadForm D qk ≤ (|s| / rr) * (3 * ‖qk‖ ^ 2) :=
              mul_le_mul (hτt s) hQ3 hQ0 (by positivity)
          _ = _ := by ring
      have hw0 : 0 ≤ w s := sq_nonneg _
      calc w s * ‖e1 s - e2‖ ≤ w s * (3 * ‖qk‖ ^ 2 * (|s| / rr)) := mul_le_mul_of_nonneg_left (h1.trans h2) hw0
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le (hws.const_mul _) (Filter.Eventually.of_forall hpt)).trans_eq ?_
    rw [integral_const_mul]
    simp only [sF1, hw]
    ring
  · -- from the mesh frequency to `q`
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg sF_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ sF_nonneg
    have h := norm_cexp_I_sub_le (a := ⟪qk, u⟫) (b := ⟪q, u⟫) (mul_nonneg (abs_nonneg t) (quadForm_nonneg hD qk))
      (mul_nonneg (abs_nonneg t) (quadForm_nonneg hD q))
    refine (show ‖e2 - eChar D q t u‖ ≤ _ from h).trans (add_le_add ?_ ?_)
    · rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _)
    · rw [← mul_sub, abs_mul]
      rw [abs_abs]
      exact mul_le_mul ht (abs_quadForm_sub_le hD qk q) (abs_nonneg _) ((abs_nonneg t).trans ht)

end QD.Blocks
