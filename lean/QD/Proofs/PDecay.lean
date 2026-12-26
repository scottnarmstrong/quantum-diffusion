module

public import QD.Statements.M11.PDecay
public import QD.Proofs.PDecay.Test
public import QD.Proofs.PDecay.Unique
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Proposition 16.2 (Decay of the continuum response) 

`QD.PDecay.proof`. No inputs. Following proof of Proposition 16.2:

* `PDecay.Symbol`: the symbol `(2π)² ξ^t a ξ + ζρ` and the derivatives of its inverse powers;
* `PDecay.Test`: the transform of the test;
* `PDecay.Response`: inverse transforms, their decay and their dependence on a parameter of the symbol;
* `PDecay.Unique`: uniqueness among the classical decaying solutions, by the maximum principle (the paper says "unique tempered
  solution"; a `C²` solution tending to zero is tempered);
* here: the solution formula and its derivatives in `ζ` and `a`.
-/

@[expose] public section

open scoped ContDiff Matrix Nat FourierTransform Topology
open MeasureTheory Real

namespace QD.PDecay

variable {a b : Matrix (Fin 3) (Fin 3) ℝ} {ρ K : ℝ} {ζ : ℂ} {f : E3 → ℂ}

/-- The multiplier `f̂ / symbol^n`. -/
noncomputable def mult (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (ζ : ℂ) (f : E3 → ℂ) (n : ℕ) (v : E3) : ℂ :=
  𝓕 f v * (sym a ρ ζ v ^ n)⁻¹

/-- The bound `Λ` of the statement. -/
noncomputable def lam (a : Matrix (Fin 3) (Fin 3) ℝ) (ρ K : ℝ) (ζ : ℂ) : ℝ :=
  1 + K + (1 + ‖ζ‖ + ζ.re⁻¹) + (ρ + ρ⁻¹) + (matOpNorm a + matOpNorm a⁻¹)

lemma bounds_lam (hs : a.IsSymm) (ha : a.PosDef) (hρ : 0 < ρ) (hζ : 0 < ζ.re) (hK : 0 ≤ K) :
    Bounds a ρ ζ (lam a ρ K ζ) ∧ K ≤ lam a ρ K ζ := by
  have h1 : 0 ≤ ‖ζ‖ := norm_nonneg _
  have h2 : 0 ≤ ζ.re⁻¹ := (inv_pos.mpr hζ).le
  have h3 : 0 ≤ ρ⁻¹ := (inv_pos.mpr hρ).le
  have h4 : 0 ≤ matOpNorm a := norm_nonneg _
  have h5 : 0 ≤ matOpNorm a⁻¹ := norm_nonneg _
  unfold lam
  refine ⟨⟨hs, ha, hρ, hζ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

lemma good_const_mul {C Λ : ℝ} {n : ℕ} {p : E3 → ℂ} {P Q : ℝ} {N : ℕ} (hp : ContDiff ℝ ∞ p)
    (hpb : ∀ i ≤ 10, ∀ v, ‖iteratedFDeriv ℝ i p v‖ ≤ P * (1 + ‖v‖) ^ 2)
    (hF : ContDiff ℝ ∞ (𝓕 f))
    (hFb : ∀ i ≤ 10, ∀ v : E3, ‖iteratedFDeriv ℝ i (𝓕 f) v‖ ≤ Q * ((1 + ‖v‖) ^ 12)⁻¹)
    (hB : Bounds a ρ ζ Λ)
    (hC : ∀ i ≤ 10, ∀ v : E3, ‖iteratedFDeriv ℝ i (fun y => (sym a ρ ζ y ^ n)⁻¹) v‖ ≤ C * Λ ^ N) :
    Good (fun v => p v * mult a ρ ζ f n v) (4 ^ 10 * P * Q * (C * Λ ^ N)) := by
  have hw : ContDiff ℝ ∞ (fun y => (sym a ρ ζ y ^ n)⁻¹) :=
    (contDiff_sym.pow n).inv fun y => pow_ne_zero _ (sym_ne_zero hB.posDef hB.rho_pos hB.re_pos y)
  simpa only [mult, mul_assoc] using good_mul hp hF hw hpb hFb hC

lemma norm_iteratedFDeriv_const_le (c : ℂ) (i : ℕ) (v : E3) :
    ‖iteratedFDeriv ℝ i (fun _ : E3 => c) v‖ ≤ ‖c‖ * (1 + ‖v‖) ^ 2 := by
  have h : 1 ≤ (1 + ‖v‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
    exact le_mul_of_one_le_right (norm_nonneg _) h
  · rw [iteratedFDeriv_const_of_ne hi, Pi.zero_apply, norm_zero]
    positivity

/-- The symbol `ξ^t b ξ (2π)²` of the derivative in the direction `b`. -/
noncomputable def dirSym (b : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) : ℂ :=
  (((2 * π) ^ 2 * quad b v : ℝ) : ℂ)

lemma contDiff_dirSym : ContDiff ℝ ∞ (dirSym b) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_quad)

lemma norm_iteratedFDeriv_dirSym_le {i : ℕ} (hi : i ≤ 10) (v : E3) :
    ‖iteratedFDeriv ℝ i (dirSym b) v‖ ≤ 2 ^ 16 * matOpNorm b * (1 + ‖v‖) ^ 2 := by
  have hcd : ContDiff ℝ ∞ (fun y => (2 * π) ^ 2 * quad b y) := contDiff_const.mul contDiff_quad
  have h1 : ‖iteratedFDeriv ℝ i (dirSym b) v‖ = (2 * π) ^ 2 * ‖iteratedFDeriv ℝ i (quad b) v‖ := by
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (x := v) (n := ∞) hcd.contDiffAt
      (i := i) (by exact_mod_cast le_top)
    have h2 : dirSym b = Complex.ofRealLI ∘ fun y => (2 * π) ^ 2 * quad b y := rfl
    have h3 : (fun y => (2 * π) ^ 2 * quad b y) = fun y => (2 * π) ^ 2 • quad b y := rfl
    rw [h2, this, h3, iteratedFDeriv_const_smul_apply' (contDiff_quad.of_le (by exact_mod_cast le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hpi : (2 * π) ^ 2 ≤ 2 ^ 6 := by nlinarith only [pi_pos, pi_lt_four]
  have h4 : (2 : ℝ) ^ i ≤ 2 ^ 10 := pow_le_pow_right₀ one_le_two hi
  have hb : 0 ≤ matOpNorm b := norm_nonneg _
  rw [h1]
  calc (2 * π) ^ 2 * ‖iteratedFDeriv ℝ i (quad b) v‖
      ≤ 2 ^ 6 * (2 ^ 10 * matOpNorm b * (1 + ‖v‖) ^ 2) := by
        refine mul_le_mul hpi ((norm_iteratedFDeriv_quad_le i v).trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hb) (sq_nonneg _)
    _ = 2 ^ 16 * matOpNorm b * (1 + ‖v‖) ^ 2 := by ring

lemma sym_add_mul (v : E3) (s : ℂ) : sym a ρ ζ v + s * ρ = sym a ρ (ζ + s) v := by
  simp only [sym]
  ring

lemma sym_add_smul (t : ℝ) (v : E3) : sym (a + t • b) ρ ζ v = sym a ρ ζ v + t * dirSym b v := by
  simp only [sym, dirSym, quad_add_smul]
  push_cast
  ring

/-- The second derivatives of an inverse transform. -/
lemma secondPartial_response {M : E3 → ℂ} {Z : ℝ} (h : Good M Z) (i j : Fin 3) (x : E3) :
    secondPartial (response M) i j x = response (fun v => -(((2 * π) ^ 2 * (v i * v j) : ℝ) : ℂ) * M v) x := by
  set N : E3 → ℂ := fun v => 2 * π * Complex.I * (v j : ℝ) * M v with hN
  have hinner : ∀ (v : E3) (l : Fin 3), inner ℝ v (EuclideanSpace.single l (1 : ℝ)) = v l := fun v l => by
    simp [EuclideanSpace.inner_single_right]
  have hM := h.integrable_self
  have hvM : Integrable (fun v => ‖v‖ * ‖M v‖) := by
    simpa only [pow_one] using h.integrable_pow (p := 1) (by norm_num)
  have hcoord : ∀ (v : E3) (l : Fin 3), ‖(2 * π * Complex.I * (v l : ℝ) : ℂ)‖ ≤ 2 * π * ‖v‖ := by
    intro v l
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      Complex.norm_of_nonneg pi_pos.le, Complex.norm_real]
    gcongr
    exact PiLp.norm_apply_le v l
  have hcont : ∀ l : Fin 3, Continuous fun v : E3 => (2 * π * Complex.I * (v l : ℝ) : ℂ) := fun l =>
    continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ l))
  have hNb : ∀ v, ‖N v‖ ≤ 2 * π * (‖v‖ * ‖M v‖) := fun v => by
    rw [hN]
    simp only [norm_mul _ (M v)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoord v j) (norm_nonneg _)
  have hNc : Continuous N := (hcont j).mul h.smooth.continuous
  have hNi : Integrable N :=
    (hvM.const_mul (2 * π)).mono' hNc.aestronglyMeasurable (Filter.Eventually.of_forall hNb)
  have hvN : Integrable (fun v => ‖v‖ * ‖N v‖) := by
    refine ((h.integrable_pow (p := 2) (by norm_num)).const_mul (2 * π)).mono'
      (continuous_norm.mul hNc.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖v‖ * ‖N v‖ ≤ ‖v‖ * (2 * π * (‖v‖ * ‖M v‖)) :=
          mul_le_mul_of_nonneg_left (hNb v) (norm_nonneg _)
      _ = 2 * π * (‖v‖ ^ 2 * ‖M v‖) := by ring
  have h1 : (fun y => fderiv ℝ (response M) y (EuclideanSpace.single j 1)) = response N := by
    funext y
    rw [fderiv_response_apply hM hvM]
    simp only [hinner, hN]
  rw [secondPartial, h1, fderiv_response_apply hNi hvN]
  refine congrArg (fun g => response g x) (funext fun v => ?_)
  simp only [hinner, hN]
  push_cast
  linear_combination (4 * (π : ℂ) ^ 2 * (v i : ℝ) * (v j : ℝ) * M v) * Complex.I_sq

/-- The inverse transform of `ρ f̂ / symbol` is a decaying solution. -/
lemma isDecayingSolution_response (ha : a.PosDef) (hρ : 0 < ρ) (hζ : 0 < ζ.re) {Z : ℝ}
    (h : Good (fun v => (ρ : ℂ) * mult a ρ ζ f 1 v) Z) (hinv : response (𝓕 f) = f) :
    IsDecayingSolution a ρ ζ f (response fun v => (ρ : ℂ) * mult a ρ ζ f 1 v) := by
  set M : E3 → ℂ := fun v => (ρ : ℂ) * mult a ρ ζ f 1 v with hM
  refine ⟨h.contDiff_response.of_le (by norm_num), fun x => ?_, h.tendsto_response⟩
  have hMi := h.integrable_self
  set T : Fin 3 → Fin 3 → E3 → ℂ := fun i j v => -(((2 * π) ^ 2 * (v i * v j) : ℝ) : ℂ) * M v with hT
  have hTi : ∀ i j, Integrable (T i j) := by
    intro i j
    have hc : Continuous fun v : E3 => -(((2 * π) ^ 2 * (v i * v j) : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)))).neg
    refine ((h.integrable_pow (p := 2) (by norm_num)).const_mul ((2 * π) ^ 2)).mono'
      (hc.mul h.smooth.continuous).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    have h1 : ‖(2 * π) ^ 2 * (v i * v j)‖ ≤ (2 * π) ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg (2 * π)), sq ‖v‖]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le v j) (norm_nonneg _) (norm_nonneg _))
        (sq_nonneg _)
    have h2 : ‖T i j v‖ = ‖(2 * π) ^ 2 * (v i * v j)‖ * ‖M v‖ := by
      rw [hT]
      exact (norm_mul _ _).trans (by rw [norm_neg, Complex.norm_real])
    rw [h2]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (M v))).trans_eq (mul_assoc _ _ _)
  set S : E3 → ℂ := fun v => ∑ i, ∑ j, ((a i j : ℝ) : ℂ) * T i j v with hS
  have hSi : Integrable S :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hTi i j).const_mul _
  have h1 : ∑ i : Fin 3, ∑ j : Fin 3, ((a i j : ℝ) : ℂ) * secondPartial (response M) i j x = response S x := by
    rw [hS, response_sum Finset.univ fun i _ => integrable_finsetSum _ fun j _ => (hTi i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [response_sum Finset.univ fun j _ => (hTi i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [response_const_mul, secondPartial_response h]
  have h2 : (fun v => -S v + ζ * ρ * M v) = fun v => (ρ : ℂ) * 𝓕 f v := by
    funext v
    have hsym : sym a ρ ζ v * M v = (ρ : ℂ) * 𝓕 f v := by
      have hne := sym_ne_zero ha hρ hζ v
      rw [hM]
      simp only [mult, pow_one]
      field_simp
    have hq : (quad a v : ℂ) = ∑ i, ∑ j, (a i j : ℂ) * (v i : ℂ) * (v j : ℂ) := by
      rw [quad_eq_sum]
      push_cast
      rfl
    have hSv : S v = -((2 * π : ℂ) ^ 2 * (quad a v : ℂ) * M v) := by
      rw [hq, hS, hT]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hSv, ← hsym, sym]
    push_cast
    ring
  have hSn : Integrable (fun v => -S v) := hSi.neg
  have h3 := response_add hSn (hMi.const_mul (ζ * ρ)) x
  rw [h2, response_neg, response_const_mul, response_const_mul, hinv] at h3
  rw [h1, h3]

/-- The half plane `Re ζ > 0`. -/
lemma isOpen_halfPlane : IsOpen {ζ : ℂ | 0 < ζ.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Differentiation in `ζ` of the inverse transform of `f̂ / symbol^{n+1}`. -/
lemma hasDerivAt_response_zeta (ha : a.PosDef) (hρ : 0 < ρ) (hζ : 0 < ζ.re) {CG : ℝ}
    (hF : Continuous (𝓕 f)) (hFb : ∀ v : E3, ‖𝓕 f v‖ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹) (n : ℕ) (x : E3) :
    HasDerivAt (fun z => response (mult a ρ z f (n + 1)) x)
      (-(n + 1) * ρ * response (mult a ρ ζ f (n + 2)) x) ζ := by
  have h := hasDerivAt_response_param (G := 𝓕 f) (h := fun _ => (ρ : ℂ)) (w := sym a ρ ζ) (CG := CG)
    (H := ρ) (δ := ζ.re / 2 * ρ) (r := ζ.re / 2) hF continuous_const continuous_sym hFb
    (fun v => by
      rw [Complex.norm_of_nonneg hρ.le]
      exact le_mul_of_one_le_right hρ.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
    (mul_pos (half_pos hζ) hρ) (half_pos hζ)
    (fun s hs v => by
      rw [sym_add_mul]
      refine le_trans ?_ (re_mul_le_norm_sym ha v)
      refine mul_le_mul_of_nonneg_right ?_ hρ.le
      rw [mem_ball_zero_iff] at hs
      have := (abs_le.mp (Complex.abs_re_le_norm s)).1
      rw [Complex.add_re]
      linarith only [hs, this]) n x
  rw [← sub_self ζ] at h
  have h' := h.comp_sub_const ζ ζ
  have hfun : (fun z => response (mult a ρ z f (n + 1)) x) =
      fun z => response (fun v => 𝓕 f v * ((sym a ρ ζ v + (z - ζ) * ρ) ^ (n + 1))⁻¹) x := by
    funext z
    refine congrArg (fun g => response g x) (funext fun v => ?_)
    rw [sym_add_mul, add_sub_cancel, mult]
  rw [hfun]
  refine h'.congr_deriv ?_
  rw [mul_assoc, ← response_const_mul (ρ : ℂ)]
  refine congrArg (fun g => _ * response g x) (funext fun v => ?_)
  rw [mult]
  ring

lemma iteratedDeriv_response (ha : a.PosDef) (hρ : 0 < ρ) {CG : ℝ} (hF : Continuous (𝓕 f))
    (hFb : ∀ v : E3, ‖𝓕 f v‖ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹) (x : E3) (k : ℕ) :
    ∀ z : ℂ, 0 < z.re → iteratedDeriv k (fun z => response (mult a ρ z f 1) x) z =
      (-1) ^ k * k ! * ρ ^ k * response (mult a ρ z f (k + 1)) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro z hz
    have heq : iteratedDeriv k (fun z => response (mult a ρ z f 1) x) =ᶠ[𝓝 z]
        fun z => (-1) ^ k * k ! * ρ ^ k * response (mult a ρ z f (k + 1)) x := by
      filter_upwards [isOpen_halfPlane.mem_nhds hz] with y hy using ih y hy
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hasDerivAt_response_zeta ha hρ hz hF hFb k x).const_mul _).deriv, Nat.factorial_succ]
    push_cast
    ring

/-- Small symmetric perturbations of a positive definite matrix are positive definite. -/
lemma eventually_posDef_add_smul (hs : a.IsSymm) (ha : a.PosDef) (hb : b.IsSymm) :
    ∀ᶠ t : ℝ in 𝓝 0, (a + t • b).IsSymm ∧ (a + t • b).PosDef := by
  have hlim : Filter.Tendsto (fun t : ℝ => |t| * matOpNorm b * matOpNorm a⁻¹) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => |t| * matOpNorm b * matOpNorm a⁻¹ :=
      (continuous_abs.mul continuous_const).mul continuous_const
    simpa using this.tendsto 0
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with t ht
  have hsym : (a + t • b).IsSymm := hs.add (hb.smul t)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsym
  set v : E3 := WithLp.toLp 2 y with hv
  have hv0 : 0 < ‖v‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.mpr fun h => hy ?_) 2
    rw [hv] at h
    exact (WithLp.toLp_eq_zero 2).mp h
  have h1 : star y ⬝ᵥ ((a + t • b) *ᵥ y) = quad (a + t • b) v := by
    rw [quad_eq_dotProduct, star_trivial]
  rw [h1, quad_add_smul]
  have h2 := norm_sq_le_quad hs ha v
  have h3 : |t * quad b v| ≤ |t| * matOpNorm b * ‖v‖ ^ 2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_quad_le v) (abs_nonneg _)
  have hq := quad_nonneg ha v
  have h4 : |t| * matOpNorm b * ‖v‖ ^ 2 < quad a v := by
    have hc : 0 ≤ |t| * matOpNorm b := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hqpos : 0 < quad a v := by
      refine lt_of_le_of_ne hq fun h => ?_
      rw [← h, mul_zero] at h2
      exact absurd h2 (not_le.mpr hv0)
    calc |t| * matOpNorm b * ‖v‖ ^ 2 ≤ |t| * matOpNorm b * (matOpNorm a⁻¹ * quad a v) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = (|t| * matOpNorm b * matOpNorm a⁻¹) * quad a v := by ring
      _ < 1 * quad a v := mul_lt_mul_of_pos_right ht hqpos
      _ = quad a v := one_mul _
  have h5 := (abs_le.mp h3).1
  linarith only [h4, h5]

/-- Differentiation in `a` of the inverse transform of `f̂ / symbol^{n+1}` in a symmetric direction. -/
lemma hasDerivAt_response_matrix (hs : a.IsSymm) (ha : a.PosDef) (hρ : 0 < ρ) (hζ : 0 < ζ.re) {CG : ℝ}
    (hF : Continuous (𝓕 f)) (hFb : ∀ v : E3, ‖𝓕 f v‖ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹) (n : ℕ) (x : E3) :
    HasDerivAt (fun t : ℝ => response (mult (a + t • b) ρ ζ f (n + 1)) x)
      (-(n + 1) * response (fun v => dirSym b v * mult a ρ ζ f (n + 2) v) x) 0 := by
  set r : ℝ := ((matOpNorm a⁻¹ + 1) * (matOpNorm b + 1))⁻¹ with hr
  have hA : 0 ≤ matOpNorm a⁻¹ := norm_nonneg _
  have hB : 0 ≤ matOpNorm b := norm_nonneg _
  have hr0 : 0 < r := by positivity
  have h := hasDerivAt_response_param (G := 𝓕 f) (h := dirSym b) (w := sym a ρ ζ) (CG := CG)
    (H := 2 ^ 16 * matOpNorm b) (δ := ζ.re * ρ) (r := r) hF contDiff_dirSym.continuous continuous_sym hFb
    (fun v => by simpa only [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_dirSym_le (b := b) (Nat.zero_le 10) v)
    (mul_pos hζ hρ) hr0
    (fun s hsr v => by
      rw [mem_ball_zero_iff] at hsr
      have hsre : |s.re| ≤ r := (Complex.abs_re_le_norm s).trans hsr.le
      have hq := quad_nonneg ha v
      have h1 : |s.re * quad b v| ≤ quad a v := by
        rw [abs_mul]
        calc |s.re| * |quad b v| ≤ r * ((matOpNorm b + 1) * ((matOpNorm a⁻¹ + 1) * quad a v)) := by
              refine mul_le_mul hsre ((abs_quad_le v).trans ?_) (abs_nonneg _) hr0.le
              refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (sq_nonneg _) (by positivity)
              exact (norm_sq_le_quad hs ha v).trans
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hq)
          _ = quad a v := by
              rw [hr]
              field_simp
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, sym_re, dirSym, Complex.re_mul_ofReal]
      have h2 := mul_nonneg (sq_nonneg (2 * π)) (show 0 ≤ quad a v + s.re * quad b v by
        linarith only [(abs_le.mp h1).1])
      linarith only [h2]) n x
  rw [← Complex.ofReal_zero] at h
  have h' := h.comp_ofReal
  have hfun : (fun t : ℝ => response (mult (a + t • b) ρ ζ f (n + 1)) x) =
      fun t : ℝ => response (fun v => 𝓕 f v * ((sym a ρ ζ v + t * dirSym b v) ^ (n + 1))⁻¹) x := by
    funext t
    refine congrArg (fun g => response g x) (funext fun v => ?_)
    rw [mult, sym_add_smul]
  rw [hfun]
  refine h'.congr_deriv ?_
  refine congrArg (fun g => _ * response g x) (funext fun v => ?_)
  rw [mult]
  ring

/-- The inverse transform of `ρ f̂ / symbol` solves the equation. -/
lemma solves (ha : a.PosDef) (hs : a.IsSymm) (hρ : 0 < ρ) (hζ : 0 < ζ.re) (hf : IsTestFunctionWithin K f) :
    IsDecayingSolution a ρ ζ f (response fun v => (ρ : ℂ) * mult a ρ ζ f 1 v) := by
  obtain ⟨CF, -, hF⟩ := exists_fourier_test_bound
  obtain ⟨C0, -, hW0⟩ := exists_norm_iteratedFDeriv_inv_sym_le 1
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf.2.2 0 (Nat.zero_le _) 0)
  obtain ⟨hB, hKΛ⟩ := bounds_lam hs ha hρ hζ hK
  obtain ⟨hFs, hFb, hinv⟩ := hF K f hf _ hB.one_le hKΛ
  have hgood := good_const_mul (f := f) (contDiff_const (c := (ρ : ℂ)))
    (fun i _ v => norm_iteratedFDeriv_const_le _ i v) hFs hFb hB (hW0 a ρ ζ _ hB)
  exact isDecayingSolution_response ha hρ hζ hgood hinv

/-- The transform of a test is continuous and decays. -/
lemma exists_fourier_decay (hf : IsTestFunctionWithin K f) :
    ∃ CG : ℝ, Continuous (𝓕 f) ∧ ∀ v : E3, ‖𝓕 f v‖ ≤ CG * ((1 + ‖v‖) ^ 10)⁻¹ := by
  obtain ⟨CF, hCF, hF⟩ := exists_fourier_test_bound
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf.2.2 0 (Nat.zero_le _) 0)
  obtain ⟨hFs, hFb, -⟩ := hF K f hf (K + 1) (le_add_of_nonneg_left hK) (le_add_of_nonneg_right zero_le_one)
  refine ⟨CF * (K + 1) ^ 14, hFs.continuous, fun v => ?_⟩
  have h0 := hFb 0 (Nat.zero_le _) v
  rw [norm_iteratedFDeriv_zero] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))

lemma bound_value {A x y Λ X C1 C2 : ℝ} {k : ℕ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (hΛ : 1 ≤ Λ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hX : X ≤ y * Λ ^ (k + 1)) :
    A * X * (x * Λ ^ 14) * (C1 * Λ ^ (2 * (k + 1) + 30)) ≤ A * x * y * (C1 + C2) * Λ ^ (3 * k + 49) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  calc A * X * (x * Λ ^ 14) * (C1 * Λ ^ (2 * (k + 1) + 30))
      ≤ A * (y * Λ ^ (k + 1)) * (x * Λ ^ 14) * (C1 * Λ ^ (2 * (k + 1) + 30)) := by gcongr
    _ = A * x * y * C1 * Λ ^ (3 * k + 47) := by
        rw [show 3 * k + 47 = (k + 1) + 14 + (2 * (k + 1) + 30) by ring, pow_add, pow_add]
        ring
    _ ≤ A * x * y * (C1 + C2) * Λ ^ (3 * k + 49) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC2) (by positivity))
          (pow_le_pow_right₀ hΛ (by omega)) (by positivity) ?_
        exact mul_nonneg (by positivity) (add_nonneg hC1 hC2)

lemma bound_direction {A T B x y z Λ X C1 C2 : ℝ} {k : ℕ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hΛ : 1 ≤ Λ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hX : X ≤ y * Λ ^ (k + 1) * z) :
    A * (X * (T * B)) * (x * Λ ^ 14) * (C2 * Λ ^ (2 * (k + 2) + 30)) ≤
      A * x * y * (C1 + T * z * C2) * Λ ^ (3 * k + 49) * B := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  calc A * (X * (T * B)) * (x * Λ ^ 14) * (C2 * Λ ^ (2 * (k + 2) + 30))
      ≤ A * (y * Λ ^ (k + 1) * z * (T * B)) * (x * Λ ^ 14) * (C2 * Λ ^ (2 * (k + 2) + 30)) := by gcongr
    _ = A * x * y * (T * z * C2) * Λ ^ (3 * k + 49) * B := by
        rw [show 3 * k + 49 = (k + 1) + 14 + (2 * (k + 2) + 30) by ring, pow_add, pow_add]
        ring
    _ ≤ A * x * y * (C1 + T * z * C2) * Λ ^ (3 * k + 49) * B := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC1) (mul_nonneg (mul_nonneg hA hx) hy))
          (pow_nonneg hΛ0 _)) hB

/-- **Proposition 16.2**. -/
theorem proof : QD.PDecay.Stmt := by
  intro k
  obtain ⟨CF, hCF, hF⟩ := exists_fourier_test_bound
  obtain ⟨C1, hC1, hW1⟩ := exists_norm_iteratedFDeriv_inv_sym_le (k + 1)
  obtain ⟨C2, hC2, hW2⟩ := exists_norm_iteratedFDeriv_inv_sym_le (k + 2)
  refine ⟨decayConst * (4 ^ 10 * CF * k ! * (C1 + 2 ^ 16 * (k + 1) * C2)), 3 * k + 49, ?_⟩
  intro a ρ K hs ha hρ f hf
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf.2.2 0 (Nat.zero_le _) 0)
  have sol : ∀ (a' : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ), a'.IsSymm → a'.PosDef → 0 < ζ.re →
      IsDecayingSolution a' ρ ζ f (response fun v => (ρ : ℂ) * mult a' ρ ζ f 1 v) :=
    fun a' ζ hs' ha' hζ => solves ha' hs' hρ hζ hf
  refine ⟨fun ζ hζ => ⟨_, sol a ζ hs ha hζ, fun u hu => decaying_unique ha hρ hζ hu (sol a ζ hs ha hζ)⟩, ?_⟩
  intro U hU
  obtain ⟨CG, hFc, hFG⟩ := exists_fourier_decay hf
  have hUeq : ∀ a' : Matrix (Fin 3) (Fin 3) ℝ, a'.IsSymm → a'.PosDef → ∀ ζ : ℂ, 0 < ζ.re → ∀ y,
      U a' ζ y = ρ * response (mult a' ρ ζ f 1) y := by
    intro a' hs' ha' ζ hζ y
    rw [decaying_unique ha' hρ hζ (hU a' ζ hs' ha' hζ) (sol a' ζ hs' ha' hζ), response_const_mul]
  set c : ℂ := (-1) ^ k * k ! * ρ ^ (k + 1) with hc
  have hiter : ∀ a' : Matrix (Fin 3) (Fin 3) ℝ, a'.IsSymm → a'.PosDef → ∀ ζ : ℂ, 0 < ζ.re → ∀ y,
      iteratedDeriv k (fun ζ' => U a' ζ' y) ζ = c * response (mult a' ρ ζ f (k + 1)) y := by
    intro a' hs' ha' ζ hζ y
    have heq : (fun ζ' => U a' ζ' y) =ᶠ[𝓝 ζ] fun ζ' => ρ * response (mult a' ρ ζ' f 1) y := by
      filter_upwards [isOpen_halfPlane.mem_nhds hζ] with z hz using hUeq a' hs' ha' z hz y
    rw [heq.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_response ha' hρ hFc hFG y k ζ hζ, hc]
    ring
  refine ⟨fun x ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have heq : (fun ζ' => U a ζ' x) =ᶠ[𝓝 ζ] fun ζ' => ρ * response (mult a ρ ζ' f 1) x := by
      filter_upwards [isOpen_halfPlane.mem_nhds hζ] with z hz using hUeq a hs ha z hz x
    exact (((hasDerivAt_response_zeta ha hρ hζ hFc hFG 0 x).const_mul (ρ : ℂ)).congr_of_eventuallyEq
      heq).differentiableAt.differentiableWithinAt
  intro Λ
  obtain ⟨hB, hKΛ⟩ : Bounds a ρ ζ Λ ∧ K ≤ Λ := bounds_lam hs ha hρ hζ hK
  obtain ⟨hFs, hFb, -⟩ := hF K f hf Λ hB.one_le hKΛ
  have hΛ := hB.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hcn : ‖c‖ ≤ k ! * Λ ^ (k + 1) := by
    rw [hc, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast, Complex.norm_of_nonneg hρ.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hB.rho_le _) (Nat.cast_nonneg _)
  -- the two multipliers
  have g1 := good_const_mul (f := f) (contDiff_const (c := c))
    (fun i _ v => norm_iteratedFDeriv_const_le _ i v) hFs hFb hB (hW1 a ρ ζ Λ hB)
  have hfun : (fun y => iteratedDeriv k (fun ζ' => U a ζ' y) ζ) =
      response (fun v => c * mult a ρ ζ f (k + 1) v) := by
    funext y
    rw [hiter a hs ha ζ hζ y, response_const_mul]
  have g2 : ∀ b : Matrix (Fin 3) (Fin 3) ℝ, b.IsSymm →
      Good (fun v => (c * -(k + 1) * dirSym b v) * mult a ρ ζ f (k + 2) v)
        (4 ^ 10 * (‖c * -(k + 1)‖ * (2 ^ 16 * matOpNorm b)) * (CF * Λ ^ 14) *
          (C2 * Λ ^ (2 * (k + 2) + 30))) := by
    intro b _
    refine good_const_mul (contDiff_const.mul contDiff_dirSym) (fun i hi v => ?_) hFs hFb hB (hW2 a ρ ζ Λ hB)
    have h1 : (fun v => c * -(k + 1) * dirSym b v) = fun v => (c * -(k + 1)) • dirSym b v := rfl
    rw [h1, iteratedFDeriv_const_smul_apply' (contDiff_dirSym.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
      mul_assoc ‖c * -(k + 1)‖]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_dirSym_le hi v) (norm_nonneg _)
  have hder : ∀ b : Matrix (Fin 3) (Fin 3) ℝ, b.IsSymm → ∀ y,
      HasDerivAt (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ)
        (response (fun v => (c * -(k + 1) * dirSym b v) * mult a ρ ζ f (k + 2) v) y) 0 := by
    intro b hb y
    have heq : (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ) =ᶠ[𝓝 0]
        fun t => c * response (mult (a + t • b) ρ ζ f (k + 1)) y := by
      filter_upwards [eventually_posDef_add_smul hs ha hb] with t ht using hiter _ ht.1 ht.2 ζ hζ y
    refine (((hasDerivAt_response_matrix hs ha hρ hζ hFc hFG k y).const_mul c).congr_of_eventuallyEq
      heq).congr_deriv ?_
    rw [← mul_assoc, ← response_const_mul]
    refine congrArg (fun g => response g y) (funext fun v => ?_)
    ring
  have hderfun : ∀ b : Matrix (Fin 3) (Fin 3) ℝ, b.IsSymm →
      (fun y => deriv (fun t : ℝ => iteratedDeriv k (fun ζ' => U (a + t • b) ζ' y) ζ) 0) =
        response (fun v => (c * -(k + 1) * dirSym b v) * mult a ρ ζ f (k + 2) v) :=
    fun b hb => funext fun y => (hder b hb y).deriv
  rw [hfun]
  refine ⟨g1.contDiff_response, fun b hb => ⟨fun y => (hder b hb y).differentiableAt, ?_⟩,
    fun m hm x => ?_⟩
  · rw [hderfun b hb]
    exact (g2 b hb).contDiff_response
  have hz : (1 + ‖x‖) ^ (-10 : ℤ) = ((1 + ‖x‖) ^ 10)⁻¹ := by
    rw [zpow_neg]
    norm_cast
  have hD := decayConst_nonneg
  rw [hz]
  refine ⟨(g1.norm_iteratedFDeriv_response_le hm x).trans ?_, fun b hb => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc decayConst _ (Λ ^ (3 * k + 49))]
    refine mul_le_mul_of_nonneg_left ?_ hD
    exact bound_value (by positivity) hCF (Nat.cast_nonneg _) hΛ hC1 (by positivity) hcn
  · rw [hderfun b hb]
    refine ((g2 b hb).norm_iteratedFDeriv_response_le hm x).trans ?_
    have hb0 : 0 ≤ matOpNorm b := norm_nonneg _
    have hcn' : ‖c * -(k + 1)‖ ≤ k ! * Λ ^ (k + 1) * (k + 1) := by
      have h1 : ‖(-(k + 1) : ℂ)‖ = k + 1 := by
        rw [norm_neg]
        exact_mod_cast Complex.norm_natCast (k + 1)
      rw [norm_mul, h1]
      exact mul_le_mul_of_nonneg_right hcn (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_assoc decayConst _ (Λ ^ (3 * k + 49)), mul_assoc decayConst _ (matOpNorm b)]
    refine mul_le_mul_of_nonneg_left ?_ hD
    exact bound_direction (by positivity) (by positivity) hb0 hCF (Nat.cast_nonneg _) hΛ hC1 hC2 hcn'

end QD.PDecay
