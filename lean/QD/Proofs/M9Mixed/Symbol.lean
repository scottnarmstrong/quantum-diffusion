module

public import QD.Lib.RelNormForms
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The symbol comparison of Lemma 14.23 

In an eigenbasis of `L = Id - S` the forms `Φ₀ = L(L + τ)⁻¹`, `Φ_a = (L + a)(L + a + τ)⁻¹` and `Φ^Δ - α Id` are diagonal;
the ratio of the symbols of `Φ^Δ - α Id` and `Φ₀` is `1 + O(|δ|/τ)`, `δ = Δ/v_*`.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M9Mixed

open QD.Lib.RelNormForms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symbol inequality at one spectral value `t ≥ 0`. -/
lemma symbol_scalar {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ) {δ : ℂ} (hδ : ‖δ‖ ≤ τ / 4) :
    ‖((t : ℂ) + δ) / ((t : ℂ) + ((τ : ℂ) + δ)) - δ / (δ + τ) - ((t : ℂ) + 0) / ((t : ℂ) + ((0 + τ : ℝ) : ℂ))‖ ≤
      4 * ‖δ‖ / τ * (t / (t + τ)) := by
  have hb : 3 * τ / 4 ≤ ‖δ + (τ : ℂ)‖ := by
    have h := norm_sub_norm_le (τ : ℂ) (-δ)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_of_nonneg hτ.le, add_comm] at h
    linarith
  have hc : 3 * τ / 4 ≤ ‖(t : ℂ) + ((τ : ℂ) + δ)‖ := by
    have h := norm_sub_norm_le ((t + τ : ℝ) : ℂ) (-δ)
    rw [norm_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
    have e : ((t + τ : ℝ) : ℂ) + δ = (t : ℂ) + ((τ : ℂ) + δ) := by
      push_cast
      ring
    rw [e] at h
    linarith
  have hb0 : δ + (τ : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by linarith) hb)
  have hc0 : (t : ℂ) + ((τ : ℂ) + δ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by linarith) hc)
  have htτ : (t : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (show t + τ ≠ 0 by linarith)
  have e : ((t : ℂ) + δ) / ((t : ℂ) + ((τ : ℂ) + δ)) - δ / (δ + τ) - ((t : ℂ) + 0) / ((t : ℂ) + ((0 + τ : ℝ) : ℂ)) =
      -((t : ℂ) / ((t : ℂ) + τ)) * (δ * ((t : ℂ) + ((τ : ℂ) + δ) + τ) / ((δ + τ) * ((t : ℂ) + ((τ : ℂ) + δ)))) := by
    rw [zero_add, add_zero]
    field_simp
    ring
  have he0 : ‖-((t : ℂ) / ((t : ℂ) + τ))‖ = t / (t + τ) := by
    rw [norm_neg, norm_div, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (by linarith)]
  have hnum : ‖(t : ℂ) + ((τ : ℂ) + δ) + τ‖ ≤ 7 / 3 * ‖(t : ℂ) + ((τ : ℂ) + δ)‖ := by
    have h := norm_add_le ((t : ℂ) + ((τ : ℂ) + δ)) (τ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hτ.le] at h
    linarith
  have hq : ‖δ * ((t : ℂ) + ((τ : ℂ) + δ) + τ) / ((δ + τ) * ((t : ℂ) + ((τ : ℂ) + δ)))‖ ≤ 4 * ‖δ‖ / τ := by
    have hbp : 0 < ‖δ + (τ : ℂ)‖ := norm_pos_iff.2 hb0
    have hcp : 0 < ‖(t : ℂ) + ((τ : ℂ) + δ)‖ := norm_pos_iff.2 hc0
    rw [norm_div, norm_mul, norm_mul, div_le_div_iff₀ (mul_pos hbp hcp) hτ]
    have h1 := mul_le_mul_of_nonneg_left hnum (mul_nonneg (norm_nonneg δ) hτ.le)
    have h2 := mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg δ) hcp.le)
    have h3 := mul_nonneg (mul_nonneg (norm_nonneg δ) hcp.le) hτ.le
    linarith
  rw [e, norm_mul, he0, mul_comm (4 * ‖δ‖ / τ)]
  exact mul_le_mul_of_nonneg_left hq (div_nonneg ht (by linarith))

/-- The pairing of a matrix which is diagonal in the basis `U`. -/
lemma pairing_conj (U : Matrix.unitaryGroup n ℂ) (d f w : n → ℂ) :
    star f ⬝ᵥ (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal d) *ᵥ w) =
      ∑ k, star ((star (U : Matrix n n ℂ) *ᵥ f) k) * d k * (star (U : Matrix n n ℂ) *ᵥ w) k := by
  have h : star (star (U : Matrix n n ℂ) *ᵥ f) = star f ᵥ* (U : Matrix n n ℂ) := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← h]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, mul_assoc]

/-- The length in a form which is diagonal in the basis `U`, with nonnegative symbol `e`. -/
lemma formLen_conj (U : Matrix.unitaryGroup n ℂ) (e : n → ℝ) (f : n → ℂ) :
    formLen (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal fun k => (e k : ℂ))) f =
      √(∑ k, e k * ‖(star (U : Matrix n n ℂ) *ᵥ f) k‖ ^ 2) := by
  rw [formLen, pairing_conj, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_right_comm, Complex.star_def, Complex.conj_mul', mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- A symbol dominated by `C e` gives a pairing bound by `C` in the form with symbol `e ≥ 0`. -/
lemma norm_pairing_conj_le (U : Matrix.unitaryGroup n ℂ) {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {d : n → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C * e k) (f w : n → ℂ) :
    ‖star f ⬝ᵥ (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal d) *ᵥ w)‖ ≤
      C * formLen (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal fun k => (e k : ℂ))) f *
        formLen (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal fun k => (e k : ℂ))) w := by
  rw [pairing_conj, formLen_conj, formLen_conj]
  set f' := star (U : Matrix n n ℂ) *ᵥ f
  set w' := star (U : Matrix n n ℂ) *ᵥ w
  have hsq : ∀ g : n → ℂ, ∑ k, (√(e k) * ‖g k‖) ^ 2 = ∑ k, e k * ‖g k‖ ^ 2 := fun g =>
    Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (he k)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => √(e k) * ‖f' k‖) (fun k => √(e k) * ‖w' k‖)
  rw [hsq, hsq] at hcs
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcs hC)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have h := mul_le_mul_of_nonneg_left (hd k) (mul_nonneg (norm_nonneg (f' k)) (norm_nonneg (w' k)))
  have hs := Real.mul_self_sqrt (he k)
  calc ‖f' k‖ * ‖d k‖ * ‖w' k‖ = ‖f' k‖ * ‖w' k‖ * ‖d k‖ := by ring
    _ ≤ ‖f' k‖ * ‖w' k‖ * (C * e k) := h
    _ = C * (√(e k) * ‖f' k‖ * (√(e k) * ‖w' k‖)) := by
      conv_lhs => rw [← hs]
      ring

/-- **The symbol comparison.** For `L ⪰ 0`, `|δ| ≤ τ/4` and `a ≥ 0`: the form `Φ₀` lies below `Φ_a`, and
`Φ^Δ - δ/(δ + τ) - Φ₀` is at most `4|δ|/τ` relative to `Φ₀`. -/
lemma symbol_bounds {L : Matrix n n ℂ} (hL : L.PosSemidef) {τ a : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) {δ : ℂ}
    (hδ : ‖δ‖ ≤ τ / 4) (f w : n → ℂ) :
    let E0 := (L + ((0 : ℝ) : ℂ) • 1) * (L + ((0 + τ : ℝ) : ℂ) • 1)⁻¹
    formLen E0 f ≤ formLen ((L + (a : ℂ) • 1) * (L + ((a + τ : ℝ) : ℂ) • 1)⁻¹) f ∧
      ‖star f ⬝ᵥ (((L + δ • 1) * (L + ((τ : ℂ) + δ) • 1)⁻¹ - (δ / (δ + τ)) • 1 - E0) *ᵥ w)‖ ≤
        4 * ‖δ‖ / τ * formLen E0 f * formLen E0 w := by
  intro E0
  set U := hL.isHermitian.eigenvectorUnitary with hU
  set t := hL.isHermitian.eigenvalues with ht
  have ht0 : ∀ k, 0 ≤ t k := hL.eigenvalues_nonneg
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U with hφ
  have hsp : L = φ (Matrix.diagonal fun k => (t k : ℂ)) := hL.isHermitian.spectral_theorem
  have hadd : ∀ c : ℂ, L + c • 1 = φ (Matrix.diagonal fun k => (t k : ℂ) + c) := by
    intro c
    conv_lhs => rw [hsp]
    rw [← map_one φ, ← map_smul φ, ← map_add φ, Matrix.smul_one_eq_diagonal, Matrix.diagonal_add]
  have hfrac : ∀ c c' : ℂ, (∀ k, (t k : ℂ) + c' ≠ 0) →
      (L + c • 1) * (L + c' • 1)⁻¹ = φ (Matrix.diagonal fun k => ((t k : ℂ) + c) / ((t k : ℂ) + c')) := by
    intro c c' h
    have hinv : (L + c' • 1)⁻¹ = φ (Matrix.diagonal fun k => ((t k : ℂ) + c')⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hadd, ← map_mul φ, Matrix.diagonal_mul_diagonal]
      have e : (fun k => ((t k : ℂ) + c') * ((t k : ℂ) + c')⁻¹) = fun _ => (1 : ℂ) :=
        funext fun k => mul_inv_cancel₀ (h k)
      rw [e, Matrix.diagonal_one, map_one]
    rw [hinv, hadd, ← map_mul φ, Matrix.diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  have hreal : ∀ b : ℝ, 0 ≤ b → (L + (b : ℂ) • 1) * (L + ((b + τ : ℝ) : ℂ) • 1)⁻¹ =
      φ (Matrix.diagonal fun k => (((t k + b) / (t k + (b + τ)) : ℝ) : ℂ)) := by
    intro b hb
    rw [hfrac]
    · push_cast
      rfl
    · intro k
      have := ht0 k
      exact_mod_cast (show t k + (b + τ) ≠ 0 by linarith)
  have hE0 : E0 = φ (Matrix.diagonal fun k => (((t k + 0) / (t k + (0 + τ)) : ℝ) : ℂ)) := hreal 0 le_rfl
  have he : ∀ b : ℝ, 0 ≤ b → ∀ k, 0 ≤ (t k + b) / (t k + (b + τ)) := fun b hb k =>
    div_nonneg (add_nonneg (ht0 k) hb) (by have := ht0 k; linarith)
  constructor
  · rw [hE0, hreal a ha, formLen_conj, formLen_conj]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have := ht0 k
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg ha hτ.le]
  · have hne : ∀ k, (t k : ℂ) + ((τ : ℂ) + δ) ≠ 0 := by
      intro k h0
      have h1 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h1
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm δ).trans hδ)).1
      have := ht0 k
      linarith
    have e : (L + δ • 1) * (L + ((τ : ℂ) + δ) • 1)⁻¹ - (δ / (δ + τ)) • 1 - E0 =
        φ (Matrix.diagonal fun k => ((t k : ℂ) + δ) / ((t k : ℂ) + ((τ : ℂ) + δ)) - δ / (δ + τ) -
          ((t k : ℂ) + 0) / ((t k : ℂ) + ((0 + τ : ℝ) : ℂ))) := by
      have hE0' : E0 = φ (Matrix.diagonal fun k => ((t k : ℂ) + 0) / ((t k : ℂ) + ((0 + τ : ℝ) : ℂ))) := by
        rw [hE0]
        push_cast
        rfl
      rw [hfrac δ _ hne, hE0', ← map_one φ, ← map_smul φ, ← map_sub φ, ← map_sub φ, Matrix.smul_one_eq_diagonal,
        Matrix.diagonal_sub, Matrix.diagonal_sub]
    rw [e, hE0]
    refine norm_pairing_conj_le U (he 0 le_rfl) (by positivity) (fun k => ?_) f w
    have h := symbol_scalar (ht0 k) hτ hδ
    simpa only [add_zero, zero_add] using h

end QD.M9Mixed
