module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Persistence: the quadratic form `U(ψ) = ⟨ψ, Aψ⟩` with `R⁻¹ ≤ A ≤ R`

Proposition 8.11 (Step 4: `U(ψ) = ‖(Im (G_{s₀})_{x₀x₀})^{1/2} ψ‖²`), with (8.3)
(`R⁻¹ ⪯ Im (G_{s₀})_{x₀x₀} ⪯ R`). For `R⁻¹ ≤ A ≤ R` the form `q(v) = Re ⟨v, Av⟩` satisfies `R⁻¹‖v‖² ≤ q(v) ≤ R‖v‖²`, and on the
unit sphere `q(ψ + d) ≤ q(ψ) + 3R‖d‖` for `‖d‖ ≤ 1` (from `q(λψ - d) ≥ 0` with `λ = ‖d‖`; no Cauchy–Schwarz inequality is needed).
These are the hypotheses on `U` of `QD.Persist.net_ratio`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace QD.Persist

variable {M : ℕ}

/-- The quadratic form `Re ⟨v, Av⟩`. -/
noncomputable def quadRe (A : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

lemma quadRe_def (A : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) : quadRe A v = (star v ⬝ᵥ (A *ᵥ v)).re := by
  unfold quadRe; rfl

lemma quadRe_add (A : Matrix (Fin M) (Fin M) ℂ) (v d : Fin M → ℂ) :
    quadRe A (v + d) = quadRe A v + ((star v ⬝ᵥ (A *ᵥ d)).re + (star d ⬝ᵥ (A *ᵥ v)).re) + quadRe A d := by
  unfold quadRe
  simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re]
  ring

lemma quadRe_smul_sub (A : Matrix (Fin M) (Fin M) ℂ) (v d : Fin M → ℂ) (l : ℝ) :
    quadRe A ((l : ℂ) • v - d) =
      l ^ 2 * quadRe A v - l * ((star v ⬝ᵥ (A *ᵥ d)).re + (star d ⬝ᵥ (A *ᵥ v)).re) + quadRe A d := by
  unfold quadRe
  simp only [star_sub, star_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, Complex.sub_re, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
  ring

lemma quadRe_one (v : Fin M → ℂ) : quadRe (1 : Matrix (Fin M) (Fin M) ℂ) v = ∑ i, ‖v i‖ ^ 2 := by
  unfold quadRe
  rw [one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma quadRe_sub_smul (A : Matrix (Fin M) (Fin M) ℂ) (c : ℝ) (v : Fin M → ℂ) :
    quadRe (A - (c : ℂ) • 1) v = quadRe A v - c * ∑ i, ‖v i‖ ^ 2 := by
  rw [← quadRe_one]
  unfold quadRe
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]

lemma quadRe_smul_sub' (A : Matrix (Fin M) (Fin M) ℂ) (c : ℝ) (v : Fin M → ℂ) :
    quadRe ((c : ℂ) • 1 - A) v = c * ∑ i, ‖v i‖ ^ 2 - quadRe A v := by
  rw [← quadRe_one]
  unfold quadRe
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]

lemma quadRe_nonneg {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) (v : Fin M → ℂ) : 0 ≤ quadRe A v :=
  (Complex.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg v)).1

variable {A : Matrix (Fin M) (Fin M) ℂ} {R : ℝ}

/-- `R⁻¹ ‖v‖² ≤ q(v) ≤ R ‖v‖²`. -/
lemma quadRe_bounds (hlo : (A - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (hhi : (((R : ℝ) : ℂ) • 1 - A).PosSemidef)
    (v : Fin M → ℂ) : R⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤ quadRe A v ∧ quadRe A v ≤ R * ∑ i, ‖v i‖ ^ 2 := by
  have h1 := quadRe_nonneg hlo v
  have h2 := quadRe_nonneg hhi v
  rw [quadRe_sub_smul] at h1
  rw [quadRe_smul_sub'] at h2
  constructor <;> linarith

/-- **`q(ψ + d) ≤ q(ψ) + 3R‖d‖`** for `‖ψ‖ = 1`, `‖d‖ ≤ 1`. -/
lemma quadRe_add_le (hlo : (A - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef) (hhi : (((R : ℝ) : ℂ) • 1 - A).PosSemidef)
    (hR : 0 < R) {v d : Fin M → ℂ} (hv : ∑ i, ‖v i‖ ^ 2 = 1) {δ : ℝ} (hδ : ∑ i, ‖d i‖ ^ 2 = δ ^ 2) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) : quadRe A (v + d) ≤ quadRe A v + 3 * R * δ := by
  have hA : A.PosSemidef := by
    have := hlo.add (PosSemidef.smul PosSemidef.one (show (0 : ℂ) ≤ ((R⁻¹ : ℝ) : ℂ) by
      exact_mod_cast (inv_pos.2 hR).le))
    simpa using this
  have hvR := (quadRe_bounds hlo hhi v).2
  have hdR := (quadRe_bounds hlo hhi d).2
  rw [hv, mul_one] at hvR
  rw [hδ] at hdR
  have hd0 := quadRe_nonneg hA d
  rw [quadRe_add]
  set X := (star v ⬝ᵥ (A *ᵥ d)).re + (star d ⬝ᵥ (A *ᵥ v)).re
  rcases hδ0.lt_or_eq with hpos | hzero
  · have h := quadRe_nonneg hA ((δ : ℂ) • v - d)
    rw [quadRe_smul_sub] at h
    -- `δ X ≤ δ² q(v) + q(d) ≤ δ² R + R δ²`
    have hX : δ * X ≤ δ * (2 * R * δ) := by nlinarith
    have hX' : X ≤ 2 * R * δ := le_of_mul_le_mul_left hX hpos
    nlinarith
  · subst hzero
    have hd : d = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖d j‖).1 (by rw [hδ]; ring) i
        (Finset.mem_univ i)
      simpa using h
    subst hd
    simp [X, quadRe]

end QD.Persist
