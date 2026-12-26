module

public import QD.Lib.OrbSiteFacts
public import QD.Statements.M2.M2Interp
public import QD.Defs.Setting.Inputs
public import QD.Lib.Schur
public import QD.Lib.Displacement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `M6DistanceClaim`: the displacement errors by interpolation

If `‖X - K‖ ≤ ε h²` and the rows and columns of `|x - y|_∞^{10000} |(X - K)_{xy}|` sum to at most `B h^{10002}`, then each
displacement error is at most `C ε^{49/50} B^{1/50}` (§10.4, (6.14) of Lemma 6.4 with `q = 10000`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6DistanceClaim

variable {Λ : Finset (Fin 3 → ℤ)}

lemma multiIndexAbs_single (i : Fin 3) (q : ℕ) : multiIndexAbs (Pi.single i q) = q := by
  unfold multiIndexAbs
  rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj _) (by simp), Pi.single_eq_same]

/-- The weighted matrix of a pure multi-index has the displaced entries. -/
lemma norm_weighted_le (Z : Matrix Λ Λ ℂ) (i : Fin 3) (q : ℕ) (x y : Λ) :
    ‖(displacementMonomial (Pi.single i q) (x.1 - y.1) : ℂ) * Z x y‖ ≤ (supDist x.1 y.1 : ℝ) ^ q * ‖Z x y‖ := by
  rw [norm_mul, QD.Lib.displacementMonomial_single, Int.cast_pow, norm_pow, Complex.norm_intCast]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ q) (norm_nonneg _)
  exact QD.Lib.OrbSiteFacts.natAbs_le_supDist x.1 y.1 i

/-- The interpolation bound for the displacement error. -/
lemma displacementError_le (hI : QD.M2Interp.Stmt) : ∃ CI : ℝ, 0 < CI ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)) (τ η ε B : ℝ) (X K : Matrix Λ Λ ℂ), 0 < τ + η → 0 ≤ ε → 0 ≤ B →
      ‖X - K‖ ≤ ε * heightLength τ η ^ 2 →
      (∀ x, ∑ y, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖ ≤ B * heightLength τ η ^ 10002) →
      (∀ y, ∑ x, (supDist x.1 y.1 : ℝ) ^ 10000 * ‖(X - K) x y‖ ≤ B * heightLength τ η ^ 10002) →
      ∀ i : Fin 3, displacementError τ η i X K ≤ CI * ε ^ (49 / 50 : ℝ) * B ^ (1 / 50 : ℝ) := by
  obtain ⟨C, hC, hint⟩ := hI 10000 (by norm_num)
  refine ⟨C, hC, fun Λ τ η ε B X K hτη hε hB hZ hrow hcol i => ?_⟩
  set h := heightLength τ η with hh
  have hpos : 0 < h := Real.rpow_pos_of_pos hτη _
  set Z := X - K with hZdef
  let W : Fin 3 → ℕ → Matrix Λ Λ ℂ := fun j q =>
    Matrix.of fun p r => (displacementMonomial (Pi.single j q) (p.1 - r.1) : ℂ) * Z p r
  have hW : ∀ j, ‖W j 10000‖ ≤ B * h ^ 10002 := fun j =>
    QD.Lib.Schur.norm_le_of_row_col_sum _ (by positivity)
      (fun x => (Finset.sum_le_sum fun y _ => norm_weighted_le Z j 10000 x y).trans (hrow x))
      (fun y => (Finset.sum_le_sum fun x _ => norm_weighted_le Z j 10000 x y).trans (hcol y))
  have hk := (hint Λ Λ Subtype.val Subtype.val Z).1 (Pi.single i 200)
    (by rw [multiIndexAbs_single]; norm_num) (by rw [multiIndexAbs_single]; norm_num)
  rw [multiIndexAbs_single] at hk
  have hmax : max (max ‖W 0 10000‖ ‖W 1 10000‖) ‖W 2 10000‖ ≤ B * h ^ 10002 :=
    max_le (max_le (hW 0) (hW 1)) (hW 2)
  have hk' : ‖W i 200‖ ≤ C * (ε * h ^ 2) ^ (49 / 50 : ℝ) * (B * h ^ 10002) ^ (1 / 50 : ℝ) := by
    refine hk.trans ?_
    have e1 : (1 - ((200 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ)) = 49 / 50 := by norm_num
    have e2 : ((200 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 1 / 50 := by norm_num
    rw [e1, e2]
    refine mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hZ (by norm_num)) hC.le)
      (Real.rpow_le_rpow (le_max_of_le_left (le_max_of_le_left (norm_nonneg _))) hmax (by norm_num))
      (Real.rpow_nonneg (le_max_of_le_left (le_max_of_le_left (norm_nonneg _))) _)
      (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
  have hmat : (Matrix.of fun x y : Λ => ((((x.1 i - y.1 i : ℤ) : ℂ) / (h : ℂ)) ^ Numbers.displacementPower *
      (X - K) x y)) = ((h ^ 200 : ℝ) : ℂ)⁻¹ • W i 200 := by
    ext x y
    simp only [W, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, QD.Lib.displacementMonomial_single, Pi.sub_apply,
      Numbers.displacementPower, div_pow, Int.cast_pow]
    simp only [Complex.ofReal_pow]
    ring
  have hdisp : displacementError τ η i X K = h ^ (-2 : ℝ) * ((h ^ 200)⁻¹ * ‖W i 200‖) := by
    rw [displacementError, ← hh, hmat]
    change h ^ (-2 : ℝ) * ‖(((h ^ 200 : ℝ) : ℂ)⁻¹ • W i 200 : Matrix Λ Λ ℂ)‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hdisp]
  have hfin : h ^ (-2 : ℝ) * ((h ^ 200)⁻¹ * (C * (ε * h ^ 2) ^ (49 / 50 : ℝ) * (B * h ^ 10002) ^ (1 / 50 : ℝ))) =
      C * ε ^ (49 / 50 : ℝ) * B ^ (1 / 50 : ℝ) := by
    rw [Real.mul_rpow hε (by positivity), Real.mul_rpow hB (by positivity), ← Real.rpow_natCast h 2,
      ← Real.rpow_natCast h 10002, ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_natCast h 200,
      ← Real.rpow_neg hpos.le]
    have : h ^ (-2 : ℝ) * (h ^ (-((200 : ℕ) : ℝ)) * (C * (ε ^ (49 / 50 : ℝ) * h ^ (((2 : ℕ) : ℝ) * (49 / 50))) *
        (B ^ (1 / 50 : ℝ) * h ^ (((10002 : ℕ) : ℝ) * (1 / 50))))) =
        C * ε ^ (49 / 50 : ℝ) * B ^ (1 / 50 : ℝ) *
          (h ^ (-2 : ℝ) * h ^ (-((200 : ℕ) : ℝ)) * h ^ (((2 : ℕ) : ℝ) * (49 / 50)) *
            h ^ (((10002 : ℕ) : ℝ) * (1 / 50))) := by ring
    rw [this, ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    norm_num
  rw [← hfin]
  gcongr

end QD.M6DistanceClaim
