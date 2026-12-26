module

public import QD.Proofs.M6Relative.Assemble
public import QD.Proofs.M6Relative.Start
public import QD.Statements.M6.M6TraceClaim

/-!
# Lemma 10.7: the trace part of the distance (Step 5)

"By (10.23) both this change and the trace contribution to the distance are bounded by `C_qM^{-0.52}`": on the singleton
grid the trace part of `dist_τ` is `max_x |Im g_s(x) - Im g_{s_a}(x)| ≤ |g_s(x) - m| + |g_{s_a}(x) - m|`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace QD.M6Relative

/-- The difference of two trace gaps `v = Im g` is at most the difference of the trace fields. -/
lemma norm_traceGap_sub_le {Λ : Type*} (g g' : Λ → ℂ) (x : Λ) :
    ‖traceGap g (fun y => conj (g y)) x - traceGap g' (fun y => conj (g' y)) x‖ ≤ ‖g x - g' x‖ := by
  have e : traceGap g (fun y => conj (g y)) x - traceGap g' (fun y => conj (g' y)) x = ((g x - g' x).im : ℂ) := by
    unfold traceGap
    have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [← sub_div, div_eq_iff hI]
    apply Complex.ext
    · simp
    · simp
      ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

/-- The trace part of the distance, from `M6TraceClaim`. -/
theorem part_trace (hTr : QD.M6TraceClaim.Stmt) : Part traceClause := by
  intro a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨Cpr₀, hCpr₀, k⟩ := hTr.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨Cpr₀, hCpr₀, fun Cpr hCpr CH Cpos hCH hCpos b hb => ⟨10003, le_rfl, fun q hq Cmom Cop hCmom hCop => ?_⟩⟩
  obtain ⟨Cq, c, hCq, hc, M₀, j⟩ := k Cpr hCpr CH Cpos Cmom Cop hCH hCpos hCmom hCop q hq b hb
  refine ⟨2 * Cq, c, by positivity, hc, max M₀ 1, fun M hM n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have p := j M ((le_max_left _ _).trans hM) n hn Λ hΛ cd hcd hdeg E haE hEb η hη Ω mΩ P ℱ W hW gp
  refine (measure_mono ?_).trans (p.trans (ENNReal.ofReal_le_ofReal (tail_mono hM1 (by linarith) le_rfl)))
  intro ω hω
  refine fun hgood => hω fun s hs sa hsa _ _ => ?_
  have h1 := hgood s hs
  have h2 := hgood sa fun u hu => hs u (hu.trans hsa)
  change matOpNorm (Matrix.diagonal _ * cellAverage (M6.singletonGrid Λ)) ≤ _
  rw [cellAverage_singletonGrid, Matrix.mul_one]
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpow : (M : ℝ) ^ (-0.52 : ℝ) ≤ (M : ℝ) ^ (-0.516 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMr (by norm_num)
  refine QD.Lib.norm_diagonal_le (by positivity) fun x => ?_
  refine (norm_traceGap_sub_le (gp s ω) (gp sa ω) x).trans ?_
  have h3 := norm_sub_le_norm_sub_add_norm_sub (gp s ω x) (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) (gp sa ω x)
  have h6 : ‖(if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) - gp sa ω x‖ =
      ‖gp sa ω x - (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)‖ := norm_sub_rev _ _
  have h7 : ‖gp s ω x - gp sa ω x‖ = ‖gp sa ω x - gp s ω x‖ := norm_sub_rev _ _
  have h4 := add_le_add (h1 x) (h2 x)
  have h5 := mul_le_mul_of_nonneg_left hpow hCq.le
  linarith

end QD.M6Relative
