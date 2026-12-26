module

public import QD.Proofs.Inputchange.RealRecover
public import QD.Proofs.Inputchange.RealT
public import QD.Proofs.Inputchange.RealData
public import QD.Lib.VStarConj
public import QD.Lib.PropagationShared
public import QD.Lib.Transforms

/-!
# Proposition 12.3: the real parameter, first part

At a real energy `E ∈ [a, b]` with `v_* = Im m ≥ c₁ = √((4 - A²)/64)` (`A = max(|a|, |b|)`): the old transform has
`‖T - 1‖ ≤ μ/c₁` (`realT_sub_one_le`), Lemma 5.13 gives the `1/4` bounds of the transfer factors (`old_transfer`), the
zero sums of `𝒞` come from `M1TransfersumsClaim` (`real_zero_sums`), so `real_data` bounds `realDataDiff` by
`K J^{215}‖V‖`;
the new transfer factor and the new transform are invertible (`real_prep`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The lower bound of `v_*` on `[a, b]`. -/
noncomputable def vLow (a b : ℝ) : ℝ := √((4 - max |a| |b| ^ 2) / 64)

lemma vLow_facts {a b E : ℝ} (ha : -2 < a) (hb : b < 2) (hE : E ∈ Set.Icc a b) :
    0 < vLow a b ∧ vLow a b ≤ vStarReal E ∧ vStarReal E ≤ 1 ∧ -2 < E ∧ E < 2 := by
  have hA : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith [hE.1, hE.2]⟩)
    (abs_lt.2 ⟨by linarith [hE.1, hE.2], hb⟩)
  have hEA : |E| ≤ max |a| |b| := abs_le.2 ⟨by
    have := neg_abs_le a; have := le_max_left |a| |b|; linarith [hE.1], by
    have := le_abs_self b; have := le_max_right |a| |b|; linarith [hE.2]⟩
  obtain ⟨h1, h2⟩ := QD.Lib.PairBounds.msc_bounds hEA hA le_rfl zero_le_one (mscBoundary E) (by simp)
  have h0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  refine ⟨Real.sqrt_pos.2 (by nlinarith), h1, (Complex.abs_im_le_norm _).trans' (le_abs_self _) |>.trans h2,
    by linarith [abs_le.1 hEA, hA], by linarith [abs_le.1 hEA, hA]⟩

/-- The transform of the statement is the real transform. -/
lemma transformT_eq_realT (𝒢 : Finpartition Λ) (J E : ℝ) (g : Λ → ℂ) :
    transformT (cellAverage 𝒢) (tauOf J) 0 (vStarPair (mscBoundary E) (conj (mscBoundary E)))
        (traceGap g fun x => conj (g x)) = realT (cellAverage 𝒢) (timeOf J) E g := by
  rw [QD.Lib.RealTEq.realT_eq, QD.Lib.VStarConj.vStarPair_conj, QD.Lib.RealTEq.traceGap_conj, one_sub_timeOf]
  rfl

end QD.Inputchange
