module

public import QD.Lib.SiteProjectionNorm
public import QD.Lib.DistanceMultiplier
public import QD.Defs.Observables.Position

/-!
# The truncated weight `|x|²` as an operator

proof of Theorem 1: "Minkowski's inequality in the norm on the left side of (4.5), applied
first with the weight restricted to `|x| ≤ L` and then with `L → ∞`". `wOp L` multiplies the fibre at `x` by `|x|²` for
`|x| ≤ L` and by `0` otherwise; `‖wOp L v‖² = ∑_{|x| ≤ L} |x|⁴ ‖P_x v‖²`.
-/

@[expose] public section

open QD.Lib.SiteProjectionNorm QD.Lib.DistanceMultiplier

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- `x ↦ |x|²/L²` on `|x| ≤ L`, `0` elsewhere. -/
noncomputable def wFun (L : ℝ) (x : Site) : ℂ :=
  if Site.norm x ≤ L then ((Site.norm x ^ 2 / L ^ 2 : ℝ) : ℂ) else 0

/-- `|x|⁴` on `|x| ≤ L`, `0` elsewhere. -/
noncomputable def wSq (L : ℝ) (x : Site) : ℝ :=
  if Site.norm x ≤ L then Site.norm x ^ 4 else 0

/-- Multiplication by `|x|²` on `|x| ≤ L`. -/
noncomputable def wOp (M : ℕ) (L : ℝ) : Hil M →L[ℂ] Hil M :=
  ((L ^ 2 : ℝ) : ℂ) • siteMultiplier M (wFun L)

theorem site_norm_nonneg (x : Site) : 0 ≤ Site.norm x := by
  rw [Site.norm]
  exact norm_nonneg _

theorem norm_wFun_le {L : ℝ} (hL : 0 < L) (x : Site) : ‖wFun L x‖ ≤ 1 := by
  unfold wFun
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact pow_le_pow_left₀ (site_norm_nonneg x) h 2
  · simp

theorem siteProjection_apply (x : Site) (v : Hil M) (a : Site × Fin M) :
    (siteProjection M x v : Site × Fin M → ℂ) a = if a.1 = x then (v : Site × Fin M → ℂ) a else 0 := by
  classical
  rw [siteProjection_eq_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single a.2 (fun o _ ho => ite_eq_right fun e => ho (Prod.ext_iff.1 e).2.symm)
      (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  · exact Finset.sum_eq_zero fun o _ => ite_eq_right fun e => h (Prod.ext_iff.1 e).1

theorem siteProjection_siteMultiplier {g : Site → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (x : Site) (v : Hil M) :
    siteProjection M x (siteMultiplier M g v) = g x • siteProjection M x v := by
  ext a
  rw [lp.coeFn_smul, Pi.smul_apply, siteProjection_apply, siteProjection_apply, siteMultiplier_apply hg]
  split_ifs with h
  · rw [h, smul_eq_mul]
  · rw [smul_zero]

theorem hasSum_wOp {L : ℝ} (hL : 0 < L) (v : Hil M) :
    HasSum (fun x : Site => wSq L x * ‖siteProjection M x v‖ ^ 2) (‖wOp M L v‖ ^ 2) := by
  have h := hasSum_sq_norm_siteProjection (wOp M L v)
  convert h using 1
  funext x
  rw [wOp, smul_apply, map_smul, siteProjection_siteMultiplier (norm_wFun_le hL), smul_smul,
    norm_smul, mul_pow, wSq, wFun]
  split_ifs with hx
  · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  · simp

/-- **Truncation**: a uniform bound on the truncated weighted norms bounds the full fourth moment. -/
theorem summable_of_wOp {v : Hil M} {B : ℝ} (h : ∀ L : ℝ, 0 < L → ‖wOp M L v‖ ≤ B) :
    Summable (fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) ∧
      ∑' x : Site, Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2 ≤ B ^ 2 := by
  have hS : ∀ S : Finset Site, ∑ x ∈ S, Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2 ≤ B ^ 2 := by
    intro S
    set L : ℝ := 1 + ∑ x ∈ S, Site.norm x
    have hL : 0 < L := by
      have := Finset.sum_nonneg fun x (_ : x ∈ S) => site_norm_nonneg x
      linarith
    have hle : ∀ x ∈ S, Site.norm x ≤ L := fun x hx => by
      have := Finset.single_le_sum (fun y (_ : y ∈ S) => site_norm_nonneg y) hx
      linarith
    calc ∑ x ∈ S, Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2
        = ∑ x ∈ S, wSq L x * ‖siteProjection M x v‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by rw [wSq, ite_eq_left (hle x hx)]
      _ ≤ ‖wOp M L v‖ ^ 2 := sum_le_hasSum S (fun x _ => by unfold wSq; split_ifs <;> positivity) (hasSum_wOp hL v)
      _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h L hL) 2
  have hsum : Summable (fun x : Site => Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) :=
    summable_of_sum_le (fun x => by positivity) hS
  exact ⟨hsum, hsum.tsum_le_of_sum_le hS⟩

/-- **Truncation, converse**: a bound on the fourth moment (in `ℝ≥0∞`) bounds every truncated weighted norm. -/
theorem norm_wOp_le_of_lintegral {v : Hil M} {B : ℝ} (hB : 0 ≤ B)
    (h : ∑' x : Site, ENNReal.ofReal (Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2))
    {L : ℝ} (hL : 0 < L) : ‖wOp M L v‖ ≤ B := by
  have hw : ∀ x, 0 ≤ wSq L x * ‖siteProjection M x v‖ ^ 2 := fun x => by unfold wSq; split_ifs <;> positivity
  have h1 : ENNReal.ofReal (‖wOp M L v‖ ^ 2) ≤ ENNReal.ofReal (B ^ 2) := by
    rw [← (hasSum_wOp hL v).tsum_eq, ENNReal.ofReal_tsum_of_nonneg hw (hasSum_wOp hL v).summable]
    refine le_trans (ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_) h
    unfold wSq
    split_ifs
    · exact le_rfl
    · rw [zero_mul]
      positivity
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact pow_le_pow_iff_left₀ (norm_nonneg _) hB two_ne_zero |>.1 h1

end QD.Lib.RandomTwo
