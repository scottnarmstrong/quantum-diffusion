module

public import QD.Defs.M14.Shells
public import QD.Lib.ColumnParseval
public import QD.Lib.SiteProjectionNorm
public import QD.Lib.PosMeasureSum

/-!
# The tail of the position measure from the columns at the source sites

proof of Lemma 22.6: for `ψ` supported on finitely many sites, `‖P_x T ψ‖² ≤ ∑_y ‖T_{xy}‖²_HS`
(Cauchy–Schwarz and `‖ψ‖ = 1`), and summing weighted column bounds over the source sites `y` bounds the tail integral.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace QD.M16Tails

variable {M : ℕ}

/-- `‖P_x T ψ‖² ≤ ∑_{y ∈ B} ‖T_{xy}‖²_HS` for a unit vector `ψ` supported on the sites of `B`. -/
lemma sq_norm_siteProjection_apply_le (T : Hil M →L[ℂ] Hil M) {ψ : Hil M} (hψ : ‖ψ‖ = 1) (B : Finset Site)
    (hB : ∀ a : Site × Fin M, ψ a ≠ 0 → a.1 ∈ B) (x : Site) :
    ‖siteProjection M x (T ψ)‖ ^ 2 ≤ ∑ y ∈ B, hsNorm (siteBlock M T x y) ^ 2 := by
  classical
  set S : Finset (Site × Fin M) := B ×ˢ Finset.univ with hS
  have hdec : ψ = ∑ a ∈ S, (ψ : Site × Fin M → ℂ) a • basisVec a.1 a.2 := by
    have h1 : HasSum (fun a => lp.single (E := fun _ : Site × Fin M => ℂ) 2 a (ψ a)) ψ :=
      lp.hasSum_single (by norm_num) ψ
    have h2 : HasSum (fun a => lp.single (E := fun _ : Site × Fin M => ℂ) 2 a (ψ a))
        (∑ a ∈ S, lp.single (E := fun _ : Site × Fin M => ℂ) 2 a (ψ a)) := by
      refine hasSum_sum_of_ne_finset_zero fun a ha => ?_
      have h0 : ψ a = 0 := by
        by_contra h
        exact ha (Finset.mem_product.2 ⟨hB a h, Finset.mem_univ _⟩)
      rw [h0, lp.single_zero]
    refine (h1.unique h2).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [basisVec, ← lp.single_smul, smul_eq_mul, mul_one]
  have hsq : ∑ a ∈ S, ‖ψ a‖ ^ 2 ≤ 1 := by
    have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ψ S
    simpa [hψ] using h
  have hcomp : ∀ o : Fin M, ‖(T ψ : Hil M) (x, o)‖ ^ 2 ≤
      ∑ a ∈ S, ‖⟪basisVec x o, T (basisVec a.1 a.2)⟫_ℂ‖ ^ 2 := by
    intro o
    have h1 : (T ψ : Hil M) (x, o) = ∑ a ∈ S, ψ a * ⟪basisVec x o, T (basisVec a.1 a.2)⟫_ℂ := by
      rw [← QD.Lib.ColumnParseval.inner_basisVec_left]
      conv_lhs => rw [hdec]
      rw [map_sum, inner_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, inner_smul_right]
    have h2 : ‖(T ψ : Hil M) (x, o)‖ ≤ ∑ a ∈ S, ‖ψ a‖ * ‖⟪basisVec x o, T (basisVec a.1 a.2)⟫_ℂ‖ := by
      rw [h1]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq
  rw [QD.Lib.SiteProjectionNorm.sq_norm_siteProjection]
  refine (Finset.sum_le_sum fun o _ => hcomp o).trans_eq ?_
  simp_rw [hS, Finset.sum_product]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (QD.Lib.ColumnParseval.hsNorm_siteBlock_sq T x y).symm

/-- The tail integral of a nonnegative weight against `∑_x ‖P_x T ψ‖² δ_{x/r}`, from weighted bounds `a y` of the columns
at the source sites `y ∈ B`. -/
lemma setLIntegral_posMeasure_le (T : Hil M →L[ℂ] Hil M) {ψ : Hil M} (hψ : ‖ψ‖ = 1) (B : Finset Site)
    (hB : ∀ a : Site × Fin M, ψ a ≠ 0 → a.1 ∈ B) (r : ℝ) {S : Set R3} (hS : MeasurableSet S) (g : R3 → ℝ)
    (hg : ∀ z, 0 ≤ g z) {C b : ℝ} (hC : 0 ≤ C) (a : Site → Site → ℝ) (ha0 : ∀ y ∈ B, ∀ x, 0 ≤ a y x)
    (hsum : ∀ y ∈ B, Summable (a y)) (hb : ∀ y ∈ B, ∑' x, a y x ≤ b)
    (hpt : ∀ y ∈ B, ∀ x : Site, r⁻¹ • Site.toE x ∈ S →
      g (r⁻¹ • Site.toE x) * hsNorm (siteBlock M T x y) ^ 2 ≤ C * a y x) :
    ∫⁻ z in S, ENNReal.ofReal (g z) ∂posMeasure M (T ψ) r ≤ ENNReal.ofReal (C * (B.card * b)) := by
  have hF : Summable fun x => C * ∑ y ∈ B, a y x := (summable_sum hsum).mul_left C
  have hF0 : ∀ x, 0 ≤ C * ∑ y ∈ B, a y x := fun x => mul_nonneg hC (Finset.sum_nonneg fun y hy => ha0 y hy x)
  have hle : ∑' x, C * ∑ y ∈ B, a y x ≤ C * (B.card * b) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum hsum, ← nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hb) hC
  rw [← lintegral_indicator hS, QD.Lib.PosMeasureSum.lintegral_posMeasure]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [ENNReal.ofReal_tsum_of_nonneg hF0 hF]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : r⁻¹ • Site.toE x ∈ S
  · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg _), Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (sq_norm_siteProjection_apply_le T hψ B hB x) (hg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [mul_comm]
    exact hpt y hy x hx
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact zero_le

end QD.M16Tails
