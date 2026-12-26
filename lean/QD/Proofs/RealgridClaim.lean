module

public import QD.Statements.M12.RealgridClaim
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.M1Variational
public import QD.Lib.SmoothFacts
public import QD.Lib.RealFactors
public import QD.Lib.RealSliding
public import QD.Lib.PositiveUnique
public import QD.Lib.GridBoxCells
public import QD.Lib.CubeBox
public import QD.Lib.LengthLarge
public import QD.Lib.AdmissibleLength
public import QD.Lib.M9CellsShared

/-!
# Claim `RealgridClaim` (proof of Lemma 17.3): the real form with grid averages

`‖𝒞₀ - 𝒲‖_τ ≤ C(𝖺_j + 𝖾_j)`. (G2) on the cells of the grid gives `‖T₀ - Id‖ ≤ 𝖺/v₀`; (G3) bounds `𝒞₀ - 𝒰` relative to `𝒰`;
(5.45) moves this to `𝒲 = ℰ_τ` (`QD.Lib.Smooth.realForms_facts`, from Lemma 5.11). The input Lemma 5.13 is
not used.
-/

@[expose] public section

open Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal Topology

open QD.Lib.RelNormForms QD.Lib.Smooth

namespace QD.RealgridClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On the real event, `‖𝒞⁰ - ℰ_τ‖_τ ≤ 7(e + d)` when the relative error to `𝒰` is at most `e` and `‖T⁰ - Id‖ ≤ d`. -/
lemma relNorm_realC_sub_energyForm_le (hMV : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc12 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {J : ℝ} (hJ0 : 0 < J) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hv : 0 < √(4 - E ^ 2) / 2) {g : Λ → ℂ} (hbr : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g)
    (𝒢 : Finpartition Λ) {e d : ℝ} (he : 0 ≤ e) (hd : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ d)
    (hsmall : e + d < 1 / 14) :
    let S := walkMatrix c Λ
    let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
    let U := realU S (cellAverage 𝒢) (timeOf J) E g
    let C := realC S (cellAverage 𝒢) (timeOf J) E g G
    IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) → relNorm U (C - U) ≤ ENNReal.ofReal e →
      relNorm (energyForm S (tauOf J) 0) (C - energyForm S (tauOf J) 0) ≤ ENNReal.ofReal (7 * (e + d)) := by
  intro S G U C hfac hrel
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hS : IsWalk S := isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  have hfin : relNorm U (C - U) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrel
  have hsum : (relNorm U (C - U)).toReal + matOpNorm (realT (cellAverage 𝒢) (timeOf J) E g - 1) ≤ e + d := by
    refine add_le_add (ENNReal.toReal_le_of_le_ofReal he hrel) (le_of_eq_of_le ?_ hd)
    exact (Matrix.cstar_norm_def _).symm
  rw [energyForm_eq_phi hS hJ0]
  refine relNorm_le_of_norm_form_le (by linarith) fun f w => ?_
  have hlim : Tendsto (fun ε : ℝ => 7 * ε * formLen (phi J S) f * formLen (phi J S) w) (𝓝[>] (e + d))
      (𝓝 (7 * (e + d) * formLen (phi J S) f * formLen (phi J S) w)) :=
    ((((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT hsmall] with ε hε
  have hε0 : 0 < ε := lt_of_le_of_lt (add_nonneg he hd0) hε.1
  exact (realForms_facts hMV hc0 hc12 hbox hc hdeg hJ0 hH hv hbr 𝒢 hε0 hε.2 hfac (hsum.trans hε.1.le) hfin).2.2.1
    f w

/-- `QD.RealgridClaim.Stmt` (claim `RealgridClaim`) from its inputs. -/
theorem proof : QD.M1Recover.Stmt → QD.M1Variational.Stmt → QD.RealgridClaim.Stmt := by
  intro _ hMV cstar hc0 hc12 lo hi hlo hlohi hhi
  set A0 : ℝ := max |lo| |hi| with hA0
  have hA02 : A0 < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA00 : 0 ≤ A0 := (abs_nonneg lo).trans (le_max_left _ _)
  set A : ℝ := 3 / 2 + A0 / 4 with hA
  have hA2 : A < 2 := by linarith
  obtain ⟨hv0, -, -⟩ := QD.Lib.RealFactors.msc_im_lower (E := 0) (A := A) (by rw [abs_zero]; linarith) hA2
  set v₀ : ℝ := √(4 - A ^ 2) / 2 with hv₀
  have hK : 0 ≤ 1 + 1 / v₀ := by positivity
  refine ⟨0, 0, fun Cpr Cbulk _ hCbulk => ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0,
    fun p hp hqStar _ _ _ _ _ Cemp _ _ _ _ => ⟨0, fun CG _ => ?_⟩⟩⟩
  have hB : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp hqStar).2.2.2.1
  have hr : Tendsto (fun J : ℝ => J ^ (-2 : ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop two_pos
  have hbulk : ∀ᶠ J : ℝ in atTop, J ^ (-2 : ℝ) ≤ 1 / 2 ∧ Cbulk * (2 * J ^ (-2 : ℝ)) ≤ (2 - A0) / 4 := by
    have h := (hr.const_mul 2).const_mul Cbulk
    rw [mul_zero, mul_zero] at h
    exact (hr.eventually (eventually_le_nhds (by norm_num))).and (h.eventually (eventually_le_nhds (by linarith)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (((eventually_ge_atTop 1).and
    (QD.Lib.M9CellsShared.eventually_mul_rpow_le (1 + 1 / v₀) (p := 0.41) (μ := 1 / 28) (by norm_num)
      (by norm_num))).and (QD.Lib.LengthLarge.eventually_forall_lengthJ (le_trans one_le_two hB) hbulk))
  refine ⟨7 * (1 + 1 / v₀), M₀, fun M hM cf hcf hdeg j n Λ E 𝒢 Z hdat a e ha0 ha he0 he H' hgood => ?_⟩
  intro J S τ g hbr G Xp T₀
  obtain ⟨⟨hM1, hsmall⟩, hJbulk⟩ := hM₀ M hM
  obtain ⟨hr2, hr4⟩ := hJbulk 0
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, pow_zero, mul_one] at hr2 hr4
  obtain ⟨hcube, hnJ, -, hEI, hgrid, -, -⟩ := hdat
  have hJ1 : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hE : |E| ≤ A := by
    have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := A0) hlohi
      (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hEI
    have h2 := QD.Lib.BulkInterval.bulkEnlargement_le hB hCbulk j hr2
    linarith
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1 (Nat.cast_nonneg _)) hnJ
    exact_mod_cast h1
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube hn1
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  -- the input
  obtain ⟨hH, -, g₁, hbr₁, ⟨-, hG2, hfac, hG3, -⟩, -⟩ := hgood
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hg : g = g₁ := QD.Lib.PositiveUnique.positiveBranch_unique (by omega) hH hcf0 hdeg hs0 hbr hbr₁
  subst hg
  -- (G2) on the cells
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hQ)).1
  have hs1 : timeOf J < 1 := hbr.1
  have hTd : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ a / v₀ :=
    QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hE hA2 ha0 hcells
  obtain ⟨-, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA2
  have hvE : 0 < vStarReal E := hv0.trans_le hv
  have hvE' : 0 < √(4 - E ^ 2) / 2 := by
    rw [← QD.Lib.BranchRegularity.mscBoundary_im]
    exact hvE
  -- the errors are small
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have ha' : a ≤ (M : ℝ) ^ (-(0.41 : ℝ)) :=
    ha.trans (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hsm : e + a / v₀ < 1 / 14 := by
    have h1 : a / v₀ ≤ (M : ℝ) ^ (-(0.41 : ℝ)) / v₀ := div_le_div_of_nonneg_right ha' hv0.le
    have h2 : (1 + 1 / v₀) * (M : ℝ) ^ (-(0.41 : ℝ)) =
        (M : ℝ) ^ (-(0.41 : ℝ)) + (M : ℝ) ^ (-(0.41 : ℝ)) / v₀ := by ring
    linarith
  have hsτ : 1 - timeOf J = τ := sub_sub_cancel 1 _
  have hT₀ : T₀ = realT (cellAverage 𝒢) (timeOf J) E g :=
    (QD.Lib.RealSliding.realT_eq_slidingTransform_of_pos _ hs1 hvE g).symm
  have hC : comparisonC T₀ (transfer S τ Xp) =
      realC S (cellAverage 𝒢) (timeOf J) E g G := by
    rw [realC, hsτ, hT₀]
  refine ⟨hfac, ?_⟩
  rw [hC]
  refine (relNorm_realC_sub_energyForm_le hMV hc0 hc12 hbox hcf hdeg hJ0 hH hvE' hbr 𝒢 he0 hTd hsm hfac hG3).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ a * (1 / v₀) := mul_nonneg ha0 (by positivity)
  have h2 : 0 ≤ e * (1 / v₀) := mul_nonneg he0 (by positivity)
  have h3 : a / v₀ = a * (1 / v₀) := by ring
  nlinarith

end QD.RealgridClaim
