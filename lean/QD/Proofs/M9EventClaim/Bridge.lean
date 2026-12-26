module

public import QD.Proofs.M9EventClaim.Large
public import QD.Proofs.M9EventClaim.AtE
public import QD.Proofs.M9EventClaim.Extras
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Change
public import QD.Statements.M9.M9BaseextraClaim
public import QD.Statements.M1.M1Recover
public import QD.Lib.RealFactors
public import QD.Lib.PositiveUnique
public import QD.Lib.AdmissibleLength
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.RangeOne
public import QD.Lib.CubeBox
public import QD.Lib.GridBoxCells
public import QD.Lib.BlockTails

/-!
# The block at level zero (`BaseExtra`)

proof of Lemma 14.21, §14.15. Choose the constant `C_base > 0` of `M9BaseextraClaim` and apply Lemma 14.19
with `C₁ = C_base`, `C_par = 2` and the required precision `N`; it fixes the precision `N₀` of the input tails. On the events
of `M9BaseextraClaim` (at precision `max(N₀^{base}, N₀)`) and of Lemma 14.21 (with displacement errors at most
`min(C_base, 1)`),
each of failure `δn^{-D_raw}/2`, the positive branches agree (`QD.Lib.PositiveUnique`); Lemma 5.13 with (G2) and (G3)
gives the conjugate error at `E` (`QD.Lib.RealFactors.recover_branch`), and Lemma 14.19 at `z₀ = E` gives the middle
profile and the tails beyond `J^{1+γ₄/5} ≤ J^{1+γ₄/4}` at every branch within `2J^{-10}` of `E`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology

namespace QD.M9EventClaim

/-- **The extra fact at level zero** from `M9BaseextraClaim`, Lemma 14.21, Lemma 14.19 and Lemma 5.13. -/
theorem baseExtra_of : QD.M9BaseextraClaim.Stmt → QD.M9Base.Stmt → QD.M9Change.Stmt → QD.M1Recover.Stmt →
    BaseExtra := by
  intro hBX hBase hCh hMR a b ha hab hb cstar hc0 hc12
  set A0 : ℝ := max |a| |b| with hA0def
  have hA02 : A0 < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA00 : 0 ≤ A0 := (abs_nonneg a).trans (le_max_left _ _)
  set A : ℝ := 3 / 2 + A0 / 4 with hAdef
  have hA2 : A < 2 := by linarith
  have hA0 : 0 ≤ A := by linarith
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  set v₀ : ℝ := √(4 - A ^ 2) / 2 with hv₀
  have hv0 : 0 < v₀ := by positivity
  obtain ⟨c₀r, Cr, hc₀r, hCr, hrec⟩ := QD.Lib.RealFactors.recover_branch hMR hc0 hc12 hA2
  obtain ⟨CprX, CbX, hBX⟩ := hBX a b ha hab hb cstar hc0 hc12
  obtain ⟨CprB, CbB, hB⟩ := hBase a b ha hab hb cstar hc0 hc12
  obtain ⟨CprC, CbC, hC⟩ := hCh a b ha hab hb cstar hc0 hc12
  refine ⟨max CprX (max CprB CprC), max CbX (max CbB (max CbC 0)), fun Cpr Cbulk hCpr hCbulk => ?_⟩
  simp only [max_le_iff] at hCpr hCbulk
  obtain ⟨hCprX, hCprB, hCprC⟩ := hCpr
  obtain ⟨hCbX, hCbB, hCbC, hCbulk0⟩ := hCbulk
  obtain ⟨νX, γX, hνX, hγX, CeX, qX, mX, hBX⟩ := hBX Cpr Cbulk hCprX hCbX
  obtain ⟨νB, γB, hνB, hγB, CeB, qB, mB, hB⟩ := hB Cpr Cbulk hCprB hCbB
  obtain ⟨νC, γC, hνC, hγC, CeC, qC, mC, hC⟩ := hC Cpr Cbulk hCprC hCbC
  refine ⟨min νX (min νB νC), min γX (min γB γC), lt_min hνX (lt_min hνB hνC), lt_min hγX (lt_min hγB hγC),
    fun x y z => max (CeX x y z) (max (CeB x y z) (CeC x y z)), fun x => max (qX x) (max (qB x) (qC x)),
    fun x => max (mX x) (max (mB x) (mC x)), fun p hp hqS hm hq0 hqM hν hγ Cemp hCemp hqs hqm hm0 => ?_⟩
  simp only [le_min_iff, max_le_iff] at hν hγ hCemp hqs hm0
  obtain ⟨hνX', hνB', hνC'⟩ := hν
  obtain ⟨hγX', hγB', hγC'⟩ := hγ
  obtain ⟨hCeX, hCeB, hCeC⟩ := hCemp
  obtain ⟨hqX, hqB, hqC⟩ := hqs
  obtain ⟨hmX, hmB, hmC⟩ := hm0
  obtain ⟨Cbe, hCbe, NX, hBX⟩ := hBX p hp hqS hm hq0 hqM hνX' hγX' Cemp hCeX hqX hqm hmX
  obtain ⟨NB, hB⟩ := hB p hp hqS hm hq0 hqM hνB' hγB' Cemp hCeB hqB hqm hmB
  have hC := hC p hp hqS hm hq0 hqM hνC' hγC' Cemp hCeC hqC hqm hmC
  refine ⟨0, fun N _ => ?_⟩
  obtain ⟨N₀c, C₂, -, hC⟩ := hC Cbe 2 N hCbe
  refine ⟨C₂, fun Draw ε hε δ hδ => ?_⟩
  obtain ⟨Cb, hB⟩ := hB NB le_rfl
  obtain ⟨εc, hεc, M₀c, hC⟩ := hC 1 one_pos
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨MB, hB⟩ := hB Draw (min Cbe 1) (lt_min hCbe one_pos) (δ / 2) hδ2
  obtain ⟨MX, hBX⟩ := hBX (max NX N₀c) (le_max_left _ _) Draw (δ / 2) hδ2
  -- large `M`
  set K : ℝ := 2 * (1 + 1 / v₀) with hKdef
  have hK : 0 < K := by positivity
  set θ : ℝ := min (min c₀r (ε / Cr)) (min (εc / Cr) (min εc (1 / 2))) with hθdef
  have hθ : 0 < θ := lt_min (lt_min hc₀r (div_pos hε hCr)) (lt_min (div_pos hεc hCr) (lt_min hεc (by norm_num)))
  have hu : ∀ᶠ M : ℕ in atTop, K * (M : ℝ) ^ (-Numbers.initialErrorExp) ≤ θ := by
    have h := ((tendsto_rpow_neg_atTop (y := Numbers.initialErrorExp)
      (by unfold Numbers.initialErrorExp; norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds hθ)
  have hμ : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-Numbers.sameSignExp) ≤ εc :=
    ((tendsto_rpow_neg_atTop (by unfold Numbers.sameSignExp; norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hεc)
  obtain ⟨ML, hL⟩ := eventually_atTop.1 ((eventually_large hp hqS (J₀ := 0) (C := 0) (Ca := 0)
    hεc hCbulk0 hA02).and (hu.and hμ))
  refine ⟨max MB (max MX (max M₀c ML)), fun M hM c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hMB, hMX, hMc, hML⟩ := hM
  obtain ⟨⟨hM0, -, -, hbulk, -⟩, hKu, hμM⟩ := hL M hML
  have h1 := hB M hMB c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat
  have h2 := hBX M hMX c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat
  dsimp only at h1 h2 ⊢
  have hnD : 0 ≤ (n : ℝ) ^ (-Draw) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  swap
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro ω hω
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hω
  obtain ⟨⟨g, hpb, hcl⟩, ⟨g', hpb', hprof, hlow, htail⟩⟩ := hn
  -- the datum
  obtain ⟨hcube, hnJ, hnB, hEI, hgrid, -, -⟩ := hdat
  set J := lengthJ M p.B 0 with hJdef
  set S := walkMatrix c Λ with hSdef
  set H := hermitianBM S W (timeOf J).toNNReal ω with hHdef
  have hJ1 : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M 0
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hH : H.IsHermitian := QD.Lib.M8Stretch.isHermitian_hermitianBM S W _ ω
  have hcf0 : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hs1 : timeOf J < 1 := hpb.1
  have hgg : g = g' := QD.Lib.PositiveUnique.positiveBranch_unique hM0 hH hcf0 hdeg hs0 hpb hpb'
  subst hgg
  apply hω
  have hEA : |E| ≤ A := by
    have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := A0) hab
      (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hEI
    have h2 := hbulk 0
    rw [hAdef]
    linarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1 (by unfold Numbers.minSideExp; norm_num)) hnJ
  have hbox : IsBox Λ := QD.Lib.CubeBox.isBox_of_isCubeOfSide hcube (by exact_mod_cast hn1)
  obtain ⟨⟨hG1, hG2, hN, -, -, hdisp⟩, hG3⟩ := hcl
  set u := (M : ℝ) ^ (-Numbers.initialErrorExp) with hudef
  have hu0 : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg M) _
  set a₀ := 2 * u with ha₀
  have hℓ0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have hcells : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ a₀ := fun Q hQ =>
    (hG2 Q (𝒢.le hQ) (QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ0 hgrid hQ)).1
  have hTn := QD.Lib.RealFactors.norm_realT_sub_one_le 𝒢 hs1 hEA hA2 (by positivity) hcells
  rw [← hv₀] at hTn
  have hKu' : a₀ + a₀ / v₀ = K * u := by rw [hKdef, ha₀]; field_simp
  have hθ1 : θ ≤ c₀r := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ ε / Cr := (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ ≤ εc / Cr := (min_le_right _ _).trans (min_le_left _ _)
  have hθ4 : θ ≤ εc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ5 : θ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hav : a₀ / v₀ < 1 := by
    have : 0 ≤ a₀ := by positivity
    linarith
  have hT1 : ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ < 1 := lt_of_le_of_lt hTn hav
  have hrel : relError S (1 - timeOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
      (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g) (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ) ≤
      ENNReal.ofReal a₀ := by
    rw [← QD.Lib.RealFactors.relNorm_real_eq_relError hcf0 hdeg 𝒢 hs1 hT1]
    exact hG3
  have hst : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  have hfac : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) := by rw [hst]; exact hN
  have hR : 0 < J ^ (p.ν₀ / 2) := Real.rpow_pos_of_pos hJ0 _
  have hpos : ∀ x, 0 < (g x).im := fun x =>
    (inv_pos.2 hR).trans_le (im_trace_bounds hM0 hG1.1 hpb.2.1.2 x).1
  obtain ⟨hX1, -⟩ := hrec Λ hbox c hc hdeg M 𝒢 E (timeOf J) a₀ (a₀ / v₀) H g hEA hs0 hs1 hH hpb hpos hfac hrel hTn
    (by positivity) (by positivity) (by rw [hKu']; exact hKu.trans hθ1)
  rw [hKu'] at hX1
  have hCrK : Cr * (K * u) ≤ ε := by
    have := mul_le_mul_of_nonneg_left (hKu.trans hθ2) hCr.le
    rwa [mul_div_cancel₀ _ hCr.ne'] at this
  have hCrK' : Cr * (K * u) ≤ εc := by
    have := mul_le_mul_of_nonneg_left (hKu.trans hθ3) hCr.le
    rwa [mul_div_cancel₀ _ hCr.ne'] at this
  rw [hst] at hX1
  -- Lemma 14.19 at `z₀ = E`
  have hstab : M4.IsStabilityBranch H S (timeOf J) (E : ℂ) g :=
    Or.inr ⟨Complex.ofReal_im E, by rw [Complex.ofReal_re]; exact hpb⟩
  have hgr : 2 * u ≤ εc := by
    have h1v : 0 ≤ 1 / v₀ := by positivity
    have h2K : 2 ≤ K := by rw [hKdef]; linarith
    have := mul_le_mul_of_nonneg_right h2K hu0
    linarith
  have hch := hC M hMc c hc hdeg 0 n hnB Λ n hcube le_rfl 𝒢 hgrid E hEI H hH
    (QD.Lib.RangeOne.isRangeOne_sum_direction S _) _ _ (Or.inl ⟨rfl, rfl⟩) (E : ℂ) g
  simp only [Complex.ofReal_im, Complex.ofReal_re, ite_true, sub_self, norm_zero] at hch
  have hγ4 : 0 ≤ p.γ₄ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h4, -⟩ := hp
    exact h4.le
  have htail' : BlockTailsAtMost (J ^ (1 + p.γ₄ / 10)) ((n : ℝ) ^ (-N₀c))
      (shiftedResolvent H S (timeOf J) (E : ℂ) g) :=
    QD.Lib.BlockTails.blockTails_mono htail le_rfl
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (le_max_right _ _)))
  obtain ⟨-, hout⟩ := hch ⟨le_rfl, by positivity, fun _ => trivial⟩ hstab hprof hlow (hX1.trans hCrK')
    (hG1.2.1.trans hμM) (fun Q hQ => (hcells Q hQ).trans hgr) (fun k => (hdisp k).trans (min_le_left _ _)) htail'
  refine ⟨g, hpb, ?_⟩
  unfold ExtraBlock
  intro s τ G m
  refine ⟨hX1.trans hCrK, fun z gz h0 h1 h2 hb => ?_⟩
  obtain ⟨hpz, -, htz, -⟩ := hout z gz ⟨h0, h1, h2⟩ hb
  exact ⟨hpz, QD.Lib.BlockTails.blockTails_mono htz (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)) le_rfl⟩

end QD.M9EventClaim
