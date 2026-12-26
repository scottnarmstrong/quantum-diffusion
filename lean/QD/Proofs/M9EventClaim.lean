module

public import QD.Statements.M9.M9EventClaim
public import QD.Statements.M9.Endnorm
public import QD.Statements.M1.M1Recover
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Change
public import QD.Statements.M9.M9Full
public import QD.Statements.M7.Paramchange
public import QD.Statements.M9.M9ChangeformsClaim
public import QD.Proofs.M9EventClaim.Assemble
public import QD.Proofs.M9EventClaim.Large
public import QD.Proofs.M9EventClaim.Bridge
public import QD.Statements.M9.M9FullextraClaim
public import QD.Statements.M9.M9BaseextraClaim
public import QD.Lib.PositiveUnique
public import QD.Lib.AdmissibleLength
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.RangeOne

/-!
# Claim `M9EventClaim` (§14.15): the event at the new length

At levels `j ≥ 1` apply Lemma 14.20 and `M9FullextraClaim`, at level `0` apply Lemma 14.21 and the block at level zero
(`Bridge.lean`: `M9BaseextraClaim` through Lemma 14.19 and Lemma 5.13), each to the datum without its parameters and with
failure `n^{-D_raw}/2`. Outside both failure sets the positive branches agree (`QD.Lib.PositiveUnique`), the clauses weaken to
`(𝖺_j, 𝖾_j, C_ev)`, and the requirements of `QD.M9Event` at `H` and at `H̄ = Hᵀ` follow deterministically (`Assemble.lean`), for
all large `M` (`Large.lean`). The second assertion of Lemma 14.2 is not used.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace QD.M9EventClaim

/-- `𝖾_j ≥ 2M^{-0.46}`. -/
lemma two_rpow_le_errorBoundE {p : M9.Params} (hp : p.Admissible) {Ce : ℝ} (hCe : 0 ≤ Ce) (M j : ℕ) :
    2 * (M : ℝ) ^ (-Numbers.initialErrorExp) ≤ errorBoundE M p.B Ce p.γ₃ j := by
  unfold errorBoundE
  have h : 0 ≤ ∑ i ∈ Finset.range j,
      (Real.log (lengthJ M p.B (i + 1)) ^ (-Numbers.gluingIncrementExp) + lengthJ M p.B (i + 1) ^ (-p.γ₃)) :=
    Finset.sum_nonneg fun i _ => add_nonneg
      (Real.rpow_nonneg (Real.log_nonneg (QD.Lib.AdmissibleLength.one_le_lengthJ hp M (i + 1))) _)
      (Real.rpow_nonneg (zero_le_one.trans (QD.Lib.AdmissibleLength.one_le_lengthJ hp M (i + 1))) _)
  linarith [mul_nonneg hCe h]

/-- `C x ≤ |C|x` for `x ≥ 0`. -/
lemma mul_le_abs_mul {C x : ℝ} (hx : 0 ≤ x) : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx

/-- Two halves. -/
lemma ofReal_half_add_half {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (1 / 2 * x) + ENNReal.ofReal (1 / 2 * x) ≤ ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **`M9EventClaim` from Lemma 14.20, `M9FullextraClaim`, Lemma 14.21 and the block at level
zero.** -/
theorem of_extras : QD.Endnorm.Stmt → QD.M9Base.Stmt → QD.M9Full.Stmt → QD.Paramchange.Stmt →
    QD.M9ChangeformsClaim.Stmt → QD.M9FullextraClaim.Stmt → BaseExtra → QD.M9EventClaim.Stmt := by
  intro hEN hBase hFull hPC hCF hFX hBX a b ha hab hb cstar hc0 hc12
  set A0 : ℝ := max |a| |b| with hA0def
  have hA02 : A0 < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hA00 : 0 ≤ A0 := (abs_nonneg a).trans (le_max_left _ _)
  set A : ℝ := 3 / 2 + A0 / 4 with hAdef
  have hA2 : A < 2 := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨c₀, Cb, J₀, hc₀, hev⟩ := event_of hEN hPC hCF hc0 hc12 hA0 hA2
  obtain ⟨CprF, CbF, hF⟩ := hFull a b ha hab hb cstar hc0 hc12
  obtain ⟨CprB, CbB, hB⟩ := hBase a b ha hab hb cstar hc0 hc12
  obtain ⟨CprFX, CbFX, hFX⟩ := hFX a b ha hab hb cstar hc0 hc12
  obtain ⟨CprBX, CbBX, hBX⟩ := hBX a b ha hab hb cstar hc0 hc12
  refine ⟨max CprF (max CprB (max CprFX (max CprBX 0))), max CbF (max CbB (max CbFX (max CbBX 0))),
    fun Cpr Cbulk hCpr hCbulk => ?_⟩
  simp only [max_le_iff] at hCpr hCbulk
  obtain ⟨hCprF, hCprB, hCprFX, hCprBX, hCpr0⟩ := hCpr
  obtain ⟨hCbF, hCbB, hCbFX, hCbBX, hCbulk0⟩ := hCbulk
  obtain ⟨νF, γF, hνF, hγF, CeF, qF, mF, hF⟩ := hF Cpr Cbulk hCprF hCbF
  obtain ⟨νB, γB, hνB, hγB, CeB, qB, mB, hB⟩ := hB Cpr Cbulk hCprB hCbB
  obtain ⟨νFX, γFX, hνFX, hγFX, CeFX, qFX, mFX, hFX⟩ := hFX Cpr Cbulk hCprFX hCbFX
  obtain ⟨νBX, γBX, hνBX, hγBX, CeBX, qBX, mBX, hBX⟩ := hBX Cpr Cbulk hCprBX hCbBX
  refine ⟨min νF (min νB (min νFX νBX)), min γF (min γB (min γFX γBX)),
    lt_min hνF (lt_min hνB (lt_min hνFX hνBX)), lt_min hγF (lt_min hγB (lt_min hγFX hγBX)),
    fun x y z => max (CeF x y z) (max (CeB x y z) (max (CeFX x y z) (CeBX x y z))),
    fun x => max (qF x) (max (qB x) (max (qFX x) (qBX x))), fun x => max (mF x) (max (mB x) (max (mFX x) (mBX x))),
    fun p hp hqS hm hq0 hqM hν hγ Cemp hCemp hqs hqm hm0 => ?_⟩
  simp only [le_min_iff, max_le_iff] at hν hγ hCemp hqs hm0
  obtain ⟨hνF', hνB', hνFX', hνBX'⟩ := hν
  obtain ⟨hγF', hγB', hγFX', hγBX'⟩ := hγ
  obtain ⟨hCeF, hCeB, hCeFX, hCeBX⟩ := hCemp
  obtain ⟨hqF, hqB, hqFX, hqBX⟩ := hqs
  obtain ⟨hmF, hmB, hmFX, hmBX⟩ := hm0
  obtain ⟨NF, hF⟩ := hF p hp hqS hm hq0 hqM hνF' hγF' Cemp hCeF hqF hqm hmF
  obtain ⟨NB, hB⟩ := hB p hp hqS hm hq0 hqM hνB' hγB' Cemp hCeB hqB hqm hmB
  obtain ⟨NFX, hFX⟩ := hFX p hp hqS hm hq0 hqM hνFX' hγFX' Cemp hCeFX hqFX hqm hmFX
  obtain ⟨NBX, hBX⟩ := hBX p hp hqS hm hq0 hqM hνBX' hγBX' Cemp hCeBX hqBX hqm hmBX
  refine ⟨max NF (max NB (max NFX NBX)), fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNF, hNB, hNFX, hNBX⟩ := hN
  obtain ⟨Cfull, hF⟩ := hF N hNF
  obtain ⟨Cbase, hB⟩ := hB N hNB
  obtain ⟨Cfx, hFX⟩ := hFX N hNFX
  obtain ⟨Cbx, hBX⟩ := hBX N hNBX
  refine ⟨max Cfull (max Cbase (max Cfx (max Cbx Cb))), fun Cev hCev CG => ?_⟩
  simp only [max_le_iff] at hCev
  obtain ⟨hCfull, hCbase, hCfx, hCbx, hCb⟩ := hCev
  obtain ⟨DF, hF⟩ := hF CG
  obtain ⟨DFX, hFX⟩ := hFX CG
  refine ⟨max DF DFX, fun D₀ hD₀ => ?_⟩
  obtain ⟨RF, hF⟩ := hF D₀ ((le_max_left _ _).trans hD₀)
  obtain ⟨RFX, hFX⟩ := hFX D₀ ((le_max_right _ _).trans hD₀)
  refine ⟨max RF RFX, fun Draw hDraw Ca Ce hCe ε hε => ?_⟩
  set ε' : ℝ := min ε (1 / 12) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨MF, hF⟩ := hF Draw ((le_max_left _ _).trans hDraw) Ca Ce hCe ε hε (1 / 2) hδ
  obtain ⟨MFX, hFX⟩ := hFX Draw ((le_max_right _ _).trans hDraw) Ca Ce hCe ε' hε' (1 / 2) hδ
  obtain ⟨MB, hB⟩ := hB Draw ε hε (1 / 2) hδ
  obtain ⟨MBX, hBX⟩ := hBX Draw ε' hε' (1 / 2) hδ
  obtain ⟨ML1, hL1⟩ := eventually_atTop.1 (eventually_large hp hqS (J₀ := J₀) (C := Cev) (Ca := Ca) hc₀ hCbulk0 hA02)
  obtain ⟨ML2, hL2⟩ := eventually_atTop.1
    (eventually_large hp hqS (J₀ := J₀) (C := Cfull) (Ca := Ca) hc₀ hCbulk0 hA02)
  refine ⟨max MF (max MFX (max MB (max MBX (max ML1 ML2)))),
    fun M hM c hc hdeg Ω mΩ P ℱ W hW j hIH Λ _ n E 𝒢 Z hdat => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hMF, hMFX, hMB, hMBX, hML1, hML2⟩ := hM
  obtain ⟨hM0, hμ, hEA, hbulk, hJ⟩ := hL1 M hML1
  obtain ⟨-, -, -, -, hJ'⟩ := hL2 M hML2
  -- the datum
  obtain ⟨hcube, hnJ, hnB, hEI, hgrid, -, η, hη1, hη2, hZ⟩ := hdat
  have hdat0 : IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n E 𝒢 [] :=
    ⟨hcube, hnJ, hnB, hEI, hgrid, by simp, η, hη1, hη2, by simp⟩
  set J := lengthJ M p.B j with hJdef
  obtain ⟨hJ₀, hJ1, hX3, hνJ, -⟩ := hJ j
  have hJ0 : 0 < J := one_pos.trans hJ1
  have hEA' : |E| ≤ A := by
    have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := A0) hab
      (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hEI
    have h2 := hbulk j
    rw [hAdef]
    linarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hJ1.le (by unfold Numbers.minSideExp; norm_num)) hnJ
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (one_pos.trans_le hn1) _) hη1
  have hηJ : η ≤ J ^ (-10 : ℝ) := by
    have e : (-Numbers.paramExp : ℝ) = -10 := by unfold Numbers.paramExp; norm_num
    rw [← e]
    exact hη2
  have hZ' : ∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ) := by
    intro z hz
    have e : (-Numbers.paramExp : ℝ) = -10 := by unfold Numbers.paramExp; norm_num
    rw [← e]
    exact hZ z hz
  have hq0' : 0 ≤ p.q₀ := by
    obtain ⟨k, hk⟩ := hqS
    obtain ⟨-, -, -, -, hq13, -⟩ := hp
    have h0 : 0 ≤ max p.qStar p.m := le_max_of_le_left (hk ▸ Nat.cast_nonneg k)
    have h1 : 0 ≤ (10 : ℝ) ^ 13 * (1 + max p.qStar p.m) := by positivity
    linarith
  have hqMid : 0 ≤ p.qMid := by
    obtain ⟨-, -, -, -, -, -, -, -, hqm4, -⟩ := hp
    linarith
  have hcf0 : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1.le (by norm_num))
  have hJ₀' : J₀ ≤ J := hJ₀
  have hnD : 0 ≤ (n : ℝ) ^ (-Draw) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- level zero
    have h1 := hB M hMB c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat0
    have h2 := hBX M hMBX c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat0
    dsimp only at h1 h2 ⊢
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ofReal_half_add_half hnD)))
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hω
    obtain ⟨⟨g, hpb, hcl⟩, ⟨g', hpb', hblk⟩⟩ := hn
    have hH := QD.Lib.M8Stretch.isHermitian_hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω
    have hgg : g = g' := QD.Lib.PositiveUnique.positiveBranch_unique hM0 hH hcf0 hdeg hs0 hpb hpb'
    subst hgg
    have ha0 : 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) ≤ c₀ := by
      have h := (hEA 0)
      simp only [errorBoundA, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h
      linarith
    refine hω (hev J hJ₀' hJ1.le hcube hc hdeg hM0 hH
      (QD.Lib.RangeOne.isRangeOne_sum_direction (walkMatrix c Λ) _) p 𝒢 Z 0 hCpr0 hq0' hqMid hEA' hη0 hηJ hZ' hgrid
      hpb ?_ ha0 hblk (min_le_left _ _) (min_le_right _ _) hμ (hX3 n hnB) hνJ hCb hCbx)
    rw [ite_eq_left rfl]
    exact baseClauses_mono hcl hCbase hJ0.le
  · -- level `j ≥ 1`
    have h1 := hF M hMF c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n E 𝒢 hdat0
    have h2 := hFX M hMFX c hc hdeg Ω mΩ P ℱ W hW j hj hIH Λ n E 𝒢 hdat0
    dsimp only at h1 h2 ⊢
    rw [ite_eq_right hj.ne', ite_eq_right hj.ne']
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ofReal_half_add_half hnD)))
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn hω
    obtain ⟨⟨g, hpb, hcl⟩, ⟨g', hpb', hblk⟩⟩ := hn
    have hH := QD.Lib.M8Stretch.isHermitian_hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω
    have hgg : g = g' := QD.Lib.PositiveUnique.positiveBranch_unique hM0 hH hcf0 hdeg hs0 hpb hpb'
    subst hgg
    set Jm := lengthJ M p.B (j - 1) with hJmdef
    obtain ⟨-, hJm1, -, -, hJm1a, -, hJm1b, -⟩ := hJ (j - 1)
    obtain ⟨-, -, -, -, hJa, hJb, -⟩ := hJ j
    obtain ⟨-, -, -, -, -, -, hJmc, -⟩ := hJ' (j - 1)
    obtain ⟨-, -, -, -, -, -, -, hJc⟩ := hJ' j
    have hx1 : 0 ≤ Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (one_pos.trans hJm1).le _) (Real.rpow_nonneg hJ0.le _)
    have hx2 : 0 ≤ Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (one_pos.trans hJm1).le _) (Real.rpow_nonneg hJ0.le _)
    have he0 : 0 < errorBoundE M p.B Ce p.γ₃ (j - 1) + Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) := by
      have h3 := two_rpow_le_errorBoundE hp hCe M (j - 1)
      have h4 : -(|Cfull| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ))) ≤ Cfull * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) := by
        rw [neg_le, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs Cfull) hx2
      have h5 : |Cfull| * (Jm ^ (-0.1 : ℝ) + J ^ (-0.2 : ℝ)) = |Cfull| * Jm ^ (-0.1 : ℝ) + |Cfull| * J ^ (-0.2 : ℝ) :=
        mul_add _ _ _
      have hMp : 0 < (M : ℝ) ^ (-Numbers.initialErrorExp) := Real.rpow_pos_of_pos (by exact_mod_cast hM0) _
      linarith
    have ha : errorBoundA M p.B Ca (j - 1) + Cev * (Jm ^ (-0.1 : ℝ) + J ^ (-0.0001 : ℝ)) ≤ c₀ := by
      have h3 := hEA (j - 1)
      have h4 := mul_le_abs_mul (C := Cev) hx1
      rw [mul_add] at h4
      linarith
    refine hω (hev J hJ₀' hJ1.le hcube hc hdeg hM0 hH
      (QD.Lib.RangeOne.isRangeOne_sum_direction (walkMatrix c Λ) _) p 𝒢 Z j hCpr0 hq0' hqMid hEA' hη0 hηJ hZ' hgrid
      hpb ?_ ha hblk (min_le_left _ _) (min_le_right _ _) hμ (hX3 n hnB) hνJ hCb hCfx)
    rw [ite_eq_right hj.ne']
    have h1 := mul_le_mul_of_nonneg_right hCfull hx1
    have h2 := mul_le_mul_of_nonneg_right hCfull hx2
    exact fullClauses_mono hcl (by linarith) he0 (by linarith) hCfull hJ0.le

/-- **Claim `M9EventClaim`** (`QD.M9EventClaim.Stmt`), §14.15, from its inputs. -/
theorem proof : QD.Endnorm.Stmt → QD.M1Recover.Stmt → QD.M9Base.Stmt → QD.M9Change.Stmt → QD.M9Full.Stmt →
    QD.Paramchange.Stmt → QD.M9BaseextraClaim.Stmt → QD.M9ChangeformsClaim.Stmt → QD.M9FullextraClaim.Stmt →
    QD.M9EventClaim.Stmt := fun hEN hMR hBase hCh hFull hPC hBX hCF hFX =>
  of_extras hEN hBase hFull hPC hCF hFX (baseExtra_of hBX hBase hCh hMR)

end QD.M9EventClaim
