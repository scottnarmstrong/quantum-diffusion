module

public import QD.Proofs.Rowslattice.AsmPreds
public import QD.Proofs.Rowslattice.CoreBad
public import QD.Proofs.Rowslattice.AsmTools
public import QD.Proofs.Rowslattice.Numerics
public import QD.Statements.M13.RowsEventConfClaim
public import QD.Statements.M13.RowsTestConfClaim
public import QD.Proofs.Rowslattice.CubeResp
public import QD.Proofs.Rowslattice.CubeInputs
public import QD.Proofs.Rowslattice.CubeEventLists
public import QD.Proofs.Rowslattice.CutDecay
public import QD.Statements.M13.RowsInitial
public import QD.Statements.M13.RowsLeading
public import QD.Statements.M10.PBoundary
public import QD.Statements.M10.PCut
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.M12.PResponse
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M13.LagEventClaim
public import QD.Statements.M13.Rowslattice
public import QD.Lib.CubeCentred
public import QD.Lib.LevelGrid
public import QD.Lib.TestOfReal
public import QD.Lib.M6Path
public import QD.Lib.RangeOne
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.BoundaryLevels
public import QD.Lib.FContinuationShared
public import QD.Lib.ExponentTools

/-!
# Proposition 18.2: the assembly (step 4)

`of_conf` proves `QD.Rowslattice.Stmt` from the inputs, with the confidence claims
`QD.RowsEventConfClaim.Stmt`, `QD.RowsTestConfClaim.Stmt`. The
prefixes of the inputs are combined (`Pre.and`), the exponents `c_D, ν` are the minima of those of Proposition 17.1,
Proposition 17.2 and
x.lag-event, and "with high probability" is `holdsWHP_of_core`: the lag assertion of x.lag-event at `l = 0`, and at every scale
the set `T` of `level_assertion_final` with the sectionwise data `CoreAt` (`coreAt_of_events`, `mem_T_at`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ComplexOrder

namespace QD.Rowslattice

/-- **Proposition 18.2 from the inputs and the confidence claims.** -/
theorem of_conf (hEv : QD.RowsEventConfClaim.Stmt) (hTest : QD.RowsTestConfClaim.Stmt) (hInit : QD.RowsInitial.Stmt)
    (hLead : QD.RowsLeading.Stmt) (hBd : QD.PBoundary.Stmt) (hCut : QD.PCut.Stmt) (hHomog : QD.PHomog.Stmt) (hLim : QD.PLimit.Stmt)
    (hResp : QD.PResponse.Stmt) (hLev : QD.ExistLevel.Stmt) (hLag : QD.LagEventClaim.Stmt)
    (hCont : QD.RowsContinuumClaim.Stmt) : QD.Rowslattice.Stmt := by
  intro μc cstar Rdep hadm a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨hprob, hcs0, hcs1, -, -, -, hell⟩ := id hadm
  rcases hab₀.lt_or_eq with hlt | heq
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, fun p _ _ _ _ _ _ _ Cemp _ _ _ _ =>
      ⟨1, 1, one_pos, one_pos, fun ν₁ ν₂ σ β _ _ _ a b ha hab hb => ?_⟩⟩
    exact absurd (ha.trans (hab.trans_lt hb)) (by rw [heq]; exact lt_irrefl _)
  set m := (a₀ + b₀) / 2 with hm
  have ha₀m : a₀ < m := by rw [hm]; linarith only [hlt]
  have hmb₀ : m < b₀ := by rw [hm]; linarith only [hlt]
  -- the prefixes of the inputs
  obtain ⟨Cpr₀, Cbulk₀, hE1⟩ := hEv a₀ b₀ ha₀ hab₀ hb₀ cstar hcs0 hcs1
  have P1 := hE1 (max Cpr₀ 1) (max Cbulk₀ 0) (le_max_left _ _) (le_max_left _ _)
  have P2 := hTest cstar hcs0 hcs1 a₀ b₀ ha₀ hab₀ hb₀
  have P3 := hInit cstar hcs0 hcs1 a₀ b₀ ha₀ hab₀ hb₀
  have P4 := hLead μc cstar Rdep hadm a₀ b₀ ha₀ hab₀ hb₀
  have P5 := hBd cstar hcs0 hcs1 a₀ m m b₀ ha₀ ha₀m le_rfl hmb₀ hb₀
  have P6 := hResp cstar hcs0 hcs1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₇, γ₇, h7a, h7b, C7, q7, m7, H7⟩ := hLim cstar hcs0 hcs1 a₀ b₀ ha₀ hab₀ hb₀
  have P7 : Pre _ := ⟨ν₇, γ₇, h7a, h7b, C7, q7, m7,
    fun p hp e1 e2 e3 e4 e5 e6 Cemp f1 f2 f3 f4 => (H7 p hp e1 e2 e3 e4 e5 e6 Cemp f1 f2 f3 f4 μc Rdep hadm).1⟩
  have P8 := hHomog cstar hcs0 hcs1 a₀ b₀ ha₀ hab₀ hb₀
  have P9 := hLag μc cstar Rdep hadm a₀ b₀ ha₀ hab₀ hb₀
  have P10 := hCont.2.1 μc cstar Rdep hadm a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨ν₀max, γ₂max, hν₀max, hγ₂max, Cemp₀, qStar₀, m₀, H⟩ := Pre.and P1 (Pre.and P2 (Pre.and P3 (Pre.and P4
    (Pre.and P5 (Pre.and P6 (Pre.and P7 (Pre.and P8 (Pre.and P9 P10))))))))
  refine ⟨ν₀max, γ₂max, hν₀max, hγ₂max, Cemp₀, qStar₀, m₀,
    fun p hp hq1 hq2 hq3 hq4 hpν hpγ Cemp hC1 hC2 hC3 hC4 => ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := H p hp hq1 hq2 hq3 hq4 hpν hpγ Cemp hC1 hC2 hC3 hC4
  obtain ⟨qN, hqN⟩ := hq1
  obtain ⟨q₀N, hq₀N⟩ := hq3
  have hB1000 := thousand_le_B hp
  have hB1 : 1 < p.B := by linarith only [hB1000]
  have hB0 : 0 < p.B := by linarith only [hB1000]
  -- x.rows-event: the constants `κ`
  obtain ⟨CG₀, hE2⟩ := q1 qN q₀N hqN.symm hq₀N.symm
  obtain ⟨Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh, μ₀, hμ₀, hE3⟩ := hE2 CG₀ le_rfl
  obtain ⟨Ca, Ce, hE4⟩ := hE3 67 confD (by norm_num [confD])
  set κ : M13.RowsConstants := ⟨max Cpr₀ 1, Cemp, CG₀, Ca, Ce, qN, q₀N, Cd, further, q₁, Cprop, Cdist, δ, M₁, Cm, Csh⟩
    with hκ
  have hκ1 : 1 ≤ κ.Cpr := le_max_right _ _
  -- the exponents of Proposition 17.1, Proposition 17.2 and x.lag-event
  obtain ⟨cR, hcR, νR, hνR, hR1⟩ := q6 μc Rdep hadm
  obtain ⟨Cl, cl, α, hcl, hα, M₀l, hlimM⟩ := q7
  obtain ⟨cL, νL, hcL, hνL, hL1⟩ := q9
  refine ⟨min (min cR cl) cL, min νR νL, lt_min (lt_min hcR hcl) hcL, lt_min hνR hνL,
    fun ν₁ ν₂ σ β hrow hpow hbeta a b ha hab hb Csupp k hCs hk Lf hLf => ?_⟩
  set cD := min (min cR cl) cL with hcD
  set ν := min νR νL with hν
  have hcD0 : 0 < cD := lt_min (lt_min hcR hcl) hcL
  have hν0 : 0 < ν := lt_min hνR hνL
  have hν₁ : 0 < ν₁ := hrow.2.2.1
  have hν₂ : 0 < ν₂ := hrow.1
  have h2ν : 2 * ν₁ ≤ ν := hrow.2.2.2.1
  have h4 : 2 * ν₁ < 0.005 := hrow.2.2.2.2.1
  have hν₁1 : ν₁ ≤ 1 := by norm_num at h4; linarith only [h4]
  have hLagW := hL1 ν₁ ν₂ σ β (QD.Lib.ExponentTools.rowExponents_mono hrow (min_le_right _ _) (min_le_right _ _))
    hpow hbeta a b ha hab hb
    Csupp 0 hCs
  obtain ⟨CR, hR2⟩ := hR1 ν hν0 (min_le_left _ _)
  obtain ⟨M₀R, CDR, hR3⟩ := hR2 0 confD (by norm_num [confD])
  -- Proposition 16.1, x.rows-continuum (2) and (4)
  obtain ⟨Ch, hH1⟩ := q8
  obtain ⟨M₀h, hH2⟩ := hH1 Rdep
  obtain ⟨lo, hi, hlo, hlohi, M₀c, hC2⟩ := q10
  obtain ⟨CK, hCK⟩ := cont4_of_stmt hCont hlo hlohi hν₁
  -- Lemma 18.6, Lemma 18.3, Lemma 18.7, and the event of x.rows-event
  obtain ⟨CT, μT, M₀T, hCT, hμT, hTst⟩ := q2 cD ν ν₁ ν₂ hcD0 hν0 hrow (max 67 k) confD (by norm_num [confD]) a b ha hab hb
    κ rfl hqN.symm hq₀N.symm hκ1
  obtain ⟨CI, μI, M₀I, hCI, hμI, hI⟩ := q3 a b ha hab hb κ rfl hqN.symm hq₀N.symm hκ1
  obtain ⟨CLd, μLd, M₀Ld, hCLd, hμLd, hLd⟩ := q4 cD ν ν₁ ν₂ hcD0 hν0 hrow CT (max CR 1) cR hCT
    (lt_of_lt_of_le one_pos (le_max_right _ _)) ((min_le_left _ _).trans (min_le_left _ _)) a b ha hab hb κ rfl hqN.symm
    hq₀N.symm hκ1
  set μ := min (min μ₀ μT) (min μI μLd) with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hμ₀ hμT) (lt_min hμI hμLd)
  obtain ⟨M₀E, CE, hE5⟩ := hE4 μ hμ0 ((min_le_left _ _).trans (min_le_left _ _))
  -- Proposition 15.2 at `D = 1400 B`, Proposition 15.1
  obtain ⟨Cδ, Ccut, ccut, hCcut, hccut, hB2⟩ := q5
  obtain ⟨M₀b, CDb, Cb, hB3⟩ := hB2 (1400 * p.B) (by positivity)
  obtain ⟨Cc, cc, hCc, hcc, CDc, hCut'⟩ := hCut
  -- the lag assertion of x.lag-event at `l = 0`
  set LagP : ∀ M : ℕ, ℕ → Cond → Mat M → Prop := fun M r _ H =>
    ∀ j j₀ : ℕ, IsLevelOf M p.B r j → IsLagIndex p.B β 0 j₀ →
    j₀ < j ∧ lagLength M p.B j j₀ ^ p.ν₀ ≤ lengthJ M p.B j ^ (σ / 10 ^ 5) ∧
      lagLength M p.B j j₀ ^ p.ν₀ ≤ lengthJ M p.B j ^ (ν₂ / 20) ∧
      shellConst (lagLength M p.B j j₀) ^ (3 * (((0 : ℕ) : ℝ) + 2) ^ 3) ≤ lengthJ M p.B j ^ (β / (5 * 10 ^ 6)) ∧
      lengthJ M p.B j ^ (β / (5 * 10 ^ 6)) ≤ (r : ℝ) ^ (β / 10 ^ 9) ∧
      (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ) ∧
      ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, UnboundedSpectral.IsBorelCalculus (hamOp H).closure Φ →
      ∀ E ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
        ∃ Bxx Bxy Byx : Matrix (Fin M) (Fin M) ℂ,
          IsBoundaryBlock Φ E x x Bxx ∧ IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
          ((2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ) - (((lagLength M p.B j j₀ ^ (-p.ν₀) / 4 : ℝ) : ℂ) • 1)).PosSemidef ∧
          ((((3 * lagLength M p.B j j₀ ^ p.ν₀ : ℝ) : ℂ) • 1) - (2 * Complex.I)⁻¹ • (Bxx - Bxxᴴ)).PosSemidef ∧
          matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)) ≤ 3 * lagLength M p.B j j₀ ^ p.ν₀ with hLagP
  have hLagW' : HoldsWHP (fun M _ _ P c' H => IsProbabilityMeasure P ∧ P.map c' = μc ∧
      IsConditionalHamiltonian M P c' H) LagP := hLagW
  have := hprob
  obtain ⟨M₀L, hLW⟩ := id hLagW'
  obtain ⟨Mh, hMh⟩ := exists_nat_rpow_neg_le Ch (s := 0.38) (by norm_num)
  refine holdsWHP_of_core hLagW' ⟨max (max (max M₀E M₀T) (max M₀I M₀Ld)) (max (max M₀R M₀b)
    (max (max M₀h M₀c) (max (max M₀l M₀L) (max Mh 1)))), fun M hM => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hME, hMT⟩, hMI, hMLd⟩, ⟨hMR, hMb⟩, ⟨hMh', hMc⟩, ⟨hMl, hML⟩, hMh2, hM1⟩ := hM
  obtain ⟨CL, hCL⟩ := hLW M hML
  obtain ⟨aM, ρM, hlimE, -, hlimit, -, hen, KH, hKH⟩ := hlimM M hMl
  have hIab : ∀ E ∈ Set.Icc a b, E ∈ Set.Icc a₀ b₀ := fun E hE => ⟨by linarith only [hE.1, ha], by linarith only [hE.2, hb]⟩
  have hEsym : ∀ E ∈ Set.Icc a b, E ∈ intervalSym (Set.Icc a₀ b₀) := fun E hE =>
    QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha₀ hb₀ (hIab E hE)
  obtain ⟨ahom, hahom⟩ := QD.Lib.AhomExistence.exists_isHomogenizedMatrix (QD.Lib.AhomEnergy.condBounds hcs0 hell)
  have hρ : ∀ E ∈ Set.Icc a b, 1 / 2 ≤ ρM E := fun E hE => half_le_of_coeffLimit (hlimE E (hIab E hE))
    (fun j sol hsol A hA => by
      obtain ⟨-, -, hah⟩ := (hH2 μc hadm M hMh' E (hEsym E hE) j sol hsol).2.2.1 A hA
      have k := ((hah ahom hahom).1).trans (hMh M hMh2)
      have k0 : 0 ≤ matOpNorm (A - ahom) := by unfold matOpNorm; exact norm_nonneg _
      have k1 := neg_abs_le (massJ (inputLaw μc) sol E (lengthJ M p.B j) - 1)
      linarith only [k, k0, k1])
  set Ka := matOpNorm (aM a) + |KH| * (b - a) ^ α with hKa
  have hKa' : ∀ E ∈ Set.Icc a b, matOpNorm (aM E) ≤ Ka := fun E hE => by
    have k1 := QD.Lib.RandomLocalCore.matOpNorm_add_le_re (aM E - aM a) (aM a)
    rw [sub_add_cancel] at k1
    have k2 := hKH E (hIab E hE) a (hIab a ⟨le_rfl, hab⟩)
    have k3 : 0 ≤ |ρM E - ρM a| := abs_nonneg _
    have k4 : |E - a| ^ α ≤ (b - a) ^ α := Real.rpow_le_rpow (abs_nonneg _)
      (by rw [abs_of_nonneg (by linarith only [hE.1])]; linarith only [hE.2]) hα.le
    have k5 : KH * |E - a| ^ α ≤ |KH| * (b - a) ^ α :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (mul_le_mul_of_nonneg_left k4 (abs_nonneg _))
    linarith only [k1, k2, k3, k5]
  -- the thresholds of the scale
  set Kbig := max (2 * numConst M Cδ CK Cl Ka (min (4 - a ^ 2) (4 - b ^ 2))) (meshBig CI CLd CK Cδ) with hKbig
  have hd : 0 < min (a - a₀) (b₀ - b) := lt_min (by linarith only [ha]) (by linarith only [hb])
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (eventually_large_J (K := Kbig) hν₁ hν₂ h4 hd)
  obtain ⟨Rc, hRc⟩ := Filter.eventually_atTop.1 (eventually_cut_le' Cc cc (CDc 1) hCc.le hcc)
  set Ctot := 6 * max CDR 0 + |CL| + (6 * (max CE 0 + CT) + 1 + (2 * Csupp + 3) ^ 3 * |CDb|) with hCtot
  refine ⟨max (max (max (lengthJ M p.B 0 ^ (200 : ℝ)) (max X₀ 2 ^ (200 * p.B))) (max Rc (6 * Csupp + 13)))
    (max (max CL 2) Ctot), fun Ω₁ mΩ₁ P₁ ℱ₁ W₁ ℱ hW₁ hW hX r hr => ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨⟨⟨hr0, hrX⟩, hrc, hroom⟩, ⟨hrL, hr2⟩, hrC⟩ := hr
  have hr1 : (1 : ℝ) ≤ r := by linarith only [hr2]
  have hrpos : (0 : ℝ) < r := by linarith only [hr2]
  -- the level, the lag, the cube and its grid
  obtain ⟨j, hj, hjuniq⟩ := hLev M p.B hM1 hB1 r hr0
  set J := lengthJ M p.B j with hJdef
  have hXJ : max X₀ 2 < J := lt_lengthJ_of_level hB0 (by positivity) hj hrX
  obtain ⟨hJ2, hJν, hJK, hJA, hJd⟩ := hX₀ J ((le_max_left _ _).trans hXJ.le)
  have hJ1 : 1 ≤ J := by linarith only [hJ2]
  have hJ0 : 0 < J := by linarith only [hJ2]
  obtain ⟨hsmall, hJr2, hrη⟩ := scale_small hJ2 hν₁1 hj.1
  obtain ⟨hn₁, hnJ, hnr, hn₂⟩ := scale_cube hJ2 hν₁1 hj.1 hj.2 hB1000
  have hν₂s : ν₂ ≤ 1 / 1000 := by
    have := hrow.2.1.trans_le (min_le_right _ _); norm_num at this ⊢; linarith only [this]
  have h20 : 20 * ν₁ < ν₂ / 10 := hrow.2.2.2.2.2
  obtain ⟨hLL, hsb⟩ := scale_times (ν₁ := ν₁) (ν₂ := ν₂) hJ2 (by linarith only [hν₂s]) (by linarith only [h20, hν₁]) hj.1
  obtain ⟨j₀, hj₀⟩ := exists_isLagIndex hB1 hbeta.1 0
  set n := ⌈(r : ℝ) ^ 4⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨Λ, hΛ⟩ := QD.Lib.CubeCentred.exists_centred 0 n
  obtain ⟨a', rfl, -⟩ := id hΛ
  have : Nonempty (cube a' n) := QD.Lib.FContinuationShared.nonempty_of_cube ⟨a', rfl⟩ hn1
  have hell0 : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have helln : ellOf J ≤ n := by
    refine Nat.ceil_mono ?_
    have k1 : J ^ Numbers.cellExp ≤ J := by
      simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num [Numbers.cellExp] : Numbers.cellExp ≤ 1)
    have k2 : J ≤ r := (Real.self_le_rpow_of_one_le hJ1 (by norm_num)).trans hj.1
    exact k1.trans (k2.trans (le_self_pow₀ hr1 (by norm_num)))
  obtain ⟨𝒢, h𝒢⟩ := QD.Lib.LevelGrid.exists_isGridOfLevel a' hell0 helln
  have hlagJ := lagLength M p.B j j₀
  set T := goodSet M (meshQ r J ν₁ (energyMesh a b r) (siteBall (Csupp * r)) (siteBall (r * J ^ ν₁)) (Lf M r)
    (dofOf μc M J)) ((r ^ 2)⁻¹) (etaOf J) (J ^ (-(ν₂ / 10)) / 2) a b (|Cδ| * J ^ (-(1 / 4 : ℝ)))
    (siteBall (Csupp * r)) with hT
  refine ⟨T, ?_, fun cf h hTh hLh => ⟨hTh.1.exists_calculus, fun Φ hΦ j' hj' => ?_⟩⟩
  swap
  · have hjj : j' = j := hjuniq j' hj'
    subst hjj
    obtain ⟨-, -, hLJ, -, -, -, hLΦ⟩ := hLh _ j₀ hj hj₀
    exact level_assertion_final hTh hj hJ1 hJν ((le_max_left _ _).trans hJK) hrow
      ((min_le_left _ _).trans (min_le_right _ _)) (by linarith only [ha, ha₀]) hab (by linarith only [hb, hb₀]) hΦ (hLf M r _ hj).2
      (fun f h1 h2 h3 => hCK J hJ1 f h1 h2 h3) (fun E hE => hlimE E (hIab E hE))
      (fun E hE j sol A hs hA => hlimit E (hIab E hE) j sol A hs hA)
      (fun E hE E' hE' j => hen E (hIab E hE) E' (hIab E' hE') j)
      (fun E hE sol hsol D hD => hC2 M hMc _ E (hIab E hE) sol hsol D hD) hρ hKa'
      (fun E hE x y hx hy => by
        obtain ⟨Bxx, Bxy, Byx, -, h2, h3, -, -, h6⟩ := hLΦ Φ hΦ E hE x y hx hy
        exact ⟨Bxy, Byx, h2, h3, h6.trans (by linarith only [hLJ])⟩)
  -- the data of the mesh
  set Aof : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun E =>
    Classical.epsilon fun A => IsCoeffMatrixJ (inputLaw μc) (solOf M J E) E J A with hAofdef
  have hAof : ∀ E ∈ Set.Icc a b, IsCoeffMatrixJ (inputLaw μc) (solOf M J E) E J (Aof E) := fun E hE =>
    Classical.epsilon_spec (hH2 μc hadm M hMh' E (hEsym E hE) j (solOf M J E) (solOf_spec M J E)).2.1
  have hEab : ∀ E ∈ energyMesh a b r, E ∈ Set.Icc a b := fun E hE => mem_Icc_of_mem_grid hab (by positivity) hE
  have hJ10 : J ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hlen : ∀ E, ((meshList r J ν₁ E).length : ℝ) ≤ (r : ℝ) ^ 67 := fun E =>
    length_meshList_le hr2 hJ1 hν₁ (hsmall.trans hJ10)
  have hlen' : ∀ E, ((meshList r J ν₁ E).length : ℝ) ≤ (r : ℝ) ^ (max 67 k) := fun E =>
    (hlen E).trans (pow_le_pow_right₀ hr1 (le_max_left _ _))
  have hmin := min_le_left (a - a₀) (b₀ - b)
  have hmin' := min_le_right (a - a₀) (b₀ - b)
  have hentries : ∀ E ∈ Set.Icc a b, ∀ e ∈ meshList r J ν₁ E, M13.IsRowsEntry J E r ν₁ n e.1 e.2.1 e.2.2 ∧
      IsDatumAtLevel (Set.Icc a₀ b₀) M p.B (max Cbulk₀ 0) j (cube a' n) n e.1 𝒢 (if e.2.1 = 0 then [] else e.2.2) :=
    fun E hE => meshList_entries_ok ha₀ hb₀ (le_max_right _ _) ⟨a', rfl⟩ hn1 hn₁ hn₂ hnJ h𝒢 hE (by linarith only [hsmall, hJd, hmin])
      (by linarith only [hsmall, hJd, hmin']) hr1 hJ1 hν₁ hsmall hnr hJA
  have hTaJ : ∀ E, ∀ sa ∈ taSet r J ν₂ (meshList r J ν₁ E), timeOf J ≤ sa := fun E sa hs =>
    timeOf_le_of_mem_taSet hLL hs
  have hHs : ∀ cf ω, ∀ s, (hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω).IsHermitian ∧
      IsRangeOne (hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω) := fun cf ω s =>
    ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩
  have hLfJ := (hLf M r j hj).2
  have hLflen : ((Lf M r).length : ℝ) ≤ (r : ℝ) ^ (max 67 k) :=
    (hLf M r j hj).1.trans (pow_le_pow_right₀ hr1 (le_max_right _ _))
  have hνJ : J ^ ν₁ ≤ J ^ ν := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith only [h2ν, hν₁])
  have hνm : J ^ (-ν) ≤ J ^ (-ν₁) := Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith only [h2ν, hν₁])
  have h2J : 2 * J ^ ν₁ ≤ J ^ ν := by
    have e : J ^ (2 * ν₁) = J ^ ν₁ * J ^ ν₁ := by rw [← Real.rpow_add hJ0]; ring_nf
    have k := Real.rpow_le_rpow_of_exponent_le hJ1 h2ν
    have k2 := mul_le_mul_of_nonneg_left hJν (Real.rpow_nonneg hJ0.le ν₁)
    linarith only [e, k, k2]
  have hLfT : ∀ f ∈ Lf M r, IsTestFunctionWithin (J ^ ν) (fun x => (f x : ℂ)) := fun f hf =>
    QD.Lib.TestOfReal.isTestFunctionWithin_ofReal (hLfJ f hf).1
      ((hLfJ f hf).2.1.trans (Metric.closedBall_subset_closedBall hνJ)) (fun i hi u => ((hLfJ f hf).2.2 i hi u).trans hνJ)
  have hDof : ∀ E ∈ Set.Icc a b, (dofOf μc M J E).IsSymm ∧ IsLoewnerBetween lo hi (dofOf μc M J E) := fun E hE =>
    ⟨isSymm_of_isDiffusionMatrixJ (isDiffusionMatrixJ_dofOf (hlimE E (hIab E hE)) j),
      hC2 M hMc j E (hIab E hE) _ (solOf_spec _ _ _) _ (isDiffusionMatrixJ_dofOf (hlimE E (hIab E hE)) j)⟩
  have hr3 : 0 ≤ (r : ℝ) ^ (-3 : ℝ) := Real.rpow_nonneg hrpos.le _
  refine coreAt_of_events (CR := max CDR 0) (aL := |CL| * (r : ℝ) ^ (-3 : ℝ)) (Ce := max CE 0) (Ct := CT)
    (bG := (n : ℝ) ^ (-(1 : ℝ))) (bB := |CDb| * J ^ (-(1400 * p.B)))
    (measurableSet_goodSet_meshQ hr1 hJ1 hν₁ (Real.rpow_pos_of_pos hJ0 _)) hab (by linarith only [ha, hb, ha₀, hb₀]) hr1
    (fun cf => (∀ x j, cstar ≤ cf x j) ∧ ∀ x, cf.degree x ≤ 1 / 2) hell
    (fun E pt => M13.RowsResponseEvent p (max CR 1) cR ν₁ (Aof E) (massJ (inputLaw μc) (solOf M J E) E J) pt.1 M j
      (cube a' n) r E (meshList r J ν₁ E) (Lf M r)
      (fun s => hermitianBM (walkMatrix pt.1 (cube a' n)) (fun i t ω => W₁ i t ω.2) s pt))
    (fun pt => LagP M r pt.1 (latticeBM pt.1 W₁ 1 pt.2))
    (fun cf E ω => M13.RowsEvent p κ μ cf M j (cube a' n) n 𝒢 (meshList r J ν₁ E) (taSet r J ν₂ (meshList r J ν₁ E))
      (fun s => hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω))
    (fun cf E ω => M13.RowsTestEvent p CT ν₁ ν₂ cf M j (cube a' n) r E (meshList r J ν₁ E) (Lf M r)
      (fun s => hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω))
    (fun cf ω => QD.Lib.ResolventLimit.Good (latticeBM cf W₁ 1 ω) ∧
      CutVecOk (latticeBM cf W₁ 1 ω) (hermitianBM (walkMatrix cf (cube a' n)) W₁ 1 ω) Cc cc n (cutBound (CDc 1) n M))
    (siteBall (Csupp * r))
    (fun cf x ω => CompOk (latticeBM cf W₁ 1 ω) a₀ b₀ (etaOf J) (|Cδ| * J ^ (-(1 / 4 : ℝ))) x)
    (le_max_right _ _) (by positivity) (le_max_right _ _) hCT.le (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- Proposition 17.1 on the product
    intro E hE
    have hE' := hEab E hE
    have hb := hR3 M hMR E (hIab E hE') j r a' hj.1 hj.2.le hΛ (solOf M J E) (solOf_spec M J E) (Aof E) (hAof E hE')
      ∅ (by simp) (by simp) (Cond × Ω₁) _ (μc.prod P₁) ℱ (fun i t ω => W₁ i t ω.2) Prod.fst hW hX
      (isConditionalHamiltonian_prod hW₁ μc).2.1
    refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hrpos.le _))))
    intro pt hpt hev
    exact hpt (rowsResponseEvent_of hrpos hJ1 h2J hνm hνJ (fun e he hη => (meshList_pos hr1 hJ1 hν₁ he hη).2.2) hLfT
      fun g hg z₁ z₂ hz f₁ f₂ h1 h2 => by
        have k := (hev.2 g hg).1 z₁ z₂ hz f₁ f₂ h1 h2
        have hm : CR * J ^ (-cR) ≤ max CR 1 * J ^ (-cR) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0.le _)
        exact ⟨fun hM ubar hu => ⟨(k.1 hM ubar hu).1.trans hm, (k.1 hM ubar hu).2.trans hm⟩,
          fun hE => ⟨(k.2 hE).1.trans hm, (k.2 hE).2.trans hm⟩⟩)
  · -- x.lag-event on the product
    exact (hCL (Cond × Ω₁) (μc.prod P₁) Prod.fst (fun pt => latticeBM pt.1 W₁ 1 pt.2)
      (isConditionalHamiltonian_prod hW₁ μc) r hrL).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hr3))
  · -- x.rows-event (confidence claim)
    intro cf hcf E hE
    exact (hE5 M hME cf hcf.1 hcf.2 j r hj ν₁ hν₁ (cube a' n) ⟨a', rfl⟩ 𝒢 E (meshList r J ν₁ E)
      (taSet r J ν₂ (meshList r J ν₁ E)) (hlen E) ((card_taSet_le _ _ _ _).trans (hlen E)) (hTaJ E)
      (hentries E (hEab E hE)) Ω₁ _ P₁ ℱ₁ W₁ hW₁).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hrpos.le _)))
  · -- Lemma 18.6 (confidence claim)
    intro cf hcf E hE
    exact hTst μ hμ0 ((min_le_left _ _).trans (min_le_right _ _)) M hMT cf hcf.1 hcf.2 j r hj (cube a' n) ⟨a', rfl⟩ 𝒢 E
      (hEab E hE) (meshList r J ν₁ E) (taSet r J ν₂ (meshList r J ν₁ E)) (real_mem_meshList _ _ _ _)
      (fun e he => (hentries E (hEab E hE) e he).1) (hlen' E) (lastTime_mem_taSet_meshList _ _ _ _ _) (Lf M r) hLflen
      hLfJ Ω₁ _ P₁ ℱ₁ W₁ hW₁
  · -- Proposition 15.1
    intro cf hcf
    have hc := hCut' cstar hcs0 hcs1 cf hcf.1 hcf.2 M hM1 Ω₁ _ P₁ ℱ₁ W₁ hW₁
    exact measure_not_le_of_ae hc.2.1 (hc.2.2 1 one_pos n (cube a' n) hn1 ⟨a', rfl⟩)
      (fun ω hx hy => ⟨good_latticeBM cf W₁ ω hx.2, fun Φ hΦ E η R h1 h2 h3 ψ hψ => hy.2.2 Φ hΦ E η R h1 h2 h3 ψ hψ⟩)
  · -- Proposition 15.2 at the sources
    intro cf hcf x _
    have hb := hB3 M hMb cf hcf.1 hcf.2 Ω₁ _ P₁ ℱ₁ W₁ hW₁ j x
    refine (measure_mono ?_).trans (hb.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _))))
    intro ω hω hev
    exact hω fun Φ hΦ E hE y η h1 h2 => (((hev.2 Φ hΦ).2.1 E hE y).2.2.1 η h1 h2).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hJ0.le _))
  · -- the total failure
    have e1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (r : ℝ) ^ (-3 : ℝ) := by
      have hn4 : (r : ℝ) ^ 4 ≤ n := Nat.le_ceil _
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one, Real.rpow_neg hrpos.le,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hr1 (by norm_num)).trans hn4)
    have e2 := boundary_sum_le (CD := CDb) hCs hr1 hJ1 hj.2
    have key : 6 * max CDR 0 * (r : ℝ) ^ (-3 : ℝ) + |CL| * (r : ℝ) ^ (-3 : ℝ) + (6 * (max CE 0 + CT) *
        (r : ℝ) ^ (-3 : ℝ) + (n : ℝ) ^ (-(1 : ℝ)) + ((siteBall (Csupp * r)).card : ℝ) * (|CDb| * J ^ (-(1400 * p.B)))) ≤
        Ctot * (r : ℝ) ^ (-3 : ℝ) := by
      calc _ ≤ 6 * max CDR 0 * (r : ℝ) ^ (-3 : ℝ) + |CL| * (r : ℝ) ^ (-3 : ℝ) + (6 * (max CE 0 + CT) *
            (r : ℝ) ^ (-3 : ℝ) + (r : ℝ) ^ (-3 : ℝ) + (2 * Csupp + 3) ^ 3 * |CDb| * (r : ℝ) ^ (-3 : ℝ)) := by
            linarith only [e1, e2]
        _ = Ctot * (r : ℝ) ^ (-3 : ℝ) := by rw [hCtot]; ring
    exact key.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr3)
  · -- the realization lies in `T`
    intro cf ω hcf hRsAll hLgω hEvTe hGω hBdAll
    obtain ⟨-, -, hLJ, -, -, -, hLΦ⟩ := hLgω j j₀ hj hj₀
    have hL0 : 0 < lagLength M p.B j j₀ :=
      lt_of_lt_of_le one_pos ((QD.Lib.BoundaryLevels.lengthJ_mono hB1.le).2 _)
    have hRsAll' : ∀ E ∈ energyMesh a b r, M13.RowsResponseEvent p (max CR 1) cR ν₁ (Aof E)
        (massJ (inputLaw μc) (solOf M J E) E J) cf M j (cube a' n) r E (meshList r J ν₁ E) (Lf M r)
        (fun s => hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω) := hRsAll
    refine mem_T_at hΛ hGω.1 (Hs := fun s => hermitianBM (walkMatrix cf (cube a' n)) W₁ s ω)
      (QD.Lib.M6Path.isHermitian_input _ _) (S := walkMatrix cf (cube a' n)) hJ2 hj.1 hrow
      hCI.le hCLd.le ((le_max_right _ _).trans hJK) hL0 hLJ hab (cube_room hCs hroom) hLfJ
      (fun η R h1 h2 h3 => hRc r hrc M hM1 η R h1 h2 h3) hDof
      (fun f hf => hCK J hJ1 f (hLfJ f hf).1 (hLfJ f hf).2.1 (hLfJ f hf).2.2)
      (fun E hE e he hη s h1 h2 => branches_of_rowsEvent (hEvTe E hE).1 he hη h1 h2) (fun E hE => ?_) (fun E hE => ?_)
      hGω.2 (fun Φ hΦ x hx E hE y η h1 h2 => hBdAll x hx Φ hΦ E (hIab E hE) y η h1 h2)
      (fun Φ hΦ E hE x hx => by
        obtain ⟨Bxx, -, -, h1, -, -, h4, h5, -⟩ := hLΦ Φ hΦ E hE x x hx hx
        exact ⟨Bxx, h1, h4, h5⟩)
    · have hh := hI μ hμ0 ((min_le_right _ _).trans (min_le_left _ _)) M hMI cf hcf.1 hcf.2 j r hj ν₁ hν₁ (cube a' n)
        ⟨a', rfl⟩ 𝒢 E (hEab E hE) (meshList r J ν₁ E) (taSet r J ν₂ (meshList r J ν₁ E)) (real_mem_meshList _ _ _ _)
        (fun e he => (hentries E (hEab E hE) e he).1) _ (hHs cf ω) (hEvTe E hE).1
      exact ⟨hh.1, fun gE hgE e he hη z hz s h1 h2 g hg x y => ((hh.2 gE hgE).1 e he hη z hz s h1 h2 g hg x y).1⟩
    · exact (hLd μ hμ0 ((min_le_right _ _).trans (min_le_right _ _)) M hMLd cf hcf.1 hcf.2 j r hj (cube a' n)
        ⟨a', rfl⟩ 𝒢 E (hEab E hE) (meshList r J ν₁ E) (taSet r J ν₂ (meshList r J ν₁ E)) (real_mem_meshList _ _ _ _)
        (fun e he => (hentries E (hEab E hE) e he).1) _ (hHs cf ω) (hEvTe E hE).1 (Lf M r) hLfJ
        (lastTime_mem_taSet_meshList _ _ _ _ _) (solOf M J E) (solOf_spec M J E) (Aof E) (hAof E (hEab E hE))
        (hEvTe E hE).2 (hRsAll' E hE)).2 (dofOf μc M J E) (isDiffusionMatrixJ_dofOf (hlimE E (hIab E (hEab E hE))) j)

end QD.Rowslattice
