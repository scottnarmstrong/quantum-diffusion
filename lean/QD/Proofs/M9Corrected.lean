module

public import QD.Statements.M9.M9Corrected
public import QD.Statements.M1.M1Grid
public import QD.Statements.M1.M1Recover
public import QD.Statements.M1.Continuation
public import QD.Statements.M9.M9Selection
public import QD.Statements.M9.M9Smoothing
public import QD.Statements.M9.Induction
public import QD.Statements.M9.M9SelectionremarkClaim
public import QD.Proofs.M9Corrected.Final
public import QD.Proofs.M9Corrected.Strict
public import QD.Proofs.M9Corrected.Interval
public import QD.Proofs.M9Corrected.RealEvent
public import QD.Proofs.M9Corrected.Transpose
public import QD.Proofs.M9Corrected.Bounds
public import QD.Proofs.M9Corrected.Levels
public import QD.Proofs.M9Corrected.Small
public import QD.Proofs.M9Corrected.Large
public import QD.Proofs.M9Corrected.Glue
public import QD.Proofs.M9Corrected.Consts
public import QD.Lib.LevelGrid
public import QD.Lib.LengthLarge
public import QD.Lib.ProfileAnti

/-!
# Lemma 14.16

On a subcube of side `⌈J^{80}⌉`, outside probability `e^{-4Θ_sel} + exp(-J_-^{0.00002})`, a correction chosen at `s_{J_-}`
gives the conclusions of the lemma at `s_J`.

Proof (proof of Lemma 14.16): at `s_{J_-}`, the induction hypothesis at level `j - 1` (one grid of level `j - 1`, no parameters)
gives
regularity with probability `1 - n^{-D₀}`; with its conjugate it is the event of Lemma 14.12, so (14.16) holds
outside probability `n^{-1}` (`RealEvent.real_facts`, `Transpose.regular_transpose`). On both events the strict estimate of
Lemma 14.6 holds (`Strict.strict`), with probability more than `1/4`, and the selection with `u = Θ_sel` gives the
correction, measurable in `H^Λ_{s_{J_-}}`, with the relaxed estimate outside probability `e^{-4Θ_sel}`. The corrected matrix is a
Brownian interval from `s_{J_-}` (`Interval.herm1_interval`), and Proposition 11.1, Proposition 11.6 (`Run.run`) hold outside
probability `2 exp(-J_-^{0.00003}) ≤ exp(-J_-^{0.00002})`; on the complement of both bad events `Final.final` and
`Interval.isSmallCorrection_of` give the conclusions. One smallness constant `T` (`Small`) and the conditions on `J_-`
(`Large`) fix `M₀`.

The inputs Theorem 3.3, Proposition 5.9 and `M9SelectionremarkClaim` are not used: the induction hypothesis is part of the
statement, and the propagation from `J_-` is used with no further family.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Corrected

/-- **Lemma 14.16**, from the inputs it uses. -/
theorem proof_core : QD.M1Grid.Stmt → QD.M1Recover.Stmt → QD.M9Selection.Stmt → QD.M9Smoothing.Stmt →
    QD.Longprofile.Stmt → QD.Propagation.Stmt → QD.M9Corrected.Stmt := by
  intro hMG hMR hSel hSm hL hP a b ha hab hb cstar hc0 hc12
  obtain ⟨hmx0, hmx2, hA2, hA0, hAn, hAA, hK, hv₀, hv₁, hδA⟩ := A_facts ha hab hb
  obtain ⟨CprS, CbulkS, hSel⟩ := hSel _ _ hAn hAA hA2 cstar hc0 hc12
  obtain ⟨CprM, CbulkM, hSm⟩ := hSm a b ha hab hb cstar hc0 hc12
  refine ⟨max (max CprS CprM) 1, max (max CbulkS CbulkM) 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  have hCbulk0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCbulk
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₁, qS₁, m₁, hSel⟩ :=
    hSel Cpr Cbulk ((le_max_left _ _).trans ((le_max_left _ _).trans hCpr))
      ((le_max_left _ _).trans ((le_max_left _ _).trans hCbulk))
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Cemp₂, qS₂, m₂, hSm⟩ :=
    hSm Cpr Cbulk ((le_max_right _ _).trans ((le_max_left _ _).trans hCpr))
      ((le_max_right _ _).trans ((le_max_left _ _).trans hCbulk))
  have hrun := fun (Cemp : ℝ) (h : 0 < Cemp) => run hP hL hc0 hc12 hAn hAA hA2 hCpr1 (by norm_num : (0 : ℝ) < 6) h
  refine ⟨min ν₁ ν₂, min γ₁ γ₂, lt_min hν₁ hν₂, lt_min hγ₁ hγ₂,
    fun ν b' b₃ => max (max (Cemp₁ ν b' b₃) (Cemp₂ ν b' b₃)) 1,
    fun Cemp => max (max (qS₁ Cemp) (qS₂ Cemp))
      (max ((if h : 0 < Cemp then Classical.choose (hrun Cemp h) else 0 : ℕ) : ℝ) (10 ^ 15)),
    fun q => max (m₁ q) (m₂ q), ?_⟩
  intro p hp hqS hpm hq0 hqM hν hγ Cemp hCemp hqs hqsm hm0
  have hCemp1 : 1 ≤ Cemp := (le_max_right _ _).trans hCemp
  have hCemp0 : 0 < Cemp := zero_lt_one.trans_le hCemp1
  obtain ⟨μ₀s, hμ₀s, -, u₀, J₀sel, hSel⟩ := hSel p hp hqS hpm hq0 hqM (hν.trans (min_le_left _ _))
    (hγ.trans (min_le_left _ _)) Cemp ((le_max_left _ _).trans ((le_max_left _ _).trans hCemp))
    ((le_max_left _ _).trans ((le_max_left _ _).trans hqs)) hqsm ((le_max_left _ _).trans hm0)
  obtain ⟨D'₀, ε₀, J₀sm, hε₀, hSm⟩ := hSm p hp hqS hpm hq0 hqM (hν.trans (min_le_right _ _))
    (hγ.trans (min_le_right _ _)) Cemp ((le_max_right _ _).trans ((le_max_left _ _).trans hCemp))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hqs)) hqsm ((le_max_right _ _).trans hm0)
    6 1 (7 + 40 / (4 - ((6 + max |a| |b|) / 4) ^ 2)) 100 le_rfl 1
  have hk15 : (10 : ℝ) ^ 15 ≤ p.qStar := (le_max_right _ _).trans ((le_max_right _ _).trans hqs)
  obtain ⟨k, hk⟩ := hqS
  obtain ⟨kq, hkq⟩ := hq0
  obtain ⟨hB1000, hγ₃, hν0, hν16r, hν100, hν16, hk8, hkq', hq00⟩ := adm_facts hp hk hkq hk15
  have hkR : Classical.choose (hrun Cemp hCemp0) ≤ k := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hqs)
    rw [dite_eq_left hCemp0, hk] at h1
    exact_mod_cast h1
  obtain ⟨Cdist, μ₀r, hCd, hμ₀r, hrs⟩ := Classical.choose_spec (hrun Cemp hCemp0) k hkR hk8 kq hkq'
  obtain ⟨C, hC, δf, M₁, hδf, hrs⟩ := hrs p.ν₀ hν0 hν16r
  obtain ⟨c₀r, Cr, hc₀r, hCr, hreal⟩ := real_facts hMR hc0 hc12 hA2
  obtain ⟨c₀, Cg, hc₀, hCg, hfin⟩ := final hMG hc0 hc12 hA2
  refine ⟨5 + 2 * C + 12 * Cg + Cdist, fun CG => ⟨max D'₀ 1, fun D₀ hD₀ Ca Ce hCe Csel hCsel ε hε q₁ hq₁ => ?_⟩⟩
  obtain ⟨M₀r, J₀r, hrs⟩ := hrs ⌈q₁⌉₊ (Nat.lt_ceil.2 (by exact_mod_cast zero_lt_one.trans_le hq₁))
  obtain ⟨T, hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10⟩ :=
    T_facts hc₀r hCr hε₀ hK hμ₀s hμ₀r (hδf ε hε) hε hCd hc₀
  let v₀ : ℝ := √(4 - ((6 + max |a| |b|) / 4) ^ 2) / 2
  let η : ℝ := v₀ * T / 8
  have hη0 : 0 < η := div_pos (mul_pos hv₀ hT0) (by norm_num)
  have hB1 : (1 : ℝ) ≤ p.B := (by norm_num : (1 : ℝ) ≤ 1000).trans hB1000
  have hB2 : (2 : ℝ) ≤ p.B := (by norm_num : (2 : ℝ) ≤ 1000).trans hB1000
  have hB0 : 0 < p.B := zero_lt_one.trans_le hB1
  have hev1 := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (ev_large (C := C) (u₀ := u₀) (J₁ := J₀sel)
    (J₂ := J₀sm) (J₃ := J₀r) (Cbulk := Cbulk) hν0 hν100 hB0 hη0 hCsel hδA)
  have hev2 := QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB2 Ca hη0
  have hev3 := eventually_errorBoundE_le hB1000 hγ₃ Ce hη0
  have hev4 : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ (-Numbers.sameSignExp) ≤ η :=
    ((tendsto_rpow_neg_atTop (by norm_num [Numbers.sameSignExp])).comp tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds hη0)
  have hev5 := QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0
  have hev6 : ∀ᶠ M : ℕ in atTop, M₀r ≤ M ∧ M₁ ε ≤ M ∧ 1 ≤ M :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀r).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (M₁ ε)).and (eventually_ge_atTop 1))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hev1.and (hev2.and (hev3.and (hev4.and (hev5.and hev6)))))
  refine ⟨M₀, fun M hM c hc hdeg Ω mΩ P ℱ W hW j hj hIH a₀ n hn1 hn2 x hx => ?_⟩
  obtain ⟨hLg, hEA, hEE, hσ, hMν, hMr, hM1r, hM1⟩ := hM₀ M hM
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  intro Λ E hE 𝒢 h𝒢 S J Jm s τ 𝒬 m CorrEv
  -- the sizes at `J_-`
  have hJmdef : lengthJ M p.B i = Jm := rfl
  have hJdef : Jm ^ p.B = J := rfl
  have hLi := hLg i
  rw [hJmdef] at hLi
  obtain ⟨h2, hJ1, hJ2, hJ3, hR2, hR4, h2R, h90, h01, hC01, h04, hlogν, hlog16, h23, hl2, hu₀, huJ, -, -⟩ := hLi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr0, hbulk0⟩ := hLg 0
  have hJm0 : 0 < Jm := two_pos.trans_le h2
  have hJm1 : (1 : ℝ) ≤ Jm := one_le_two.trans h2
  obtain ⟨hJ40, h80, h100, h90n, hB3, hJn, h4n, hn10, hJmJ, -⟩ := side_facts h2 hB1000
  rw [hJdef] at hJ40 h80 h100 h90n hB3 hJn h4n hn10 hJmJ
  set n' : ℕ := ⌈J ^ (80 : ℝ)⌉₊ with hn'
  obtain ⟨hR1, hR2', hδR, h4d⟩ := nu_facts h2 hν0 hν100 hR2 hR4
  obtain ⟨hℓ1, hℓ2, hell0, -⟩ := ell_facts hJm1 h04
  have hJ0 : 0 < J := hJm0.trans_le hJmJ
  have hJ1' : (1 : ℝ) ≤ J := hJm1.trans hJmJ
  obtain ⟨hℓJ1, hℓJ2, -, hℓJ4⟩ :=
    ell_facts hJ1' (h04.trans (Real.rpow_le_rpow hJm0.le hJmJ (by norm_num)))
  have hellmono : ellOf Jm ≤ ellOf J :=
    Nat.ceil_mono (Real.rpow_le_rpow hJm0.le hJmJ (by norm_num [Numbers.cellExp]))
  have hℓJm : (ellOf Jm : ℝ) ≤ Jm := hℓ1.trans hℓ2
  -- the energy
  have hEA' : |E| ≤ (6 + max |a| |b|) / 4 := abs_le_of_mem_intervalJ' hab hB2 hCbulk0 hr0 hbulk0 hE
  have hEprev : E ∈ intervalJ (Set.Icc a b) M p.B Cbulk i := mem_intervalJ_pred hB2 hCbulk0 hr0 hE
  have hEI : E ∈ Set.Icc (-((6 + max |a| |b|) / 4)) ((6 + max |a| |b|) / 4) := abs_le.1 hEA'
  -- the side and the number of orbitals
  have hMJν : (M : ℝ) ≤ Jm ^ p.ν₀ := hMν i
  have hlogn := log_side h2 hB1000 hlogν M hMJν
    (Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith only [hν100, hB1000]))
  have h16one : (10 : ℝ) ^ (-16 : ℤ) ≤ 1 := by norm_num
  have hlogn16 := log_side h2 hB1000 hlog16 M (hMJν.trans (Real.rpow_le_rpow_of_exponent_le hJm1 hν16))
    (Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith only [h16one, hB1000]))
  rw [hJdef, ← hn'] at hlogn hlogn16
  have hMJm : (M : ℝ) ≤ Jm :=
    hMJν.trans ((Real.rpow_le_rpow_of_exponent_le hJm1 (hν100.trans (by norm_num))).trans_eq (Real.rpow_one Jm))
  have hsetup : M6.IsInitialSetup p.ν₀ Jm n' M := ⟨h2, hν0, hν16r, h90n, max_le hMJν hlogn⟩
  -- the subcube
  have hcube : IsCubeOfSide Λ n' := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ := id hcube
  have hn'1r : (1 : ℝ) ≤ (n' : ℝ) := (by norm_num : (1 : ℝ) ≤ 4).trans h4n
  have hn'1 : (1 : ℤ) ≤ n' := by exact_mod_cast hn'1r
  have hside : ∀ i, a' i + 1 ≤ a' i + (n' : ℤ) := fun i => (add_le_add_iff_left _).2 hn'1
  have hbox : IsBox Λ := by
    rw [ha']
    exact ⟨fun i => a' i + 1, fun i => a' i + n', hside, rfl⟩
  have hmem : (fun i => a' i + 1) ∈ Λ := by
    rw [ha']
    exact Finset.mem_Icc.2 ⟨le_rfl, hside⟩
  have : Nonempty Λ := ⟨⟨_, hmem⟩⟩
  have hne : Λ.Nonempty := ⟨_, hmem⟩
  have hellle' : (ellOf Jm : ℝ) ≤ (n' : ℝ) := hℓJm.trans (hJmJ.trans hJn)
  have hellle : ellOf Jm ≤ n' := by exact_mod_cast hellle'
  obtain ⟨𝒢₀, h𝒢₀⟩ : ∃ 𝒢₀ : Finpartition Λ, IsGridOfLevel (ellOf Jm) Λ 𝒢₀ := by
    rw [ha']
    exact QD.Lib.LevelGrid.exists_isGridOfLevel a' hell0 hellle
  -- the induction hypothesis at level `j - 1`
  have hIHi := hIH i (Nat.lt_succ_self i) Λ n' E 𝒢₀ []
    ⟨hcube, h90n, hB3, hEprev, h𝒢₀, Nat.zero_le 2, (n' : ℝ) ^ (-2 : ℝ), le_rfl, hn10,
      fun z hz => absurd hz List.not_mem_nil⟩
  have hregP : P {ω | ¬ Regular S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG Jm E 𝒢₀ (errorBoundA M p.B Ca i)
      (errorBoundE M p.B Ce p.γ₃ i) (hermitianBM S W (timeOf Jm).toNNReal ω)} ≤
      ENNReal.ofReal ((n' : ℝ) ^ (-D₀)) := by
    refine (measure_mono fun ω hω => ?_).trans hIHi
    exact fun hG => hω (regular_of_good hG)
  -- the smallness facts
  have hσ0 : 0 < (M : ℝ) ^ (-Numbers.sameSignExp) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hM1) _
  have hd90 : 0 < Jm ^ (-90 : ℝ) := Real.rpow_pos_of_pos hJm0 _
  have he0 : 0 ≤ errorBoundE M p.B Ce p.γ₃ i := errorBoundE_nonneg M hB0.le hCe p.γ₃ i
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22⟩ :=
    small_facts (C := C) hv₀ hv₁ hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9 hT10 hK hCr hCd hσ0 hd90 (hEA i) (hEE i) hσ
      h90 h01 hC01
  let μr := max (max (errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ)) ((M : ℝ) ^ (-Numbers.sameSignExp) + Jm ^ (-90 : ℝ)))
    (errorBoundE M p.B Ce p.γ₃ i + Jm ^ (-90 : ℝ))
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hCpr0 : 0 < Cpr := zero_lt_one.trans_le hCpr1
  have hprof : ∀ x y : Λ, 0 ≤ profile Cpr p.q₀ Jm x.1 y.1 := fun x y => by
    unfold profile
    exact mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) _)
      (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg hCpr0.le hq00.le) hJm0.le))) _)
  have hRn : Jm ^ (p.ν₀ / 2) ≤ n' := by linarith only [h2R, hR2, hJmJ, hJn]
  -- Lemma 14.12 with the event of regularity and its conjugate
  have hgridS : ∀ Q ∈ 𝒢₀.parts, IsBox Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ 6 * Jm := fun Q hQ =>
    ⟨(cells_facts hell0 h𝒢₀ Q hQ).1, fun x hx y hy =>
      ((cells_facts hell0 h𝒢₀ Q hQ).2 x hx y hy).trans (by linarith only [hℓ1, hℓ2, hJm0])⟩
  have hsm2 := hSm D₀ ((le_max_left _ _).trans hD₀) ε₀ hε₀ le_rfl ε₀ hε₀ le_rfl Jm hJ2 J hJ40 n' M h80 h100 hMJm
    hlogn16 c hc hdeg Ω mΩ P ℱ W hW Λ hcube 𝒢₀ hgridS E hEA'
    (fun H => Regular S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG Jm E 𝒢₀ (errorBoundA M p.B Ca i) (errorBoundE M p.B Ce p.γ₃ i) H ∧
      Regular S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG Jm E 𝒢₀ (errorBoundA M p.B Ca i) (errorBoundE M p.B Ce p.γ₃ i)
        (entrywiseConj H))
    (fun H hH => by
      obtain ⟨hreg, -⟩ := hH
      have ha0 : 0 ≤ errorBoundA M p.B Ca i := by
        obtain ⟨-, -, g, -, -, hG2, -⟩ := hreg
        exact a_nonneg_of_regularG2 hG2 h𝒢₀ hell0 hne
      obtain ⟨hinit, hex⟩ := hreal Λ hbox c hc hdeg M 𝒢₀ n' E Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG Jm _ _ ε₀ ε₀ H hEA' ha0 he0
        s1 s2 s3 s4 s5 s6 s7 s8 s9 hJm1 hν0.le h2R hRn hℓJm hell0 hprof h𝒢₀ hreg
      exact ⟨hex, hinit⟩)
    (fun H => ⟨fun h => ⟨h.2, (entrywiseConj_entrywiseConj H).symm ▸ h.1⟩,
      fun h => ⟨(entrywiseConj_entrywiseConj H) ▸ h.2, h.1⟩⟩)
    (by
      refine (measure_mono fun ω hω => ?_).trans hregP
      exact fun hreg => hω ⟨hreg, by
        rw [entrywiseConj_of_isHermitian (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _)]
        exact regular_transpose (QD.Lib.M8TailShared.walk_symm c) hreg⟩)
  -- Lemma 14.6 with `u = Θ_sel`
  have hlogJ : Real.log J = p.B * Real.log Jm := Real.log_rpow hJm0 p.B
  have hu₀' : u₀ ≤ selTheta Csel J := by
    unfold selTheta
    rw [hlogJ]
    exact hu₀
  have huJ' : selTheta Csel J ≤ Jm := by
    unfold selTheta
    rw [hlogJ]
    exact huJ
  have hn4 : (n' : ℝ) ^ (-D₀) ≤ 1 / 4 := by
    have h1 : (n' : ℝ) ^ (-D₀) ≤ (n' : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn'1r (by linarith only [hD₀, le_max_right D'₀ 1])
    have h2' : (n' : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) h4n
    exact h1.trans h2'
  have hn4' : (n' : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) h4n
  have hP1 : IsProbabilityMeasure P := hW.1
  have hsel := hSel Jm hJ1 (selTheta Csel J) hu₀' huJ' n' M hsetup c hc hdeg Ω mΩ P ℱ W hW Λ hcube 𝒢₀ h𝒢₀ [] [E]
    (fun U hU => absurd hU List.not_mem_nil) (fun U hU => absurd hU List.not_mem_nil)
    (fun E' hE' => (List.mem_singleton.1 hE') ▸ hEI) true J hJmJ le_rfl
    (Jm ^ (p.ν₀ / 2)) (errorBoundA M p.B Ca i) ((M : ℝ) ^ (-Numbers.sameSignExp)) (errorBoundE M p.B Ce p.γ₃ i)
    (1 / 5) (errorBoundA M p.B Ca i) (J ^ (-p.γ₂)) (Jm ^ p.ν₀) (errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ))
    ((M : ℝ) ^ (-Numbers.sameSignExp) + Jm ^ (-90 : ℝ)) (errorBoundE M p.B Ce p.γ₃ i + Jm ^ (-90 : ℝ))
    (1 / 5 + Jm ^ (-90 : ℝ)) (errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ)) (J ^ (-p.γ₂) + Jm ^ (-90 : ℝ))
    (one_le_two.trans hR2) le_rfl hR1 hR2' (add_sub_cancel_left _ _).ge (add_sub_cancel_left _ _).ge
    (add_sub_cancel_left _ _).ge (add_sub_cancel_left _ _).ge (add_sub_cancel_left _ _).ge
    (add_sub_cancel_left _ _).ge he0 s11 s12 s13 s14
  obtain ⟨Vsel, hVm, hVP⟩ := hsel (by
    refine quarter_lt _ hn4 hn4' ((measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add hregP hsm2)))
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hreg : Regular S Cpr p.ν₀ Cemp p.q₀ p.γ₃ CG Jm E 𝒢₀ (errorBoundA M p.B Ca i) (errorBoundE M p.B Ce p.γ₃ i)
        (hermitianBM S W (timeOf Jm).toNNReal ω) := not_not.1 hc1
    have ha0 : 0 ≤ errorBoundA M p.B Ca i := by
      obtain ⟨-, -, g, -, -, hG2, -⟩ := hreg
      exact a_nonneg_of_regularG2 hG2 h𝒢₀ hell0 hne
    apply hω
    obtain ⟨hH, hR, g, hbr, hcr, hex, hds, hun, hrel, hrms, hdisp, hG2, hun', hanti⟩ :=
      strict hc' hdeg hA2 hEA' ha0 s10 hell0 hℓJm h𝒢₀ _ hreg (not_not.1 hc2) le_rfl
    refine ⟨hH, hR, fun U hU => absurd hU List.not_mem_nil, fun E' hE' => ?_⟩
    rw [List.mem_singleton.1 hE']
    exact ⟨g, hbr, hcr, hex, hds, hun, hrel, hrms, hdisp, fun _ => ⟨hG2, hun', hanti⟩⟩)
  -- Proposition 11.1 and Proposition 11.6 for the corrected matrix
  obtain ⟨hBI, hrange⟩ := herm1_interval hW S hVm (timeOf Jm).toNNReal (M7.finalTime n' 0).toNNReal
  have hgd : (M3.gridDiameter 𝒢₀ : ℝ) ≤ 6 * Jm := by
    have h1 : (M3.gridDiameter 𝒢₀ : ℝ) ≤ 3 * (ellOf Jm : ℕ) := by
      exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢₀
    linarith only [h1, hℓ1, hℓ2, hJm0]
  have hμr₀ : μr ≤ μ₀r := s16
  have hrunP := hrs M hMr Jm hJ3 J hJm1 hJ40 n' hsetup hJn Λ hcube c hc hdeg 𝒢₀ hgd E hEI μr s15 hμr₀ Ω mΩ P ℱ W hW
    _ hBI hrange
  -- the two bad events
  refine ⟨fun H => herm1 (Vsel H), measurable_herm1.comp hVm, ?_⟩
  refine (measure_bad_le P hVP hrunP ?_ ?_).trans (prob_sum_le (exp_two_le h23 hl2))
  · intro ω hA
    obtain ⟨hVH, hVR, hEst, -⟩ := hA
    obtain ⟨hH0, hR0, -, hEc⟩ := hEst
    obtain ⟨g₀, hbr₀, hcr₀, hex₀, hds₀, hun₀, hrel₀, hrms₀, hdisp₀, -⟩ := hEc E (List.mem_singleton_self E)
    rw [herm1_eq hVH hVR, ← hkq]
    have hμ' : errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ) ≤ μr := (le_max_left _ _).trans (le_max_left _ _)
    have hσ' : (M : ℝ) ^ (-Numbers.sameSignExp) + Jm ^ (-90 : ℝ) ≤ μr := (le_max_right _ _).trans (le_max_left _ _)
    have hρ' : errorBoundE M p.B Ce p.γ₃ i + Jm ^ (-90 : ℝ) ≤ μr := le_max_right _ _
    exact ⟨hH0, hR0, g₀, hbr₀, hcr₀, fun Q hQ hQb => ⟨(hex₀ Q hQ hQb).1.trans hμ', (hex₀ Q hQ hQb).2.trans hμ'⟩,
      hds₀.trans hσ', hun₀, hrel₀.trans (ENNReal.ofReal_le_ofReal hρ'), fun Q hQ => (hrms₀ Q hQ).trans hμ',
      fun k => (hdisp₀ k).trans s14⟩
  · intro ω hA hC
    obtain ⟨hVH, hVR, hEst, Aset, hAset, hcard, hnorm⟩ := hA
    obtain ⟨hH0, hR0, -, hEc⟩ := hEst
    obtain ⟨g₀, hbr₀, hcr₀, -, -, -, hrel₀, -, -, hext⟩ := hEc E (List.mem_singleton_self E)
    obtain ⟨hG2₀, -, hanti₀⟩ := hext rfl
    dsimp only at hC ⊢
    rw [herm1_eq hVH hVR] at hC ⊢
    obtain ⟨⟨g₁, hbr₁⟩, hout⟩ := hC
    have hO := hout g₀ g₁ hbr₀ hbr₁
    have hHerm₁ : (hermitianBM S W s.toNNReal ω - Vsel (hermitianBM S W (timeOf Jm).toNNReal ω)).IsHermitian :=
      (QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ _ _).sub hVH
    have ha'0 : 0 ≤ errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ) := a_nonneg_of_regularG2 hG2₀ h𝒢₀ hell0 hne
    have hd1 : 0 ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_nonneg hJm0.le _
    have hd901 : Jm ^ (-90 : ℝ) ≤ Jm ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJm1 (by norm_num)
    have h4C : 4 * Jm ^ (-0.1 : ℝ) ≤ (5 + 2 * C + 12 * Cg + Cdist) * Jm ^ (-0.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hC, hCg, hCd]) hd1
    have ha₁ : errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ) +
        (Jm ^ (-(1 / 4 : ℝ)) + 2 * Jm ^ (-(1 / 4 : ℝ)) / ((Jm ^ p.ν₀)⁻¹) ^ 2) ≤
        errorBoundA M p.B Ca i + 4 * Jm ^ (-0.1 : ℝ) := by linarith only [h4d]
    have hθ := div_le_div_of_nonneg_right ha₁ hv₀.le
    have hθ0 : 0 ≤ (errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ) +
        (Jm ^ (-(1 / 4 : ℝ)) + 2 * Jm ^ (-(1 / 4 : ℝ)) / ((Jm ^ p.ν₀)⁻¹) ^ 2)) / v₀ :=
      div_nonneg (add_nonneg ha'0 (add_nonneg (Real.rpow_nonneg hJm0.le _) (by positivity))) hv₀.le
    have hℓ0 : (0 : ℝ) ≤ 3 * ellOf J / J := by positivity
    obtain ⟨hn4, hn5, hn7⟩ := final_numerics (e := errorBoundE M p.B Ce p.γ₃ i) (d₉₀ := Jm ^ (-90 : ℝ))
      (d₁ := Jm ^ (-0.1 : ℝ)) (Jγ := J ^ (-p.γ₂)) (Jq := (Jm / J) ^ 2) (J4 := J ^ (-0.4 : ℝ)) (μr := μr) rfl hC.le hCg
      hCd hd901 hd90.le hd1 he0 hℓ0 hℓJ4 hθ0 (hθ.trans s21) s22 (Real.rpow_nonneg hJ0.le _) (sq_nonneg _) s18
    obtain ⟨-, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hfin Λ hbox c hc hdeg M 𝒢₀ 𝒢 E Jm J Cpr p.q₀ (⌈q₁⌉₊ : ℝ) Cemp Cdist C μr
      (Jm ^ p.ν₀) (errorBoundE M p.B Ce p.γ₃ i + Jm ^ (-90 : ℝ)) (errorBoundA M p.B Ca i + Jm ^ (-90 : ℝ))
      (J ^ (-p.γ₂) + Jm ^ (-90 : ℝ)) ε (5 + 2 * C + 12 * Cg + Cdist) (errorBoundE M p.B Ce p.γ₃ i)
      (errorBoundA M p.B Ca i) p.γ₂ (fun ε => 0 < ε ∧ μr ≤ δf ε ∧ M₁ ε ≤ M) _ _ g₀ g₁ hEA' hJ1' h𝒢₀ h𝒢 hell0
      hellmono (by linarith only [hℓJ1, hℓJ2, hJ0]) hHerm₁ hbr₀ hbr₁ (Real.rpow_pos_of_pos hJm0 _) hcr₀ hrel₀
      (add_nonneg he0 hd90.le) hG2₀ ha'0 hanti₀ hO ⟨hε, s17, hM1r⟩ hM1 hC.le hJm0 hδR
      (by linarith only [ha₁, h4C]) (hθ.trans s20) (hθ.trans s21) hn4 hn5 s19 hn7
    have hq₁0 : 0 < q₁ := zero_lt_one.trans_le hq₁
    refine ⟨g₁, isSmallCorrection_of hVH hVR Aset hAset hcard hnorm, hbr₁, c2, c3, c4, c5, c6, c7,
      fun x y => (c8 x y).trans ?_, c9⟩
    exact mul_le_mul_of_nonneg_left (QD.Lib.ProfileAnti.profile_anti hCpr0 hJ0 hq₁0 (Nat.le_ceil q₁) _ _)
      (Real.rpow_nonneg hJm0.le _)

/-- **Lemma 14.16**. Theorem 3.3 and `M9SelectionremarkClaim` are unused. -/
theorem proof : QD.M1Grid.Stmt → QD.M1Recover.Stmt → QD.M9Selection.Stmt → QD.M9Smoothing.Stmt →
    QD.Continuation.Stmt → QD.Longprofile.Stmt → QD.Propagation.Stmt → QD.Induction.Stmt →
    QD.M9SelectionremarkClaim.Stmt → QD.M9Corrected.Stmt :=
  fun hMG hMR hSel hSm _ hL hP _ _ => proof_core hMG hMR hSel hSm hL hP

end QD.M9Corrected
