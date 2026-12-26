module

public import QD.Statements.M1.Stability
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Statements.M7.Paramchange
public import QD.Statements.M7.Propagation
public import QD.Statements.M9.Endnorm
public import QD.Statements.M9.Induction
public import QD.Statements.M10.PCut
public import QD.Statements.M14.M14Elimination
public import QD.Statements.M14.M14Exterior
public import QD.Statements.M14.M14Hopping
public import QD.Statements.M14.M14Transfer
public import QD.Proofs.M14Transfer.Omega
public import QD.Proofs.M14Transfer.Random
public import QD.Proofs.M14Transfer.Setup
public import QD.Lib.CubeCentred
public import QD.Lib.GoodInitial
public import QD.Lib.PositiveUnique

/-!
# Lemma 19.9 (Transfer to the Brownian matrix at time one)

 .
-/

public section

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal ComplexOrder

namespace QD.M14Transfer

private lemma union_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α} {a b : ℝ≥0∞} (h1 : μ s ≤ a)
    (h2 : μ t ≤ b) : μ (s ∪ t) ≤ a + b :=
  (measure_union_le s t).trans (add_le_add h1 h2)

/-- Lemma 19.9. Proposition 11.6 and Proposition 5.1 are not used: the change of the blocks by `J^{-1/4}` is a clause of
Proposition 11.1, and the uniqueness of the positive branch is the library's. -/
theorem proof : QD.Endnorm.Stmt → QD.M14Elimination.Stmt → QD.M14Exterior.Stmt → QD.M14Hopping.Stmt →
    QD.PCut.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.Propagation.Stmt → QD.Stability.Stmt →
    QD.Induction.Stmt → QD.M7aExpConjClaim.Stmt → QD.M14Transfer.Stmt := by
  intro hEnd hElim hExt hHop hPC _ hPar hPr _ hInd hExp cstar hc0 hc1 a'' b'' ha hab hb
  obtain ⟨CprI, CbI, hI⟩ := hInd a'' b'' ha hab.le hb cstar hc0 hc1
  obtain ⟨CprE, CbE, hEn⟩ := hEnd.2 a'' b'' ha hab.le hb cstar hc0 hc1
  refine ⟨max (max CprI CprE) 1, fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  set Cbulk : ℝ := max (max CbI CbE) 0 with hCbulk
  have hCbulk0 : 0 ≤ Cbulk := le_max_right _ _
  obtain ⟨ν₀I, γI, hν₀I, hγI, CeI, qI, mI, hI⟩ := hI Cpr Cbulk
    (((le_max_left _ _).trans (le_max_left _ _)).trans hCpr) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨ν₀E, γE, hν₀E, hγE, CeE, qE, mE, hEn⟩ := hEn Cpr Cbulk
    (((le_max_right _ _).trans (le_max_left _ _)).trans hCpr) ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨ν₀X, γX, hν₀X, hγX, CeX, qX, mX, hX⟩ := hExt cstar hc0 hc1 a'' b'' ha hab hb
  obtain ⟨ν₀H, γH, hν₀H, hγH, CeH, qH, mH, hH⟩ := hHop cstar hc0 hc1 a'' b'' ha hab hb
  have hch : ∀ Cemp : ℝ, ∃ qMin : ℕ, 0 < Cemp → ∀ qs : ℕ, qMin ≤ qs → ∀ q : ℕ,
      (10 : ℝ) ^ (13 : ℕ) * ((qs : ℝ) + 1) < q →
      ∃ μ : ℝ, 0 < μ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
      ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J → ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
      ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ J → ∀ E η : ℝ, E ∈ Set.Icc a'' b'' → 0 < η →
      (n : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ J ^ (-10 : ℝ) →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
        P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q J μ 𝒢 [⟨E, η⟩]
              (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) ∧
            ¬ ∀ g : Λ → ℂ, M4.IsStabilityBranch (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ)
                (timeOf J) ⟨E, η⟩ g → ∀ x y : Λ,
              matOpNorm (block ((hermitianBM (walkMatrix c Λ) W 1 ω - (⟨E, η⟩ : ℂ) • 1)⁻¹ -
                shiftedResolvent (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω) (walkMatrix c Λ) (timeOf J)
                  ⟨E, η⟩ g) x y) ≤ J ^ (-(1 / 4 : ℝ))} ≤
          ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
    intro Cemp
    by_cases h : 0 < Cemp
    · obtain ⟨qm, hq⟩ := change_event hPr hc0 hc1 ha hab.le hb hCpr1 h
      exact ⟨qm, fun _ => hq⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose qL hqL using hch
  refine ⟨min (min (min ν₀I ν₀E) (min ν₀X ν₀H)) (10 ^ (-16 : ℝ)), min (min γI γE) (min γX γH),
    lt_min (lt_min (lt_min hν₀I hν₀E) (lt_min hν₀X hν₀H)) (Real.rpow_pos_of_pos (by norm_num) _),
    lt_min (lt_min hγI hγE) (lt_min hγX hγH),
    fun u v w => max (max (max (CeI u v w) (CeE u v w)) (max (CeX u v w) (CeH u v w))) 1,
    fun Cemp => max (max (max (qI Cemp) (qE Cemp)) (max (qX Cemp) (qH Cemp))) (qL Cemp : ℝ),
    fun q => max (max (mI q) (mE q)) (max (mX q) (mH q)), ?_⟩
  intro p hp hkq hkm hkq₀ hkqm hν hγ Cemp hCemp hqs hqm hm0 l a' b' haa' hab' hbb'
  simp only [le_min_iff] at hν hγ
  simp only [max_le_iff] at hCemp hqs hm0
  have hCemp0 : 0 < Cemp := one_pos.trans_le hCemp.2
  obtain ⟨CG₀, hI⟩ := hI p hp hkq hkm hkq₀ hkqm hν.1.1.1 hγ.1.1 Cemp hCemp.1.1.1 hqs.1.1.1 hqm hm0.1.1
  set CG : ℝ := max CG₀ 1 with hCG
  obtain ⟨D₀min, hI⟩ := hI CG (le_max_left _ _)
  obtain ⟨ME, hEn⟩ := hEn p hp hkq hkm hkq₀ hkqm hν.1.1.2 hγ.1.2 Cemp hCemp.1.1.2 hqs.1.1.2 hqm hm0.1.2 CG
  obtain ⟨νX, hνX, hX⟩ := hX p hp hkq hkm hkq₀ hkqm hν.1.2.1 hγ.2.1 Cemp hCemp.1.2.1 hqs.1.2.1 hqm hm0.2.1 l a' b'
    haa' hab' hbb'
  have hH := hH p hp hkq hkm hkq₀ hkqm hν.1.2.2 hγ.2.2 Cemp hCemp.1.2.2 hqs.1.2.2 hqm hm0.2.2 l a' b'
    haa' hab' hbb'
  obtain ⟨Cel, hCel, hel⟩ := hElim l
  obtain ⟨k, hk⟩ := hkq
  obtain ⟨kq, hkq⟩ := hkq₀
  have hqLk : qL Cemp ≤ k := by
    have h := hqs.2
    rw [hk] at h
    exact_mod_cast h
  obtain ⟨hν₀0, -, -, hb₃, hq₀, -, -, -, -, -, -, -, hB, -⟩ := hp
  have hq₀' : (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq := by
    rw [← hk, ← hkq]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq₀
    linarith only [le_max_left p.qStar p.m]
  obtain ⟨μ, hμ, hch⟩ := hqL Cemp hCemp0 k hqLk kq hq₀'
  obtain ⟨Mch, Jch, hch⟩ := hch p.ν₀ hν₀0 hν.2
  have hB1 : 1000 ≤ p.B := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB
    linarith only [h, hb₃]
  have hq₀0 : 0 ≤ p.q₀ := by
    rw [hkq]
    exact Nat.cast_nonneg _
  have hν₀1 : p.ν₀ ≤ 1 / 1000 := by
    refine hν.2.trans ?_
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  refine ⟨1 / (1000 * (Cel + 1)), by positivity, fun ν₅ hν₅ hν₅m => ?_⟩
  obtain ⟨νH, hνH, hH⟩ := hH ν₅ hν₅
  refine ⟨min (min νX νH) (min ν₅ (1 / 1000)), lt_min (lt_min hνX hνH) (lt_min hν₅ (by norm_num)),
    fun νe hνe hνem => ?_⟩
  simp only [le_min_iff] at hνem
  obtain ⟨Jel, hel⟩ := hel ν₅ νe hν₅ hνe hνem.2.1
  set N : ℝ := (((2 * l + 3) ^ 3 : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Nat.one_le_pow 3 (2 * l + 3) (by omega)
  refine ⟨2 * N ^ 2, mul_pos two_pos (pow_pos (one_pos.trans_le hN1) 2), fun D' hD' => ?_⟩
  -- the constants of the events
  obtain ⟨CD, hcut⟩ := blocks_events hPC
  obtain ⟨cE, hcE, hstep⟩ := step_one hExp
  obtain ⟨MX, CX, hX⟩ := hX νe hνe hνem.1.1 D' hD'
  obtain ⟨MH, CH, hH⟩ := hH νe hνe hνem.1.2 D' hD'
  set D₀ : ℝ := max D₀min D' with hD₀
  obtain ⟨Ca, Ce, MI, hI⟩ := hI D₀ (le_max_left _ _)
  obtain ⟨h₀, hpar⟩ := real_upper_change hPar
  -- the thresholds
  set A₀ : ℝ := max |a''| |b''| with hA₀
  have hA₀2 : A₀ < 2 := max_lt (abs_lt.2 ⟨ha, hab.trans hb⟩) (abs_lt.2 ⟨ha.trans hab, hb⟩)
  have hA₀0 : 0 ≤ A₀ := (abs_nonneg _).trans (le_max_left _ _)
  set c₀ : ℝ := √((4 - A₀ ^ 2) / 64) with hc₀
  have h4A : 0 < 4 - A₀ ^ 2 := by nlinarith only [hA₀0, hA₀2]
  have hc₀0 : 0 < c₀ := Real.sqrt_pos.2 (div_pos h4A (by norm_num))
  have hc₀1 : c₀ ≤ 1 := Real.sqrt_le_one.2 (by nlinarith only [sq_nonneg A₀])
  set κ : ℝ := Cel * ν₅ with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hCel.le hν₅.le
  have hν₅1 : ν₅ ≤ 1 / 1000 := by
    refine hν₅m.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith only [hCel]
  have hκ1 : κ ≤ 1 / 1000 := by
    have h := mul_le_mul_of_nonneg_left hν₅m (show 0 ≤ Cel + 1 by linarith)
    have e : (Cel + 1) * (1 / (1000 * (Cel + 1))) = 1 / 1000 := by
      have : Cel + 1 ≠ 0 := by positivity
      field_simp
    rw [e, add_mul, one_mul] at h
    rw [hκ]
    linarith only [h, hν₅]
  have hfar := eventually_far (gap := min (a' - a'') (b'' - b')) (CD D') D' l hN1 hνe hνem.2.2 hν₀0 hν₀1 hν₅1 hκ0 hκ1
    hc₀0 hcE (lt_min (sub_pos.2 haa') (sub_pos.2 hbb'))
  have hsmallM : ∀ e : ℝ, 0 < e → ∀ᶠ M : ℕ in atTop, CG * (M : ℝ) ^ (-e) ≤ μ := by
    intro e he
    have h := ((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).const_mul CG
    rw [mul_zero] at h
    exact h.eventually (eventually_le_nhds hμ)
  have hMev : ∀ᶠ M : ℕ in atTop, (∀ j, Far N νe p.ν₀ ν₅ κ c₀ cE (CD D') D' (min (a' - a'') (b'' - b')) l (lengthJ M p.B j) ∧
        h₀ ≤ lengthJ M p.B j ∧ Jel ≤ lengthJ M p.B j ∧ Jch ≤ lengthJ M p.B j) ∧
      (∀ j, (M : ℝ) ≤ lengthJ M p.B j ^ p.ν₀) ∧ 1 ≤ M ∧ MX ≤ M ∧ MH ≤ M ∧ MI ≤ M ∧ ME ≤ M ∧ Mch ≤ (M : ℝ) ∧
      CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ ∧ CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ := by
    have hB1' : 1 ≤ p.B := by linarith
    filter_upwards [QD.Lib.LengthLarge.eventually_forall_lengthJ hB1' (hfar.and ((eventually_ge_atTop h₀).and
        ((eventually_ge_atTop Jel).and (eventually_ge_atTop Jch)))),
      QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1' hν₀0, eventually_ge_atTop 1,
      eventually_ge_atTop MX, eventually_ge_atTop MH, eventually_ge_atTop MI, eventually_ge_atTop ME,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop Mch,
      hsmallM Numbers.formBoundExp (by unfold Numbers.formBoundExp; norm_num),
      hsmallM Numbers.sameSignExp (by unfold Numbers.sameSignExp; norm_num)] with M a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hMev
  refine ⟨M₀, max CX 0 + max CH 0 + 6, fun M hM c hcl hcd Ω mΩ P ℱ W hW j _ E hE x₀ => ?_⟩
  intro J n Λ hΛ E' η hηn hηJ S sJ Hs H1
  obtain ⟨hJall, hMJ, hM1, hMX, hMH, hMI, hME, hMch, hform, hsame⟩ := hM₀ M hM
  obtain ⟨hF, hJh, hJel, hJch⟩ := hJall j
  change Far N νe p.ν₀ ν₅ κ c₀ cE (CD D') D' (min (a' - a'') (b'' - b')) l J at hF
  change h₀ ≤ J at hJh
  change Jel ≤ J at hJel
  change Jch ≤ J at hJch
  have hMJν : (M : ℝ) ≤ J ^ p.ν₀ := hMJ j
  have hJ8 : 8 ≤ J := hF.eight
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hMJ' : (M : ℝ) ≤ J := hMJν.trans ((Real.rpow_le_rpow_of_exponent_le hJ1
    (show p.ν₀ ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have hM0 : 0 < M := hM1
  -- the times
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have htlt : timeOf J < 1 := sub_lt_self _ (Real.rpow_pos_of_pos hJ0 _)
  have hsJ : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  have hsJ1 : sJ < 1 := Real.toNNReal_lt_one.2 htlt
  have hsq : √(1 - (sJ : ℝ)) = J⁻¹ := by
    rw [hsJ, timeOf, sub_sub_cancel, Real.rpow_neg hJ0.le, Real.sqrt_inv]
    norm_num [Real.sqrt_sq hJ0.le]
  -- the sides
  have hn800 := side_bounds hJ1 800 (by norm_num)
  have hn80 := side_bounds hJ1 80 (by norm_num)
  simp only [Nat.cast_ofNat] at hn800 hn80
  change J ^ 800 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * J ^ 800 ∧ J ≤ (n : ℝ) at hn800
  set n' : ℕ := ⌈J ^ (80 : ℝ)⌉₊ with hn'
  obtain ⟨Λ', hΛ'⟩ := QD.Lib.CubeCentred.exists_centred x₀ n'
  have h80800 : J ^ 80 ≤ J ^ 800 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hnn' : 8 * l + 24 ≤ n' := by
    have h := hF.side.trans hn80.1
    exact_mod_cast h
  have hnn : 8 * l + 24 ≤ n := by
    have h := hF.side.trans (h80800.trans hn800.1)
    exact_mod_cast h
  have hn1 : 1 ≤ n := by omega
  have hn'1 : 1 ≤ n' := by omega
  have hcubeΛ : IsCubeOfSide Λ n := by
    obtain ⟨u, hu, -⟩ := hΛ
    exact ⟨u, hu⟩
  have hcubeΛ' : IsCubeOfSide Λ' n' := by
    obtain ⟨u, hu, -⟩ := id hΛ'
    exact ⟨u, hu⟩
  have hsub : Λ' ⊆ Λ :=
    subcube_subset hΛ hΛ' (subcube_side hJ8 hn800.1 hn80.2.1) (by omega)
  have hSΛ' : shellBall x₀ (l + 1) ⊆ Λ' := fun x hx => by
    have h := supDist_le_of_norm1 (QD.Lib.L1Shells.mem_shellBall.1 hx)
    exact mem_of_centred hΛ' (by omega)
  have hSΛ : shellBall x₀ (l + 1) ⊆ Λ := hSΛ'.trans hsub
  have hne : Nonempty Λ := by
    refine ⟨⟨x₀, hSΛ (QD.Lib.L1Shells.mem_shellBall.2 ?_)⟩⟩
    rw [sub_self]
    simp [Site.norm1]
    positivity
  -- the energies and the height
  have hE' : |E' - E| ≤ J ^ (-10 : ℝ) ∧ η ≤ J ^ (-10 : ℝ) := by
    have h0 : 0 ≤ η := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hηn
    exact ⟨by linarith only [hηJ, h0], by linarith only [hηJ, abs_nonneg (E' - E)]⟩
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _) hηn
  have hEab : E ∈ Set.Icc a'' b'' := ⟨haa'.le.trans hE.1, hE.2.trans hbb'.le⟩
  have hE'ab : E' ∈ Set.Icc a'' b'' := by
    have h1 := abs_le.1 (hE'.1.trans hF.near)
    have h2 := min_le_left (a' - a'') (b'' - b')
    have h3 := min_le_right (a' - a'') (b'' - b')
    exact ⟨by linarith only [h1.1, h2, hE.1], by linarith only [h1.2, h3, hE.2]⟩
  have hEA : |E| ≤ A₀ := abs_le_max_abs_abs hEab.1 hEab.2
  -- the grid and the datum
  obtain ⟨𝒢, h𝒢, h𝒢d⟩ := exists_grid hJ1 hF.grid hcubeΛ hn800.2.2
  set z : ℂ := ⟨E', η⟩ with hz
  have hdatum : IsDatumAtLevel (Set.Icc a'' b'') M p.B Cbulk j Λ n E 𝒢 [z] :=
    datum rfl hJ8 hB1 ha hb hCbulk0 hEab hcubeΛ hn800.1 hn800.2.1 h𝒢 hηn hE'.1 hE'.2
  have hsetup : M6.IsInitialSetup p.ν₀ J n M :=
    initialSetup hJ8 hν₀0 hν.2 hF.logn hMJν hMJ' hn800.1 hn800.2.1
  -- the blocks
  have hbn : cutBound (CD D') n M ≤ J ^ νe := cutBound_le hJ8 hF.cut hM1 800 n hn1 hn800.2.1 le_rfl
  have hbn' : cutBound (CD D') n' M ≤ J ^ νe := cutBound_le hJ8 hF.cut hM1 80 n' hn'1 hn80.2.1 (by norm_num)
  have hcut1 := hcut cstar hc0 hc1 c hcl hcd M hM1 Ω mΩ P ℱ W hW D' hD' n Λ hn1 hcubeΛ sJ hsJ1
  have hcut2 := hcut cstar hc0 hc1 c hcl hcd M hM1 Ω mΩ P ℱ W hW D' hD' n' Λ' hn'1 hcubeΛ' sJ hsJ1
  -- the events
  have hExtP := hX M hMX c hcl hcd Ω mΩ P ℱ W hW j ‹1 ≤ j› E hE x₀ Λ' hΛ'
  have hHopP := hH M hMH c hcl hcd Ω mΩ P ℱ W hW j ‹1 ≤ j› E hE x₀ Λ' hΛ'
  have hIndP := (hI M hMI c hcl hcd Ω mΩ P ℱ W hW j Λ n E 𝒢 [z] hdatum).1
  have hChP := hch M hMch J hJch n hsetup Λ hcubeΛ c hcl hcd 𝒢 h𝒢d E' η hE'ab hη0 hηn hE'.2 Ω mΩ P ℱ W hW
  dsimp only at hExtP hHopP
  -- the probability of the union
  set X : ℝ := J ^ (-D') with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg hJ0.le _
  have hpow : ∀ (side : ℕ) (D : ℝ), J ≤ side → D' ≤ D → ENNReal.ofReal ((side : ℝ) ^ (-D)) ≤ ENNReal.ofReal X :=
    fun side D hs hD => ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow_of_nonpos hJ0 hs (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)))
  have hexp : ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) ≤ ENNReal.ofReal X := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hXdef, Real.rpow_def_of_pos hJ0 (-D'), Real.exp_le_exp]
    linarith only [hF.prob]
  have hU := union_le (union_le (union_le
      (union_le (hExtP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left CX 0) hX0)))
        (hHopP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left CH 0) hX0))))
      (union_le (hIndP.trans (hpow n D₀ hn800.2.2 (le_max_right _ _))) (hChP.trans hexp)))
    (union_le (hcut1.1.trans (hpow n D' hn800.2.2 le_rfl)) (hcut1.2.trans (hpow n D' hn800.2.2 le_rfl))))
    (union_le (hcut2.1.trans (hpow n' D' hn80.2.2 le_rfl)) (hcut2.2.trans (hpow n' D' hn80.2.2 le_rfl)))
  refine (measure_mono ?_).trans (hU.trans (le_of_eq ?_))
  swap
  · have h1 : 0 ≤ max CX 0 * X := mul_nonneg (le_max_right _ _) hX0
    have h2 : 0 ≤ max CH 0 * X := mul_nonneg (le_max_right _ _) hX0
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add hX0 hX0, ← ENNReal.ofReal_add (add_nonneg h1 h2)
      (add_nonneg hX0 hX0), ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) (add_nonneg hX0 hX0))
      (add_nonneg hX0 hX0), ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h1 h2) (add_nonneg hX0 hX0))
      (add_nonneg hX0 hX0)) (add_nonneg hX0 hX0)]
    congr 1
    ring
  -- the deterministic conclusion off the events
  intro ω hω
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨⟨g1, g2⟩, g3, g4⟩, g5, g6⟩, g7, g8⟩ := hcon
  apply hω
  have hext := not_not.1 g1
  have hhop := not_not.1 g2
  have hgoodω := not_not.1 g3
  have hb1 := not_not.1 g5
  have hbd := not_not.1 g6
  have hb1' := not_not.1 g7
  have hbd' := not_not.1 g8
  obtain ⟨hHh, hHr, g, hg, hreg, gZ, hgZ, hgood⟩ := hgoodω
  change (Hs ω).IsHermitian at hHh
  change IsRangeOne (Hs ω) at hHr
  change IsPositiveBranch (Hs ω) S (timeOf J) E g at hg
  have hcore : CrudeBoundsCore Cpr p.q₀ J (J ^ (p.ν₀ / 2)) (Hs ω) (shiftedResolvent (Hs ω) S (timeOf J) (E : ℂ) g) :=
    hreg.1.1
  have hc0' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hcl x j)
  have hCpr0 : 0 ≤ Cpr := zero_le_one.trans hCpr1
  -- the blocks
  have hsmall : ∀ {Λ₀ : Finset Site} (A B : Matrix (Λ₀ × Fin M) (Λ₀ × Fin M) ℂ),
      (∀ x y : Λ₀, matOpNorm (block A x y) ≤ J ^ νe) → (∀ x y : Λ₀, matOpNorm (block (A - B) x y) ≤ J ^ νe / J) →
      ∀ x y : Λ₀, matOpNorm (block B x y) ≤ 2 * J ^ νe := by
    intro Λ₀ A B hA hAB x y
    have e : block B x y = block A x y - block (A - B) x y := by
      ext a b
      simp [block]
    rw [e, two_mul]
    exact (QD.Lib.RelNorm.matOpNorm_sub_le _ _).trans (add_le_add (hA x y)
      ((hAB x y).trans (div_le_self (Real.rpow_nonneg hJ0.le _) hJ1)))
  have hinc : ∀ {side : ℕ} {a : ℝ}, cutBound (CD D') side M ≤ J ^ νe → a ≤ √(1 - (sJ : ℝ)) * cutBound (CD D') side M →
      a ≤ J ^ νe / J := by
    intro side a h1 h2
    rw [hsq] at h2
    rw [div_eq_inv_mul]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hJ0.le))
  set H' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ := hermitianBM (walkMatrix c Λ') W sJ ω with hH'def
  have hb1Λ : ∀ x y : Λ, matOpNorm (block (H1 ω) x y) ≤ J ^ νe := fun x y => (hb1 x y).trans hbn
  have hbdΛ : ∀ x y : Λ, matOpNorm (block (H1 ω - Hs ω) x y) ≤ J ^ νe / J := fun x y => hinc hbn (hbd x y)
  have hHs2 := hsmall (H1 ω) (Hs ω) hb1Λ hbdΛ
  have hH's2 := hsmall (hermitianBM (walkMatrix c Λ') W 1 ω) H' (fun x y => (hb1' x y).trans hbn')
    fun x y => hinc hbn' (hbd' x y)
  -- the subcube
  have hH'h : H'.IsHermitian := isHermitian_hermitianBM _ _ _ _
  have hco : ∀ a b : Site × Fin M, a.1 ∈ shellBall x₀ (l + 1) → b.1 ∈ shellBall x₀ (l + 1) →
      cubeToMat H' a b = cubeToMat (Hs ω) a b :=
    coupling hsub c W sJ ω hΛ' (by omega) hSΛ hSΛ'
  have hH'1 : ∀ a b : Λ' × Fin M, 1 < Site.norm1 (a.1.1 - b.1.1) → H' a b = 0 :=
    hermitianBM_eq_zero_of_norm1 _ _ _ _
  -- Step 1
  obtain ⟨hy0, hy1, hyE⟩ := shift_facts hEA hA₀2 hJ1
  rw [← hc₀] at hy0
  have hcmp := hstep M c Ω W sJ ω x₀ l Λ Λ' n n' hsub hΛ' hcubeΛ hcubeΛ' hSΛ hSΛ' J c₀ νe (scalarShift J E) hJ8 hMJ'
    hc₀0 hc₀1 (by linarith [hνem.2.2]) hy0 hn800.2.1 hn80.1 hn80.2.1 hF.seven hF.side hF.tail hHs2 hH's2
  -- Lemma 19.8
  have helim := hel J hJel M hM1 E (by linarith only [ha, hEab.1]) (by linarith only [hb, hEab.2]) x₀ Λ' hSΛ' H' hH'h
    hH'1 hext.1 hext.2 hhop.1 hhop.2.1 hhop.2.2.1 hhop.2.2.2
  have hA := helim.1 (E : ℂ) (Set.mem_insert _ _)
  -- the positive branch and the upper parameter
  refine ⟨⟨g, by rw [hsJ]; exact hg⟩, fun g' hg' => ?_⟩
  rw [hsJ] at hg' ⊢
  obtain rfl : g' = g := QD.Lib.PositiveUnique.positiveBranch_unique hM0 hHh hc0' hcd htime hg' hg
  have hzim : z.im = η := rfl
  have hzeq : ((E' : ℂ) + (η : ℂ) * Complex.I) = z := (Complex.mk_eq_add_mul_I _ _).symm
  have hfin : ∀ x y : Λ, matOpNorm (block ((H1 ω - ((E' : ℂ) + (η : ℂ) * Complex.I) •
        (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ - shiftedResolvent (Hs ω) S (timeOf J) (E : ℂ) g') x y) ≤
      2 * J ^ (-(1 / 4 : ℝ)) := by
    intro x y
    have hinit := QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses hHh hHr hgZ hgood hJ1 hν₀0.le hCpr0 hq₀0
      hform hsame
    rw [hkq] at hinit
    have hzZ : z ∈ [z] := List.mem_singleton_self _
    have hbz : M4.IsStabilityBranch (Hs ω) S (timeOf J) z (gZ z) := Or.inl (hgZ z hzZ)
    have hch1 := (not_not.1 fun h => g4 ⟨hinit, h⟩ : ∀ gg : Λ → ℂ, M4.IsStabilityBranch (Hs ω) S (timeOf J) z gg →
      ∀ x y : Λ, matOpNorm (block ((H1 ω - z • 1)⁻¹ - shiftedResolvent (Hs ω) S (timeOf J) z gg) x y) ≤
        J ^ (-(1 / 4 : ℝ))) (gZ z) hbz x y
    -- Proposition 12.1
    have hEnd' := (hEn M hME c hcl hcd j Λ n E 𝒢 [z] hdatum _ _ (Hs ω) g' gZ hHh hHr hg hreg hgZ hgood).1
    have hch2 := hpar J hJh hJ8 cstar hc0 hc1 n Λ hcubeΛ c hcl hcd M hM0 (Hs ω) hHh Cpr p.q₀ p.ν₀ E E' η hCpr0 hq₀0
      hν₀0.le hν₀1 hη0 hηJ g' (gZ z) hg (hgZ z hzZ) hcore hEnd'.1 hEnd'.2 x y
    have h7 : J ^ (-(7 : ℝ)) ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have e : block ((H1 ω - z • 1)⁻¹ - shiftedResolvent (Hs ω) S (timeOf J) (E : ℂ) g') x y =
        block ((H1 ω - z • 1)⁻¹ - shiftedResolvent (Hs ω) S (timeOf J) z (gZ z)) x y +
          block (shiftedResolvent (Hs ω) S (timeOf J) z (gZ z) -
            shiftedResolvent (Hs ω) S (timeOf J) (E : ℂ) g') x y := by
      ext a b
      simp [block]
    rw [hzeq, e, two_mul]
    exact (QD.Lib.M8TailShared.matOpNorm_add_le' _ _).trans (add_le_add hch1 (hch2.trans h7))
  exact det hM1 hSΛ hSΛ' (Hs ω) (H1 ω) H' hHh hco c hc0' hcd hCpr0 hq₀0 hν₀0.le hνe.le hc₀0 hc₀1
    (hEA.trans hA₀2.le) hMJ' hF.large hy0 hy1 hyE hb1Λ hbdΛ hcmp hA.1 hA.2 helim.2 hhop.2.2.1 hhop.1 g' hg hcore _ hfin

end QD.M14Transfer
