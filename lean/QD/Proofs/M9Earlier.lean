module

public import QD.Statements.M9.M9Earlier
public import QD.Statements.M9.Endnorm
public import QD.Statements.M9.Induction
public import QD.Statements.M7.Propagation
public import QD.Proofs.M9Earlier.Conclusion
public import QD.Proofs.M9Earlier.Data
public import QD.Lib.ErrorBoundSmall
public import QD.Lib.GridDiameter
public import QD.Lib.InitialParams
public import QD.Lib.SiteFacts

/-!
# Proof of Lemma 14.3 (estimates at earlier lengths) 

The datum `(Λ', E', 𝒢, {E' + iη})` is good at `s_{J_i}` outside probability `(n')^{-D₀}` by the induction hypothesis. Its item
(G5) is the initial estimate at `E' + iη`, from which Proposition 11.6 is started (`Event.lean`; its event contains that of
Proposition 11.1, so Proposition 11.1 is not used separately). Lemma 14.2 and Proposition 12.1 compare the trace at `E' + iη`
with
that at `E'`, where (G2) holds (`Data.lean`). `Conclusion.lean` collects the conclusions on one path. The hypothesis of
Theorem 3.3 is not used: the statement carries the induction hypothesis itself.
-/

public section

open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ENNReal NNReal ComplexOrder

namespace QD.M9Earlier

/-- The conditions on the number `M` of orbitals which involve `M` alone. -/
lemma eventually_orbitals {ν₀ μ : ℝ} (hν : 0 < ν₀) (hμ : 0 < μ) (CG J₀ Cbulk δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ ∧
      CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ ∧ (M : ℝ) ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ ν₀ ∧
      J₀ ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ∧ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ (-2 : ℝ) ≤ 1 / 2 ∧
      Cbulk * (2 * Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ (-2 : ℝ)) ≤ δ := by
  have hx : Tendsto (fun M : ℕ => (M : ℝ) ^ (0.9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.9)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ (0.9 : ℝ))) atTop atTop := Real.tendsto_exp_atTop.comp hx
  have hneg : ∀ a : ℝ, 0 < a → Tendsto (fun M : ℕ => CG * (M : ℝ) ^ (-a)) atTop (𝓝 0) := fun a ha => by
    simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul CG
  have h2 : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hexp
  have h3 : Tendsto (fun M : ℕ => Cbulk * (2 * Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ (-2 : ℝ))) atTop (𝓝 0) := by
    simpa using (h2.const_mul 2).const_mul Cbulk
  have hM : ∀ᶠ M : ℕ in atTop, (M : ℝ) ≤ Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ ν₀ := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 0.9) ν₀ hν).comp hx
    filter_upwards [h.eventually_le_const one_pos] with M hM
    simp only [Function.comp_apply] at hM
    rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel (by norm_num : (0.9 : ℝ) ≠ 0), Real.rpow_one,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hM
    rwa [← Real.exp_mul, mul_comm]
  rw [Numbers.formBoundExp, Numbers.sameSignExp]
  filter_upwards [eventually_gt_atTop 0, (hneg 0.41 (by norm_num)).eventually_le_const hμ,
    (hneg 0.43 (by norm_num)).eventually_le_const hμ, hM, hexp.eventually_ge_atTop J₀,
    h2.eventually_le_const (u := 1 / 2) (by norm_num), h3.eventually_le_const hδ] with M a b c d e f g
  exact ⟨a, b, c, d, e, f, g⟩

/-- **Lemma 14.3**, from the inputs it uses. -/
theorem proof_core : QD.Endnorm.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.M9Earlier.Stmt := by
  intro hEnd hLp hPc a b ha hab hb cstar hc0 hc12
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = max |a| |b| := ⟨_, rfl⟩
  have hA₀2 : A₀ < 2 := hA₀ ▸
    max_lt (abs_lt.2 ⟨ha, lt_of_le_of_lt hab hb⟩) (abs_lt.2 ⟨lt_of_lt_of_le ha hab, hb⟩)
  have hA₀0 : 0 ≤ A₀ := hA₀ ▸ (abs_nonneg a).trans (le_max_left _ _)
  have hIcc : ∀ x ∈ Set.Icc a b, |x| ≤ A₀ := fun x hx => hA₀ ▸ abs_le_max_abs_abs hx.1 hx.2
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 3 / 2 + A₀ / 4 := ⟨_, rfl⟩
  have hA : A < 2 := by linarith only [hA₀2, hAdef]
  have hA0 : 0 ≤ A := by linarith only [hA₀0, hAdef]
  obtain ⟨CprE, CbE, hE⟩ := hEnd.2 a b ha hab hb cstar hc0 hc12
  refine ⟨max CprE 1, max CbE 0, fun Cpr Cbulk hCpr hCb => ?_⟩
  obtain ⟨ν₀E, γ₂E, hν₀E, hγ₂E, CempE, qE, mE, hE⟩ :=
    hE Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCb)
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  have hCb0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCb
  refine ⟨ν₀E, γ₂E, hν₀E, hγ₂E, fun ν b' b₃ => max (CempE ν b' b₃) 1,
    fun Cemp => max (qE Cemp) (if h : 0 < Cemp then
      max ((event hLp hc0 hc12 hA hA0 hCpr1 h).choose_spec.2.choose : ℝ) (10 ^ 14 + 1) else 0), mE,
    fun p hp hk₁ hk₂ hk₃ hk₄ hν hγ Cemp hCemp hqS hqm hm CG => ?_⟩
  have hCemp0 : 0 < Cemp := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hCemp)
  obtain ⟨M₁, hEM⟩ := hE p hp hk₁ hk₂ hk₃ hk₄ hν hγ Cemp ((le_max_left _ _).trans hCemp)
    ((le_max_left _ _).trans hqS) hqm hm CG
  refine ⟨0, fun D₀ hD₀ Ca Ce ε hε q₁ hq₁ => ?_⟩
  obtain ⟨hν0, hν16, -, hb₃, hq₀, -, -, -, -, -, -, -, hB, -, -⟩ := hp
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := hν16.trans_eq (by
    rw [← Real.rpow_intCast]
    norm_num)
  have hB2 : 2 ≤ p.B := by
    have h := (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB)
    linarith only [h, hb₃]
  obtain ⟨k, hk⟩ := hk₁
  obtain ⟨kq, hkq⟩ := hk₃
  have hqS' := (le_max_right _ _).trans hqS
  rw [dite_eq_left hCemp0, hk] at hqS'
  have hkS : (event hLp hc0 hc12 hA hA0 hCpr1 hCemp0).choose_spec.2.choose ≤ k := by
    exact_mod_cast (le_max_left _ _).trans hqS'
  have hk8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k := by
    have h := (le_max_right _ _).trans hqS'
    rw [zpow_neg, lt_inv_mul_iff₀ (by positivity)]
    norm_num at h ⊢
    linarith only [h]
  have hkq' : (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq := by
    rw [← hkq, ← hk, add_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [le_max_left p.qStar p.m]) (by positivity)) hq₀
  have hCd := (event hLp hc0 hc12 hA hA0 hCpr1 hCemp0).choose_spec.1
  have hlp := (event hLp hc0 hc12 hA hA0 hCpr1 hCemp0).choose_spec.2.choose_spec k hkS hk8 kq hkq'
  generalize (event hLp hc0 hc12 hA hA0 hCpr1 hCemp0).choose = Cd at hCd hlp
  obtain ⟨μlp, hμlp, hlp⟩ := hlp
  have hq₁0 : 0 < q₁ := lt_of_lt_of_le one_pos hq₁
  obtain ⟨C, -, δf, Mδ, hδf, M₀l, J₀l, hlp⟩ := hlp p.ν₀ hν0 hν16' ⌈q₁⌉₊ (Nat.ceil_pos.2 hq₁0)
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min μlp (min (δf ε) (ε / (2 * Cd))) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμdef ▸ lt_min hμlp (lt_min (hδf ε hε) (div_pos hε (mul_pos two_pos hCd)))
  have hμlp' : μ ≤ μlp := hμdef ▸ min_le_left _ _
  have hμδ : μ ≤ δf ε := hμdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hCdμ : Cd * μ ≤ ε / 2 := by
    have h : μ ≤ ε / (2 * Cd) := hμdef ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos two_pos hCd)] at h
    linarith only [h]
  obtain ⟨h₀, htrace⟩ := trace_near hPc
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * √((4 - A ^ 2) / 64))⁻¹ := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (eventually_large hν0 hν16' p.B D₀ C K hε h₀)
  have hev := (((eventually_orbitals hν0 hμ0 CG (max J₀l J₁) Cbulk ((2 - A₀) / 4) (by linarith only [hA₀2])).and
    (eventually_ge_atTop M₁)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀l)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (Mδ ε)).and
      (QD.Lib.ErrorBoundSmall.eventually_errorBoundA_le_of_pos hB2 Ca (half_pos hε)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM c hc hdeg Ω mΩ P ℱ W hW j _ hIH i hi Λ' n' hΛ hn1 hn2 E' hE' η hη1 hη2 𝒢 h𝒢 => ?_⟩
  intro S z Concl
  obtain ⟨Ji, hJi⟩ : ∃ Ji : ℝ, lengthJ M p.B i = Ji := ⟨_, rfl⟩
  rw [hJi] at hn1 hn2 hη2 h𝒢
  obtain ⟨⟨⟨⟨hM0, h41, h43, hMν, hJexp, hexp2, hexpC⟩, hMend⟩, hMlp⟩, hMδ, herr⟩ := hM₀ M hM
  have hJexp' : Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ≤ Ji := by
    have h := QD.Lib.BulkInterval.lengthJ_zero_le (M := M) (le_trans one_le_two hB2) i
    rwa [Numbers.lengthExp, hJi] at h
  have hJ₀ : max J₀l J₁ ≤ Ji := hJexp.trans hJexp'
  have hL : Large p.ν₀ p.B D₀ C K ε h₀ Ji := hJ₁ Ji ((le_max_right _ _).trans hJ₀)
  have hJ2 := hL.two_le
  have hJ1 : 1 ≤ Ji := le_trans one_le_two hJ2
  have hJ0 : 0 < Ji := lt_of_lt_of_le one_pos hJ1
  have hEA : |E'| ≤ A := by
    have h1 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ hab hIcc hE'
    have h2 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB2 hCb0 i (by rwa [Numbers.lengthExp])
    rw [Numbers.lengthExp] at h2
    linarith only [h1, h2, hexpC, hAdef]
  have hn0 : (0 : ℝ) < n' := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hn1
  have : Nonempty Λ' := by
    rw [← Fintype.card_pos_iff, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    exact pow_pos (by exact_mod_cast hn0) 3
  have hη0 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hη1
  have hMJ : (M : ℝ) ≤ Ji ^ p.ν₀ := hMν.trans (Real.rpow_le_rpow (Real.exp_pos _).le hJexp' hν0.le)
  have hlogn : Real.log n' ≤ p.B ^ 3 * Real.log Ji := by
    rw [← Real.log_rpow hJ0]
    exact Real.log_le_log hn0 hn2
  have hsetup : M6.IsInitialSetup p.ν₀ Ji n' M := by
    refine ⟨hJ2, hν0, hν16', hn1, max_le hMJ (le_trans ?_ hL.logSide)⟩
    have hB3 : 1 ≤ p.B ^ 3 := one_le_pow₀ (le_trans one_le_two hB2)
    have hMB : (M : ℝ) ≤ Ji ^ (p.B ^ 3) := by
      refine hMJ.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (hν16'.trans (le_trans ?_ hB3)))
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hpos : 0 < Ji ^ (p.B ^ 3) := Real.rpow_pos_of_pos hJ0 _
    rw [← Real.log_rpow hJ0, ← Real.log_mul two_ne_zero hpos.ne']
    refine Real.log_le_log (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg _)) ?_
    linarith only [hn2, hMB]
  have hdatum : IsDatumAtLevel (Set.Icc a b) M p.B Cbulk i Λ' n' E' 𝒢 [z] := by
    unfold IsDatumAtLevel
    rw [hJi]
    refine ⟨hΛ, hn1, hn2, hE', h𝒢, by simp, η, hη1, hη2, fun w hw => ?_⟩
    rw [List.mem_singleton.1 hw]
    refine ⟨rfl, ?_⟩
    change |E' - E'| ≤ _
    rw [sub_self, abs_zero]
    exact Real.rpow_nonneg hJ0.le _
  have hgrid : (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * Ji := by
    have h1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf Ji : ℝ) := by
      exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
    have h2 : (ellOf Ji : ℝ) < Ji ^ (0.6 : ℝ) + 1 := by
      rw [ellOf, Numbers.cellExp]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)
    have h3 : 1 ≤ Ji ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    linarith only [hL.grid, h1, h2, h3]
  have hbad₁ := hIH i hi Λ' n' E' 𝒢 [z] hdatum
  rw [hJi] at hbad₁
  have hbad₂ := hlp M hMlp Ji ((le_max_left _ _).trans hJ₀) n' hsetup Λ' hΛ c hc hdeg 𝒢 hgrid E' η hEA hη0
    (QD.Lib.InitialParams.isInitialParams_singleton hJ1 hη0.le hη1 hη2) μ hμ0 hμlp' Ω mΩ P ℱ W hW
  have hprob : Real.exp (-(Ji ^ (0.00003 : ℝ))) ≤ (n' : ℝ) ^ (-D₀) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hlogn hD₀
    have h2 := hL.prob
    linarith only [h1, h2]
  refine (measure_mono (fun ω (hω : ¬ Concl ω) => ?_)).trans ((measure_union_le _ _).trans
    ((add_le_add hbad₁ (hbad₂.trans (ENNReal.ofReal_le_ofReal hprob))).trans ?_))
  swap
  · have h := Real.rpow_nonneg hn0.le (-D₀)
    rw [← ENNReal.ofReal_add h h]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h])
  rw [Set.mem_union]
  refine or_iff_not_imp_left.2 fun hGood => ?_
  have hG := not_not.1 hGood
  unfold GoodAtLevel at hG
  rw [hJi] at hG
  obtain ⟨hH, hr, g, hg, hreg, gZ, hsol, hgood⟩ := hG
  have hz : z ∈ [z] := List.mem_singleton_self _
  have hinit := initial_of_good hH hr (hsol z hz) hgood hJ1 hν0.le (le_trans zero_le_one hCpr1)
    (by rw [hkq]; exact Nat.cast_nonneg _) hη0.le h41 h43
  rw [hkq] at hinit
  refine ⟨hinit, fun hF => hω ?_⟩
  have hcr := hgood.1 z hz
  have hE2 := hEM M hMend c hc hdeg i Λ' n' E' 𝒢 [z] hdatum
  dsimp only at hE2
  rw [hJi] at hE2
  have hend := (hE2 _ _ _ g gZ hH hr hg hreg hsol hgood).2 z hz
  have hR : 0 < Ji ^ (3 * p.ν₀ / 4) := Real.rpow_pos_of_pos hJ0 _
  have hR1 : Ji ^ (3 * p.ν₀ / 4) ≤ Ji ^ (0.001 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hJ1 ?_
    have : p.ν₀ ≤ 0.001 := hν16'.trans (by
      rw [Real.rpow_neg (by norm_num)]
      norm_num)
    linarith only [this, hν0]
  have hq₀0 : 0 ≤ p.q₀ := by
    rw [hkq]
    exact Nat.cast_nonneg _
  have htr := htrace Ji hL.threshold cstar hc0 hc12 n' Λ' hΛ c hc hdeg M hM0 _ hH E' η hη0 hη2 g (gZ z) hg
    (hsol z hz) hend.1
    (fun x y => (hcr.2.2 x y).trans ((mul_le_of_le_one_right hR.le
      (QD.Lib.ProfileBounds.profile_le_one (le_trans zero_le_one hCpr1) hq₀0 hJ0.le _ _)).trans hR1))
    (fun x => (QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR) (hcr.2.1 x).1).trans
      ((inv_inv _).trans_le hR1))
    (by
      have e : 1 - timeOf Ji = tauOf Ji := by rw [timeOf, tauOf, sub_sub_cancel]
      rw [traceSolve, e]
      exact hend.2.le)
  intro s hs hs1
  rw [hJi] at hs
  have key := conclusion (q := q₁) (A := A) hL hF hM0 hν0.le (hsol z hz) hcr htr
    (fun Q hQ hbox => (hreg.2.1 Q hQ hbox).1) (herr i) hEA hA hK hη0 hη2 hCd.le hμ0.le hCdμ
    ⟨hε, hμδ, hMδ⟩ (lt_of_lt_of_le one_pos hCpr1) hq₁0 (Nat.le_ceil _) s hs hs1
  rw [← hJi] at key
  exact key

/-- **Lemma 14.3**. Proposition 11.1 and Theorem 3.3 are unused. -/
theorem proof : QD.Endnorm.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.Propagation.Stmt →
    QD.Induction.Stmt → QD.M9Earlier.Stmt :=
  fun hEnd hLp hPc _ _ => proof_core hEnd hLp hPc

end QD.M9Earlier
