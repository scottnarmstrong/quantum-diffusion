module

public import QD.Statements.M10.M10Finite
public import QD.Statements.M9.Endnorm
public import QD.Statements.M9.Induction
public import QD.Statements.M7.Longprofile
public import QD.Statements.M1.Stability
public import QD.Proofs.M10Finite.Steps
public import QD.Lib.GoodInitial
public import QD.Lib.LengthLarge
public import QD.Lib.LevelGrid
public import QD.Lib.GridDiameter
public import QD.Lib.SiteFacts
public import QD.Lib.ProfileBounds
public import QD.Lib.CrudeMono

/-!
# Proof of Lemma 15.4 (comparison with the real energy) 

For each triple `(E, E', η)` of the list, Theorem 3.3 at the datum `(Λ, E, 𝒢, {E' + iη})` gives (G1) and (G5). Lemma 14.2 and
Proposition 12.1 compare the resolvents at `E` and at `z = E' + iη` at the time `s_J`; (G5) is the initial estimate at `z`, from
which Proposition 11.1 bounds the change of each block up to the time one (`Steps.lean`). The block bound of Proposition 11.6 used
in
the paper is part of the statement of Proposition 11.1, and the upper solution of (G5) is used throughout, so Proposition 11.6 and
Proposition 5.1 are not used separately.
-/

public section

open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M10Finite

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The conditions on the length `J` used for one triple and in the union over the list. -/
lemma eventually_length {ν₀ : ℝ} (hν : 0 < ν₀) (B K h₀ J₀ : ℝ) : ∀ᶠ J : ℝ in atTop,
    2 ≤ J ∧ h₀ ≤ J ∧ J₀ ≤ J ∧ 6 * J ^ (0.6 : ℝ) ≤ J ∧ Real.log 2 + B ^ 3 * Real.log J ≤ J ^ ν₀ ∧
      K * B ^ 3 * Real.log J ≤ J ^ (0.00003 : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop h₀, eventually_ge_atTop J₀,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop 6,
    (tendsto_rpow_atTop hν).eventually_ge_atTop (2 * Real.log 2),
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (2 * B ^ 3) hν,
    QD.Lib.LengthLarge.eventually_const_mul_log_le_rpow (K * B ^ 3) (by norm_num : (0 : ℝ) < 0.00003)]
    with J h2 hh hJ h6 hl2 hlog hprob
  have hJ0 : 0 < J := by linarith only [h2]
  refine ⟨h2, hh, hJ, ?_, by linarith only [hl2, hlog], hprob⟩
  refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hJ0.le _)).trans_eq ?_
  rw [← Real.rpow_add hJ0]
  norm_num

/-- **The union over the list** (proof of Lemma 15.4, "We take `D₀ > D+k+2` for the union"): at most `n^k` events, each of
probability at
most `2n^{-(D+k+2)}`. -/
lemma union_bound {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (L : Finset ι) (bad : Set Ω) (B : ι → Set Ω)
    {n k : ℕ} {D : ℝ} (hn : (2 : ℝ) ≤ n) (hcard : (L.card : ℝ) ≤ (n : ℝ) ^ k) (hsub : bad ⊆ ⋃ e ∈ L, B e)
    (hB : ∀ e ∈ L, P (B e) ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-(D + k + 2)))) :
    P bad ≤ ENNReal.ofReal ((n : ℝ) ^ (-D)) := by
  have hn0 : (0 : ℝ) < n := by linarith only [hn]
  have hp : 0 ≤ 2 * (n : ℝ) ^ (-(D + k + 2)) := mul_nonneg zero_le_two (Real.rpow_nonneg hn0.le _)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le L B).trans ((Finset.sum_le_sum hB).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard hp).trans ?_)
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith only [hn]
  have e : (n : ℝ) ^ (-D) = (n : ℝ) ^ k * (n : ℝ) ^ (-(D + k + 2)) * (n : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    ring_nf
  rw [e, mul_left_comm, mul_comm 2]
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _))

/-- **The conclusions on one path** (proof of Lemma 15.4): the comparison at `s_J` and the change of each block
afterwards. -/
lemma path_bounds {S : Matrix Λ Λ ℝ} {J E : ℝ} {z : ℂ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gz : Λ → ℂ}
    (hC : Continues S J z H) (hgz : IsUpperSolution (H (timeOf J).toNNReal) S (timeOf J) z gz)
    (hcmp : ∀ x y, matOpNorm (block (shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) z gz -
      shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) (E : ℂ) g) x y) ≤ J ^ (-7 : ℝ)) :
    ∀ s : ℝ≥0, (timeOf J).toNNReal ≤ s → s ≤ 1 →
      (∃ g' : Λ → ℂ, IsUpperSolution (H s) S s z g') ∧
      ∀ g' : Λ → ℂ, IsUpperSolution (H s) S s z g' → ∀ x y : Λ,
        matOpNorm (block (shiftedResolvent (H s) S s z g' -
          shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) (E : ℂ) g) x y) ≤
          J ^ (-7 : ℝ) + J ^ (-(1 / 4 : ℝ)) := by
  intro s hs hs1
  refine ⟨(hC s hs hs1).1, fun g' hg' x y => ?_⟩
  have hlater := (hC s hs hs1).2 gz g' hgz hg' x y
  have e : ∀ A B C : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, block (A - C) x y = block (A - B) x y + block (B - C) x y := by
    intro A B C
    ext i j
    simp only [block, Matrix.sub_apply, Matrix.add_apply]
    ring
  have htri : ∀ X Y : Matrix (Fin M) (Fin M) ℂ, matOpNorm (X + Y) ≤ matOpNorm X + matOpNorm Y := by
    intro X Y
    unfold matOpNorm
    rw [map_add]
    exact norm_add_le _ _
  rw [e _ (shiftedResolvent (H (timeOf J).toNNReal) S (timeOf J) z gz), add_comm (J ^ (-7 : ℝ))]
  exact (htri _ _).trans (add_le_add hlater (hcmp x y))

/-- **Lemma 15.4**. -/
theorem proof : QD.Endnorm.Stmt → QD.Longprofile.Stmt → QD.Paramchange.Stmt → QD.Propagation.Stmt →
    QD.Stability.Stmt → QD.Induction.Stmt → QD.M10Finite.Stmt := by
  intro hEnd _ hPc hProp _ hInd cstar hc0 hc12 a b ha hab hb
  obtain ⟨CprI, CbI, hI⟩ := hInd a b ha hab hb cstar hc0 hc12
  obtain ⟨CprE, CbE, hE⟩ := hEnd.2 a b ha hab hb cstar hc0 hc12
  refine ⟨max (max CprI CprE) 1, fun Cpr hCpr => ?_⟩
  obtain ⟨Cbulk, hCbulk⟩ : ∃ C : ℝ, C = max (max CbI CbE) 0 := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cbulk := hCbulk ▸ le_max_right _ _
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  have hCprm := (le_max_left _ _).trans hCpr
  obtain ⟨νI, γI, hνI, hγI, CempI, qI, mI, hI⟩ := hI Cpr Cbulk ((le_max_left _ _).trans hCprm)
    (hCbulk ▸ (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨νE, γE, hνE, hγE, CempE, qE, mE, hE⟩ := hE Cpr Cbulk ((le_max_right _ _).trans hCprm)
    (hCbulk ▸ (le_max_right _ _).trans (le_max_left _ _))
  refine ⟨min νI νE, min γI γE, lt_min hνI hνE, lt_min hγI hγE,
    fun ν b' b₃ => max (max (CempI ν b' b₃) (CempE ν b' b₃)) 1,
    fun Cemp => max (max (qI Cemp) (qE Cemp)) (if h : 0 < Cemp then
      max ((continuation_event hProp hc0 hc12 ha hab hb hCpr1 h).choose : ℝ) (10 ^ 14 + 1) else 0),
    fun q => max (mI q) (mE q), fun p hp hk₁ hk₂ hk₃ hk₄ hν hγ Cemp hCemp hqS hqm hm => ?_⟩
  intro ν₀ q₀ B k D hD
  have hCemp0 : 0 < Cemp := one_pos.trans_le ((le_max_right _ _).trans hCemp)
  have hCempm := (le_max_left _ _).trans hCemp
  have hqSm := (le_max_left _ _).trans hqS
  obtain ⟨CG, hI⟩ := hI p hp hk₁ hk₂ hk₃ hk₄ (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans hCempm) ((le_max_left _ _).trans hqSm) hqm ((le_max_left _ _).trans hm)
  obtain ⟨D₀min, hI⟩ := hI CG le_rfl
  obtain ⟨Ca, Ce, M₀I, hI⟩ := hI (max D₀min (D + k + 2)) (le_max_left _ _)
  obtain ⟨M₀E, hE⟩ := hE p hp hk₁ hk₂ hk₃ hk₄ (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans hCempm) ((le_max_right _ _).trans hqSm) hqm ((le_max_right _ _).trans hm) CG
  obtain ⟨hν0, hν16, -, hb₃, hq₀, -, -, -, -, -, -, -, hB, -, -⟩ := hp
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := hν16.trans_eq (by
    rw [← Real.rpow_intCast]
    norm_num)
  have hB2 : 2 ≤ p.B := by
    have h := (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB)
    linarith only [h, hb₃]
  have hB1 : 1 ≤ p.B := one_le_two.trans hB2
  obtain ⟨kk, hkk⟩ := hk₁
  obtain ⟨kq, hkq⟩ := hk₃
  have hqS' := (le_max_right _ _).trans hqS
  rw [dite_eq_left hCemp0, hkk] at hqS'
  have hkS : (continuation_event hProp hc0 hc12 ha hab hb hCpr1 hCemp0).choose ≤ kk := by
    exact_mod_cast (le_max_left _ _).trans hqS'
  have hk8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * kk := by
    have h := (le_max_right _ _).trans hqS'
    rw [zpow_neg, lt_inv_mul_iff₀ (by positivity)]
    norm_num at h ⊢
    linarith only [h]
  have hkq' : (10 : ℝ) ^ (13 : ℕ) * ((kk : ℝ) + 1) < kq := by
    rw [← hkq, ← hkk, add_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [le_max_left p.qStar p.m]) (by positivity)) hq₀
  obtain ⟨μ, hμ, hprop⟩ := (continuation_event hProp hc0 hc12 ha hab hb hCpr1 hCemp0).choose_spec kk hkS hk8 kq hkq'
  obtain ⟨M₀P, J₀P, hprop⟩ := hprop p.ν₀ hν0 hν16'
  obtain ⟨h₀, hcmp⟩ := compare_near hPc
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ M : ℕ in atTop, CG * (M : ℝ) ^ (-c) ≤ μ := fun c hc => by
    have h := ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul CG
    rw [mul_zero] at h
    exact h.eventually_le_const hμ
  have hlen := QD.Lib.LengthLarge.eventually_forall_lengthJ hB1 (eventually_length hν0 p.B (D + k + 2) h₀ J₀P)
  have hev := (eventually_ge_atTop M₀I).and <| (eventually_ge_atTop M₀E).and <|
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop M₀P).and <| (eventually_gt_atTop 0).and <|
    (hsmall Numbers.formBoundExp (by unfold Numbers.formBoundExp; norm_num)).and <|
    (hsmall Numbers.sameSignExp (by unfold Numbers.sameSignExp; norm_num)).and <|
    (QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0).and hlen
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM cf hc hdeg Ω mΩ P ℱ W hW j n Λ hΛ => ?_⟩
  intro J hn1 hn2 L hcard hL S sJ
  obtain ⟨hMI, hME, hMP, hM0, h41, h43, hMν, hlen⟩ := hM₀ M hM
  obtain ⟨hJ2, hJh, hJP, hJgrid, hJside, hJprob⟩ := hlen j
  have hMJ : (M : ℝ) ≤ J ^ p.ν₀ := hMν j
  have hJ1 : 1 ≤ J := one_le_two.trans hJ2
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hJn : J ≤ (n : ℝ) := by
    refine le_trans ?_ hn1
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (1 : ℝ) ≤ 90 by norm_num)
  have hn2' : (2 : ℝ) ≤ n := le_trans hJ2 hJn
  have hn0 : (0 : ℝ) < n := two_pos.trans_le hn2'
  have : Nonempty Λ := by
    rw [← Fintype.card_pos_iff, QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]
    exact pow_pos (by exact_mod_cast hn0) 3
  have h06 : J ^ (0.6 : ℝ) ≤ J := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ1 (show (0.6 : ℝ) ≤ 1 by norm_num)
  obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf J) Λ 𝒢 := by
    have hpos : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
    have hle : ellOf J ≤ n := Nat.ceil_le.2 (h06.trans hJn)
    obtain ⟨a₀, rfl⟩ := hΛ
    exact QD.Lib.LevelGrid.exists_isGridOfLevel a₀ hpos hle
  have hgrid : (M3.gridDiameter 𝒢 : ℝ) ≤ 1 * J := by
    have h1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by
      exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h𝒢
    have h2 : (ellOf J : ℝ) < J ^ (0.6 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hJ0.le _)
    have h3 : 1 ≤ J ^ (0.6 : ℝ) := Real.one_le_rpow hJ1 (by norm_num)
    linarith only [hJgrid, h1, h2, h3]
  have hsetup : M6.IsInitialSetup p.ν₀ J n M := by
    refine ⟨hJ2, hν0, hν16', hn1, max_le hMJ (le_trans ?_ hJside)⟩
    have hexp : p.ν₀ ≤ p.B ^ 3 :=
      (hν16'.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))).trans (one_le_pow₀ hB1)
    have hMB : (M : ℝ) ≤ J ^ (p.B ^ 3) := hMJ.trans (Real.rpow_le_rpow_of_exponent_le hJ1 hexp)
    rw [← Real.log_rpow hJ0, ← Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hJ0 _).ne']
    refine Real.log_le_log (add_pos_of_pos_of_nonneg hn0 (Nat.cast_nonneg _)) ?_
    have hnB : (n : ℝ) ≤ J ^ (p.B ^ 3) := hn2
    linarith only [hnB, hMB]
  have hpow : Real.exp (-(J ^ (0.00003 : ℝ))) ≤ (n : ℝ) ^ (-(D + k + 2)) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    have hlog : Real.log n ≤ p.B ^ 3 * Real.log J := by
      rw [← Real.log_rpow hJ0]
      exact Real.log_le_log hn0 hn2
    have h1 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ D + k + 2 by positivity)
    linarith only [h1, hJprob]
  have hdatum : ∀ e ∈ L, IsDatumAtLevel (Set.Icc a b) M p.B Cbulk j Λ n e.1 𝒢 [⟨e.2.1, e.2.2⟩] := by
    intro e he
    obtain ⟨hE₁, -, hEE, hηn, hηJ⟩ := hL e he
    refine ⟨hΛ, hn1, hn2, QD.Lib.LengthLarge.mem_intervalJ_of_mem_Icc ha hb hCb0 M j hE₁, h𝒢, by simp,
      e.2.2, hηn, hηJ, fun z hz => ?_⟩
    rw [List.mem_singleton.1 hz]
    exact ⟨rfl, hEE⟩
  refine union_bound P L _ (fun e =>
    {ω | ¬ GoodAtLevel Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG cf j e.1 𝒢 [⟨e.2.1, e.2.2⟩] (errorBoundA M p.B Ca j)
        (errorBoundE M p.B Ce p.γ₃ j) (hermitianBM S W (timeOf J).toNNReal ω)} ∪
    {ω | M6.InitialEstimateUpper S Cpr p.ν₀ Cemp kq J μ 𝒢 [⟨e.2.1, e.2.2⟩] (hermitianBM S W (timeOf J).toNNReal ω) ∧
      ¬ Continues S J ⟨e.2.1, e.2.2⟩ (fun u => hermitianBM S W u ω)}) hn2' hcard ?_ (fun e he => ?_)
  swap
  · obtain ⟨-, hE₂, -, hηn, hηJ⟩ := hL e he
    have hfirst := (hI M hMI cf hc hdeg Ω mΩ P ℱ W hW j Λ n e.1 𝒢 _ (hdatum e he)).1
    have hsecond := hprop M hMP J hJP n hsetup Λ hΛ cf hc hdeg 𝒢 hgrid e.2.1 e.2.2 hE₂
      ((Real.rpow_pos_of_pos hn0 _).trans_le hηn) hηn hηJ Ω mΩ P ℱ W hW
    have hp : 0 ≤ (n : ℝ) ^ (-(D + k + 2)) := Real.rpow_nonneg hn0.le _
    rw [two_mul, ENNReal.ofReal_add hp hp]
    refine (measure_union_le _ _).trans (add_le_add (hfirst.trans ?_) (hsecond.trans (ENNReal.ofReal_le_ofReal hpow)))
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hn2') (neg_le_neg (le_max_right _ _)))
  intro ω hω
  by_contra hno
  refine hω fun e he => ?_
  obtain ⟨hgood, hcont⟩ := not_or.1 fun h => hno (Set.mem_iUnion₂.2 ⟨e, he, h⟩)
  obtain ⟨-, -, -, hηn, hηJ⟩ := hL e he
  have hη0 : 0 < e.2.2 := (Real.rpow_pos_of_pos hn0 _).trans_le hηn
  have hG := not_not.1 hgood
  unfold GoodAtLevel at hG
  obtain ⟨hH, hr, g, hg, hreg, gZ, hsol, hcl⟩ := hG
  intro z
  have hz : z = ⟨e.2.1, e.2.2⟩ := (Complex.mk_eq_add_mul_I _ _).symm
  clear_value z
  subst hz
  have hkq0 : 0 ≤ p.q₀ := hkq ▸ Nat.cast_nonneg _
  have hinit := QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses (μ := μ) hH hr hsol hcl hJ1 hν0.le
    (zero_le_one.trans hCpr1) hkq0 h41 h43
  rw [hkq] at hinit
  have hC : Continues S J ⟨e.2.1, e.2.2⟩ (fun u => hermitianBM S W u ω) :=
    by_contra fun h => hcont ⟨hinit, h⟩
  have hgz := hsol _ (List.mem_singleton_self (⟨e.2.1, e.2.2⟩ : ℂ))
  have hend := hE M hME cf hc hdeg j Λ n e.1 𝒢 _ (hdatum e he)
  dsimp only at hend
  have hinv := (hend _ _ _ g gZ hH hr hg hreg hsol hcl).1
  have hcr := hreg.1.1
  have hR : 0 < J ^ (p.ν₀ / 2) := Real.rpow_pos_of_pos hJ0 _
  have hRlt : J ^ (p.ν₀ / 2) < J ^ (0.001 : ℝ) := by
    refine Real.rpow_lt_rpow_of_exponent_lt (one_lt_two.trans_le hJ2) ?_
    have : p.ν₀ ≤ 0.001 := hν16'.trans (by
      rw [Real.rpow_neg (by norm_num)]
      norm_num)
    linarith only [this]
  have hnorm : ‖(⟨e.2.1, e.2.2⟩ : ℂ) - (e.1 : ℂ)‖ ≤ 2 * J ^ (-10 : ℝ) := by
    have e1 : (⟨e.2.1, e.2.2⟩ : ℂ) - (e.1 : ℂ) = ((e.2.1 - e.1 : ℝ) : ℂ) + (e.2.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [e1, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hL e he).2.2.1
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη0.le]
      exact hηJ
  have hnear := hcmp J hJh cstar hc0 hc12 n Λ hΛ cf hc hdeg M hM0 _ hH e.1 ⟨e.2.1, e.2.2⟩ hη0 hηJ hnorm g _ hg hgz
    hinv.1
    (fun x y => (hcr.2.2 x y).trans_lt <| (mul_le_of_le_one_right hR.le
      (QD.Lib.ProfileBounds.profile_le_one (zero_le_one.trans hCpr1) hkq0 hJ0.le _ _)).trans_lt hRlt)
    (fun x => (QD.Lib.CrudeMono.norm_inv_le_of_posSemidef_sub (inv_pos.2 hR) (hcr.2.1 x).1).trans_lt
      ((inv_inv _).trans_lt hRlt))
    hinv.2
  have htime : 0 ≤ timeOf J := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num))
  have hsJr : (sJ : ℝ) = timeOf J := Real.coe_toNNReal _ htime
  refine ⟨g, ?_⟩
  rw [hsJr]
  exact ⟨hg, hcr, path_bounds hC hgz hnear⟩

end QD.M10Finite
