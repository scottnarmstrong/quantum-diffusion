module

public import QD.Proofs.M9Base.Grid
public import QD.Proofs.M9Base.Large
public import QD.Proofs.M9Base.Inputs
public import QD.Proofs.M9Base.Antisym
public import QD.Proofs.M9Base.Level
public import QD.Statements.M9.M9Base
public import QD.Statements.M9.M9Locality
public import QD.Statements.M6.Initial
public import QD.Statements.M7.Propagation
public import QD.Lib.BulkInterval

/-!
# Lemma 14.21: the case `j = 0`

With `J = J_0 = exp(M^{0.9})` and `J_- = J^{1/B}`, the event is the intersection of:
Proposition 12.4 at `J` (with the input `M7bEveryJ0Claim`) on the grid of the datum; Proposition 12.4 at
`J_-`, with the empirical constant lowered by one, on a block grid of sides comparable to `J_-^{0.6}`; the event of Proposition
11.6 started at `J_-`; and the event of Lemma 14.12. The excesses at `J` come from those at `J_-` and the
block change. The inputs Lemma 14.10, Proposition 10.3 and Proposition 11.1 are not used separately: the bounds of
Lemma 14.10(i) needed here follow from the initial estimate at `J_-`, and the event of Proposition 11.6 contains that of
Proposition 11.1.
-/

public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Base

/-- An energy of the enlarged bulk interval of level `0` lies in `[-A, A]`, `A = (6 + max{|a|, |b|})/4`, for large `J_0`. -/
lemma abs_energy_le {a b B Cbulk E : ℝ} {M : ℕ} (hab : a ≤ b) (hm2 : max |a| |b| < 2) (hB : 2 ≤ B) (hC : 0 ≤ Cbulk)
    (hE : E ∈ intervalJ (Set.Icc a b) M B Cbulk 0)
    (hbig : max 1 (1 / min (1 / 2) ((2 - max |a| |b|) / (8 * (Cbulk + 1)))) ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp)) :
    |E| ≤ (6 + max |a| |b|) / 4 := by
  set m := max |a| |b| with hm
  set J := Real.exp ((M : ℝ) ^ Numbers.lengthExp) with hJ
  set u := min (1 / 2) ((2 - m) / (8 * (Cbulk + 1))) with hu
  have hu0 : 0 < u := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hJ1 : 1 ≤ J := (le_max_left _ _).trans hbig
  have hJ2 : J ^ (-2 : ℝ) ≤ u := by
    have h1 : 1 / u ≤ J := (le_max_right _ _).trans hbig
    have h2 : J ^ (-2 : ℝ) ≤ J⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    refine h2.trans ?_
    rw [one_div] at h1
    have := inv_anti₀ (inv_pos.2 hu0) h1
    rwa [inv_inv] at this
  have hbe := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) (B := B) (Cbulk := Cbulk) hB hC 0
    (hJ2.trans (min_le_left _ _))
  have h := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := m) hab (fun y hy => by
    rw [hm]
    exact abs_le_max_abs_abs hy.1 hy.2) hE
  have h1 : Cbulk * (2 * J ^ (-2 : ℝ)) ≤ (2 - m) / 4 := by
    have h2 := hJ2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
    linarith
  linarith

/-- **Lemma 14.21**. -/
theorem proof : QD.M1Recover.Stmt → QD.M9Locality.Stmt → QD.M9Smoothing.Stmt → QD.Everylength.Stmt →
    QD.Initial.Stmt → QD.Longprofile.Stmt → QD.Propagation.Stmt → QD.M7bEveryJ0Claim.Stmt → QD.M9Base.Stmt := by
  intro hMR _ hSm hEv _ hLp _ hJ0 a b ha hab hb cstar hc0 hc12
  -- the bulk
  have hm2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hm0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (6 + max |a| |b|) / 4 := ⟨_, rfl⟩
  have hA : A < 2 := by linarith
  have hA0 : 0 ≤ A := by linarith
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hv0 : 0 < √(4 - A ^ 2) / 2 := div_pos (Real.sqrt_pos.2 h4A) two_pos
  obtain ⟨Cprs, Cbulks, hs⟩ := antisym hMR hSm ha hab hb hc0 hc12 hAdef hA
  obtain ⟨Cprj, hj⟩ := good_everyJ0 hJ0 hc0 hc12 hA hA0
  obtain ⟨Cpre, he⟩ := good_everylength hEv hc0 hc12 hA hA0
  refine ⟨max 1 (max Cprs (max Cprj Cpre)), max Cbulks 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  simp only [max_le_iff] at hCpr hCbulk
  obtain ⟨hCpr1, hCprs, hCprj, hCpre⟩ := hCpr
  obtain ⟨hCbulks, hCbulk0⟩ := hCbulk
  obtain ⟨νs, γs, hνs, hγs, Cemps, qs, ms, hs⟩ := hs Cpr Cbulk hCprs hCbulks
  obtain ⟨Cempj, hj⟩ := hj Cpr hCprj
  obtain ⟨Cempe, he⟩ := he Cpr hCpre
  choose qj hqj using hj
  choose qe hqe using he
  have hT := fun (Cemp : ℝ) (hC : 0 < Cemp) => transport hLp hc0 hc12 hA hA0 hCpr1 hC
  choose qlp hlp using hT
  refine ⟨min νs (10 ^ (-16 : ℝ)), γs, lt_min hνs (Real.rpow_pos_of_pos (by norm_num) _), hγs,
    fun ν₀ b₀ b₃ => max (Cemps ν₀ b₀ b₃) (max Cempj (max (Cempe + 1) (max (2 / (√(4 - A ^ 2) / 2)) 2))),
    fun Cemp => max (qs Cemp) (max (if h : Cempj ≤ Cemp then (qj Cemp h : ℝ) else 0)
      (max (if h : Cempe ≤ Cemp - 1 then (qe (Cemp - 1) h : ℝ) else 0)
        (max (if h : 0 < Cemp - 1 then (qlp (Cemp - 1) h : ℝ) else 0) (10 ^ 15)))),
    ms, fun p hp hqS hmm hq0 hqMid hν hγ Cemp hCemp hqStar hqm hm0' => ?_⟩
  -- the constants
  simp only [max_le_iff] at hCemp
  obtain ⟨hCemps, hCempj, hCempe1, hCempv, hCemp2⟩ := hCemp
  have hCempe : Cempe ≤ Cemp - 1 := by linarith
  have hCemp0 : 0 < Cemp - 1 := by linarith
  obtain ⟨k, hk⟩ := hqS
  obtain ⟨kq, hkq⟩ := hq0
  have hkj : qj Cemp hCempj ≤ kq ∧ qe (Cemp - 1) hCempe ≤ kq ∧ qlp (Cemp - 1) hCemp0 ≤ k ∧ (10 : ℝ) ^ 15 ≤ k ∧
      (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq := by
    have h1 := hqStar
    simp only [dite_eq_left hCempj, dite_eq_left hCempe, dite_eq_left hCemp0, max_le_iff] at h1
    obtain ⟨-, h2, h3, h4, h5⟩ := h1
    have h6 := hp.2.2.2.2.1
    rw [hkq, hk] at h6
    have h7 : (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h6
      have := le_max_left (k : ℝ) p.m
      linarith
    have h8 : (k : ℝ) ≤ kq := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hk] at h2 h3 h4 h5
    refine ⟨?_, ?_, by exact_mod_cast h4, h5, h7⟩
    · exact_mod_cast h2.trans h8
    · exact_mod_cast h3.trans h8
  obtain ⟨hkj, hke, hkl, hk15, hk13⟩ := hkj
  have hk8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * k := by
    have h1 : (10 : ℝ) ^ (-6 : ℤ) * (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ (-6 : ℤ) * k :=
      mul_le_mul_of_nonneg_left hk15 (by positivity)
    exact lt_of_lt_of_le (by norm_num) h1
  obtain ⟨μlp, hμlp, hlp⟩ := hlp (Cemp - 1) hCemp0 k hkl hk8 kq hk13
  refine ⟨0, fun N hN => ?_⟩
  -- the run
  have hν0 : 0 < p.ν₀ := hp.1
  have hν16 : p.ν₀ ≤ 10 ^ (-16 : ℝ) := hν.trans (min_le_right _ _)
  have hνz : p.ν₀ ≤ 1 / 8 := hp.2.1.trans (by norm_num)
  have hν8 : 2 * p.ν₀ ≤ 1 / 4 := by linarith
  have hb3 : 26000 * 10 ^ 16 < p.b₃ := hp.2.2.2.1
  have hγ2 : 0 < p.γ₂ := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hB : 1000 ≤ p.B := by
    have h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb3.le
    linarith
  have hB0 : 0 < p.B := by linarith
  have hγ4 : 0 < p.γ₄ := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbb : 10 ^ 3 / p.ν₀ < p.b := hp.2.2.1
  obtain ⟨q₁, hq₁, hq₁big⟩ : ∃ q₁ : ℕ, 1 ≤ q₁ ∧ 8 * (p.B ^ 3 * (N + 3) + 26) ≤ p.γ₄ * q₁ := by
    refine ⟨⌈8 * (p.B ^ 3 * (N + 3) + 26) / p.γ₄⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
    rw [← div_le_iff₀' hγ4]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_add_right _ 1
  obtain ⟨C, hC, δf, M₁, hδf, M₀lp, J₀lp, hlp⟩ := hlp p.ν₀ hν0 hν16 q₁ hq₁
  refine ⟨4 * (2 * C + 1), fun Draw ε hε δ hδ => ?_⟩
  -- the thresholds of the inputs
  obtain ⟨Dout, hDout⟩ : ∃ Dout : ℝ, Dout = max Draw 0 + 1 := ⟨_, rfl⟩
  have hDout1 : 1 ≤ Dout := by
    have := le_max_right Draw 0
    linarith
  obtain ⟨D, J₀s, θ₀, hDD, hθ0, hsm⟩ :=
    hs p hp ⟨k, hk⟩ hmm ⟨kq, hkq⟩ hqMid (hν.trans (min_le_left _ _)) hγ Cemp hCemps
      ((le_max_left _ _).trans hqStar) hqm hm0' Dout (by linarith)
  have hD0 : 0 < D := by linarith
  obtain ⟨M₀e, hev1⟩ := hqe (Cemp - 1) hCempe kq hke p.ν₀ hν0 hν16 p.b hbb D hD0 4 (by norm_num)
  obtain ⟨M₀j, hjv⟩ := hqj Cemp hCempj kq hkj p.ν₀ hν0 hν16 p.B (by linarith) D hD0 6 (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min θ₀ (min μlp (min (δf ε) (√(4 - A ^ 2) / 2 / 2))) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min hθ0 (lt_min hμlp (lt_min (hδf ε hε) (div_pos hv0 two_pos)))
  obtain ⟨Jt, hJt⟩ : ∃ Jt : ℝ, Jt = max 1 (1 / min (1 / 2) ((2 - max |a| |b|) / (8 * (Cbulk + 1)))) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 2 (max (2 / (√(4 - A ^ 2) / 2))
      (max J₀lp (max J₀s (max (4 / δ) (max ((Cpr * q₁) ^ ((q₁ : ℝ) / 2)) Jt))))) := ⟨_, rfl⟩
  -- "for large `M`"
  have hev := (eventually_sizes hB0 hν0 D p.b K ht0).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max M₀e (max M₀j (max M₀lp (M₁ ε))))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat => ?_⟩
  obtain ⟨⟨hM2, hμt, hM05, hKJ, hMb, hMν, hlog16, hlogν, hDM⟩, hMM⟩ := hM₀ M hM
  simp only [max_le_iff] at hMM
  obtain ⟨hMe, hMj, hMlp, hM1⟩ := hMM
  dsimp only
  -- the lengths
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (M : ℝ) ^ (0.9 : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hKJ hMb hMν hlog16 hlogν hDM
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = lengthJ M p.B 0 := ⟨_, rfl⟩
  have hJe : J = Real.exp ((M : ℝ) ^ Numbers.lengthExp) := by
    rw [hJ, QD.Lib.BulkInterval.lengthJ_eq_exp, pow_zero, mul_one]
  have hJx : J = Real.exp x := by rw [hJe, hx, Numbers.lengthExp]
  obtain ⟨Jm, hJm⟩ : ∃ Jm : ℝ, Jm = Real.exp (p.B⁻¹ * x) := ⟨_, rfl⟩
  rw [← hJm] at hKJ hMb
  -- the datum
  rw [← hJ]
  obtain ⟨hcube, hn90, hnB, hEI, hgrid, -, -⟩ := hdat
  rw [← hJ] at hn90 hnB hgrid
  rw [Numbers.minSideExp] at hn90
  obtain ⟨hJJm, hJm1, hJmJ, hJm40, hJn, hMJν, h2ν, hMJm, hJm90, hlog95, hlog16', hlogν', hexp⟩ :=
    sizes (D := D) hB (by linarith) hD0.le hx hJx hJm hM2 hM05 hMν hlog16 hlogν hDM hn90 hnB
  have hM1' : (1 : ℝ) ≤ M := by linarith
  have hJ1 : 1 ≤ J := hJm1.trans hJmJ
  have hJm0 : 0 < Jm := by linarith
  have hJmn : Jm ≤ n := hJmJ.trans hJn
  have hn1' : (1 : ℝ) ≤ n := hJ1.trans hJn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  rw [hK] at hKJ
  simp only [max_le_iff] at hKJ
  obtain ⟨hK2, hKv, hKlp, hKs, hKδ, hKq, hKt⟩ := hKJ
  obtain ⟨a0, rfl⟩ := hcube
  have hcube : IsCubeOfSide (cube a0 n) n := ⟨a0, rfl⟩
  have hcard : Fintype.card (cube a0 n) = n ^ 3 := QD.Lib.SiteFacts.card_of_isCubeOfSide hcube
  have : Nonempty (cube a0 n) := Fintype.card_pos_iff.1 (by rw [hcard]; exact pow_pos hn1 3)
  have hEA : |E| ≤ A := by
    rw [hAdef]
    refine abs_energy_le hab hm2 (by linarith) hCbulk0 hEI ?_
    rw [← hJe, ← hJt]
    exact hKt.trans hJmJ
  -- the smallness
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (M : ℝ) ^ (-0.47 : ℝ) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact Real.rpow_pos_of_pos (by linarith) _
  rw [← hμ, ht] at hμt
  simp only [le_min_iff] at hμt
  obtain ⟨hμθ, hμlp', hμδ, hμv0⟩ := hμt
  have hμv : μ / (√(4 - A ^ 2) / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hv0]
    linarith
  have h046 : μ ≤ 2 * (M : ℝ) ^ (-Numbers.initialErrorExp) := by
    have h5 : μ ≤ (M : ℝ) ^ (-Numbers.initialErrorExp) := by
      rw [hμ, Numbers.initialErrorExp]
      exact Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)
    have h6 : 0 ≤ (M : ℝ) ^ (-Numbers.initialErrorExp) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have h043 : μ ≤ (M : ℝ) ^ (-Numbers.sameSignExp) := by
    rw [hμ, Numbers.sameSignExp]
    exact Real.rpow_le_rpow_of_exponent_le hM1' (by norm_num)
  -- the grids
  have hdg := datumGrid_facts hJ1 hgrid
  obtain ⟨𝒢', hg1, hg2, hg3⟩ := blockGrid_facts (a := a0) (n := n) hJm1 hJmn
  have hc' : ∀ y j, 0 ≤ c y j := fun y j => hc0.le.trans (hc y j)
  -- the four events
  have hA1 := hjv M hMj J (by rw [hJx, hx]) hJ1 n hn90 hnB (cube a0 n) hcube c hc hdeg E hEA 𝒢 hdg.1 hdg.2
    Ω mΩ P ℱ W hW
  rw [← hμ, ← hkq] at hA1
  have hA2 : ∀ W' : LatticeDirection M → ℝ≥0 → Ω → ℝ, IsBrownianFamily P ℱ W' →
      P {ω | ¬ GoodReal (walkMatrix c (cube a0 n)) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢' E
          (hermitianBM (walkMatrix c (cube a0 n)) W' (timeOf Jm).toNNReal ω)} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
    intro W' hW'
    rw [hkq, hμ]
    exact hev1 M hMe Jm hJm1 hMb n hJm90 hlog95 (cube a0 n) hcube c hc hdeg E hEA 𝒢' hg1 hg2 Ω mΩ P ℱ W' hW'
  have hsetup : M6.IsInitialSetup p.ν₀ Jm n M := ⟨hK2, hν0, hν16, hJm90, max_le hMJν hlogν'⟩
  have hgd : (M3.gridDiameter 𝒢' : ℝ) ≤ 4 * Jm := by
    refine hg2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have := Real.rpow_le_rpow_of_exponent_le hJm1 (show (0.6 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hA3 := hlp M hMlp Jm hKlp J hJm1 hJmJ hJm40 n hsetup hJn (cube a0 n) hcube c hc hdeg 𝒢' hgd E hEA μ hμ0 hμlp'
    Ω mΩ P ℱ W hW
  have hA4 := hsm Jm hKs hK2 hKv J hJm40 n M
    ((Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num : (80 : ℝ) ≤ 90)).trans hn90) hnB hJmn hMJm hlog16' c hc hdeg
    (cube a0 n) hcube 𝒢' hg3 E hEA μ hμ0 hμθ Ω mΩ P ℱ W hW hA2
  -- the union bound
  have hu0 : 0 ≤ (n : ℝ) ^ (-Dout) := Real.rpow_nonneg hn0.le _
  have hDu : ((n : ℝ) + M) ^ (-D) ≤ (n : ℝ) ^ (-Dout) :=
    (Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg hDD))
  have hexpu : Real.exp (-(Jm ^ (0.00003 : ℝ))) ≤ (n : ℝ) ^ (-Dout) :=
    hexp.trans (Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg hDD))
  refine le_trans (level_bound P W hc' hdeg 𝒢 𝒢' p hcard hn1 hEA hA hμ0.le hμv h046 h043 hCpr1 hkq hq₁ hJm1 hJmJ hν0
    hν8 h2ν (by linarith) hJJm hγ2 hC.le hN hnB (hKq.trans hJmJ) hq₁big hCempv (Disp := fun ε' => 0 < ε' ∧ μ ≤ δf ε' ∧
      M₁ ε' ≤ M) ⟨hε, hμδ, hM1⟩ hu0 (hA1.trans (ENNReal.ofReal_le_ofReal hDu))
    ((hA2 W hW).trans (ENNReal.ofReal_le_ofReal hDu)) (hA3.trans (ENNReal.ofReal_le_ofReal hexpu)) hA4)
    (ENNReal.ofReal_le_ofReal (four_le hδ hn1' (hKδ.trans hJmn) hDout))

end QD.M9Base
