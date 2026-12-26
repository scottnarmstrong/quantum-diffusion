module

public import QD.Lib.M9BaseCore.Grid
public import QD.Lib.M9BaseCore.Large
public import QD.Lib.M9BaseCore.Inputs
public import QD.Lib.M9BaseCore.Transport
public import QD.Lib.M9BaseCore.Endpoint
public import QD.Lib.SiteFacts

/-!
# The run of Lemma 14.21 at the length `J₀`

With `J = J₀ = exp(M^{0.9})` and `J_- = J^{1/B}`, outside probability `δ n^{-D_raw}` three
events hold together on a datum of level `0`: Proposition 12.4 at `J` (with the input `M7bEveryJ0Claim`) on the grid of
the datum; Proposition 12.4 at `J_-`, with the empirical constant lowered by one, on a block grid of sides comparable
to `J_-^{0.6}`; and the event of Proposition 11.6 started at `J_-`, with far blocks of any fixed order `q₁`.

`measure_four_le` is moved from `QD.Proofs.M9Base.Level` (for `M9BaseextraClaim`), unchanged except for the namespace;
`run` is the construction in the proof of `QD.M9Base.proof` (`QD.Proofs.M9Base`), in general form: the order `q₁`, the
displacement tolerance `ε` and a lower bound `K` on `J_-` are parameters, and the events of Lemma 14.12 are left out.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.Lib.M9BaseCore

/-- The union bound for the four failure events. -/
lemma measure_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {B1 B2 B3 B4 bad : Set Ω} {u : ℝ} (hu : 0 ≤ u)
    (hsub : bad ⊆ B1 ∪ B2 ∪ B3 ∪ B4) (h1 : P B1 ≤ ENNReal.ofReal u) (h2 : P B2 ≤ ENNReal.ofReal u)
    (h3 : P B3 ≤ ENNReal.ofReal u) (h4 : P B4 ≤ ENNReal.ofReal u) : P bad ≤ ENNReal.ofReal (4 * u) := by
  have e : ENNReal.ofReal (4 * u) = ENNReal.ofReal u + ENNReal.ofReal u + ENNReal.ofReal u + ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_add hu hu, ← ENNReal.ofReal_add (by positivity) hu, ← ENNReal.ofReal_add (by positivity) hu]
    congr 1
    ring
  rw [e]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ h4))
  refine (measure_union_le _ _).trans (add_le_add ?_ h3)
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- **The run of Lemma 14.21**: the real events at `J₀` and at `J_- = J₀^{1/B}` and the
event of Proposition 11.6 from `J_-` to `J₀`, together, outside probability `δ n^{-D_raw}`. -/
theorem run (hEv : QD.Everylength.Stmt) (hLp : QD.Longprofile.Stmt) (hJ0 : QD.M7bEveryJ0Claim.Stmt) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) :
    ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr → ∃ (Cemp₀ : ℝ) (qStar₀ : ℝ → ℝ),
    ∀ p : M9.Params, p.Admissible → (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.q₀ = k) →
    ∀ Cemp : ℝ, Cemp₀ ≤ Cemp → qStar₀ Cemp ≤ p.qStar →
    ∀ q₁ : ℕ, 1 ≤ q₁ → ∃ C : ℝ, 0 < C ∧
    ∀ Cbulk : ℝ, 0 ≤ Cbulk → ∀ Draw ε δ K : ℝ, 0 < ε → 0 < δ →
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ),
      IsDatumAtLevel (Set.Icc a b) M p.B Cbulk 0 Λ n E 𝒢 [] →
      ∃ (Jm : ℝ) (𝒢' : Finpartition Λ),
        lengthJ M p.B 0 = Jm ^ p.B ∧ 1 ≤ Jm ∧ K ≤ Jm ∧ 2 ≤ Jm ^ p.ν₀ ∧
        P {ω | ¬ (GoodReal (walkMatrix c Λ) Cpr p.ν₀ Cemp p.q₀ (lengthJ M p.B 0) ((M : ℝ) ^ (-0.47 : ℝ)) 𝒢 E
              (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B 0)).toNNReal ω) ∧
            GoodReal (walkMatrix c Λ) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm ((M : ℝ) ^ (-0.47 : ℝ)) 𝒢' E
              (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω) ∧
            Moved (walkMatrix c Λ) Cpr q₁ p.ν₀ (lengthJ M p.B 0) Jm C E (fun ε' => ε' = ε)
              (hermitianBM (walkMatrix c Λ) W (timeOf Jm).toNNReal ω)
              (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M p.B 0)).toNNReal ω))} ≤
          ENNReal.ofReal (δ * (n : ℝ) ^ (-Draw)) := by
  -- the bulk
  have hm2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hm0 : 0 ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (6 + max |a| |b|) / 4 := ⟨_, rfl⟩
  have hA : A < 2 := by linarith
  have hA0 : 0 ≤ A := by linarith
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hv0 : 0 < √(4 - A ^ 2) / 2 := div_pos (Real.sqrt_pos.2 h4A) two_pos
  obtain ⟨Cprj, hj⟩ := good_everyJ0 hJ0 hc0 hc12 hA hA0
  obtain ⟨Cpre, he⟩ := good_everylength hEv hc0 hc12 hA hA0
  refine ⟨max 1 (max Cprj Cpre), fun Cpr hCpr => ?_⟩
  simp only [max_le_iff] at hCpr
  obtain ⟨hCpr1, hCprj, hCpre⟩ := hCpr
  obtain ⟨Cempj, hj⟩ := hj Cpr hCprj
  obtain ⟨Cempe, he⟩ := he Cpr hCpre
  choose qj hqj using hj
  choose qe hqe using he
  have hT := fun (Cemp : ℝ) (hC : 0 < Cemp) => transport hLp hc0 hc12 hA hA0 hCpr1 hC
  choose qlp hlp using hT
  refine ⟨max Cempj (max (Cempe + 1) (max (2 / (√(4 - A ^ 2) / 2)) 2)),
    fun Cemp => max (if h : Cempj ≤ Cemp then (qj Cemp h : ℝ) else 0)
      (max (if h : Cempe ≤ Cemp - 1 then (qe (Cemp - 1) h : ℝ) else 0)
        (max (if h : 0 < Cemp - 1 then (qlp (Cemp - 1) h : ℝ) else 0) (10 ^ 15))),
    fun p hp hqS hq0 Cemp hCemp hqStar q₁ hq₁ => ?_⟩
  -- the constants
  simp only [max_le_iff] at hCemp
  obtain ⟨hCempj, hCempe1, hCempv, hCemp2⟩ := hCemp
  have hCempe : Cempe ≤ Cemp - 1 := by linarith
  have hCemp0 : 0 < Cemp - 1 := by linarith
  obtain ⟨k, hk⟩ := hqS
  obtain ⟨kq, hkq⟩ := hq0
  have hkj : qj Cemp hCempj ≤ kq ∧ qe (Cemp - 1) hCempe ≤ kq ∧ qlp (Cemp - 1) hCemp0 ≤ k ∧ (10 : ℝ) ^ 15 ≤ k ∧
      (10 : ℝ) ^ (13 : ℕ) * ((k : ℝ) + 1) < kq := by
    have h1 := hqStar
    simp only [dite_eq_left hCempj, dite_eq_left hCempe, dite_eq_left hCemp0, max_le_iff] at h1
    obtain ⟨h2, h3, h4, h5⟩ := h1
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
  have hν0 : 0 < p.ν₀ := hp.1
  have hν16 : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact hp.2.1
  obtain ⟨C, hC, δf, M₁, hδf, M₀lp, J₀lp, hlp⟩ := hlp p.ν₀ hν0 hν16 q₁ hq₁
  refine ⟨C, hC, fun Cbulk hCbulk0 Draw ε δ K hε hδ => ?_⟩
  -- the run
  have hνz : p.ν₀ ≤ 1 / 8 := hν16.trans (by norm_num)
  have hb3 : 26000 * 10 ^ 16 < p.b₃ := hp.2.2.2.1
  have hB : 1000 ≤ p.B := by
    have h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have : (1 : ℝ) ≤ p.b₃ := le_trans (by norm_num) hb3.le
    linarith
  have hB0 : 0 < p.B := by linarith
  have hbb : 10 ^ 3 / p.ν₀ < p.b := hp.2.2.1
  -- the thresholds of the inputs
  obtain ⟨Dout, hDout⟩ : ∃ Dout : ℝ, Dout = max Draw 0 + 1 := ⟨_, rfl⟩
  have hDout1 : 1 ≤ Dout := by
    have := le_max_right Draw 0
    linarith
  obtain ⟨D, hDD⟩ : ∃ D : ℝ, Dout ≤ D := ⟨Dout, le_rfl⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨M₀e, hev1⟩ := hqe (Cemp - 1) hCempe kq hke p.ν₀ hν0 hν16 p.b hbb D hD0 4 (by norm_num)
  obtain ⟨M₀j, hjv⟩ := hqj Cemp hCempj kq hkj p.ν₀ hν0 hν16 p.B (by linarith) D hD0 6 (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min μlp (min (δf ε) (√(4 - A ^ 2) / 2 / 2)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min hμlp (lt_min (hδf ε hε) (div_pos hv0 two_pos))
  obtain ⟨Jt, hJt⟩ : ∃ Jt : ℝ, Jt = max 1 (1 / min (1 / 2) ((2 - max |a| |b|) / (8 * (Cbulk + 1)))) := ⟨_, rfl⟩
  obtain ⟨K', hK⟩ : ∃ K' : ℝ, K' = max 2 (max (2 / (√(4 - A ^ 2) / 2)) (max J₀lp (max (4 / δ) (max K Jt)))) :=
    ⟨_, rfl⟩
  -- "for large `M`"
  have hev := (eventually_sizes hB0 hν0 D p.b K' ht0).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max M₀e (max M₀j (max M₀lp (M₁ ε))))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun M hM c hc hdeg Ω mΩ P ℱ W hW Λ n E 𝒢 hdat => ?_⟩
  obtain ⟨⟨hM2, hμt, hM05, hKJ, hMb, hMν, hlog16, hlogν, hDM⟩, hMM⟩ := hM₀ M hM
  simp only [max_le_iff] at hMM
  obtain ⟨hMe, hMj, hMlp, hM1⟩ := hMM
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
  have hJ1 : 1 ≤ J := hJm1.trans hJmJ
  have hJmn : Jm ≤ n := hJmJ.trans hJn
  have hn1' : (1 : ℝ) ≤ n := hJ1.trans hJn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  rw [hK] at hKJ
  simp only [max_le_iff] at hKJ
  obtain ⟨hK2, hKv, hKlp, hKδ, hKK, hKt⟩ := hKJ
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
  rw [← hμ]
  rw [← hμ, ht] at hμt
  simp only [le_min_iff] at hμt
  obtain ⟨hμlp', hμδ, -⟩ := hμt
  -- the grids
  have hdg := datumGrid_facts hJ1 hgrid
  obtain ⟨𝒢', hg1, hg2, -⟩ := blockGrid_facts (a := a0) (n := n) hJm1 hJmn
  -- the three events
  have hA1 := hjv M hMj J (by rw [hJx, hx]) hJ1 n hn90 hnB (cube a0 n) hcube c hc hdeg E hEA 𝒢 hdg.1 hdg.2
    Ω mΩ P ℱ W hW
  rw [← hμ, ← hkq] at hA1
  have hA2 : P {ω | ¬ GoodReal (walkMatrix c (cube a0 n)) Cpr p.ν₀ (Cemp - 1) p.q₀ Jm μ 𝒢' E
      (hermitianBM (walkMatrix c (cube a0 n)) W (timeOf Jm).toNNReal ω)} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D)) := by
    rw [hkq, hμ]
    exact hev1 M hMe Jm hJm1 hMb n hJm90 hlog95 (cube a0 n) hcube c hc hdeg E hEA 𝒢' hg1 hg2 Ω mΩ P ℱ W hW
  have hsetup : M6.IsInitialSetup p.ν₀ Jm n M := ⟨hK2, hν0, hν16, hJm90, max_le hMJν hlogν'⟩
  have hgd : (M3.gridDiameter 𝒢' : ℝ) ≤ 4 * Jm := by
    refine hg2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have := Real.rpow_le_rpow_of_exponent_le hJm1 (show (0.6 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hA3 := hlp M hMlp Jm hKlp J hJm1 hJmJ hJm40 n hsetup hJn (cube a0 n) hcube c hc hdeg 𝒢' hgd E hEA μ hμ0 hμlp'
    Ω mΩ P ℱ W hW
  refine ⟨Jm, 𝒢', hJJm, hJm1, hKK, h2ν, ?_⟩
  -- the union bound
  have hu0 : 0 ≤ (n : ℝ) ^ (-Dout) := Real.rpow_nonneg hn0.le _
  have hDu : ((n : ℝ) + M) ^ (-D) ≤ (n : ℝ) ^ (-Dout) :=
    (Real.rpow_le_rpow_of_nonpos hn0 (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg hDD))
  have hexpu : Real.exp (-(Jm ^ (0.00003 : ℝ))) ≤ (n : ℝ) ^ (-Dout) :=
    hexp.trans (Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg hDD))
  have h4 : P (∅ : Set Ω) ≤ ENNReal.ofReal ((n : ℝ) ^ (-Dout)) := by
    rw [measure_empty]
    exact zero_le
  refine le_trans (measure_four_le P hu0 (fun ω hω => ?_) (hA1.trans (ENNReal.ofReal_le_ofReal hDu))
    (hA2.trans (ENNReal.ofReal_le_ofReal hDu)) (hA3.trans (ENNReal.ofReal_le_ofReal hexpu)) h4)
    (ENNReal.ofReal_le_ofReal (four_le hδ hn1' (hKδ.trans hJmn) hDout))
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨h1, h2'⟩, h3⟩, -⟩ := hcon
  refine Set.mem_ofPred.1 hω ?_
  have hG1 := not_not.1 (mt Set.mem_ofPred.2 h1)
  have hG2 := not_not.1 (mt Set.mem_ofPred.2 h2')
  have hMv := not_not.1 fun h => h3 (Set.mem_ofPred.2 ⟨by rw [← hkq]; exact hG2.1, h⟩)
  refine ⟨hG1, hG2, hMv.mono fun ε' hε' => ?_⟩
  rw [hε']
  exact ⟨hε, hμδ, hM1⟩

end QD.Lib.M9BaseCore
