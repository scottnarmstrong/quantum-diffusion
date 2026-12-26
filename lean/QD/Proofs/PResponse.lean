module

public import QD.Proofs.PResponse.Inner
public import QD.Proofs.PResponse.NumFact
public import QD.Proofs.PResponse.SideFacts
public import QD.Proofs.PResponse.GoodMono
public import QD.Proofs.PResponse.DecFact
public import QD.Proofs.PResponse.Asymp
public import QD.Lib.M9CellsShared
public import QD.Lib.FContinuationShared
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Statements.M1.M1Variational
public import QD.Statements.M11.M11Form
public import QD.Statements.M12.M12Averages
public import QD.Statements.M2.M2Range
public import QD.Statements.M1.Continuation
public import QD.Statements.M11.PDecay
public import QD.Statements.M11.PHomog
public import QD.Statements.M11.PHomresp
public import QD.Statements.M7.Propagation
public import QD.Statements.M1.Stability
public import QD.Statements.M9.Induction
public import QD.Statements.M12.M12rangeClaim
public import QD.Statements.M12.RealgridClaim
public import QD.Statements.M12.PResponse

/-!
# Proof of Proposition 17.1

Paper: statement.
-/

public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.PResponse

theorem proof : QD.M1Variational.Stmt → QD.M11Form.Stmt → QD.M12Averages.Stmt → QD.M2Range.Stmt →
    QD.Continuation.Stmt → QD.PDecay.Stmt → QD.PHomog.Stmt → QD.PHomresp.Stmt → QD.Propagation.Stmt →
    QD.Stability.Stmt → QD.Induction.Stmt → QD.M12rangeClaim.Stmt → QD.RealgridClaim.Stmt → QD.PResponse.Stmt := by
  intro _ hform hM12 _ _ hdec hhomog hhomresp hprop hstab hind hrange _ cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨Cpr₁, Cb₁, hI0⟩ := hind lo hi hlo hlohi hhi cstar hc0 hc12
  obtain ⟨Cpr₂, Cb₂, hF0⟩ := hform cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨Cpr₃, Cb₃, hA0⟩ := hM12 cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨Cpr, hCpr⟩ : ∃ x, x = max (max Cpr₁ Cpr₂) (max Cpr₃ 1) := ⟨_, rfl⟩
  obtain ⟨Cbulk, hCbulk⟩ : ∃ x, x = max (max Cb₁ Cb₂) (max Cb₃ 0) := ⟨_, rfl⟩
  have hCpr1 : 1 ≤ Cpr := by rw [hCpr]; exact le_max_of_le_right (le_max_right _ _)
  have hCb0 : 0 ≤ Cbulk := by rw [hCbulk]; exact le_max_of_le_right (le_max_right _ _)
  obtain ⟨νI, γI, hνI, hγI, CeI, qI, mI, hI1⟩ :=
    hI0 Cpr Cbulk (by rw [hCpr]; exact le_max_of_le_left (le_max_left _ _))
      (by rw [hCbulk]; exact le_max_of_le_left (le_max_left _ _))
  obtain ⟨νF, γF, hνF, hγF, CeF, qF, mF, hF1⟩ :=
    hF0 Cpr Cbulk (by rw [hCpr]; exact le_max_of_le_left (le_max_right _ _))
      (by rw [hCbulk]; exact le_max_of_le_left (le_max_right _ _))
  obtain ⟨νA, γA, hνA, hγA, CeA, qA, mA, hA1⟩ :=
    hA0 Cpr Cbulk (by rw [hCpr]; exact le_max_of_le_right (le_max_left _ _))
      (by rw [hCbulk]; exact le_max_of_le_right (le_max_left _ _))
  obtain ⟨νH, γH, hνH, hγH, CeH, qH, mH, hH1⟩ := hhomresp cstar lo hi hlo hlohi hhi
  obtain ⟨⟨v₀, hv₀, hvE⟩, νR, γR, hνR, hγR, CeR, qR, mR, hR1⟩ := hrange cstar hc0 hc12 lo hi hlo hlohi hhi
  obtain ⟨νG, γG, hνG, hγG, CeG, qG, mG, hG1⟩ := hhomog cstar hc0 hc12 lo hi hlo hlohi hhi
  have hT := fun (Cemp : ℝ) (h : 0 < Cemp) => time_one hprop hc0 hc12 (a := (lo - 2) / 2) (b := (hi + 2) / 2)
    (by linarith only [hlo]) (by linarith only [hlohi]) (by linarith only [hhi]) hCpr1 (Cgrid := 6) (by norm_num) h
  classical
  let qT : ℝ → ℝ := fun Cemp => if h : 0 < Cemp then ((hT Cemp h).choose : ℝ) else 0
  refine ⟨min (min (min νI νF) (min νA νH)) (min νR νG), min (min (min γI γF) (min γA γH)) (min γR γG),
    by positivity, by positivity,
    fun a b c => max (max (max (CeI a b c) (CeF a b c)) (max (CeA a b c) (CeH a b c))) (max (max (CeR a b c) (CeG a b c)) 1),
    fun C => max (max (max (qI C) (qF C)) (max (qA C) (qH C))) (max (max (qR C) (qG C)) (max (qT C) (10 ^ 15))),
    fun q => max (max (max (mI q) (mF q)) (max (mA q) (mH q))) (max (mR q) (mG q)), ?_⟩
  intro p hp hqk hmk hq0k hqmk hν hγ Cemp hCemp hqS hqm hm0 B μ Rdep hμ
  -- the inputs at `p`, `Cemp`
  have hCe : ∀ x, x ≤ max (max (max (CeI p.ν₀ p.b p.b₃) (CeF p.ν₀ p.b p.b₃)) (max (CeA p.ν₀ p.b p.b₃)
      (CeH p.ν₀ p.b p.b₃))) (max (max (CeR p.ν₀ p.b p.b₃) (CeG p.ν₀ p.b p.b₃)) 1) → x ≤ Cemp :=
    fun x hx => hx.trans hCemp
  have hqq : ∀ x, x ≤ max (max (max (qI Cemp) (qF Cemp)) (max (qA Cemp) (qH Cemp)))
      (max (max (qR Cemp) (qG Cemp)) (max (qT Cemp) (10 ^ 15))) → x ≤ p.qStar := fun x hx => hx.trans hqS
  have hmm : ∀ x, x ≤ max (max (max (mI p.qStar) (mF p.qStar)) (max (mA p.qStar) (mH p.qStar)))
      (max (mR p.qStar) (mG p.qStar)) → x ≤ p.m := fun x hx => hx.trans hm0
  have hνν : ∀ x, min (min (min νI νF) (min νA νH)) (min νR νG) ≤ x → p.ν₀ ≤ x := fun x hx => hν.trans hx
  have hγγ : ∀ x, min (min (min γI γF) (min γA γH)) (min γR γG) ≤ x → p.γ₂ ≤ x := fun x hx => hγ.trans hx
  obtain ⟨CGI, hI2⟩ := hI1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  obtain ⟨CGF, hF2⟩ := hF1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  obtain ⟨CGA, hA2⟩ := hA1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  have hH2 := hH1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  have hR2 := hR1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  obtain ⟨CGG, hG2⟩ := hG1 p hp hqk hmk hq0k hqmk (hνν _ (by simp)) (hγγ _ (by simp)) Cemp (hCe _ (by simp))
    (hqq _ (by simp)) hqm (hmm _ (by simp))
  -- the parameters
  obtain ⟨kS, hkS⟩ := hqk
  obtain ⟨kq, hkq⟩ := hq0k
  have hpb := QD.Lib.M9CellsShared.parameter_bounds hp ⟨kS, hkS⟩
  obtain ⟨hν0p, hν16, -, -, hq13, -, -, -, -, -, -, hγ2, -, -, -⟩ := hp
  have hB2 : 2 ≤ B := hpb.2.2.2.1
  have hBbig : 27 * 10 ^ 12 < B := by
    have h := hpb.2.2.2.2
    have h1 : 1 ≤ p.b₁ := hpb.1
    have h3 : 90 ≤ p.b₃ := hpb.2.2.1
    have : 300 * 10 ^ 9 * 1 * 90 ≤ 300 * 10 ^ 9 * p.b₁ * p.b₃ := by gcongr
    change 27 * 10 ^ 12 < p.B
    linarith only [h, this]
  have hB1 : 1 ≤ B := by linarith only [hB2]
  have hγ₃ : 0 < p.γ₃ := by
    unfold M9.Params.γ₃
    have : 0 < 1 / (10 * p.B) := by change 0 < 1 / (10 * B); positivity
    positivity
  have hγ₃le : p.γ₃ ≤ 1 / 100 := by
    unfold M9.Params.γ₃
    have : min p.γ₂ (min (1 / (10 * p.B)) 0.1) ≤ 0.1 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this]
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact hν16
  have hν01 : p.ν₀ ≤ 1 := hν16'.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  -- `C_G`
  obtain ⟨CG, hCG⟩ : ∃ x, x = max (max CGI CGF) (max CGA 1) := ⟨_, rfl⟩
  have hCG1 : 1 ≤ CG := by rw [hCG]; exact le_max_of_le_right (le_max_right _ _)
  obtain ⟨C11, M11, hF3⟩ := hF2 CG (by rw [hCG]; exact le_max_of_le_left (le_max_right _ _))
  obtain ⟨D₀min, hI3⟩ := hI2 CG (by rw [hCG]; exact le_max_of_le_left (le_max_left _ _))
  have hA3 := hA2 CG (by rw [hCG]; exact le_max_of_le_right (le_max_left _ _))
  obtain ⟨νh, ch, hνh, hch, Ch, hH3⟩ := hH2 1 one_pos
  obtain ⟨MR, hR3⟩ := hR2 μ Rdep hμ
  obtain ⟨MG, hG3⟩ := hG2 Rdep
  -- Proposition 11.1 to time one
  have hCemp0 : 0 < Cemp := lt_of_lt_of_le one_pos (hCe _ (by simp))
  have hqT : ((hT Cemp hCemp0).choose : ℝ) ≤ kS := by
    have h := hqq (qT Cemp) (by simp)
    have e : qT Cemp = ((hT Cemp hCemp0).choose : ℝ) := dite_eq_left_of_eq_true (eq_true hCemp0)
    rwa [e, hkS] at h
  have h15 : (10 : ℝ) ^ 15 ≤ kS := by
    have h := hqq (10 ^ 15) (by simp)
    rwa [hkS] at h
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * kS := by
    rw [zpow_neg]
    have : (10 : ℝ) ^ (6 : ℤ) = 10 ^ 6 := by norm_num
    rw [this]
    have : (10 : ℝ) ^ 15 * (10 ^ 6)⁻¹ ≤ (10 ^ 6)⁻¹ * kS := by rw [mul_comm]; gcongr
    norm_num at this ⊢
    linarith only [this]
  have hq0 : (10 : ℝ) ^ (13 : ℕ) * ((kS : ℝ) + 1) < kq := by
    have h1 : (kS : ℝ) ≤ max p.qStar p.m := hkS ▸ le_max_left _ _
    have h2 : (10 : ℝ) ^ (13 : ℕ) * ((kS : ℝ) + 1) ≤ 10 ^ 13 * (1 + max p.qStar p.m) := by
      rw [add_comm (kS : ℝ)]; gcongr
    rw [← hkq]
    exact h2.trans_lt hq13
  have hqTn : (hT Cemp hCemp0).choose ≤ kS := Nat.cast_le.1 hqT
  have hspec := (hT Cemp hCemp0).choose_spec
  obtain ⟨μ₀, hμ₀, hT2⟩ := hspec kS hqTn hq8 kq hq0
  obtain ⟨Cp, hCp, MT, JT, hT3⟩ := hT2 p.ν₀ hν0p hν16'
  obtain ⟨C₁, N₁, hC₁, hdf⟩ := dec_fact hdec
  -- the exponents `c`, `ν_max`
  obtain ⟨c, hcdef⟩ : ∃ x, x = min (min (3 * p.γ₃) ch) 0.1 / 4 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcdef]; positivity
  have hc1 : 4 * c ≤ 3 * p.γ₃ := by rw [hcdef]; linarith only [min_le_left (min (3 * p.γ₃) ch) 0.1, min_le_left (3 * p.γ₃) ch]
  have hc2 : 4 * c ≤ ch := by rw [hcdef]; linarith only [min_le_left (min (3 * p.γ₃) ch) 0.1, min_le_right (3 * p.γ₃) ch]
  have hc3 : 4 * c ≤ 0.1 := by rw [hcdef]; linarith only [min_le_right (min (3 * p.γ₃) ch) 0.1]
  refine ⟨c, hcpos, min (min (c / 10) (νh / 2)) (min (1 / ((N₁ : ℝ) + 4)) (1 / 2000)), by positivity,
    fun ν hν0 hνm => ?_⟩
  have hνc : 10 * ν ≤ c := by
    have := hνm.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith only [this]
  have hνh2 : ν ≤ νh / 2 := hνm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hνN : ν * ((N₁ : ℝ) + 4) ≤ 1 := by
    have h := hνm.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at h
  have hν2000 : ν ≤ 1 / 2000 := hνm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hν3 : ν < 10 ^ (-3 : ℤ) := by
    have e : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    rw [e]
    exact hν2000.trans_lt (by norm_num)
  have hA3' := hA3 ν hν0 hν3
  obtain ⟨C12, M12, hA4⟩ := hA3'
  obtain ⟨C11', hC11'⟩ : ∃ x, x = max C11 0 := ⟨_, rfl⟩
  obtain ⟨C12', hC12'⟩ : ∃ x, x = max C12 0 := ⟨_, rfl⟩
  obtain ⟨Ch', hCh'⟩ : ∃ x, x = max Ch 0 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ x, x = 9 + 3 / (2 * v₀) + 4 / cstar := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ x, x = C₁ * K0 ^ N₁ := ⟨_, rfl⟩
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have hCL0 : 0 ≤ CL := by rw [hCL]; positivity
  refine ⟨constTot C11' C12' Ch' (2 * Cp) CL (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal v₀,
    fun k D hD => ?_⟩
  obtain ⟨D₀, hD₀⟩ : ∃ x, x = max D₀min ((D + 30 + |k|) / 4) := ⟨_, rfl⟩
  obtain ⟨Ca, Ce, MI, hI4⟩ := hI3 D₀ (by rw [hD₀]; exact le_max_left _ _)
  obtain ⟨MH, CDh, hH4⟩ := hH3 Rdep D hD
  -- the bulk constants of the kernel bound
  obtain ⟨Am, hAmdef⟩ : ∃ x, x = max |lo| |hi| := ⟨_, rfl⟩
  have hAm2 : Am < 2 := by
    rw [hAmdef]
    exact max_lt (abs_lt.2 ⟨by linarith only [hlo], by linarith only [hlohi, hhi]⟩)
      (abs_lt.2 ⟨by linarith only [hlo, hlohi], hhi⟩)
  have hAm0 : 0 ≤ Am := by rw [hAmdef]; exact le_max_of_le_left (abs_nonneg _)
  obtain ⟨Aκ, hAκ⟩ : ∃ x, x = (Am + 2) / 2 := ⟨_, rfl⟩
  have hAκ2 : Aκ < 2 := by rw [hAκ]; linarith only [hAm2]
  have hAmκ : Am < Aκ := by rw [hAκ]; linarith only [hAm2]
  have hAκ0 : 0 ≤ Aκ := by rw [hAκ]; linarith only [hAm0]
  have h4A : 0 < 4 - Aκ ^ 2 := by
    have h := mul_lt_mul'' hAκ2 hAκ2 hAκ0 hAκ0
    rw [sq]; linarith only [h]
  obtain ⟨kk, hkk⟩ : ∃ x, x = 256 / (4 - Aκ ^ 2) + 1 / 2 := ⟨_, rfl⟩
  have hkk0 : 0 ≤ kk := by rw [hkk]; positivity
  obtain ⟨q, hq⟩ : ∃ x, x = (4 - Aκ ^ 2) / 64 := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hev := ev_jfacts hB1 JT (ν := ν) (νh := νh) (v₀ := v₀) (c := c) (C12 := C12') (cE := constE C11' C12' v₀)
    (kk := kk) (lo := lo) (hi := hi) (Aκ := Aκ) (Am := Am) (q := q) (ν₀ := p.ν₀) (X := D + 30 + |k|)
    (by linarith only [hν2000]) (by linarith only [hνh2, hνh]) hcpos (by linarith only [hc3]) hlo hhi hAmκ hq0 hν0p
  have hδev := QD.Lib.M9CellsShared.eventually_mul_rpow_le C11' (p := 0.40) (μ := 1 / 2) (by norm_num) (by norm_num)
  have hb₅ev := QD.Lib.M9CellsShared.eventually_mul_rpow_le CG (p := Numbers.sameSignExp) (μ := 1 / 4)
    (by unfold Numbers.sameSignExp; norm_num) (by norm_num)
  have hμev := QD.Lib.M9CellsShared.eventually_mul_rpow_le CG (p := Numbers.formBoundExp) (μ := μ₀)
    (by unfold Numbers.formBoundExp; norm_num) hμ₀
  have hMJ := QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1 hν0p
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hev.and (hδev.and (hb₅ev.and (hμev.and (hMJ.and
    ((eventually_ge_atTop (max (max (max MI M11) (max M12 MH)) (max (max MR MG) 1))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop MT)))))))
  refine ⟨M₀, max CDh 0 + 1030, fun M hM E hE j r a₀ => ?_⟩
  obtain ⟨hJF, hδM, hb₅M, hμM, hMJM, hMs, hMT⟩ := hM₀ M hM
  intro J n Λ hr1 hr2 hcen sol hsol A hA ρJ vs τ Mixed Equal Test Resp L hL hLp Ω mΩ P ℱ W cr hW hcr hlaw
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hJF j
  simp only [max_le_iff] at hMs
  obtain ⟨⟨⟨hMI, hM11⟩, hM12', hMH⟩, ⟨hMR, hMG⟩, hM1⟩ := hMs
  -- sizes
  have hJ1 : 1 ≤ J := by linarith only [f1]
  have hJ2 : 2 ≤ J := by linarith only [f1]
  have hJ0 : 0 < J := by linarith only [f1]
  have hr1' : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr1
  have hr0 : 0 < r := by linarith only [hr1']
  obtain ⟨hn4, hn2⟩ := ceil_four_bounds hr1'
  obtain ⟨hv, hv1⟩ := hvE E hE
  have hvs0 : 0 < vs := hv₀.trans_le hv
  have hΛ : IsCubeOfSide Λ n := ⟨a₀, rfl⟩
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := (one_le_pow₀ hr1').trans hn4
    exact_mod_cast this
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hν1 : ν ≤ 1 := by linarith only [hν2000]
  -- the coefficients
  obtain ⟨hρ1, hρ2, hAs, hLw⟩ := hR3 M hMR E hE j sol hsol A hA
  have hpd : A.PosDef := ((hG3 μ hμ M hMG E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hE) j sol
    hsol).2.2.1 A hA).1
  have hdet : IsUnit A.det := hpd.det_pos.ne'.isUnit
  have hAn : matOpNorm A ≤ 1 / 2 := matOpNorm_le_of_loewner hAs (by positivity) (by norm_num) hLw
  have hAi : matOpNorm A⁻¹ ≤ 4 / cstar := by
    have h := matOpNorm_inv_le_of_loewner hdet (by positivity) hLw
    rwa [inv_div] at h
  -- `w = J^ν r^{-2} ≤ J^{-399}`
  have hw : J ^ ν * r ^ (-2 : ℝ) ≤ J ^ (-399 : ℝ) := by
    have h1 : J ^ ν ≤ J ^ (1 : ℝ) := rpow_le_of_exp hJ1 hν1
    have h2 : r ^ (-2 : ℝ) ≤ J ^ (-((200 : ℝ) * 2)) := rpow_neg_le_of_le hJ1 hr1 (by norm_num)
    calc J ^ ν * r ^ (-2 : ℝ) ≤ J ^ (1 : ℝ) * J ^ (-((200 : ℝ) * 2)) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hJ0.le _)
      _ = J ^ (-399 : ℝ) := by rw [← Real.rpow_add hJ0]; norm_num
  have hw1 : J ^ (-399 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hηw : ∀ η : ℝ, r ^ 2 * η ≤ J ^ ν → η ≤ J ^ ν * r ^ (-2 : ℝ) := fun η h => by
    rw [Real.rpow_neg hr0.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hr4 : r ^ 4 ≤ J ^ (800 * B) := by
    calc r ^ 4 ≤ (J ^ (200 * B)) ^ 4 := by gcongr
      _ = J ^ (800 * B) := by rw [← Real.rpow_mul_natCast hJ0.le]; ring_nf
  have hB3 : (n : ℝ) ≤ J ^ (B ^ 3) := by
    have hBB : 801 ≤ B * B := by nlinarith only [hBbig]
    have hB3' : 800 * B + 1 ≤ B ^ 3 := by nlinarith only [hBB, hB1]
    calc (n : ℝ) ≤ 2 * J ^ (800 * B) := by linarith only [hn2, hr4]
      _ ≤ J * J ^ (800 * B) := by gcongr
      _ = J ^ (800 * B + 1) := by rw [Real.rpow_add hJ0, Real.rpow_one, mul_comm]
      _ ≤ J ^ (B ^ 3) := rpow_le_of_exp hJ1 hB3'
  have hs0 : 0 ≤ timeOf J := by
    unfold timeOf
    have : J ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
    linarith only [this]
  have hsJ : (((timeOf J).toNNReal : ℝ≥0) : ℝ) = timeOf J := Real.coe_toNNReal _ hs0
  have h90 : J ^ (90 : ℝ) ≤ n :=
    ((rpow_le_of_exp hJ1 (by norm_num)).trans hr1).trans ((le_self_pow₀ hr1' (by norm_num)).trans hn4)
  have hν₀J : J ^ p.ν₀ ≤ J := (rpow_le_of_exp hJ1 hν01).trans_eq (Real.rpow_one J)
  have hsetup := setup_fact hJ2 hν0p hν16' hB1 h90 hn2 hr1' hr2 (hMJM j) hν₀J f14
  have : Nonempty Λ := QD.Lib.FContinuationShared.nonempty_of_cube hΛ hn1
  -- the constants are nonnegative
  have h11' : 0 ≤ C11' := by rw [hC11']; exact le_max_right _ _
  have h12' : 0 ≤ C12' := by rw [hC12']; exact le_max_right _ _
  have hCh0 : 0 ≤ Ch' := by rw [hCh']; exact le_max_right _ _
  have hCG0 : 0 ≤ CG := by linarith only [hCG1]
  have hMpos : (0 : ℝ) < M := by linarith only [hM1r]
  have hEAm : |E| ≤ Am := by
    rw [hAmdef, abs_le]
    exact ⟨by linarith only [hE.1, neg_abs_le lo, le_max_left |lo| |hi|],
      by linarith only [hE.2, le_abs_self hi, le_max_right |lo| |hi|]⟩
  have hker := ker_fact (Λ := Λ) hJ2 hr0 hAκ2 hEAm (hw.trans f11) (hw.trans hw1) (by rw [← hq]; exact hw.trans f12)
    (by
      rw [← hq]
      refine le_trans ?_ (hkk ▸ f13)
      have hsq : 0 < √q := Real.sqrt_pos.2 hq0
      gcongr
      all_goals first | exact hw | exact le_add_of_nonneg_right (by norm_num))
  rw [← hkk] at hker
  have hδ0 : 0 ≤ C11' * (M : ℝ) ^ (-(0.40 : ℝ)) := mul_nonneg h11' (Real.rpow_nonneg hMpos.le _)
  have hnum := num_fact hΛ f1 hr1 hn2 hν0 hνc hνN hc1 hc2 hc3 hv₀ hv hν01 hρ1 hρ2 h11' h12' hCh0 hCp.le hCL0 hδ0 hδM
    (γ := Ch * J ^ (-ch)) (mul_le_mul_of_nonneg_right (hCh' ▸ le_max_left _ _) (Real.rpow_nonneg hJ0.le _)) f7 f8 f9
    f10 hb₅M
  -- the probability of the event of Proposition 16.3
  have hPH := (hH4 μ hμ M hMH E hE j r a₀ hr1 hr2 hcen sol hsol A hA Ω mΩ P ℱ W cr hW hcr hlaw).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left CDh 0) (Real.rpow_nonneg hr0.le (-D))))
  -- the failure sum
  have hD₀' : D + 30 + |k| ≤ 4 * D₀ := by
    have := le_max_right D₀min ((D + 30 + |k|) / 4)
    rw [← hD₀] at this
    linarith only [this]
  have hy : Real.exp (-(J ^ (0.00003 : ℝ))) ≤ r ^ (-(D + 30 + |k|)) := by
    have hX : 0 ≤ D + 30 + |k| := by linarith only [hD, abs_nonneg k]
    have h1 : r ^ (D + 30 + |k|) ≤ J ^ (200 * B * (D + 30 + |k|)) := by
      rw [Real.rpow_mul hJ0.le]
      exact Real.rpow_le_rpow hr0.le hr2 hX
    have h2 : r ^ (D + 30 + |k|) * Real.exp (-(J ^ (0.00003 : ℝ))) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans f15
    have hpos := Real.rpow_pos_of_pos hr0 (D + 30 + |k|)
    rw [Real.rpow_neg hr0.le, ← one_div, le_div_iff₀ hpos, mul_comm]
    exact h2
  have hprob := prob_fact (n := (n : ℝ)) (D₀ := D₀) (CDh := max CDh 0) hr1' hn4 hD hD₀' hy
  -- the clauses at the triples
  have hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ CG * (M : ℝ) ^ (-Numbers.formBoundExp) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1r (by
      unfold Numbers.sameSignExp Numbers.formBoundExp; norm_num)) hCG0
  have hμ'0 : 0 < CG * (M : ℝ) ^ (-Numbers.formBoundExp) :=
    mul_pos (by linarith only [hCG1]) (Real.rpow_pos_of_pos hMpos _)
  have hDec : ∀ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ, IsTestFunctionWithin (J ^ ν) f₁ →
      ∃ Ub : ℂ → EuclideanSpace ℝ (Fin 3) → ℂ,
      (∀ ζ : ℂ, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρJ ζ f₁ (Ub ζ)) ∧
      (∀ (ζ : ℂ) ubar, J ^ (-ν) ≤ ζ.re → IsDecayingSolution A ρJ ζ f₁ ubar → ubar = Ub ζ) ∧
      ∀ ζ ζ' : ℂ, J ^ (-ν) ≤ ζ.re → ‖ζ‖ ≤ 3 / 2 * J ^ ν / vs → J ^ (-ν) ≤ ζ'.re → ‖ζ'‖ ≤ 3 / 2 * J ^ ν / vs →
        ∀ y, ‖Ub ζ' y - Ub ζ y‖ ≤ CL * (J ^ ν) ^ N₁ * ‖ζ' - ζ‖ := by
    rw [hCL, hK0]
    exact lip_bound hC₁ hdf hAs hpd hρ1 hρ2 hJ1 hν0.le hv₀ hv hc0 hAn hAi
  have hR : 3 / 2 * J ^ ν / vs ≤ J ^ νh := by
    calc 3 / 2 * J ^ ν / vs ≤ 3 / 2 * J ^ ν / v₀ :=
          div_le_div_of_nonneg_left (by positivity) hv₀ hv
      _ = 3 / (2 * v₀) * J ^ ν := by ring
      _ ≤ J ^ νh := f4
  have hννh : ν ≤ νh := by linarith only [hνh2, hν0]
  refine inner_bound hstab hc0 hc12 hlo hhi hM1 (by linarith only [hB2] : (1 : ℝ) < B) hCb0 hE a₀ hμ
    (A := A) (ρJ := ρJ) (Cpr := Cpr) (ν₀ := p.ν₀) (Cemp := Cemp) (q₀ := p.q₀) (γ₃ := p.γ₃) (CG := CG)
    (a := errorBoundA M B Ca j) (e := errorBoundE M B Ce p.γ₃ j) (ν := ν) (c := c)
    (δ := C11' * (M : ℝ) ^ (-(0.40 : ℝ))) (ε₁ := C12' * J ^ (-3 : ℝ)) (ε₂ := C11' * J ^ (-(3 * p.γ₃)))
    (d := C12' * J ^ (-5 : ℝ)) (γ := Ch * J ^ (-ch)) (F := 6 * (J ^ ν) ^ 3) (b := 2 * Cp * J ^ (-0.1 : ℝ))
    (b₅ := CG * (M : ℝ) ^ (-Numbers.sameSignExp)) (k := kk) (Υ := J ^ (p.ν₀ / 2) / v₀) (Lip := CL * (J ^ ν) ^ N₁)
    (Cp := Cp) (μ' := CG * (M : ℝ) ^ (-Numbers.formBoundExp)) (D₀ := D₀) (CDh := max CDh 0)
    (CD := max CDh 0 + 1030) (D := D) (kL := k) (νh := νh) (ah := (lo - 2) / 2) (bh := (hi + 2) / 2) L hW hcr hlaw
    f1 hr1 hB3 hν0.le hν1 f3 (hw.trans hw1) hvs0 hv1 hν0p.le (by linarith only [hCpr1])
    (hkq ▸ Nat.cast_nonneg kq) le_rfl hsame ?_ ?_ le_rfl (div_le_div_of_nonneg_left (Real.rpow_nonneg hJ0.le _) hv₀ hv)
    (fun f hf => scaledNorm_test_le hr1' (Real.one_le_rpow hJ1 hν0.le) hf) (rpow_le_of_exp hJ1 hννh)
    (rpow_le_of_exp hJ1 (by linarith only [hννh])) hR hnum hL
    (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hprob
    hker ?_ ?_ ?_ hPH ?_ hDec hLp
  · -- the real parts near `E`
    intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    exact ⟨by linarith only [hx1, f5, hE.1], by linarith only [hx2, f6, hE.2]⟩
  · -- the height bound of Proposition 11.1
    intro η hη hrη
    have h1s : 1 - (((timeOf J).toNNReal : ℝ≥0) : ℝ) = J ^ (-2 : ℝ) := by rw [hsJ]; unfold timeOf; ring
    have hηJ : η ≤ J ^ (-2 : ℝ) :=
      ((hηw η hrη).trans hw).trans (rpow_le_of_exp hJ1 (by norm_num))
    rw [h1s]
    calc Cp * heightLength (J ^ (-2 : ℝ)) η ^ (-0.1 : ℝ) ≤ Cp * (2 * J ^ (-0.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (height_bound hJ1 hη hηJ) hCp.le
      _ = 2 * Cp * J ^ (-0.1 : ℝ) := by ring
  · -- Theorem 3.3 per datum
    intro cf hcf hdeg 𝒢 Z hd
    exact (hI4 M hMI cf hcf hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 Z hd).1
  · -- Lemma 16.5
    intro cf hcf hdeg 𝒢 hd H' hG g hg
    obtain ⟨-, ha, he⟩ := hI4 M hMI cf hcf hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 [] hd
    have hG' := goodAtLevel_mono hG (le_max_left _ 0) (le_max_left _ 0)
    obtain ⟨-, -, k1, k2, -⟩ := hF3 M hM11 cf hcf hdeg j n Λ E 𝒢 hd _ _ (le_max_right _ _)
      (max_le (ha.trans_eq (by unfold Numbers.densityBoundExp; rfl)) (Real.rpow_nonneg hMpos.le _))
      (le_max_right _ _) (max_le (he.trans_eq (by unfold Numbers.formBoundExp; rfl)) (Real.rpow_nonneg hMpos.le _))
      H' hG' g hg
    refine ⟨k1.trans (ENNReal.ofReal_le_ofReal ?_), k2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_right (hC11' ▸ le_max_left _ _) (Real.rpow_nonneg hMpos.le _)
    · exact mul_le_mul_of_nonneg_right (hC11' ▸ le_max_left _ _) (Real.rpow_nonneg hJ0.le _)
  · -- Lemma 17.3
    intro cf hcf hdeg z₁ z₂ hz 𝒢 hd H' hG _ _ g g₁ g₂ hg hg₁ hg₂
    obtain ⟨-, ha, he⟩ := hI4 M hMI cf hcf hdeg Ω mΩ P ℱ W hW j Λ n E 𝒢 _ hd
    have hG' := goodAtLevel_mono hG (le_max_left _ 0) (le_max_left _ 0)
    obtain ⟨k1, -, k3, k4⟩ := hA4 M hM12' cf hcf hdeg j r a₀ E z₁ z₂ hr1 hr2 hcen hz 𝒢 hd _ _ (le_max_right _ _)
      (max_le (ha.trans_eq (by unfold Numbers.densityBoundExp; rfl)) (Real.rpow_nonneg hMpos.le _))
      (le_max_right _ _) (max_le (he.trans_eq (by unfold Numbers.formBoundExp; rfl)) (Real.rpow_nonneg hMpos.le _))
      H' hG' g g₁ g₂ hg hg₁ hg₂
    refine ⟨k1, k3.trans ?_, k4.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_right (hC12' ▸ le_max_left _ _) (Real.rpow_nonneg hJ0.le _)
    · exact mul_le_mul_of_nonneg_right (hC12' ▸ le_max_left _ _) (Real.rpow_nonneg hJ0.le _)
  · -- Proposition 11.1 to time one
    intro cf hcf hdeg 𝒢 hd η U hη hU hUη hUre
    rw [hkq]
    exact hT3 M hMT J f2 n hsetup Λ hΛ cf hcf hdeg 𝒢 hd η U hη hU hUη hUre _ hμ'0 hμM Ω mΩ P ℱ W hW _ hsJ

end QD.PResponse
