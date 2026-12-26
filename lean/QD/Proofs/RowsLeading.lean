module

public import QD.Statements.M13.RowsLeading
public import QD.Statements.M13.RowsInitial
public import QD.Statements.M13.RowsRow
public import QD.Statements.M13.RowsTest
public import QD.Statements.M11.PDecay
public import QD.Statements.M11.PHomog
public import QD.Statements.M7.Propagation
public import QD.Statements.M12.PResponse
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M13.RowsContinuumClaim
public import QD.Statements.M13.RowsLastIntervalClaim
public import QD.Proofs.RowsLeading.Algebra
public import QD.Proofs.RowsLeading.Continuum
public import QD.Proofs.RowsLeading.Datum
public import QD.Lib.AdmissibleLength
public import QD.Lib.AhomEnergy
public import QD.Lib.M11CorrectorFields.Setup
public import QD.Lib.OrbSiteFacts

/-!
# Lemma 18.7 (The coefficient at the start of the last interval) : the proof

The first term of (18.12) is small by (18.7) (Lemma 18.4). In the second, `X̄₁` is replaced by `X₁` by
(18.11) (`RowsLastIntervalClaim`), and the event of Proposition 17.1 gives (18.18) with `ū = v_*Ψ_f`
(`RowsContinuumClaim` (3), `ū` from Proposition 16.2, the coefficients from Proposition 16.1). Then `Ψ_f(x/r)` is replaced by
`Ψ_f(x₀/r)`
(derivative bounds of `RowsContinuumClaim` (4)), `Im g_{s_J}(E)` by `v_b` (Lemma 18.3), and the resolvent identity gives
the coefficient (`RowsLeading/Algebra`).

The hypotheses `QD.RowsTest.Stmt`, `QD.PResponse.Stmt` (their events are hypotheses of the lemma), `QD.Propagation.Stmt` (its
event is part of §18's event) and `QD.ExistLevel.Stmt` (the level is given) are not used.
-/

public section

open MeasureTheory
open scoped ContDiff Matrix NNReal ComplexConjugate Matrix.Norms.L2Operator

namespace QD.RowsLeading

/-- **Lemma 18.7**. -/
theorem proof : QD.RowsInitial.Stmt → QD.RowsRow.Stmt → QD.RowsTest.Stmt → QD.PDecay.Stmt → QD.PHomog.Stmt →
    QD.Propagation.Stmt → QD.PResponse.Stmt → QD.ExistLevel.Stmt → QD.RowsContinuumClaim.Stmt →
    QD.RowsLastIntervalClaim.Stmt → QD.RowsLeading.Stmt := by
  intro rowsInit rowsRow _ pdecay phomog _ _ _ cont lastInt μc cstar Rdep hμ a₀ b₀ ha₀ hab₀ hb₀
  have hc0 : 0 < cstar := hμ.2.1
  have hc1 : cstar ≤ 1 / 12 := hμ.2.2.1
  obtain ⟨n₁, g₁, hn₁, hg₁, E₁, q₁, m₁, H₁⟩ := rowsInit cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨n₂, g₂, hn₂, hg₂, E₂, q₂, m₂, H₂⟩ := rowsRow cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨n₃, g₃, hn₃, hg₃, E₃, q₃, m₃, H₃⟩ := lastInt cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨n₄, g₄, hn₄, hg₄, E₄, q₄, m₄, H₄⟩ := phomog cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀
  obtain ⟨n₅, g₅, hn₅, hg₅, E₅, q₅, m₅, H₅⟩ := cont.2.1 μc cstar Rdep hμ a₀ b₀ ha₀ hab₀ hb₀
  refine ⟨min n₁ (min n₂ (min n₃ (min n₄ n₅))), min g₁ (min g₂ (min g₃ (min g₄ g₅))),
    lt_min hn₁ (lt_min hn₂ (lt_min hn₃ (lt_min hn₄ hn₅))), lt_min hg₁ (lt_min hg₂ (lt_min hg₃ (lt_min hg₄ hg₅))),
    fun x y z => max (E₁ x y z) (max (E₂ x y z) (max (E₃ x y z) (max (E₄ x y z) (E₅ x y z)))),
    fun x => max (q₁ x) (max (q₂ x) (max (q₃ x) (max (q₄ x) (max (q₅ x) 2)))),
    fun x => max (m₁ x) (max (m₂ x) (max (m₃ x) (max (m₄ x) (m₅ x)))),
    fun p hp hk1 hk2 hk3 hk4 hν hγ Cemp hCemp hqS hqm hm cD ν ν₁ ν₂ hcD hνpos hRE Ct Cr cr hCt hCr hcr a b haa hab
      hbb κ hκ1 hκ2 hκ3 hκ4 => ?_⟩
  simp only [le_min_iff] at hν hγ
  simp only [max_le_iff] at hCemp hqS hm
  obtain ⟨hν1, hν2, hν3, hν4, hν5⟩ := hν
  obtain ⟨hγ1, hγ2, hγ3, hγ4, hγ5⟩ := hγ
  obtain ⟨hC1, hC2, hC3, hC4', hC5⟩ := hCemp
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hqtwo⟩ := hqS
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := hm
  have hκq : 2 * 1 ≤ κ.qStar := by
    have h : (2 : ℝ) ≤ (κ.qStar : ℝ) := hκ2 ▸ hqtwo
    exact_mod_cast h
  obtain ⟨Ci, μi, Mi, hCi, hμi, Hi⟩ :=
    H₁ p hp hk1 hk2 hk3 hk4 hν1 hγ1 Cemp hC1 hq1 hqm hm1 a b haa hab hbb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨CR, μR, MR, hCR, hμR, HR⟩ :=
    H₂ p hp hk1 hk2 hk3 hk4 hν2 hγ2 Cemp hC2 hq2 hqm hm2 a b haa hab hbb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨CL, μL, ML, hCL, hμL, HL⟩ :=
    H₃ p hp hk1 hk2 hk3 hk4 hν3 hγ3 Cemp hC3 hq3 hqm hm3 cD ν ν₁ ν₂ hcD hνpos hRE a b haa hab hbb κ hκ1 hκ2 hκ3 hκ4
  obtain ⟨CH, H4⟩ := H₄ p hp hk1 hk2 hk3 hk4 hν4 hγ4 Cemp hC4' hq4 hqm hm4
  obtain ⟨MH, H4'⟩ := H4 Rdep
  obtain ⟨lo, hi, hlo, hlohi, MD, H5⟩ := H₅ p hp hk1 hk2 hk3 hk4 hν5 hγ5 Cemp hC5 hq5 hqm hm5
  obtain ⟨-, hν₂s, hν₁, -, -, h20⟩ := hRE
  have hν₂D : ν₂ < cD / 10 := hν₂s.trans_le (min_le_left _ _)
  have hν₂m : ν₂ < 0.001 := hν₂s.trans_le (min_le_right _ _)
  obtain ⟨C0, hΨC⟩ := cont.2.2.2 lo hi ν₁ hlo hlohi hν₁
  set C4 : ℝ := |C0| with hC4def
  have hC4 : 0 ≤ C4 := abs_nonneg _
  set C : ℝ := Ct + CR + CR * (Cr + 6 * CL) + 2 * C4 * CR + C4 * Ci * CR + 2 * C4 * CR with hCdef
  have hC1' : 0 ≤ CR * (Cr + 6 * CL) := mul_nonneg hCR.le (by linarith)
  have hC2' : 0 ≤ 2 * C4 * CR := mul_nonneg (mul_nonneg zero_le_two hC4) hCR.le
  have hC3' : 0 ≤ C4 * Ci * CR := mul_nonneg (mul_nonneg hC4 hCi.le) hCR.le
  refine ⟨C, min μi (min μR μL), max Mi (max MR (max ML (max MH MD))), by linarith, lt_min hμi (lt_min hμR hμL),
    fun μ hμ0 hμle M hM c hc hdeg j r hlev Λ _ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent => ?_⟩
  intro J S sJ Lf hLf hTa sol hsol A hA htest hresp
  simp only [le_min_iff] at hμle
  obtain ⟨hμ1, hμ2, hμ3⟩ := hμle
  simp only [max_le_iff] at hM
  obtain ⟨hMi, hMR, hML, hMH, hMD⟩ := hM
  have hE' : E ∈ Set.Icc a₀ b₀ := ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have hE2 : -2 < E ∧ E < 2 := ⟨by linarith [hE'.1], by linarith [hE'.2]⟩
  have hvs : 0 < vStarReal E := vStarReal_pos_of_bulk hE2.1 hE2.2
  have hJ1 : 1 ≤ J := QD.Lib.AdmissibleLength.one_le_lengthJ hp M j
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ1
  -- the coefficients
  have hcoef := (H4' μc hμ M hMH E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha₀ hb₀ hE') j sol hsol).2.2.1
    A hA
  obtain ⟨hApd, hρ, -⟩ := hcoef
  set ρ : ℝ := massJ (inputLaw μc) sol E J with hρdef
  have hD0 : IsDiffusionMatrixJ (inputLaw μc) sol E J (diffusionMatrixOf (vStarReal E) ρ A) := ⟨A, hA, rfl⟩
  refine ⟨⟨_, hD0⟩, fun D hD gE hgE => ?_⟩
  intro GE e he hη hηlo hηhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ sb gb g1 hgb hg1 Gb₁ Gb₂ G1₁ G1₂ f hf x₀ y ψ₂ ψ₁ hψ₂ hψ₁
    hU₁ hU₂ fr lhs
  have hDA : D = diffusionMatrixOf (vStarReal E) ρ A := by
    obtain ⟨A', hA', rfl⟩ := hD
    rw [QD.Lib.AhomEnergy.eq_of_isSymm_of_quad hA'.1 hA.1 fun ξ => (hA'.2 ξ).trans (hA.2 ξ).symm]
  have hDs : D.IsSymm := by
    rw [hDA]
    exact hA.1.smul _
  have hDl : IsLoewnerBetween lo hi D := H5 M hMD j E hE' sol hsol D hD
  -- the scales
  set η := e.2.1 with hηdef
  have hr : J ^ (200 : ℝ) ≤ r := hlev.1
  have hr1 : 1 ≤ r := (Real.one_le_rpow hJ1 (by norm_num)).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  set h : ℝ := r * J ^ (-ν₂) with hhdef
  have hν₂0 : 0 < ν₂ := by linarith
  have hν₂1 : ν₂ ≤ 1 := by linarith
  have hJ2h : J ^ 2 ≤ h := by
    have e1 : J ^ 2 = J ^ (200 : ℝ) * J ^ (-198 : ℝ) := by
      rw [← Real.rpow_add hJ0, ← Real.rpow_natCast]
      norm_num
    rw [e1]
    exact mul_le_mul hr (Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith)) (Real.rpow_nonneg hJ0.le _) hr0.le
  have hh1 : 1 ≤ h := (one_le_pow₀ hJ1).trans hJ2h
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh1
  have hhn : h ≤ (⌈r ^ 4⌉₊ : ℝ) := by
    have h1 : h ≤ r := mul_le_of_le_one_right hr0.le (Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by linarith))
    exact h1.trans ((le_self_pow₀ hr1 (by norm_num)).trans (Nat.le_ceil _))
  -- the last interval
  have hli := HL μ hμ0 hμ3 M hML c hc hdeg j r hlev Λ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent e he hη hηhi z₁ hz₁ z₂ hz₂
    hre up₁ up₂ (hTa e he hη hηhi)
  obtain ⟨hsJ, hsb1, hrestart⟩ := hli
  have hsb : (sb : ℝ) = lastTime r J ν₂ η :=
    Real.coe_toNNReal _ ((NNReal.coe_nonneg sJ).trans hsJ.le)
  set τ : ℝ := lastTau r J ν₂ η with hτdef
  have hτsb : 1 - (sb : ℝ) = τ := by
    rw [hsb, lastTime, ← hτdef]
    ring
  have hτ0 : 0 ≤ τ := by
    rw [← hτsb, hsb]
    linarith
  have hτη : τ + η = h ^ (-2 : ℝ) := by
    rw [hτdef, lastTau, lastLength, ← hhdef]
    ring
  have hτh : τ ≤ h ^ (-2 : ℝ) := by linarith
  have hheight : heightLength (1 - (sb : ℝ)) η = h := by
    rw [hτsb, heightLength, hτη, ← Real.rpow_mul hh0.le]
    norm_num
  have hs1 : sJ ≤ sb := by
    rw [← NNReal.coe_le_coe, hsb]
    exact hsJ.le
  have hsb1' : sb ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsb]
    exact hsb1.le
  have hs2 : (sb : ℝ) ≤ M7.finalTime ⌈r ^ 4⌉₊ η := by
    rw [M7.finalTime, ite_eq_right hη.ne']
    exact_mod_cast hsb1'
  -- the walk
  have hcS : ∀ x i, 0 ≤ c x i := fun x i => hc0.le.trans (hc x i)
  have hS : ∀ x x', 0 ≤ S x x' := QD.Lib.Walk.walkMatrix_nonneg hcS hdeg
  have hrow : ∀ x, ∑ x', S x x' = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hSn : ‖cplx S‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hcS hdeg
  -- the row at `s_b`
  have hR := HR μ hμ0 hμ2 M hMR c hc hdeg j r hlev ν₁ hν₁ Λ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent gE hgE e he hη z₁
    hz₁ z₂ hz₂ up₁ up₂ sb hs1 hs2 (hheight.symm ▸ hJ2h) (hheight.symm ▸ hhn) gb hgb x₀ y ψ₂ ψ₁ hψ₂ hψ₁ hU₁ hU₂
  rw [hheight] at hR
  set Yb : Λ → ℂ := rowVector Gb₂ Gb₁ ψ₂ ψ₁ with hYb
  obtain ⟨hY2, hYq⟩ := hR
  have hweight := weight_bounds hS GE gE hgE.2.1.2 hgE.2.2.1
  set w : Λ → ℝ := M7.columnWeightW S gE GE with hwdef
  have hw0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hweight x).1
  have hY1 : ∑ x, ‖Yb x‖ ≤ CR * h ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hYq 0 (Nat.zero_le _)).1
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (hweight x).1
  -- the test
  obtain ⟨hfs, hfsupp, hfd⟩ := hLf f hf
  have hfr : ∀ x, ‖fr x‖ ≤ J ^ ν₁ := fun x => by
    have h0 := hfd 0 (by norm_num) (r⁻¹ • Site.toE x.1)
    rw [norm_iteratedFDeriv_zero] at h0
    exact (Complex.norm_real _).le.trans h0
  have hfr2 : ∑ x, ‖fr x‖ ^ 2 ≤ (J ^ ν₁) ^ 2 * (2 * (r * J ^ ν₁) + 1) ^ 3 :=
    QD.Lib.SampleSum.sum_norm_sq_sample_le Λ hr0 (Real.rpow_nonneg hJ0.le _)
      (isTestFunctionWithin_ofReal hfs hfsupp hfd)
  have htst := htest gE hgE e he hη hηlo hηhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ gb g1 hgb hg1 f hf x₀ y ψ₂ ψ₁ hψ₂ hψ₁ hU₁ hU₂
  set Xbar := continuation S (1 - (sb : ℝ)) (twoRes Gb₂ Gb₁) with hXbar
  change ‖lhs - ((r ^ 2)⁻¹ : ℂ) * M13.rowPair Yb fr -
    (τ : ℂ) * M13.rowPair Yb (cplx S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar *ᵥ fr)))‖ ≤ Ct * J ^ (-0.1 : ℝ) at htst
  -- (18.11)
  set X1 := twoRes G1₂ G1₁ with hX1
  have hrs : ‖X1 - Xbar‖ ≤ CL * h ^ (-0.1 : ℝ) * heightLength 0 η ^ 2 := by
    have h1 := (hrestart 1 hsb1' le_rfl g1 gb hg1 hgb).2
    have e10 : (1 : ℝ) - ((1 : ℝ≥0) : ℝ) = 0 := by simp
    have e11 : (((1 : ℝ≥0) : ℝ) - (sb : ℝ)) = 1 - (sb : ℝ) := by simp
    rw [e10, e11] at h1
    exact h1
  -- (17.4)
  set w₁ := M13.signedParam up₁ z₁ with hw₁
  set w₂ := M13.signedParam up₂ z₂ with hw₂
  have hX1' : twoRes ((Hs 1 - w₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)
      ((Hs 1 - w₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹) = X1 := by
    have h1 := signedRes_one (Hs 1) (hHs 1).1 S up₁ z₁ (g1 z₁)
    have h2 := signedRes_one (Hs 1) (hHs 1).1 S up₂ z₂ (g1 z₂)
    rw [hX1, hw₁, hw₂, ← h1, ← h2]
  have hrp := hresp gE hgE e he hη hηlo hηhi z₁ hz₁ z₂ hz₂ hre up₁ up₂ f hf
  change (up₁ ≠ up₂ → _) ∧ (up₁ = up₂ → _) at hrp
  rw [← hw₁, ← hw₂, hX1'] at hrp
  -- the entry of the prescribed family
  obtain ⟨-, hent⟩ := h𝓛 e he
  rcases hent with ⟨h0, -⟩ | ⟨-, -, hU, -, -⟩
  · exact absurd h0 hη.ne'
  have hcr' : 10 * ν₂ ≤ cr := by linarith
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  swap
  -- equal signs
  · have hop : ¬ IsOppositePair w₁ w₂ := by
      rw [hw₁, hw₂, ← heq]
      exact not_opposite_of_eq ((hU z₁ hz₁).1 ▸ hη) ((hU z₂ hz₂).1 ▸ hη) up₁
    have hresp1 : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr)) ≤ Cr * J ^ (-cr) :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.sqrt_nonneg _))) (hrp.2 heq)
    have h1 := equal_signs_le (ν₂ := ν₂) hJ1 hr hν₁ h20 hν₂m hcr' hCt.le hCR.le hCr.le hCL.le hη hηlo hτ0 hτh hSn Yb
      fr X1 Xbar lhs hfr hfr2 hY2 hY1 htst hrs hresp1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hJ0.le _))
    linarith
  -- opposite signs
  · intro Dif
    obtain ⟨a', b', hab', hDif, hG, hΔr, hopp, hΔif⟩ := opposite_params
      (fun z => shiftedResolvent (Hs sb) S sb z (gb z)) hη (hU z₁ hz₁).1 (hU z₂ hz₂).1 up₁ up₂ hne hw₁ hw₂ Gb₁ Gb₂ Dif
      rfl rfl rfl
    have ha' : a' ∈ e.2.2 := by
      rcases hab' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hz₁, hz₂]
    have hb' : b' ∈ e.2.2 := by
      rcases hab' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hz₂, hz₁]
    have hab : r ^ 2 * (|a'.re - E| + |b'.re - E|) ≤ 2 * J ^ ν₁ := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hre
      · rwa [add_comm]
    set Δ : ℂ := (a' - conj b') / (2 * Complex.I) with hΔdef
    obtain ⟨hΔre, hΔn⟩ := gap_bounds (E := E) (J := J) (ν₁ := ν₁) hη (hU a' ha').1 (hU b' hb').1 hr0 hηhi hab
    rw [← hΔdef] at hΔre hΔn
    -- the continuum solution
    set κ₀ : ℂ := (r : ℂ) ^ 2 * Δ with hκ₀
    have hκre : κ₀.re = r ^ 2 * η := by
      rw [hκ₀, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hΔre]
    have hκpos : 0 < κ₀.re := hκre ▸ mul_pos (pow_pos hr0 2) hη
    have hκJ : J ^ (-ν₁) ≤ κ₀.re := hκre ▸ hηlo
    obtain ⟨ub, hub, hubx⟩ := continuum_solution pdecay cont hA.1 hApd hρ hvs hDA hlo hDl hfs hfsupp hfd hκpos
    set Ψ : Λ → ℂ := fun x => rowSolution D κ₀ f (r⁻¹ • Site.toE x.1) with hΨdef
    have hζ : ((r ^ 2 : ℝ) : ℂ) * Δ / (vStarReal E : ℂ) = κ₀ / (vStarReal E : ℂ) := by
      rw [hκ₀, Complex.ofReal_pow]
    -- (18.18)
    have hresp1 := hrp.1 hne
    rw [hΔif] at hresp1
    have hresp2 := hresp1 ub (hζ.symm ▸ hub)
    have hυ : (fun x : Λ => (massRatio gE (vStarReal E) x : ℂ) * sampleScaled r ub x.1) =
        fun x => (((gE x).im : ℝ) : ℂ) * Ψ x := by
      funext x
      have : (vStarReal E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hvs.ne'
      simp only [hΨdef, massRatio, sampleScaled, hubx, Complex.ofReal_div]
      field_simp
    have hresp3 : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr) - fun x => (((gE x).im : ℝ) : ℂ) * Ψ x) ≤
        Cr * J ^ (-cr) := by
      rw [← hυ]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.sqrt_nonneg _))) hresp2
    -- the derivative bounds (18.16)
    have hder := hΨC J hJ1 f hfs hfsupp hfd D hDs hDl κ₀ hκJ
    have hC0 : C0 * J ^ (6 * ν₁) ≤ C4 * J ^ (6 * ν₁) :=
      mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.rpow_nonneg hJ0.le _)
    have hval : ∀ v, ‖rowSolution D κ₀ f v‖ ≤ C4 * J ^ (6 * ν₁) ∧
        ‖fderiv ℝ (rowSolution D κ₀ f) v‖ ≤ C4 * J ^ (6 * ν₁) := by
      intro v
      obtain ⟨-, -, h1, -⟩ := hder v
      have h2 := h1.trans hC0
      have n1 := norm_nonneg (rowSolution D κ₀ f v)
      have n2 := norm_nonneg (fderiv ℝ (rowSolution D κ₀ f) v)
      have n3 := norm_nonneg (deriv (fun κ' => rowSolution D κ' f v) κ₀)
      exact ⟨by linarith only [h2, n2, n3], by linarith only [h2, n1, n3]⟩
    set Ψ₀ : ℂ := Ψ x₀ with hΨ₀
    have hΨ₀n : ‖Ψ₀‖ ≤ C4 * J ^ (6 * ν₁) := (hval _).1
    have hLip : ∀ x y : Λ, S x y ≠ 0 →
        ‖Ψ y - Ψ₀‖ ≤ C4 * J ^ (6 * ν₁) * (2 * (1 + (supDist x.1 x₀.1 : ℝ)) / r) := fun x y hxy =>
      (norm_sub_le_of_fderiv_le' (B := C4 * J ^ (6 * ν₁)) (fun v => (hder v).1) (fun v => (hval v).2) _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sample_points_le hr0 hxy)
          (mul_nonneg hC4 (Real.rpow_nonneg hJ0.le _)))
    have hgoal : rowSolutionPair D r w₁ w₂ f (r⁻¹ • Site.toE x₀.1) = Ψ₀ := by
      simp only [rowSolutionPair, hopp, ↓reduceIte, hΔr, hΨ₀, hΨdef, hκ₀]
    -- `v_b` and (18.3)
    set vb : Λ → ℂ := fun y => (gb a' y - conj (gb b' y)) / (2 * Complex.I) with hvb
    have hri := ((Hi μ hμ0 hμ1 M hMi c hc hdeg j r hlev ν₁ hν₁ Λ hΛ 𝒢 E hE 𝓛 Ta hE0 h𝓛 Hs hHs hevent).2 gE
      hgE).1 e he hη
    have hsol : ∀ z ∈ e.2.2, SolvesShifted (Hs sb) S sb z (gb z) := by
      intro z hz
      rcases hgb z hz with h1 | ⟨h1, -⟩
      · exact h1.2.1
      · exact absurd ((hU z hz).1.symm.trans h1) hη.ne'
    have hclose : ∀ z ∈ e.2.2, ∀ y : Λ, ‖gb z y - gE y‖ ≤ Ci * J ^ (-(1 / 4 : ℝ)) := by
      intro z hz y
      have h1 := (hri z hz sb hs1 hs2 (gb z) (hgb z hz) y y).1
      rw [(hsol z hz).2 y, hgE.2.1.2 y, ← QD.Lib.OrbSiteFacts.siteTrace_sub]
      exact (QD.Lib.M9RemovalBlocks.norm_siteTrace_le _ y).trans h1
    have huv : ∀ y, ‖(((gE y).im : ℝ) : ℂ) - vb y‖ ≤ Ci * J ^ (-(1 / 4 : ℝ)) := fun y =>
      norm_im_sub_le (hclose a' ha' y) (hclose b' hb' y)
    -- the resolvent identity
    have hid := pair_resolvent_identity (Hs sb) (hHs sb).1 S sb a' b' (gb a') (gb b') (hsol a' ha') (hsol b' hb') Gb₂ Gb₁
      hG ψ₂ ψ₁
    rw [← hDif, ← hYb, hτsb, ← hΔdef, ← hvb] at hid
    have key := opposite_signs_le (ν₂ := ν₂) hJ1 hr hν₁ h20 hν₂m hcr' hCt.le hCR.le hCr.le hCL.le hCi.le hC4 hη hηlo
      hτ0 hτh hh1 hS hrow hSn Yb fr Ψ vb (fun y => (gE y).im) (fun x => (supDist x.1 x₀.1 : ℝ)) w Ψ₀ Δ _ lhs X1 Xbar
      hfr hfr2 hY2 hY1 (hYq 1 hκq).1 (fun _ => Nat.cast_nonneg _) (fun x => (hweight x).2) hw0 hΨ₀n hLip huv hΔn htst
      hrs hresp3 hid
    change ‖lhs - (star ψ₂ ⬝ᵥ (((2 * Complex.I)⁻¹ • Dif) *ᵥ ψ₁)) * rowSolutionPair D r w₁ w₂ f (r⁻¹ • Site.toE x₀.1)‖ ≤
      C * J ^ (-(ν₂ / 5))
    rw [hgoal]
    exact key

end QD.RowsLeading
