module

public import QD.Proofs.Narrow.Combine
public import QD.Proofs.Narrow.Matrices
public import QD.Proofs.Narrow.GoodProb
public import QD.Statements.M17.Narrow
public import QD.Statements.M17.M16Gaussian
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.M13.Rowslattice
public import QD.Statements.Exist.ExistLag
public import QD.Statements.M13.LagEventClaim
public import QD.Lib.HoldsWHPOps
public import QD.Lib.LengthLarge
public import QD.Lib.AhomExistence
public import QD.Lib.RpowEventually
public import QD.Lib.M11CorrectorFields.Setup

/-!
# Proposition 21.4: the assembly

Constants: minima/maxima of the prefixes of Rowslattice, LagEventClaim, `holdsWHP_height` (PBoundary), PHomog and PLimit;
`cD = min(cD_rows, cD_lag, c)` with `c` the rate of (17.6). The event: Rowslattice (for the list `Lf` once `J` is large),
LagEventClaim at `l = 0` and `HeightEv`, combined by `holdsWHP_and`; at each tuple `tuple_full`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function QD.Lib.FourierProfile Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Narrow

open QD.Lib.ExponentTools (rowExponents_mono ev_le_rpow ev_mul_rpow_neg_le)


/-- **Proposition 21.4** from the inputs. -/
theorem narrow (hG : QD.M16Gaussian.Stmt) (hInv : QD.M16Inversion.Stmt) (hPB : QD.PBoundary.Stmt)
    (hPH : QD.PHomog.Stmt) (hPL : QD.PLimit.Stmt) (hRows : QD.Rowslattice.Stmt) (hExistLag : QD.ExistLag.Stmt)
    (hLev : QD.ExistLevel.Stmt) (hLag : QD.LagEventClaim.Stmt) (hM : BorelCalculusMeasures.Stmt)
    (hSA : SelfAdjointResolvent.Stmt) : QD.Narrow.Stmt := by
  intro μc cstar Rdep hlaw a₀ b₀ ha₀ hab hb₀
  obtain ⟨hμ, hc0, hc1, -, -, -, hell⟩ := id hlaw
  obtain ⟨KD, hKD, hdm⟩ := dm_facts hG hc0 hc1 ha₀ hab hb₀
  obtain ⟨ahom, hahom⟩ :=
    QD.Lib.AhomExistence.exists_isHomogenizedMatrix (QD.Lib.AhomEnergy.condBounds hc0 hell)
  have h4 := QD.Lib.L1Prefix.L1.and (hRows μc cstar Rdep hlaw a₀ b₀ ha₀ hab hb₀)
    (QD.Lib.L1Prefix.L1.and (hLag μc cstar Rdep hlaw a₀ b₀ ha₀ hab hb₀)
      (QD.Lib.L1Prefix.L1.and (holdsWHP_height hPB hSA hLev hlaw ha₀ hab hb₀) (hPH cstar hc0 hc1 a₀ b₀ ha₀ hab hb₀)))
  obtain ⟨ν₄, γ₄, hν₄, hγ₄, Ce₄, qs₄, m₄, hk₄⟩ := h4
  obtain ⟨νP, γP, hνP, hγP, CeP, qsP, mP, hkP⟩ := hPL cstar hc0 hc1 a₀ b₀ ha₀ hab hb₀
  refine ⟨min ν₄ νP, min γ₄ γP, lt_min hν₄ hνP, lt_min hγ₄ hγP, fun x y z => max (Ce₄ x y z) (CeP x y z),
    fun t => max (qs₄ t) (qsP t), fun t => max (m₄ t) (mP t),
    fun p hp h1 h2 h3 h4 hpν hpγ Cemp hC hq hqm hm => ?_⟩
  have hpν₄ := hpν.trans (min_le_left _ _)
  have hpνP := hpν.trans (min_le_right _ _)
  have hpγ₄ := hpγ.trans (min_le_left _ _)
  have hpγP := hpγ.trans (min_le_right _ _)
  have hC₄ := (le_max_left _ _).trans hC
  have hCP := (le_max_right _ _).trans hC
  have hq₄ := (le_max_left _ _).trans hq
  have hqP := (le_max_right _ _).trans hq
  have hm₄ := (le_max_left _ _).trans hm
  have hmP := (le_max_right _ _).trans hm
  obtain ⟨hR, hLg, hH, hPHp⟩ := hk₄ p hp h1 h2 h3 h4 hpν₄ hpγ₄ Cemp hC₄ hq₄ hqm hm₄
  obtain ⟨hPLa', hPLu⟩ := hkP p hp h1 h2 h3 h4 hpνP hpγP Cemp hCP hqP hqm hmP μc Rdep hlaw
  obtain ⟨Mu, hMu⟩ := hPLu a₀ b₀ ha₀ hab hb₀ p hp h1 h2 h3 h4 hpνP hpγP Cemp hCP hqP hqm hmP
  dsimp only at hPLa' hPHp
  obtain ⟨Cpl, cpl, αpl, hcpl, hαpl, Mpl, hPLM⟩ := hPLa'
  obtain ⟨CH, hCH⟩ := hPHp
  obtain ⟨MH, hMH⟩ := hCH Rdep
  obtain ⟨cDR, νR, hcDR, hνR, hR⟩ := hR
  obtain ⟨cDL, νL, hcDL, hνL, hLg⟩ := hLg
  obtain ⟨e₀, he₀, hH⟩ := hH
  have hB2 : 2 ≤ p.B := (QD.Lib.M9CellsShared.parameter_bounds hp h1).2.2.2.1
  have hB1 : 1 < p.B := by linarith only [hB2]
  refine ⟨min (min cDR cDL) cpl, min νR νL, lt_min (lt_min hcDR hcDL) hcpl, lt_min hνR hνL,
    fun ν₁ ν₂ σ β hRE hPow hβ a b ha hab' hb Csupp k hCs hk L hL Lf hLf => ?_⟩
  have hRE_R : RowExponents cDR νR ν₁ ν₂ :=
    rowExponents_mono hRE ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _)
  have hRE_L : RowExponents cDL νL ν₁ ν₂ :=
    rowExponents_mono hRE ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
  obtain ⟨hσ0, h12, -, hmin⟩ := id hPow
  obtain ⟨-, hν₂c, -, -, -, -⟩ := id hRE
  have hσc : 200 * σ ≤ cpl := by
    have h1 : ν₂ < cpl / 10 := hν₂c.trans_le ((min_le_left _ _).trans (by
      have := min_le_right (min cDR cDL) cpl
      linarith only [this]))
    have h2 : 201 * σ ≤ ν₂ / 10 - σ := hmin.trans (min_le_right _ _)
    linarith only [h1, h2, hσ0]
  have hσν : σ < ν₁ := by linarith only [h12, hσ0]
  obtain ⟨cχ, hcχ0, hcχ⟩ := chi_consts hL
  obtain ⟨j₀, hj₀, -⟩ := hExistLag p.B β hB1 hβ.1 0
  have hvm := vmin_pos ha₀ hb₀ hab
  have hgap : 0 < min (a - a₀) (b₀ - b) := lt_min (by linarith only [ha]) (by linarith only [hb])
  have hvc : 0 < min (vmin a₀ b₀ * cstar / 6) 1 := lt_min (by positivity) one_pos
  have hKD' : 0 ≤ KD * max Cpl 0 := mul_nonneg hKD (le_max_right _ _)
  have hevJ : ∀ᶠ J : ℝ in atTop, 1 ≤ J ∧ 3 * J ^ σ ≤ J ^ ν₁ ∧
      Kmax cχ cχ cχ cχ cχ e₀ (KD * max Cpl 0) ≤ J ^ (49 * σ) ∧
      max Cpl 0 * J ^ (-cpl) ≤ min (vmin a₀ b₀ * cstar / 6) 1 ∧ 1 * J ^ (-(400 - σ)) ≤ min (a - a₀) (b₀ - b) := by
    filter_upwards [eventually_ge_atTop 1,
      QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow 3 hσν one_pos, ev_le_rpow (α := 49 * σ) (by linarith only [hσ0]) _,
      ev_mul_rpow_neg_le hcpl hvc, ev_mul_rpow_neg_le (α := 400 - σ) (K := 1) (by linarith only [hPow.2.2.1, hσ0]) hgap] with J h1 h2 h3 h4 h5
    exact ⟨h1, (h2.trans_eq (one_mul _)).le, h3, h4, h5⟩
  have hCHM : ∀ᶠ M : ℕ in atTop, CH * (M : ℝ) ^ (-(0.38 : ℝ)) ≤ cstar / 2 :=
    tendsto_natCast_atTop_atTop.eventually (ev_mul_rpow_neg_le (by norm_num) (by positivity))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 ((QD.Lib.LengthLarge.eventually_forall_lengthJ hB1.le hevJ).and
    ((QD.Lib.LengthLarge.eventually_natCast_le_lengthJ_rpow hB1.le (ν := 1 / 8) (by norm_num)).and
      (hCHM.and (eventually_ge_atTop (max (max Mu Mpl) MH)))))
  classical
  let Lf' : ℕ → ℕ → List (R3 → ℝ) := fun M r => if M₁ ≤ M then Lf M r else []
  have hLf' : ∀ (M r j : ℕ), IsLevelOf M p.B r j →
      ((Lf' M r).length : ℝ) ≤ (r : ℝ) ^ k ∧
      ∀ f ∈ Lf' M r, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (lengthJ M p.B j ^ ν₁) ∧
        ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M p.B j ^ ν₁ := by
    intro M r j hj
    by_cases hMM : M₁ ≤ M
    · have e : Lf' M r = Lf M r := by simp only [Lf', hMM, ↓reduceIte]
      rw [e]
      obtain ⟨hlen, hfs⟩ := hLf M r j hj
      obtain ⟨hJall, -⟩ := hM₁ M hMM
      obtain ⟨hJ1, h3J, -⟩ := hJall j
      refine ⟨hlen, fun f hf => ?_⟩
      obtain ⟨hfd, -, hfs', hfi⟩ := hfs f hf
      refine ⟨hfd, hfs'.trans (Metric.closedBall_subset_closedBall ?_),
        fun i hi u => (hfi i hi u).trans (rpow_mono hJ1 h12.le)⟩
      exact h3J
    · have e : Lf' M r = [] := by simp only [Lf', hMM, ↓reduceIte]
      rw [e]
      exact ⟨by simp only [List.length_nil, Nat.cast_zero]; positivity, fun f hf => absurd hf List.not_mem_nil⟩
  have hRw := hR ν₁ ν₂ σ β hRE_R hPow hβ a b ha hab' hb Csupp k hCs hk Lf' hLf'
  have hLw := hLg ν₁ ν₂ σ β hRE_L hPow hβ a b ha hab' hb Csupp 0 hCs
  have hHw := hH Csupp hCs
  refine QD.Lib.HoldsWHPOps.holdsWHP_mono (QD.Lib.HoldsWHPOps.holdsWHP_and hRw
    (QD.Lib.HoldsWHPOps.holdsWHP_and hLw hHw)) ⟨M₁, fun M hMM => ⟨0, fun r _ c H ⟨hRev, hLev', hHev⟩ => ?_⟩⟩
  obtain ⟨hJall, hMJ, hCHM', hMbig⟩ := hM₁ M hMM
  have hMuM : Mu ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hMbig)
  have hMpl : Mpl ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hMbig)
  have hMH' : MH ≤ M := (le_max_right _ _).trans hMbig
  have hLfe : Lf' M r = Lf M r := by simp only [Lf', hMM, ↓reduceIte]
  refine ⟨hRev.1, fun Φ hΦ j hj => ?_⟩
  dsimp only
  obtain ⟨hJ1, h3J, hKc, hdJ, hgJ⟩ := hJall j
  set J := lengthJ M p.B j with hJdef
  intro E hE
  have hE' : E ∈ Set.Icc a₀ b₀ := ⟨by linarith only [hE.1, ha], by linarith only [hE.2, hb]⟩
  obtain ⟨aMf, ρMf, hlim, -, hrate, -⟩ := hPLM M hMpl
  refine ⟨⟨aMf E, ρMf E, hlim E hE'⟩, fun aM ρM hlimE δ hδ1 hδ2 t ht χ₁ hχ₁ χ₂ hχ₂ f hf x y hx hy => ?_⟩
  obtain ⟨rfl, rfl⟩ := hMu M hMuM E ⟨hE', hE'⟩ aM (aMf E) ρM (ρMf E) hlimE (hlim E hE')
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ1
  obtain ⟨-, hδ0, hδJ', -, -, -, -⟩ := scales (ν₁ := ν₁) hJ1 hj.1 hδ1 hδ2 ht
  have hLx := hLev' j j₀ hj hj₀
  dsimp only at hLx
  obtain ⟨-, hLv, -, -, -, -, hLΦ⟩ := hLx
  obtain ⟨Bxx, Bxy, Byx, hxx, hxy, hyx, -, hPx, hTm⟩ := hLΦ Φ hΦ E hE x y hx hy
  obtain ⟨Byy, -, -, hyy, -, -, -, hPy, -⟩ := hLΦ Φ hΦ E hE y x hy hx
  obtain ⟨sol, hsol⟩ := QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf J) (auxParam E J)
  have hRx := hRev.2 Φ hΦ j hj
  dsimp only at hRx
  obtain ⟨⟨DJ, A, hA, hDJe⟩, hRD⟩ := hRx E hE sol hsol
  have hPHx := hMH μc hlaw M hMH' E (QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem ha₀ hb₀ hE') j sol hsol
  obtain ⟨-, -, hPHA, -⟩ := hPHx
  obtain ⟨hAPD, -, hAhom⟩ := hPHA A hA
  obtain ⟨hAerr, hahomL⟩ := hAhom ahom hahom
  have hrt := (hrate E hE' j sol A hsol hA).1
  have hd : matOpNorm (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E J) A -
      diffusionMatrixOf (vStarReal E) (ρMf E) (aMf E)) ≤ max Cpl 0 * J ^ (-cpl) := by
    have h0 : 0 ≤ matOpNorm (A - aMf E) := norm_nonneg _
    have h1 := abs_nonneg (massJ (inputLaw μc) sol E J - ρMf E)
    have h2 : Cpl * J ^ (-cpl) ≤ max Cpl 0 * J ^ (-cpl) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hJ0.le _)
    linarith only [hrt, h0, h1, h2]
  obtain ⟨hDJp, hDMp, hheat⟩ := hdm E _ (ρMf E) _ A (aMf E) ahom hE' hAPD hahomL (hAerr.trans hCHM')
    (isSymm_of_coeffLimit (hlim E hE')) hd (hdJ.trans (min_le_left _ _)) (hdJ.trans (min_le_right _ _))
  subst hDJe
  have heb0 : 0 ≤ (M : ℝ) * (e₀ * J ^ (-(1 / 4 : ℝ))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg he₀ (Real.rpow_nonneg hJ0.le _))
  have heb : (M : ℝ) * (e₀ * J ^ (-(1 / 4 : ℝ))) ≤ e₀ * J ^ (-(1 / 8 : ℝ)) := by
    calc (M : ℝ) * (e₀ * J ^ (-(1 / 4 : ℝ))) ≤ J ^ (1 / 8 : ℝ) * (e₀ * J ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hMJ j) (mul_nonneg he₀ (Real.rpow_nonneg hJ0.le _))
      _ = e₀ * (J ^ (1 / 8 : ℝ) * J ^ (-(1 / 4 : ℝ))) := by ring
      _ = e₀ * J ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_add hJ0]; norm_num
  have hg : ∀ u v : Site, (u = x ∨ u = y) → (v = x ∨ v = y) → ∀ p' : ℝ, |p'| ≤ 1 → ∀ q ∈ Set.Ioc 0 (etaOf J),
      ‖latticeResolventBlock Φ (((E + δ * p' : ℝ) : ℂ) + (q : ℂ) * Complex.I) u v -
        latticeResolventBlock Φ (((E + δ * p' : ℝ) : ℂ) + (etaOf J : ℂ) * Complex.I) u v‖ ≤
        (M : ℝ) * (e₀ * J ^ (-(1 / 4 : ℝ))) := by
    intro u v hu hv p' hp' q hq
    have hu' : Site.norm u ≤ Csupp * r := by rcases hu with rfl | rfl <;> assumption
    have hv' : Site.norm v ≤ Csupp * r := by rcases hv with rfl | rfl <;> assumption
    have hδp : |δ * p'| ≤ min (a - a₀) (b₀ - b) := by
      rw [abs_mul, abs_of_pos hδ0]
      have e : σ - 400 = -(400 - σ) := by ring
      rw [e] at hδJ'
      calc δ * |p'| ≤ δ * 1 := mul_le_mul_of_nonneg_left hp' hδ0.le
        _ ≤ 1 * J ^ (-(400 - σ)) := by linarith only [hδJ']
        _ ≤ _ := hgJ
    have hEp : E + δ * p' ∈ Set.Icc a₀ b₀ := by
      have h1 := abs_le.1 (hδp.trans (min_le_left _ _))
      have h2 := abs_le.1 (hδp.trans (min_le_right _ _))
      exact ⟨by linarith only [h1.1, hE.1], by linarith only [h2.2, hE.2]⟩
    exact hHev j hj Φ hΦ (E + δ * p') hEp u v hu' hv' q hq
  have hLfl : ∀ f ∈ Lf M r, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ y, |f y| ≤ 1) ∧
      ∀ s, 0 ≤ s → ∀ u, |heatFlow (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E J) A) f s u -
        heatFlow (diffusionMatrixOf (vStarReal E) (ρMf E) (aMf E)) f s u| ≤ KD * max Cpl 0 * J ^ (-cpl) := by
    intro f hf
    have hLx := hLf M r j hj
    dsimp only at hLx
    obtain ⟨hfd, hf1, hts, -⟩ := hLx.2 f hf
    refine ⟨hfd, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hts, hf1, fun s hs u => ?_⟩
    exact (hheat f hfd.continuous.measurable hf1 s hs u).trans_eq (mul_assoc _ _ _).symm
  have hrowEv := fun z₁ z₂ hz f (hf : f ∈ Lf M r) => hRD _ ⟨A, hA, rfl⟩ z₁ z₂ hz f (hLfe ▸ hf) x y hx hy
  have hJν : 2 * J ^ σ ≤ J ^ ν₁ := by linarith only [h3J, Real.rpow_nonneg hJ0.le σ]
  obtain ⟨hint, hbd⟩ := tuple_full hM hInv hSA hΦ (hL χ₁ hχ₁).1 (hL χ₂ hχ₂).1 (hL χ₁ hχ₁).2 (hL χ₂ hχ₂).2
    (hcχ χ₁ hχ₁) (hcχ χ₂ hχ₂) hcχ0 he₀ hKD' hJ1 hPow hσc hJν hj.1 hδ1 hδ2 ht hKc _ _ hDJp hDMp
    (mul_nonneg hKD' (Real.rpow_nonneg hJ0.le _)) le_rfl (Lf M r) hLfl x y hxx hyy hxy hyx hPx hPy hTm hLv heb0 heb
    hg hrowEv f hf
  exact ⟨hint, Bxy, Byx, hxy, hyx, hbd⟩

end QD.Narrow
