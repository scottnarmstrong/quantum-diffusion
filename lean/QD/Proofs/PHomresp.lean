module

public import QD.Statements.M11.M11Averages
public import QD.Statements.M11.M11Correctors
public import QD.Statements.M11.M11Form
public import QD.Statements.M11.M11Interior
public import QD.Statements.M11.M11Reconstruction
public import QD.Statements.M11.PDecay
public import QD.Statements.M11.PHomog
public import QD.Statements.M11.CommutatorClaim
public import QD.Statements.M11.EllipticClaim
public import QD.Statements.M11.EnergySplitClaim
public import QD.Statements.M11.WeakClaim
public import QD.Statements.Background.AhomExists
public import QD.Statements.M11.PHomresp
public import QD.Proofs.PHomresp.GoodEv
public import QD.Proofs.PHomresp.Prob
public import QD.Proofs.PHomresp.MatFacts
public import QD.Proofs.PHomresp.Large
public import QD.Proofs.PHomresp.UbarDecay
public import QD.Proofs.PHomresp.SolLocal

/-!
# Proposition 16.3 (Homogenized response): proof

Target: `theorem QD.PHomresp.proof : QD.M11Averages.Stmt → QD.M11Correctors.Stmt → QD.M11Form.Stmt → QD.M11Interior.Stmt →
QD.M11Reconstruction.Stmt → QD.PDecay.Stmt → QD.PHomog.Stmt → QD.CommutatorClaim.Stmt → QD.EllipticClaim.Stmt →
QD.EnergySplitClaim.Stmt → QD.WeakClaim.Stmt → QD.AhomExists.Stmt → QD.PHomresp.Stmt`. Paper: proof of Proposition 16.3.

Unused inputs: `QD.M11Correctors.Stmt`, `QD.M11Reconstruction.Stmt`, `QD.EnergySplitClaim.Stmt` (the correctors come with
(16.30) and (16.31) from `QD.M11Averages.Stmt`; the energy split is not needed, the weak equation being used
through `QD.WeakClaim.Stmt`).
Libraries used: `QD.Lib.M11FailMeasurable` (`interiorGood`, `nullMeasurableSet_interiorGood`, `cube_exists_bilin`),
`QD.Lib.ResponseWeight`, `QD.Lib.LengthLarge`, `QD.Lib.SlidingAverage`, `QD.Lib.M11CorrectorFields`.

Structure of `proof`: the prefixes of Interior, Weak/Elliptic/Form (`cube_at`), Averages, Commutator and PHomog are combined
(maxima of thresholds, minima of caps); `c_av = min(c_st, 1)/2`, `ν_h = c_av/(8(N + 11))` (`N` from Proposition 16.2 at `k = 4`),
`c = c_av/2`, `C = constC …`; `M₀` from `exists_M_large`; at each law the choice `locSol sol` (local) is used for the inputs,
the cells `Pt` are fixed (`cells_exist`), and `prob_bad_le` bounds the bad event by Interior's (sections, `prob_not_mem_le`)
plus (16.31) (under the law of the inputs); on the good samples `sample_good` (`GoodEv`) gives the event.

Helper modules of `PHomresp/`:
* `Law`: the law of `(cr, W(s)/√s)` is `inputLaw μ`; `prob_not_mem_le`
  (now an application of `QD.Lib.SectionAverage.measure_not_mem_le_of_sections`); `hermitianBM_eq_cubeInputOf`.
  `SolLocal`: `locSol sol` (local choice, agrees with `sol` on (C3) samples).
* (`QD.Lib.ResponseWeight`): `wt r x = (1 + |x|/r)^{-10}`, `sum_wt_le` (`∑ wt ≤ (1 + 2r)³`), `wt_le_mul` (factor `2^{10}`
  within distance `r`).
* `Cells`: (16.36) for a `Finpartition` into cells of diameter `≤ r`: `sum_wt_sq_le`, `sum_sq_le_of_wt` (cell averages
  decaying like the weight), `sum_wt_abs_le` (weighted `ℓ¹`).
* `Taylor`: `dd F n v y = D^nF(y)v`, `DecayBound N P F`, mean value `norm_dd_sub_le` and Taylor `norm_dd_taylor_le` with decay.
* `Sample`: `samplePt r x = x/r`; the same bounds at lattice samples with `wt` (`norm_dd_sample_le`, `_sub_le`, `_taylor_le`).
* `Psi`: `cutoff ρ`, `cutPsi ρ u = u χ(·/ρ)`, `decayBound_cutPsi`, `cutPsi_eq_near`, `cutPsi_eq_zero`, `secondPartial_eq_dd`.
  (Cut off at `ρ = r` instead of the paper's `r^{1/4}`: support radius `2r²` in lattice units, far inside the cube of side `r⁴`.)
* `Riemann`: `riemann_sum_le` (Step 6's Riemann sum, error `2(2K + 5)³ L/r`).
* `CubeBilin`: polarization algebra, Cauchy–Schwarz `abs_polarize_le`.
* `Sesq`: `sesq b p' p` (the complex extension of `QD.WeakClaim.Stmt`), linearity, `norm_sesq_le`.
* `WeakForm`: `pOf`, `cubeNorm`, `cn`, `tnorm`, `aform` (the weak form of `QD.WeakClaim.Stmt`), coercivity `re_aform_self_ge`,
  error estimate `tnorm_sub_le`.
* `Solve`: `existsUnique_solution` (cube solution from the weak equation and coercivity), `scaledNorm_sub_le` (error `2ε/m`).
* `LatticeSum`: `finsum_add_right`, `finsum_sbp` (summation by parts), `sum_eq_finsum`, `sum_subtype_eq_finsum`,
  `sum_antisymm_symm`.
* `Bridge`: `liftField`, `statApplyLattice_lift` (rows on lifted stationary fields), `statFormB_eq_sum`.
* `Pointwise`: `sum_norm_sq_le` (square sums from pointwise bounds `a wt ∑|g_k|`, cell-bounded `g_k`).
* `Gradient`: `psiS`, `psiD`, `trialV`, `trialW`, `corrField`, `qField`; `cn_gradErr_sq_le`, `sum_trialErr_sq_le`
  (16.38); first differences `norm_diff_psiS_le`, `norm_diff_psiD_le`.
* `CubeSesq`: `norm_sesq_polarize_le` (`‖B(p',p)‖ ≤ 4K cn cn`), `norm_sesq_sub_le` (Interior comparison on complex fields).
* `StatSide`: `capply`, `sesq_statFormB_eq`, `statApplyLattice_sum`, `comm`, `capply_mul`.
* `CorrLift`: `ptOf` (Correctors' `pt`), `atS`, `corrField_eq`, `qField_eq`, `capply_qField` (rows on `q` via residuals).
* `APart`: `opL`, `gA`, `divG`, `apart_sbp`, `norm_divG_le` (Taylor, `9·2^{10}a P wt/r²`).
* `SigPart`: `IsInner`, `sigTerm`, `sigRem`, `sigpart_eq` (antisymmetric vanishing), `norm_sigRem_le`.

* `BcSplit`: `sesq_statFormB_split` (`⟨p', B_J q⟩ = A-part + sigTerm + yTerm + commTerm`).
* `PairBound`: `norm_pair_le`, `cn_sq_psiY_le` (also bounds `cn q`, with `Yl i = liftField (ptOf v w i) ω`), `norm_yTerm_le`.
* `CommBound`: `boxPlus`, `lip_psiD`, `boxRms_comm_le`, `norm_commTerm_le`.
* `BcResidual`: `trialPair`, `bc_residual`: `r⁻¹B^Λ(p', pᵃ) = r⁻³∑ conj(v')(LΨ)_r + error` (six explicit error terms).

* `MassPart`: `mass_eq` (`∑ conj(u')(ϖ - ρ)h = (ϖ - m)-piece + summed-by-parts Σ₀-piece + Y₀-piece`), `norm_massT2_le`.
* `Transform`: `transposeSum_im` (`ϖ` real), `transpose_mulVec_apply`, `source_sub_mass`.
* `CutRes`: `cutRes` (`LΨ + ζρΨ - ρf`), `cutRes_eq_zero` (`‖y‖ < r`), `norm_cutRes_le` (decay beyond `r`), `toE_coordVec`.
* `Slide`: (c) the source `‖Tᵗf_r - ϖf_r‖` (`sum_source_sq_le`), `sum_transform_sq_le` (`Tφ - υφ`), `norm_mass_sub_le`
  (`ϖ` vs `υ` masses), `sqrt_sum_mulVec_le`.
* `Norms`: `cn_le_tnorm`, `sqrt_sum_v_le`, `norm_scaled_pair_le`, `geom_le'`. `FormNum`: (a) `bc_numeric`.
  `MassNum`: (b) `mass_numeric`, `pair_wt_le`. `Tail`: (d) `tail_le`, `pair_tail_le`, `norm_opL_le`, `cutRes_sample_le`,
  `cutPsi_sub_sample_le`. `ResSplit`: `residual_split` (exact). `Residual`: `residual_le` (`≤ resErr · tnorm`).
* `ErrU`: `scaledNorm_sub_le_add`, `scaledNorm_add_le`, `scaledNorm_mulVec_le`, `matOpNorm_le_one_add`, `scaledNorm_trial_le`,
  `scaledNorm_transform_le` (Step 5 pieces). `Step6`: `mass_avg_le` (`u' = 1`), `avg_mass_le` (with Riemann), `avg_upsilon_le`.
* `CoreU`: `u_bounds` (Step 5 on one sample). `Geom`: `geom_of_norm` (far sites). `CellGrid`: `exists_cells` (cells of sides
  in `[m, 2m-1]`). `Mat`: `loewner_of_near`, `abs_entry_le`, `matOpNorm_le_of_entries`, `matOpNorm_inv_le`. `Decay`:
  `decayBound_of_test`, `decayBound_mul`, `sample_diff_le`. `UbarDecay`: `ubar_decay` (Proposition 16.2 at `k = 4`). `AvgCells`:
  `avg_terms`, `isBox_boxPlus`. `Fields`: `IsCellPartition`, `cell_bounds`. `Support`: `support_facts`. `DecayApp`: `psi_decay`,
  `source_decay`, `prod_decay`, `diff_decay`.
* `Det`: `det_resid`, `det_u` (first bound `≤ errU`), `det_mass` (masses `≤ errM`) on one sample, all hypotheses explicit.
  `Consts`: `errU_le` (`≤ 2^{40}Z⁴ε₀`), `errM_le`. `Scale`: `smalls` (`ε₀ = C_s J^{-c_av}`), `bigs` (`Z = bigK·X^{N+11}`,
  `X = J^{ν_h}`), `final_le` (`≤ 2^{40}K⁴C_s J^{-c_av/2}` once `4(N + 11)ν_h ≤ c_av/2`).
  `CommutatorClaim` is used only with `K ≥ 0` (`0 ≤ K →` in `CommBound`/`FormNum`/`Residual`/`Det`), so `C_comm` may be replaced
  by `max C_comm 0`.

* `CubeAt`: `cube_at` (Weak, Elliptic, Form under their common prefix: `KernelFacts`, `CubeFacts`). `Thresh`: `geo_facts`,
  `cells_exist`, `cells_sides`. `Good`: `constC`, `bounds_at` (the three bounds `≤ C J^{-c_av/2}`), `unique_at`.
  `GoodEv`: `sample_good` (the event on a good sample). `Prob`: `prob_bad_le`. `MatFacts`: `mat_facts` (`|a_J| ≤ 1`,
  `‖a_J‖ ≤ 9`, `‖a_J⁻¹‖ ≤ 2/c_*`, `ρ_J ∈ [1/2, 3/2]`). `Large`: `one_lt_B`, `exists_M_large`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace QD.PHomresp

/-- **Proposition 16.3.** -/
theorem proof : QD.M11Averages.Stmt → QD.M11Correctors.Stmt → QD.M11Form.Stmt → QD.M11Interior.Stmt →
    QD.M11Reconstruction.Stmt → QD.PDecay.Stmt → QD.PHomog.Stmt → QD.CommutatorClaim.Stmt → QD.EllipticClaim.Stmt →
    QD.EnergySplitClaim.Stmt → QD.WeakClaim.Stmt → QD.AhomExists.Stmt → QD.PHomresp.Stmt := by
  intro hAv _hCo hFo hIn _hRe hDe hPH hCm hEl _hES hWe hAh cstar lo hi hlo hle hhi
  by_cases hcs : 0 < cstar ∧ cstar ≤ 1 / 12
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun _ _ _ => 0, fun _ => 0, fun _ => 0, ?_⟩
    intro p _ _ _ _ _ _ _ _ _ _ _ _ B c₀ _
    exact ⟨1, 1, one_pos, one_pos, 0, fun Rdep D _ => ⟨0, 0, fun μ hμ => absurd ⟨hμ.2.1, hμ.2.2.1⟩ hcs⟩⟩
  obtain ⟨hc0, hc1⟩ := hcs
  obtain ⟨Cp₁, Cb₁, hCu⟩ := cube_at hWe hEl hFo cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨Cp₂, Cb₂, hI⟩ := hIn cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, E₁, q₁, m₁, hCu⟩ := hCu (max Cp₁ Cp₂) (max Cb₁ Cb₂) (le_max_left _ _) (le_max_left _ _)
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, E₂, q₂, m₂, hI⟩ := hI (max Cp₁ Cp₂) (max Cb₁ Cb₂) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨ν₃, γ₃, hν₃, hγ₃, E₃, q₃, m₃, hAv⟩ := hAv cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨ν₄, γ₄, hν₄, hγ₄, E₄, q₄, m₄, hCm⟩ := hCm cstar hc0 hc1 lo hi hlo hle hhi
  obtain ⟨ν₅, γ₅, hν₅, hγ₅, E₅, q₅, m₅, hPH⟩ := hPH cstar hc0 hc1 lo hi hlo hle hhi
  refine ⟨min ν₁ (min ν₂ (min ν₃ (min ν₄ ν₅))), min γ₁ (min γ₂ (min γ₃ (min γ₄ γ₅))),
    lt_min hν₁ (lt_min hν₂ (lt_min hν₃ (lt_min hν₄ hν₅))), lt_min hγ₁ (lt_min hγ₂ (lt_min hγ₃ (lt_min hγ₄ hγ₅))),
    fun x y z => max (E₁ x y z) (max (E₂ x y z) (max (E₃ x y z) (max (E₄ x y z) (E₅ x y z)))),
    fun t => max (q₁ t) (max (q₂ t) (max (q₃ t) (max (q₄ t) (q₅ t)))),
    fun t => max (m₁ t) (max (m₂ t) (max (m₃ t) (max (m₄ t) (m₅ t)))), ?_⟩
  intro p hp k1 k2 k3 k4 hν hγ Cemp hE hq hqm hm B c₀ hc₀
  simp only [le_min_iff] at hν hγ
  simp only [max_le_iff] at hE hq hm
  obtain ⟨hν1, hν2, hν3, hν4, hν5⟩ := hν
  obtain ⟨hγ1, hγ2, hγ3, hγ4, hγ5⟩ := hγ
  obtain ⟨hE1, hE2, hE3, hE4, hE5⟩ := hE
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := hq
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := hm
  obtain ⟨CG₁, hCu⟩ := hCu p hp k1 k2 k3 k4 hν1 hγ1 Cemp hE1 hq1 hqm hm1
  obtain ⟨CG₂, hI⟩ := hI p hp k1 k2 k3 k4 hν2 hγ2 Cemp hE2 hq2 hqm hm2
  obtain ⟨cst, CA, hcst, hAv⟩ := hAv p hp k1 k2 k3 k4 hν3 hγ3 Cemp hE3 hq3 hqm hm3
  obtain ⟨Cc, Mc, hCm⟩ := hCm p hp k1 k2 k3 k4 hν4 hγ4 Cemp hE4 hq4 hqm hm4
  obtain ⟨CH, hPH⟩ := hPH p hp k1 k2 k3 k4 hν5 hγ5 Cemp hE5 hq5 hqm hm5
  obtain ⟨CF, MF, hCu⟩ := hCu (max CG₁ CG₂) (le_max_left _ _)
  obtain ⟨CI, hI⟩ := hI (max CG₁ CG₂) (le_max_right _ _)
  obtain ⟨Ck, Nk, hdec⟩ := ubar_decay hDe
  obtain ⟨Cb, hCb1, hCb⟩ := exists_bound_bump 3
  have hB1 : 1 < p.B := one_lt_B hp
  have hcav0 : 0 < min cst 1 / 2 := by positivity
  have hcav : min cst 1 / 2 ≤ 1 / 2 := by linarith [min_le_right cst 1]
  have hcavc : min cst 1 / 2 < cst := by linarith [min_le_left cst 1]
  refine ⟨min cst 1 / 2 / (8 * ((Nk : ℝ) + 11)), min cst 1 / 2 / 2, by positivity, by positivity,
    constC Cb Ck Nk cstar c₀ CA CI Cc, ?_⟩
  intro Rdep D hD
  obtain ⟨MA, M₁, CDA, hAv⟩ := hAv Rdep
  obtain ⟨MI, CDI, hI⟩ := hI D hD
  obtain ⟨MH, hPH⟩ := hPH Rdep
  obtain ⟨ML, hML⟩ := exists_M_large hB1.le |CF| |CF| CH (min (1 / 2) (cstar / 2)) (by positivity)
  refine ⟨max MF (max MA (max (M₁ (min cst 1 / 2) D) (max MI (max Mc (max MH ML))))),
    max CDI 0 + max (CDA (min cst 1 / 2) D) 0, ?_⟩
  intro μ hμ M hM E hE j r a₀ J n Λ hr1 hr2 hcen sol hsol A hA ρJ vs τ Ω mΩ P ℱ W cr hW hcr hlaw
  simp only [max_le_iff] at hM
  obtain ⟨hMF, hMA, hM1, hMI, hMc, hMH, hML'⟩ := hM
  obtain ⟨hM0, hJ200, hF4, hF9, hH⟩ := hML M hML'
  have hJ200 : 200 ≤ J := hJ200 j
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hEs := QD.Lib.M11CorrectorFields.mem_intervalSym_of_mem hlo hhi hE
  have hsol' := isUpperSolutionChoice_locSol hsol
  have hA' := (isCoeffMatrixJ_locSol hμ hM0 hJ1 hsol A).2 hA
  have hρeq := massJ_locSol hμ hM0 hJ1 hsol
  obtain ⟨-, -, hAf, hexmin, -⟩ := hPH μ hμ M hMH E hEs j sol hsol
  obtain ⟨u0, w0, hmin⟩ := hexmin (Pi.single 0 1)
  have hmin' := (isCoeffMinimizer_locSol hμ hM0 hJ1 hsol _ u0 w0).2 hmin
  obtain ⟨v, w, Sig, Sig₀, Y, Y₀, -, -, -, hSig, -, -, hres, hmass, hlast⟩ :=
    hAv μ hμ M hMA E hE j (locSol sol) hsol' (solLocal_locSol sol) A hA'
  obtain ⟨-, haver, hsmall⟩ := hlast 0 u0 w0 hmin'
  rw [hρeq] at hmass
  obtain ⟨hApd, hρpos, hahom⟩ := hAf A hA
  obtain ⟨⟨Ah, hAhm⟩, -, -⟩ := hAh μ cstar Rdep hμ
  obtain ⟨hdist, hL14⟩ := hahom Ah hAhm
  obtain ⟨ha1, hAn, hAi, hρ1, hρ2⟩ := mat_facts hc0 hA.1 hApd hL14 hdist (hH.trans (min_le_left _ _))
    (hH.trans (min_le_right _ _))
  have hν1 : min cst 1 / 2 / (8 * ((Nk : ℝ) + 11)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ Nk := Nat.cast_nonneg _
    linarith
  obtain ⟨-, -, -, -, -, hm0, hmn⟩ := geo_facts hJ200 hr1 hν1
  obtain ⟨Pt, hPt⟩ := cells_exist a₀ hm0 hmn
  have hS := hsmall (min cst 1 / 2) D hcav0 hcavc hD hM1 r hr1 hr2 a₀ hcen Pt (cells_sides hJ1 hPt)
  have hs0 : 0 < timeOf J := by
    unfold timeOf
    have : J ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    linarith
  have hs : (timeOf J).toNNReal ≠ 0 := by
    intro h
    rw [Real.toNNReal_eq_zero] at h
    linarith
  have hGI := QD.Lib.M11FailMeasurable.nullMeasurableSet_interiorGood μ cstar Rdep hμ lo hi hlo hle hhi (max Cp₁ Cp₂)
    (max Cb₁ Cb₂) p.ν₀ Cemp p.q₀ p.B p.γ₃ (max CG₁ CG₂) CI M hM0 hB1 E hE j r a₀ (by linarith) hr1 (locSol sol) hsol'
  refine le_trans (prob_bad_le hW hcr hlaw hμ hs hGI (ε₁ := ENNReal.ofReal (CDI * r ^ (-D)))
    (GS := {ω : Input M | ∀ Q ∈ Pt.parts, boxRms Q (fun x (_ : Unit) => Y₀ (inputShift x ω)) +
      ∑ i : Fin 3, boxRms Q (fun x => Y i (inputShift x ω)) ≤ CA * J ^ (-(min cst 1 / 2))}) ?_ hS ?_) ?_
  · intro c hc1 hc2
    have hIb := hI M hMI c hc1 hc2 Ω mΩ P ℱ W hW E hE j r hr1 hr2 a₀ hcen (locSol sol) hsol'
    dsimp only at hIb
    refine le_trans (measure_mono ?_) hIb
    intro ω hω hb
    apply hω
    rw [hermitianBM_eq_cubeInputOf c (cube a₀ ⌈r ^ 4⌉₊) hs0 ω] at hb
    exact hb
  · intro ω hGIω hGSω hc1 hc2 hn
    apply hn
    intro S H'
    have hH : H' = cubeInputOf (cr ω) (wStd W (timeOf J).toNNReal ω) Λ (timeOf J) :=
      hermitianBM_eq_cubeInputOf (cr ω) Λ hs0 ω
    rw [hH]
    exact sample_good (locSol sol) E (cr ω, wStd W (timeOf J).toNNReal ω) a₀ r rfl hJ200 hr1 hcen hc0 hc₀ hcav0 hcav rfl
      hGIω ((hCu M hMF E hE j).2 (cr ω) hc1 hc2 a₀ ⌈r ^ 4⌉₊) hF4 hF9
      ((hCu M hMF E hE j).1 (locSol sol) hsol' (cr ω, wStd W (timeOf J).toNNReal ω) hc1 hc2) v w Sig Sig₀ Y Y₀ A hSig hres
      hmass (haver (cr ω, wStd W (timeOf J).toNNReal ω) hc1 hc2) Pt hPt hGSω
      (fun qlo qhi hQ Yf K hL p => hCm M hMc E hEs j (locSol sol) hsol' (cr ω, wStd W (timeOf J).toNNReal ω) hc1 hc2 qlo
        qhi hQ Yf K hL p) ha1 hAn hAi hρ1 hρ2
      (fun K f hf ζ hζ ubar hu => hdec A ρJ K hA.1 hApd hρpos f hf ζ hζ ubar hu) hCb hCb1
  · have hrD : 0 ≤ r ^ (-D) := Real.rpow_nonneg (by linarith [Real.one_le_rpow hJ1 (show (0 : ℝ) ≤ 200 by norm_num)]) _
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hrD) (mul_nonneg (le_max_right _ _) hrD)]
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _

end QD.PHomresp
