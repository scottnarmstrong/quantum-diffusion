module

public import QD.Proofs.M8Tail.RowCore
public import QD.Proofs.M8Tail.Step4OscTools

/-!
# The oscillation of Step 4 at fixed constants (proof of Lemma 13.9)

"Between consecutive points on a continuous stretch the row bracket bound in Step 1 and the drift bound `CR⁸h⁴` including
`XSX` show that the stopped oscillation of every `Xf` is below `ℓ_in^{-100}` in maximum norm outside probability `o(1)`, by the
same scalar martingale inequality."

`osc_core`: one stretch `[t_k, T]` (`T ≤ t_k + δ`) with input `H'_{t_k} + Ĥ_u - Ĥ_{t_k}` (right value of the comparison path at
`t_k`), the fixed live set `liveSet … t_k T` and direction `0` (`stretch_ito`, so the dual vector is `f`). The martingale event
of `row_event` (one stretch) has probability `≤ 4|Λ|e^{-u²/(2K)}`. Off it, at a sample with continuous `Ŵ` where the almost-sure
clauses hold: for a random `t ∈ (t_k, T]` with no correction in `(t_k, t)` and a reached left side, the liveness up to `t`
(`hreachlive`, from `reached_stretch_live`) lies in the fixed live set (`liveSet_mono_right`), so the stretch is not stopped
before `t`; the input at `t` is the left value of the comparison path (`comparisonPathLeft_stretch`); and
`op X_t f - op X_{t_k} f = N_t + ∫_{t_k}^t op(XSX + Z)f`, with `|N_t| < 2u` and the drift `≤ (t - t_k)((R⁴/(1 - T))² + Z_b)`
(`drift_le`, `timeIntegral_apply_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8Tail

/-- **The oscillation after a deterministic mesh point, at fixed constants.** -/
theorem osc_core (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] (hΛ : IsCubeOfSide Λ n) {cd : Cond} (hcl : ∀ x j, cstar ≤ cd x j)
    (hcd : ∀ x, cd.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {ℓ ℓin : ℝ} (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    {z : ℂ} (hz : z.re ∈ Set.Icc a b) (hz0 : 0 < z.im) (hz1 : z.im ≤ 1) {μ B : ℝ}
    (hB : 2 ≤ B) {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ' : Filtration ℝ≥0 mΩ}
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P' ℱ' What)
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hYm : ∀ s' : ℝ≥0, Measurable[ℱ' s'] (fun ω => Ytilde ω (s' : ℝ)))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian)
    {Reach : Ω → ℝ → Prop} {g₀ : Ω → Λ → ℂ}
    (hg₀ : ∀ ω t, Reach ω t → IsUpperSolution (hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω)
      (walkMatrix cd Λ) (M8.startTime ℓin) z (g₀ ω))
    {tk T : ℝ} (hs₀0 : 0 ≤ M8.startTime ℓin) (hs₀ : M8.startTime ℓin ≤ tk) (htT : tk < T) (hT1 : T < 1)
    (hreachlive : ∀ ω, Continuous (fun s : ℝ => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) → ∀ t, Reach ω t →
      tk < t → t ≤ T → (∀ x, M8.IsCorrectionTime ℓ ℓin x → tk < x → t ≤ x) →
      ∀ r ∈ Set.Icc tk t, (r, M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
          (Ytilde ω) tk + (hermitianBM (walkMatrix cd Λ) What r.toNNReal ω -
            hermitianBM (walkMatrix cd Λ) What tk.toNNReal ω),
          hermitianBM (walkMatrix cd Λ) What (M8.startTime ℓin).toNNReal ω) ∈
        liveSet (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ)))
          (ℓin ^ (-0.01 : ℝ)) B tk t)
    {ρ Zb : ℝ}
    (hlr : ∀ Hr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Hr.IsHermitian → ∀ gr : Λ → ℂ,
        IsUpperSolution Hr (walkMatrix cd Λ) (M8.startTime ℓin) z gr → ∀ op : Bool,
      ∀ p ∈ liveSet (walkMatrix cd Λ) z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ)))
          (ℓin ^ (-0.01 : ℝ)) B tk T,
        p.2.1.IsHermitian → p.2.2 = Hr → ∀ G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        (∀ g, IsUpperSolution p.2.1 (walkMatrix cd Λ) p.1 z g →
          G₁ = shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g ∧
          G₂ = (shiftedResolvent p.2.1 (walkMatrix cd Λ) p.1 z g)ᴴ) →
        ∀ v : Λ → ℂ, (∀ x, ‖v x‖ ≤ 1) → ∀ x : Λ,
          ∑ ι, ‖(opM op (pairNoise (walkMatrix cd Λ) p.1 G₁ G₂ ι) *ᵥ v) x‖ ^ 2 ≤ ρ ∧
            ‖(opM op (M3.residualDrift (walkMatrix cd Λ) p.1 G₁ G₂ Finset.univ) *ᵥ v) x‖ ≤ Zb)
    {u δ Kq thr K : ℝ} (hu : 0 < u) (hu4 : 4 * u = thr) (hρ : 0 ≤ ρ) (hZb : 0 ≤ Zb) (hKq : 0 < Kq)
    (hδT : T - tk ≤ δ) (hρK : ρ * δ ≤ Kq) (hdrift : δ * ((M8.radius ℓin ^ 4 / (1 - T)) ^ 2 + Zb) ≤ thr / 2)
    (hfin : 4 * (n : ℝ) ^ 3 * Real.exp (-(u ^ 2) / (2 * Kq)) ≤ ℓin ^ (-K))
    (f : Λ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (tr : Bool) :
    P' {ω | ∃ t : ℝ, tk < t ∧ t ≤ T ∧ (∀ u, tk < u → u < t → ¬ M8.IsCorrectionTime ℓ ℓin u) ∧ Reach ω t ∧
        ∃ gk g : Λ → ℂ,
        IsUpperSolution (M8.comparisonPath ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω)
          tk) (walkMatrix cd Λ) tk z gk ∧
        IsUpperSolution (M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω)
          (Ytilde ω) t) (walkMatrix cd Λ) t z g ∧
        ∃ x : Λ, thr < ‖(opM tr (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin
            (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z g)
            (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin
              (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) t) (walkMatrix cd Λ) t z g)ᴴ -
          twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin
            (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) tk) (walkMatrix cd Λ) tk z gk)
            (shiftedResolvent (M8.comparisonPath ℓ ℓin
              (fun s => hermitianBM (walkMatrix cd Λ) What s.toNNReal ω) (Ytilde ω) tk) (walkMatrix cd Λ) tk z gk)ᴴ) *ᵥ
            f) x‖} ≤
      ENNReal.ofReal (ℓin ^ (-K)) := by
  classical
  set S := walkMatrix cd Λ with hSd
  have hR : 0 < M8.radius ℓin := Real.rpow_pos_of_pos (by linarith) _
  have hcf : ∀ x j, 0 ≤ cd x j := fun x j => hc0.le.trans (hcl x j)
  have hM0 : 0 < M := hM
  have htk0 : 0 ≤ tk := hs₀0.trans hs₀
  set c : ℝ≥0 := tk.toNNReal with hcdef
  set Tn : ℝ≥0 := T.toNNReal with hTdef
  have hc : (c : ℝ) = tk := Real.coe_toNNReal _ htk0
  have hTn : (Tn : ℝ) = T := Real.coe_toNNReal _ (by linarith)
  have hcT : c ≤ Tn := Real.toNNReal_le_toNNReal htT.le
  -- the inputs of the stretch
  obtain ⟨Hc, hHc⟩ : ∃ Hc : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ ω, Hc ω =
      M8.comparisonPath ℓ ℓin (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) tk := ⟨_, fun _ => rfl⟩
  obtain ⟨Hr, hHr⟩ : ∃ Hr : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, ∀ ω, Hr ω =
      hermitianBM S What (M8.startTime ℓin).toNNReal ω := ⟨_, fun _ => rfl⟩
  have hHcm : Measurable[ℱ' c] Hc := by
    have h1 := QD.Lib.M8Stretch.measurable_corrConst ℱ' hL hLℓ
      (Hh := fun ω s => hermitianBM S What s.toNNReal ω) hYm c
    have h2 := QD.Lib.M8Stretch.measurable_hermitianBM S (t := c) (fun ι => hW.2.2.2.1 ι c)
    have e : Hc = fun ω => (M8.comparisonPath ℓ ℓin (fun s => hermitianBM S What s.toNNReal ω)
        (Ytilde ω) (c : ℝ) - hermitianBM S What ((c : ℝ)).toNNReal ω) + hermitianBM S What c ω := by
      funext ω
      rw [hHc, Real.toNNReal_coe, sub_add_cancel, hc]
    rw [e]
    exact h1.add h2
  have hHrm : Measurable[ℱ' c] Hr := by
    have e : Hr = fun ω => hermitianBM S What (M8.startTime ℓin).toNNReal ω := funext hHr
    rw [e]
    exact (QD.Lib.M8Stretch.measurable_hermitianBM _ (fun ι => hW.2.2.2.1 ι _)).mono
      (ℱ'.mono (Real.toNNReal_le_toNNReal hs₀)) le_rfl
  have hHH : ∀ ω u, (hermitianBM S What u ω).IsHermitian := fun ω u =>
    QD.Lib.M8Stretch.isHermitian_hermitianBM _ _ u ω
  have hHerm : ∀ ω, (Hc ω).IsHermitian := fun ω => by
    rw [hHc]
    exact QD.Lib.M8Stretch.isHermitian_comparisonPath hL (fun u => hHH ω _) (hYH ω) _
  have hHrH : ∀ ω, (Hr ω).IsHermitian := fun ω => by
    rw [hHr]
    exact hHH ω _
  -- the live set
  set F := liveSet (M := M) S z (scStieltjes z) (M8.startTime ℓin) (M8.radius ℓin) μ (ℓin ^ (-(4 / 100 : ℝ)))
    (ℓin ^ (-0.01 : ℝ)) B tk T with hFd
  have hFc : IsClosed F := isClosed_liveSet _ _ _ _ _ _ _ _ _ _ _ (by linarith) hB
  have hbr : ∀ p ∈ F, ∃ g, BranchAt S z p g := by
    intro p hp
    obtain ⟨g, G, J, K', gr, Gr, hl⟩ := hp.2
    obtain ⟨hG, -, -, -, hup, -, hunit⟩ := hl.spec hz0
    subst hG
    exact ⟨g, hup, hunit⟩
  -- the stretch and the martingale event
  obtain ⟨τ, G₁, G₂, Nd, hS⟩ := stretch_ito hIto hFormula hExists hRC hc0 hc1 ha hab hb hΛ cd hcl hcd hM hz hz0
    hz1 hW hcT (by rw [hTn]; exact hT1.le) hHcm hHrm hHerm hFc hbr f (measurable_const (a := (0 : Λ → ℂ))) T tr
  have hSC : StretchConcl P' ℱ' What S z c Tn Hc Hr F f 0 T tr τ G₁ G₂ Nd := hS
  obtain ⟨c', hc'0, hc'1⟩ : ∃ c' : ℕ → ℝ≥0, c' 0 = c ∧ c' 1 = Tn := ⟨fun i => if i = 0 then c else Tn, rfl, rfl⟩
  have hEv := row_event hRC hFormula hVille hW (k := 1) (c := c') (Hc := fun _ => Hc) (Hr := Hr)
    (fun _ _ ω => hHerm ω) (F := fun _ => F) (f := f) (gd := 0) (s' := T) (tr := tr) (τ := fun _ => τ)
    (G₁ := fun _ => G₁) (G₂ := fun _ => G₂) (Nd := fun _ => Nd)
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [zero_add, hc'0, hc'1]
      exact hSC)
    (ρ := ρ) (K := Kq) (u := u) (Ku := 1) hKq hρ
    (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [zero_add, hc'0, hc'1, hTn, hc]
      exact (mul_le_mul_of_nonneg_left hδT hρ).trans hρK) hu.le
    (fun i _ => ae_of_all _ fun ω _ s _ _ x => by simpa using hf x) hHrH
    (fun i _ p hp hH1 hH2 G₁' G₂' hcl' v hv x => by
      obtain ⟨g, G, J, K', gr, Gr, hl⟩ := hp.2
      exact (hlr p.2.2 hH2 gr (hl.spec hz0).2.2.2.2.2.1 tr p hp hH1 rfl G₁' G₂' hcl' v hv x).1)
  have hnum : 4 * ((1 : ℕ) : ℝ) * ((n ^ 3 : ℕ) : ℝ) * Real.exp (-(u ^ 2) / (2 * Kq)) ≤ ℓin ^ (-K) := by
    push_cast
    simpa using hfin
  rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ] at hEv
  have hEv' := hEv.trans (ENNReal.ofReal_le_ofReal hnum)
  -- the bad event lies in the martingale event up to a null set
  have hae3 : ∀ᵐ ω ∂P', ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  refine (measure_mono_ae ((hSC.ae.and hae3).mono fun ω hω hbad => ?_)).trans hEv'
  obtain ⟨t, htk, htT', hno, hRe, gk, g, hgk, hg, x, hx⟩ := hbad
  by_contra hE
  have hcont : Continuous (fun s : ℝ => hermitianBM S What s.toNNReal ω) :=
    (QD.Lib.BranchRegularity.continuous_hermitianBM hω.2).comp continuous_real_toNNReal
  set t' : ℝ≥0 := t.toNNReal with ht'def
  have ht' : (t' : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have hct' : c ≤ t' := Real.toNNReal_le_toNNReal htk.le
  have ht'T : t' ≤ Tn := Real.toNNReal_le_toNNReal htT'
  have hlive : ∀ r : ℝ≥0, c ≤ r → r ≤ t' → stretchState S What c Hc Hr r ω ∈ F := by
    intro r h1 h2
    have h := hreachlive ω hcont t hRe htk htT' (fun x hx h => not_lt.1 fun h' => hno x h h' hx) r
      ⟨by rw [← hc]; exact NNReal.coe_le_coe.2 h1, by rw [← ht']; exact NNReal.coe_le_coe.2 h2⟩
    have h' := liveSet_mono_right htT' h
    convert h' using 1
    simp only [stretchState, hHc, hHr, Real.toNNReal_coe]
  have hA : stretchState S What c Hc Hr c ω ∈ F := hlive c le_rfl hct'
  have hτ : t' ≤ τ ω := hSC.2.2.2.1 ω hA t' ht'T hlive
  obtain ⟨-, hall⟩ := hω.1 hA
  obtain ⟨-, hclt, -, heqt⟩ := hall t' hct' hτ
  obtain ⟨-, hclc, -, heqc⟩ := hall c le_rfl (hSC.2.1 ω).1
  simp only [Pi.zero_apply, smul_zero, add_zero, Matrix.mulVec_zero, sub_zero] at heqt heqc
  have hN0 : Nd c ω = 0 := start_martingale_zero heqc intervalIntegral.integral_same
  -- the two ends
  rw [stretchState_start, hHc, hc] at hclc
  have hin : (stretchState S What c Hc Hr t' ω).2.1 =
      M8.comparisonPathLeft ℓ ℓin (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) t := by
    rw [comparisonPathLeft_stretch hL htk (fun s hs h1 => not_lt.1 fun h2 => hno s h1 h2 hs), ← hHc ω]
    rfl
  rw [hin, ht'] at hclt
  rw [clause_twoRes hclt hg, clause_twoRes hclc hgk] at heqt
  -- the martingale part
  have hN : ‖Nd t' ω x - Nd c ω x‖ < 2 * u := by
    by_contra h
    exact hE ⟨0, one_pos, t', by rw [hc'0]; exact hct', by rw [zero_add, hc'1]; exact ht'T,
      WithTop.coe_le_coe.2 hτ, x, by rw [hc'0]; exact not_lt.1 h⟩
  rw [hN0, Pi.zero_apply, sub_zero] at hN
  -- the drift
  set D := (M8.radius ℓin ^ 4 / (1 - T)) ^ 2 + Zb with hDd
  have hD0 : 0 ≤ D := by positivity
  have hI := timeIntegral_apply_le (F := fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ f)
    hct' hD0 (fun r hr1 hr2 y => by
      have h1 : c ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le (c.2.trans hr1.le)).2 hr1.le
      have h2 : r.toNNReal ≤ t' := Real.toNNReal_le_iff_le_coe.2 hr2
      obtain ⟨hFr, hclr, -, -⟩ := hall r.toNNReal h1 (h2.trans hτ)
      have hZ0 := (hlr (Hr ω) (hHrH ω) (g₀ ω) (by rw [hHr]; exact hg₀ ω t hRe) tr _ hFr
        (isHermitian_stretchState (hHerm ω)) rfl _ _ hclr f hf y).2
      obtain ⟨gr, hgr⟩ := exists_upper_of_live hz0 hFr
      have hr1' : ((r.toNNReal : ℝ≥0) : ℝ) ≤ T := (NNReal.coe_le_coe.2 (h2.trans ht'T)).trans_eq hTn
      have hb := live_im_bounds hM0 hcf hcd hz0 hFr (isHermitian_stretchState (hHerm ω)) (NNReal.coe_nonneg _)
        (show ((r.toNNReal : ℝ≥0) : ℝ) ≤ 1 by linarith) hgr
      obtain ⟨e1, e2⟩ := hclr gr hgr
      rw [e1, e2] at hZ0
      change ‖(opM tr (M3.pairDriftOn S (r.toNNReal : ℝ) (G₁ r.toNNReal ω) (G₂ r.toNNReal ω) Finset.univ) *ᵥ f) y‖ ≤ D
      rw [e1, e2]
      refine (drift_le hM0 hcf hcd (isHermitian_stretchState (hHerm ω)) (NNReal.coe_nonneg _)
        (show ((r.toNNReal : ℝ≥0) : ℝ) < 1 by linarith) hz0 hgr
        hR (fun x => (hb x).1) (fun x => (hb x).2) tr hf y hZ0).trans ?_
      have h1T : 0 < 1 - T := by linarith
      have : M8.radius ℓin ^ 4 / (1 - (r.toNNReal : ℝ)) ≤ M8.radius ℓin ^ 4 / (1 - T) :=
        div_le_div_of_nonneg_left (by positivity) h1T (by linarith)
      have h0 : 0 ≤ M8.radius ℓin ^ 4 / (1 - (r.toNNReal : ℝ)) := div_nonneg (by positivity) (by linarith)
      simp only [hDd]
      gcongr) x
  have hdt : (t' : ℝ) - c ≤ δ := by rw [ht', hc]; linarith
  have hID : D * ((t' : ℝ) - c) ≤ D * δ := mul_le_mul_of_nonneg_left hdt hD0
  have hdiff : opM tr (twoRes (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin
      (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) t) S t z g)
      (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin
        (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) t) S t z g)ᴴ -
      twoRes (shiftedResolvent (M8.comparisonPath ℓ ℓin
        (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) tk) S tk z gk)
        (shiftedResolvent (M8.comparisonPath ℓ ℓin
          (fun s => hermitianBM S What s.toNNReal ω) (Ytilde ω) tk) S tk z gk)ᴴ) *ᵥ f =
      Nd t' ω + timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ f) c t' := by
    rw [opM_sub, Matrix.sub_mulVec, heqt]
    abel
  rw [hdiff, Pi.add_apply] at hx
  have := norm_add_le (Nd t' ω x)
    (timeIntegral (fun s => opM tr (M3.pairDriftOn S s (G₁ s ω) (G₂ s ω) Finset.univ) *ᵥ f) c t' x)
  rw [mul_comm] at hdrift
  linarith

end QD.M8Tail
